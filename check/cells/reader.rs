use anyhow::{anyhow, ensure, Result};
use rtos_block::{
    base64_decode, base64_encode,
    boc_compression::{boc_compress, boc_decompress, CompressionAlgorithm},
    BocReader, Cell, CellLoader, CellsTempStorage, UInt256,
};
use std::{
    collections::BTreeMap,
    io::{self, BufRead, Cursor},
    sync::Arc,
};

struct Store {
    rows: BTreeMap<u32, Cell>,
    loader: CellLoader,
    cleaned: bool,
}

impl Store {
    fn fresh() -> Self {
        Self {
            rows: BTreeMap::new(),
            loader: Arc::new(|_| Err(anyhow!("unexpected external cell"))),
            cleaned: false,
        }
    }
}

impl CellsTempStorage for Store {
    fn load_hash_and_depth(&self, index: u32) -> Result<(UInt256, u16)> {
        let c = self.load_cell(index)?;
        Ok((c.repr_hash().clone(), c.repr_depth()))
    }
    fn load_cell(&self, index: u32) -> Result<Cell> {
        self.rows
            .get(&index)
            .cloned()
            .ok_or_else(|| anyhow!("missing cell"))
    }
    fn store_cell(&mut self, index: u32, cell: &Cell) -> Result<()> {
        ensure!(!self.cleaned && self.rows.insert(index, cell.clone()).is_none());
        Ok(())
    }
    fn cleanup(&mut self) -> Result<()> {
        ensure!(!self.cleaned);
        self.cleaned = true;
        Ok(())
    }
    fn loader(&self) -> &CellLoader {
        &self.loader
    }
}

fn observations(roots: &[Cell]) -> String {
    roots
        .iter()
        .map(|c| format!("{}/{:X},", c.repr_depth(), c.repr_hash()))
        .collect()
}

fn pack(bytes: &[u8]) -> Result<()> {
    let stream = BocReader::new().stream_read(&mut Cursor::new(bytes))?;
    ensure!(!stream.interrupted && (1..=3).contains(&stream.roots.len()));
    let expected = observations(&stream.roots);
    let mut mem = Store::fresh();
    let mut file = Store::fresh();
    let mut src = Cursor::new(bytes);
    for data in [
        BocReader::new().read(bytes)?,
        BocReader::new().read_to_storage(bytes, &mut mem)?,
        BocReader::new().read_to_storage_from_reader(&mut src, &mut file)?,
    ] {
        ensure!(!data.interrupted && observations(&data.roots) == expected);
    }
    ensure!(src.position() == bytes.len() as u64);
    for s in [mem, file] {
        ensure!(s.cleaned && s.rows.len() == stream.header.cells_count);
    }
    print!("{expected}");
    for algo in [
        CompressionAlgorithm::BaselineLZ4,
        CompressionAlgorithm::ImprovedStructureLZ4,
    ] {
        let packet = boc_compress(stream.roots.clone(), algo)?;
        print!(" {}", base64_encode(packet));
    }
    println!();
    Ok(())
}

fn main() -> Result<()> {
    let mode = std::env::args().nth(1).ok_or_else(|| anyhow!("mode"))?;
    ensure!(matches!(mode.as_str(), "pack" | "unpack"));
    for line in io::stdin().lock().lines() {
        let line = line?;
        ensure!((1..=65536).contains(&line.len()));
        let bytes = base64_decode(line)?;
        if mode == "pack" {
            pack(&bytes)?;
        } else {
            let roots = boc_decompress(bytes, 65536)?;
            ensure!((1..=3).contains(&roots.len()));
            println!("{}", observations(&roots));
        }
    }
    Ok(())
}
