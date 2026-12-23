// Mirror the batch protocol in store.cpp with the RTOS storage implementation.
use std::io::{self, BufRead, Write};
use storage::db::rocksdb::{AccessType, RocksDb};

fn main() -> anyhow::Result<()> {
    let db = RocksDb::new(".", "store", None, AccessType::ReadWrite)?;
    let table = db.table::<String>("replay", true)?;
    if std::env::args().nth(1).as_deref() == Some("read") {
        table.for_each(&mut |key, value| {
            println!(
                "{}\t{}",
                std::str::from_utf8(key)?,
                std::str::from_utf8(value)?
            );
            Ok(true)
        })?;
        return Ok(());
    }
    assert_eq!(std::env::args().len(), 1);
    let mut input = io::stdin().lock().lines();
    while let Some(start) = input.next() {
        assert_eq!(start?, "begin");
        let mut ok = true;
        let mut puts = Vec::new();
        let mut deletes = Vec::new();
        let end = loop {
            let line = input.next().expect("missing batch boundary")?;
            if line.starts_with("end ") {
                break line;
            }
            let (key, value) = line[1..].split_once('\t').expect("batch entry");
            assert!(!key.is_empty());
            match line.as_bytes()[0] {
                b'?' => {
                    let got = table.try_get_raw(key.as_bytes())?;
                    ok &= match got {
                        None => value.is_empty(),
                        Some(found) => !value.is_empty() && found.as_ref() == value.as_bytes(),
                    };
                }
                b'+' if !value.is_empty() => puts.push((key.to_owned(), value.to_owned())),
                b'-' => deletes.push(key.to_owned()),
                _ => panic!("batch operation"),
            }
        };
        if !ok {
            println!("skip");
            io::stdout().flush()?;
            continue;
        }
        let puts: Vec<_> = puts
            .iter()
            .map(|(k, v)| (k.as_bytes(), v.as_bytes()))
            .collect();
        let deletes: Vec<_> = deletes.iter().map(|k| k.as_bytes()).collect();
        if end == "end before" {
            unsafe { libc::_exit(81) }
        }
        assert!(matches!(
            end.as_str(),
            "end commit" | "end after" | "end flush"
        ));
        table.write_batch_sync(&puts, &deletes)?;
        if end == "end after" {
            unsafe { libc::_exit(82) }
        }
        if end == "end flush" {
            table.sync_wal()?;
            table.flush_family()?;
            unsafe { libc::_exit(83) }
        }
        println!("applied");
        io::stdout().flush()?;
    }
    Ok(())
}
