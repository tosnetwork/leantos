import TrialTrace

open Transfer TrialTrace
private def columns (f : Fields) : List Nat :=
  [f.fits.toNat, f.packed.toNat, f.code, f.debit, f.net, f.mine, f.rest, f.fine, f.cells, f.bits]

private def emit (id pos cap : Nat) (row : Row) : String :=
  let b := row.book
  let last := (row.ending.map columns).getD (List.replicate 10 0)
  let xs := [id,pos,cap] ++ columns row.reading ++ last ++
    [b.balance,b.fines,b.collected,b.forwarding,b.reserve,b.cells,b.bits,b.skipped,row.answer.getD 99]
  String.intercalate " " (xs.map toString)

private def layout (c b d root : Nat) : Layout :=
  ⟨c,b,d,if root = 1024 then none else some root⟩

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let some xs := ((line.trimAscii.toString.splitOn " ").mapM String.toNat?)
      | throw (IO.userError "non-numeric input")
    let [id,m,bal,v,lump,bit,cell,frac,limit,bits,depth,ac,ab,c0,b0,d0,r0,c1,b1,d1,r1,c2,b2,d2,r2] := xs
      | throw (IO.userError "expected one request and three layouts")
    let p : MsgPrices := ⟨lump,bit,cell,frac⟩
    let pay := m%2 == 1
    let cap := allowance p.look limit (lookFunds pay bal v)
    let i : Layouts.Input := ⟨p,⟨limit,bits,depth,ac,ab⟩,⟨bal,0,0,0,0,0,0,0⟩,v,pay,m>=2,cap⟩
    let rows := trace i [layout c0 b0 d0 r0, layout c1 b1 d1 r1, layout c2 b2 d2 r2]
    for row in rows, pos in [:rows.length] do
      IO.println (emit id pos cap row)
