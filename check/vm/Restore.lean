import Machine

open Machine.Child

def asInt : Slot → IO String
  | .integer n => pure (toString n)
  | _ => throw (IO.userError "unexpected non-integer return")

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [index,k,m,r,l,j,u,a,b,t,w,g] :=
        (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "nested call input")
    if k > 1 || j > 1 || ![0,8,256,264].contains m || ![0,3,8,256,264].contains u ||
        r > 40 || a > 40 || l > 600 || b > 600 || (t != 0 && t != 6) || w > 40 || g > 600 then
      throw (IO.userError "nested call domain")
    let prior := ints ((List.range w).map (· + 100))
    let argc := w + 4 + u/256 + (u/8%2) + j
    let outer : Call := ⟨⟨m,r,ints [99],(0,0),none⟩,k,l,argc⟩
    let inner : Call := ⟨⟨u,a,prior,(0,0),none⟩,j,b,2⟩
    let out := nest [outer,inner] (fun n => leaf u t n (0,0)) g
    let stack ← out.stack.mapM asInt
    IO.println (String.intercalate " "
      ([toString index,toString out.status,toString out.gas,toString out.saved.isSome.toNat] ++ stack))
