import Transfer.Printed
open Transfer.Printed

def main (args : List String) : IO Unit := do
  let lines ← match args with
    | ["cpp"] => pure cppFile
    | ["rust"] => pure rustFile
    | _ => throw (IO.userError "expected cpp or rust")
  IO.println (String.intercalate "\n" lines)
