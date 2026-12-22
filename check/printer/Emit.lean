import Transfer.Printed
open Transfer.Printed

def main (args : List String) : IO Unit := do
  let lines ← match args with
    | ["names"] => pure [String.intercalate " " (rules.map Rule.name)]
    | ["cpp"] => pure cppFile
    | ["rust"] => pure rustFile
    | _ => throw (IO.userError "expected cpp, rust or names")
  IO.println (String.intercalate "\n" lines)
