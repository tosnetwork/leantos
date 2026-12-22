import Restart

def main : IO Unit := do
  for p in [:9] do
    for b in [:2] do
      IO.println s!"{2*p+b} {Restart.action p (b == 1)}"
