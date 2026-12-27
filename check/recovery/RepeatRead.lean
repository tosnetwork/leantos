import SharedView
import Reopen

namespace PairedHistory.Readback.Receipts.Reopen
open Cells.SharedGraph.Multiple
open SharedView (view Agreement)

theorem replay {p q : Reencode.Packet} (cert : Agreement p q)
    (project : SharedView.View → Snapshot) (x : Snapshot) (before after : List Snapshot) :
    scan x (before ++ project (view p) :: project (view q) :: after) =
    scan x (before ++ project (view p) :: after) := by
  rw [←SharedView.identical cert]
  exact duplicate _ _ _ _

end PairedHistory.Readback.Receipts.Reopen
#print axioms PairedHistory.Readback.Receipts.Reopen.replay
