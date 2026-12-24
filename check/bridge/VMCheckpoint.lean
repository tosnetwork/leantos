namespace VMMap
open Machine

theorem checkpointSave (tag live saved : Nat) :
    common_checkpointSave tag live saved = Checkpoint.save tag live saved := by
  unfold common_checkpointSave Checkpoint.save
  grind

theorem checkpointPublish (code live saved : Nat) :
    common_checkpointPublish code live saved = Checkpoint.publish code live saved := by
  unfold common_checkpointPublish Checkpoint.publish
  grind

theorem checkpointResume (jump : Bool) (k : Nat) :
    common_checkpointResume jump k = Checkpoint.resume jump k := by
  unfold common_checkpointResume Checkpoint.resume
  grind

theorem checkpointStatus (k : Nat) (resumed fault : Bool) :
    common_checkpointStatus k resumed fault = Checkpoint.status k resumed fault := by
  unfold common_checkpointStatus Checkpoint.status
  grind

end VMMap

#print axioms VMMap.checkpointSave
#print axioms VMMap.checkpointPublish
#print axioms VMMap.checkpointResume
#print axioms VMMap.checkpointStatus
