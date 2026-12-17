module

public import CFSG.Sporadic.Co2Jc.Words
import CFSG.Sporadic.Co2Smith.GlNJH1

namespace CFSG.Sporadic.Co2Jc
open CFSG.Sporadic.Co2Smith

public theorem wordAct_lt {w : List ℕ} (hw : ∀ k ∈ w, k < 3) {m : ℕ} (hm : m < 1024) :
    wordAct w m < 1024 := by
  induction w with
  | nil => simpa [wordAct] using hm
  | cons k w ih =>
    have hk : k < 3 := hw k (by simp)
    have hw' : ∀ j ∈ w, j < 3 := fun j hj => hw j (by simp [hj])
    change CFSG.Sporadic.Co2Smith.Native.glNJT k (wordAct w m) < 1024
    exact glNJT_lt hk _

end CFSG.Sporadic.Co2Jc
