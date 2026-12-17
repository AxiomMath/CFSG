
module

public import Certificates.Data.Kernel.SporSch.J4SCols
public import CFSG.Sporadic.Schreier.J4SCommGenInputs
import CFSG.Certificates.Kernel.Spor.RawOrbEval
import CFSG.Init.Task

public section

namespace CFSG.KS.SporSch.C11

private theorem xorSubK_eq : ∀ (V : List Nat) (m : Nat),
    xorSubK V m = CFSG.Sporadic.J4Schreier.xorSub V m
  | [], _ => rfl
  | v :: V, m => by
    change Nat.xor (Bool.rec (motive := fun _ => Nat) 0 v (Nat.beq (Nat.mod m 2) 1))
      (xorSubK V (Nat.div m 2)) = _
    rw [xorSubK_eq V, CFSG.Sporadic.J4Schreier.xorSub, KC.SlpM.chk_nIf]
    by_cases hm : m % 2 = 1
    · have hb : Nat.beq (Nat.mod m 2) 1 = true := Nat.beq_eq.mpr hm
      rw [ite_eq_left hb, ite_eq_left hm]
      rfl
    · have hb : ¬ Nat.beq (Nat.mod m 2) 1 = true := fun h => hm (Nat.eq_of_beq_eq_true h)
      rw [ite_eq_right hb, ite_eq_right hm]
      rfl

theorem span_sound {V : List Nat} (h : spanK V = true) :
    ∀ c < 2048, ∃ m < 2048, CFSG.Sporadic.J4Schreier.xorSub V m = c := by
  unfold spanK at h
  have e := Nat.eq_of_beq_eq_true h
  rw [CFSG.KS.Raw.Orb.foldN_eq] at e
  intro c hc
  obtain ⟨m, hm, e⟩ := full_cover (xorSubK V) (N := 2048) e c hc
  exact ⟨m, hm, by rw [← xorSubK_eq]; exact e⟩

end CFSG.KS.SporSch.C11

end
