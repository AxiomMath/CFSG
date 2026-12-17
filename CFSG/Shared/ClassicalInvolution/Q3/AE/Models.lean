module

public import CFSG.ClassicalInvolution.Q3.AE.Group
public import Mathlib.GroupTheory.PGroup
import CFSG.ClassicalInvolution.Q3.AE.Models
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

namespace CFSG.ClassicalInvolution.Q3.Sec13.Sit16

public theorem e16b6_perm_one_of_normal (N : Subgroup ↥(AE.aeSub 6)) [N.Normal]
    (hN : IsPGroup 2 ↥N) : ∀ w ∈ N, (w : AE.Wr 6).perm = 1 := by
  let pm : ↥(AE.aeSub 6) →* ↥(alternatingGroup (Fin 6)) :=
    MonoidHom.codRestrict ((AE.permHom 6).comp (AE.aeSub 6).subtype) _
      (fun w => Equiv.Perm.mem_alternatingGroup.mpr ((AE.mem_aeSub).mp w.2).2)
  have hsurj : Function.Surjective pm := by
    intro σ
    have hσ : (σ : Equiv.Perm (Fin 6)) ∈ alternatingGroup (Fin 6) := σ.2
    refine ⟨⟨AE.Wr.ofPerm (σ : Equiv.Perm (Fin 6)), ?_⟩, ?_⟩
    · exact AE.mem_aeSub.mpr ⟨by simp [AE.Wr.wsum, AE.Wr.ofPerm],
        Equiv.Perm.mem_alternatingGroup.mp hσ⟩
    · exact Subtype.ext rfl
  have : (N.map pm).Normal := Subgroup.Normal.map inferInstance pm hsurj
  have hP : IsPGroup 2 ↥(N.map pm) := hN.map pm
  have hsimp : IsSimpleGroup ↥(alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map pm) with hbot | htop
  · intro w hw
    have hpw : pm w ∈ N.map pm := Subgroup.mem_map_of_mem pm hw
    rw [hbot, Subgroup.mem_bot] at hpw
    exact congrArg (fun y : ↥(alternatingGroup (Fin 6)) => (y : Equiv.Perm (Fin 6))) hpw
  · exact absurd (htop ▸ hP) not_isPGroup_top_alt6

end CFSG.ClassicalInvolution.Q3.Sec13.Sit16
