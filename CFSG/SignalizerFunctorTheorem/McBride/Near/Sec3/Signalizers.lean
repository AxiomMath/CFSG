module

public import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec3.Thm310
public import CFSG.SignalizerFunctorTheorem.McBride.Near.Sec3.Thm311b
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

open CFSG.Open

namespace CFSG.SignalizerFunctorTheorem.McBride.Near

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subgroup G} {θ : G → Subgroup G}

theorem thetaLG_mem_assoc
    (hθ : NearFunctor p A θ)
    {Y : Subgroup G} (hY : Y ∈ dset p A θ)
    (hc : IsCompleteIn (signalizers p A (thetaYFun p A θ Y) (NearASolvable p A))) :
    thetaLG p A θ Y ∈ assoc p A θ := by
  obtain ⟨W', hW', hmax⟩ := hc
  have hle : thetaLG p A θ Y ≤ W' := by
    refine iSup₂_le fun X hX => ?_
    exact (thetaL_le_thetaY' hθ hY hX).trans
      (hmax _ (Thm310.thetaY_mem_signalizers hθ (thetaY_mem_esetX' hθ hY hX)))
  have hW'θ : W' ∈ assoc p A θ :=
    signalizers_mono_functor (fun a _ _ => Thm310.thetaY_le Y (θ a)) hW'
  have hadm : Admits A (thetaLG p A θ Y) := by
    refine Admits.iSup fun X => Admits.iSup fun _ => ?_
    refine Admits.iSup fun P => Admits.iSup fun hP => ?_
    exact hP.1.1.2.1.1.1
  exact mem_assoc_of_le hθ.prime hW'θ hle hadm

end CFSG.SignalizerFunctorTheorem.McBride.Near
