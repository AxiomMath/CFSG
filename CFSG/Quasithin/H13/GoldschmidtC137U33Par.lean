module

public import CFSG.Quasithin.Background.C2Blocks
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LayerBin
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.U3.GC137

open Subgroup CFSG.Quasithin CFSG.QuasithinUnique

section Iso

variable {Q Y : Type} [Group Q] [Group Y]

theorem isG2Two_of_equiv (Φ : Q ≃* Y) (h : IsG2Two Y) : IsG2Two Q := by
  obtain ⟨hc, hz, D, hDn, hDi, hDp⟩ := h
  refine ⟨?_, ?_, D.map Φ.symm.toMonoidHom, ?_, ?_, ?_⟩
  · rw [Nat.card_congr Φ.toEquiv]
    exact hc
  · ext z
    rw [Subgroup.mem_bot]
    constructor
    · intro hz'
      have : Φ z ∈ Subgroup.center Y := Subgroup.mem_center_iff.2 fun g => by
        obtain ⟨q, rfl⟩ := Φ.surjective g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz' q]
      rw [hz, Subgroup.mem_bot] at this
      exact Φ.injective (by rw [this, map_one])
    · rintro rfl
      exact Subgroup.one_mem _
  · exact Subgroup.Normal.map hDn _ Φ.symm.surjective
  · exact (Subgroup.index_map_equiv D Φ.symm).trans hDi
  · exact Obs3324.isPSU_of_equiv (D.equivMapOfInjective Φ.symm.toMonoidHom Φ.symm.injective).symm hDp

theorem isMaxParabolic2_of_equiv (Φ : Q ≃* Y) {P : Subgroup Y}
    (h : IsMaxParabolic2 (⊤ : Subgroup Y) P) :
    IsMaxParabolic2 (⊤ : Subgroup Q) (P.map Φ.symm.toMonoidHom) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨L829N.s9g2_isParabolic_map_top Φ.symm h1, fun htop => h2 ?_, fun Q' hQ' hQ'top hle => ?_⟩
  · have := congrArg (Subgroup.map Φ.toMonoidHom) htop
    rwa [LocalAnalysis.WeakClosure81.w183finSp44Pair_map_map_symm, Subgroup.map_top_of_surjective _ Φ.surjective] at this
  · have hQ'Y : IsParabolic2 (⊤ : Subgroup Y) (Q'.map Φ.toMonoidHom) := L829N.s9g2_isParabolic_map_top Φ hQ'
    have hne : Q'.map Φ.toMonoidHom ≠ ⊤ := fun htop => hQ'top (by
      have := congrArg (Subgroup.map Φ.symm.toMonoidHom) htop
      rwa [map_symm_map_equiv, Subgroup.map_top_of_surjective _ Φ.symm.surjective] at this)
    have hle' : P ≤ Q'.map Φ.toMonoidHom := by
      intro y hy
      have : Φ.symm y ∈ Q' := hle ⟨y, hy, rfl⟩
      exact ⟨_, this, by simp⟩
    have := h3 _ hQ'Y hne hle'
    have h4 := congrArg (Subgroup.map Φ.symm.toMonoidHom) this
    rwa [map_symm_map_equiv] at h4

end Iso

end CFSG.Quasithin.H13.U3.GC137
