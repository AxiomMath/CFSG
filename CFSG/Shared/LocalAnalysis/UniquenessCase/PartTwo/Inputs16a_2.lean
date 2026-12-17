module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs16a
import CFSG.Quasithin.EmptyFaithful.S151bModule

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement

public theorem s16h_perm_eq_one_of_fixes {W : Type} [CommGroup W]
    {A L : Subgroup (MulAut W)}
    (hgen : (⨆ X ∈ conjSubs A (commSub (⊤ : Subgroup W) L), X) = ⊤)
    (h2 : ∀ g ∈ A, g ∉ normalizer (L : Set (MulAut W)) →
      ⁅L, L.map (MulAut.conj g).toMonoidHom⁆ = ⊥ ∧
        commSub (commSub (⊤ : Subgroup W) L) (L.map (MulAut.conj g).toMonoidHom) = ⊥)
    {l : MulAut W} (hl : l ∈ L)
    (hfix : ∀ u ∈ commSub (⊤ : Subgroup W) L, l u = u) : l = 1 := by
  have hF : fixV (Subgroup.zpowers l) = ⊤ := by
    rw [← top_le_iff, ← hgen]
    apply iSup_le
    intro X
    apply iSup_le
    intro hX
    obtain ⟨a, ha, rfl⟩ := hX
    intro u hu
    rw [mem_fixV_zpowers_iff_apply]
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hu
    by_cases haN : a ∈ normalizer (L : Set (MulAut W))
    · have haw : a w ∈ commSub (⊤ : Subgroup W) L :=
        commSub_top_map151b (X := L) (Y := L) (g := a)
          (fun x hx => (Subgroup.mem_normalizer_iff.mp haN x).mp hx) w hw
      exact hfix (a w) haw
    · have hainvN : a⁻¹ ∉ normalizer (L : Set (MulAut W)) := by
        intro hcon
        exact haN ((normalizer (L : Set (MulAut W))).inv_mem hcon)
      have hbot := (h2 a⁻¹ (A.inv_mem ha) hainvN).2
      have hle := commSub_eq_bot_iff.mp hbot
      have hy : (MulAut.conj a⁻¹).toMonoidHom l ∈ L.map (MulAut.conj a⁻¹).toMonoidHom :=
        Subgroup.mem_map_of_mem (MulAut.conj a⁻¹).toMonoidHom hl
      have hconj : (MulAut.conj a⁻¹).toMonoidHom l = a⁻¹ * l * a := rfl
      have hfixy : (a⁻¹ * l * a) w = w := by
        rw [← hconj]
        exact (mem_fixV.mp (hle hw)) _ hy
      have h1 : a⁻¹ (l (a w)) = w := by
        simpa [MulAut.mul_apply] using hfixy
      have h2' : l (a w) = a w := by
        have := congrArg (fun z => a z) h1
        rwa [MulAut.apply_inv_self] at this
      exact h2'
  ext v
  have hv : v ∈ fixV (Subgroup.zpowers l) := by rw [hF]; trivial
  simpa using (mem_fixV_zpowers_iff_apply.mp hv)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
