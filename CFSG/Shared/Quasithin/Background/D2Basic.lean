module

public import CFSG.Quasithin.Background.D2Basic
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.IsPerfect

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public lemma c23a_commSub_zpowers_le {W : Type*} [CommGroup W] (τ : MulAut W)
    (C' : Subgroup W) (hB1 : ∀ u : W, τ u * u⁻¹ ∈ C')
    (hB2 : ∀ u : W, τ⁻¹ u * u⁻¹ ∈ C') :
    commSub ⊤ (Subgroup.zpowers τ) ≤ C' := by
  refine (Subgroup.closure_le _).2 ?_
  rintro c ⟨x, hx, u, -, rfl⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact c23a_zpow_mul_inv_mem τ C' hB1 hB2 k u

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public lemma s16h_apply_commSub_zpowers_mem {W : Type} [CommGroup W] {g i : MulAut W}
    (hgi : g * i = i * g) {w : W}
    (hw : w ∈ commSub (⊤ : Subgroup W) (Subgroup.zpowers i)) :
    g w ∈ commSub (⊤ : Subgroup W) (Subgroup.zpowers i) := by
  refine Subgroup.closure_induction (p := fun c _ =>
      g c ∈ commSub (⊤ : Subgroup W) (Subgroup.zpowers i)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y, hy, u, -, rfl⟩
    have hyg : g * y = y * g := f4e_commute_zpowers_of hgi hy
    have h1 : g (y u) = y (g u) := by rw [← MulAut.mul_apply, hyg, MulAut.mul_apply]
    rw [map_mul, map_inv, h1]
    exact Subgroup.subset_closure ⟨y, hy, g u, Subgroup.mem_top _, rfl⟩
  · rw [map_one]; exact Subgroup.one_mem _
  · intro a b _ _ ha hb
    rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  · intro a _ ha
    rw [map_inv]; exact Subgroup.inv_mem _ ha

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w16g_mem_perfect_chain (R : Subgroup (MulAut W)) (hR : ⁅R, R⁆ = R)
    (Y₀ Y₁ Y : Subgroup W) (h1 : commSub Y₁ R ≤ Y₀) (h2 : commSub Y R ≤ Y₁)
    {r : MulAut W} (hr : r ∈ R) {y : W} (hy : y ∈ Y) : r y * y⁻¹ ∈ Y₀ := by
  have : Group.IsPerfect ↥R := Subgroup.isPerfect_iff.mpr hR
  let θ : ↥R →* W ⧸ Y₀ :=
    { toFun := fun s => QuotientGroup.mk ((s : MulAut W) y * y⁻¹)
      map_one' := by simp
      map_mul' := by
        intro s t
        have ht : (t : MulAut W) y * y⁻¹ ∈ Y₁ :=
          h2 (Subgroup.subset_closure ⟨(t : MulAut W), t.2, y, hy, rfl⟩)
        have hs : (s : MulAut W) ((t : MulAut W) y * y⁻¹) *
            ((t : MulAut W) y * y⁻¹)⁻¹ ∈ Y₀ :=
          h1 (Subgroup.subset_closure ⟨(s : MulAut W), s.2, _, ht, rfl⟩)
        have hquot : ((s : MulAut W) ((t : MulAut W) y * y⁻¹) : W ⧸ Y₀) =
            (((t : MulAut W) y * y⁻¹ : W) : W ⧸ Y₀) := by
          rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
          exact hs
        have hEq1 : ((s * t : ↥R) : MulAut W) y * y⁻¹ =
            (s : MulAut W) ((t : MulAut W) y * y⁻¹) *
              ((s : MulAut W) y * y⁻¹) := by
          rw [Subgroup.coe_mul, MulAut.mul_apply, map_mul, map_inv]
          group
        show QuotientGroup.mk (((s * t : ↥R) : MulAut W) y * y⁻¹) =
          QuotientGroup.mk ((s : MulAut W) y * y⁻¹) *
            QuotientGroup.mk ((t : MulAut W) y * y⁻¹)
        rw [hEq1, QuotientGroup.mk_mul, hquot]
        exact mul_comm _ _ }
  have hmem : (⟨r, hr⟩ : ↥R) ∈ θ.ker :=
    Group.Abelianization.commutator_le_ker θ Group.IsPerfect.mem_commutator
  have hθ : θ ⟨r, hr⟩ = 1 := MonoidHom.mem_ker.mp hmem
  have h1' : QuotientGroup.mk (r y * y⁻¹) = (1 : W ⧸ Y₀) := by
    show θ ⟨r, hr⟩ = 1
    exact hθ
  exact (QuotientGroup.eq_one_iff (r y * y⁻¹)).mp h1'

end CFSG.LocalAnalysis.WeakClosure81
