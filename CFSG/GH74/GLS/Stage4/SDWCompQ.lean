module

public import CFSG.GroupTheory.QuasiDihedralFusion.Defs
import CFSG.GroupTheory.QuasiDihedralFusion.Basic
import CFSG.GroupTheory.QuasiDihedralFusion.Structure
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion

public section

namespace CFSG.GH74.GLS.Stage4.Rest

private theorem sdwQ_aux_isPGroup_closure_pair {G : Type*} [Group G] {a b : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hab : Commute a b) :
    IsPGroup 2 (Subgroup.closure ({a, b} : Set G)) := by
  have hcomm : ({a, b} : Set G).Pairwise Commute := by
    intro x hx y hy hxy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hab
    · rcases hy with rfl | rfl
      · exact hab.symm
      · exact absurd rfl hxy
  have hcommU : IsMulCommutative (Subgroup.closure ({a, b} : Set G)) :=
    Subgroup.isMulCommutative_closure hcomm
  have hsq : ∀ x ∈ Subgroup.closure ({a, b} : Set G), x ^ 2 = 1 := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [← ha]; exact pow_orderOf_eq_one _
      · rw [← hb]; exact pow_orderOf_eq_one _
    | one => exact one_pow 2
    | mul x y hx hy ihx ihy =>
      have hxy : Commute x y :=
        congrArg Subtype.val (isMulCommutative_iff.mp hcommU ⟨x, hx⟩ ⟨y, hy⟩)
      rw [hxy.mul_pow, ihx, ihy, one_mul]
    | inv x hx ih => rw [inv_pow, ih, inv_one]
  intro g
  exact ⟨1, Subtype.ext (by simpa using hsq g g.2)⟩

theorem sdw_not_klein_four_in_Q {X : Type} [Group X] [Finite X] {R : Sylow 2 X} {K₀ : Subgroup X}
    (h : CFSG.QuasiDihedralFusion.IsQGroupData R K₀) {u v : X} (hu : u ∈ K₀) (hv : v ∈ K₀)
    (hu2 : orderOf u = 2) (hv2 : orderOf v = 2) (huv : u * v = v * u) (hne : u ≠ v) : False := by
  have : K₀.Normal := h.normal
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, -, ⟨eY⟩⟩ := h.quaternion.exists_quaternion_equiv
  set u' : K₀ := ⟨u, hu⟩ with hu'
  set v' : K₀ := ⟨v, hv⟩ with hv'
  have hu'2 : orderOf u' = 2 := by rw [hu', Subgroup.orderOf_mk]; exact hu2
  have hv'2 : orderOf v' = 2 := by rw [hv', Subgroup.orderOf_mk]; exact hv2
  obtain ⟨P, hP⟩ := (sdwQ_aux_isPGroup_closure_pair hu'2 hv'2 (Subtype.ext huv)).exists_le_sylow
  have hu'P : u' ∈ (P : Subgroup K₀) := hP (Subgroup.subset_closure (Set.mem_insert _ _))
  have hv'P : v' ∈ (P : Subgroup K₀) :=
    hP (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨eP⟩ := CFSG.QuasiDihedralFusion.nonempty_sylow_equiv_inf R K₀ P
  let e : P ≃* QuaternionGroup (2 ^ k) := eP.trans eY
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hinv : ∀ (c : K₀) (hc : c ∈ (P : Subgroup K₀)), orderOf c = 2 →
      e ⟨c, hc⟩ = QuaternionGroup.a (2 ^ k : ℕ) := by
    intro c hc hc2
    apply quaternionGroup_eq_a_of_orderOf_eq_two
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk]
    exact hc2
  have h1 := (hinv u' hu'P hu'2).trans (hinv v' hv'P hv'2).symm
  exact hne (congrArg (fun c : (P : Subgroup K₀) => ((c : K₀) : X)) (e.injective h1))

end CFSG.GH74.GLS.Stage4.Rest
