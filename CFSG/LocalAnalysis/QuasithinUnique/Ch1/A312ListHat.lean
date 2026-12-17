module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListAlt
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.QuasithinUnique.Vol2Native.A312L

open scoped commutatorElement
open CFSG.Quasithin CFSG.QuasithinUnique.Unc25K1.Six

theorem solvable_overgroups_of_isSylowTwoOf {Y : Type} [Group Y] [Finite Y] {T₀ : Subgroup Y}
    (hT₀ : CFSG.QuasithinUnique.IsSylowTwoOf T₀ ⊤)
    (h : ∀ M : Subgroup Y, T₀ ≤ M → M ≠ ⊤ → Group.IsSolvable ↥M) {T : Subgroup Y}
    (hT : CFSG.QuasithinUnique.IsSylowTwoOf T ⊤) (M : Subgroup Y) (hTM : T ≤ M) (hne : M ≠ ⊤) :
    Group.IsSolvable ↥M := by
  obtain ⟨g, hg⟩ := H13.L32A.C.SkPf.exists_map_conj_eq hT hT₀
  let e : Y ≃* Y := MulAut.conj g
  refine isSolvable_map_mulEquiv e M (h _ ?_ ?_)
  · rw [← hg]
    exact Subgroup.map_mono hTM
  · intro htop
    apply hne
    have := congrArg (Subgroup.map e.symm.toMonoidHom) htop
    rw [map_symm_map_equiv, Subgroup.map_top_of_surjective _ e.symm.surjective] at this
    exact this

theorem A312For.of_central_quotient {X Y : Type} [Group X] [Finite X] [Group Y] [Finite Y]
    (hq : CFSG.IsQuasisimple X) (π : X →* Y) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center X)
    (h : ∀ T : Subgroup Y, CFSG.QuasithinUnique.IsSylowTwoOf T ⊤ → ∀ M : Subgroup Y, T ≤ M →
      M ≠ ⊤ → Group.IsSolvable ↥M) : A312For X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow 2 X))
  have hT := H13.L32A.C.SkPf.isSylowTwoOf_sylow P
  refine A312For.of_solvable_overgroups hq (P : Subgroup X) hT fun M hPM hMtop => ?_
  have hTY := A312.isSylowTwoOf_top_map π hπ hT
  have hMY : (P : Subgroup X).map π ≤ M.map π := Subgroup.map_mono hPM
  have hne : M.map π ≠ ⊤ := by
    intro htop
    apply hMtop
    have hsup : M ⊔ Subgroup.center X = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : Subgroup X) = (M.map π).comap π := by rw [htop, Subgroup.comap_top]
        _ = M ⊔ π.ker := Subgroup.comap_map_eq π M
        _ ≤ M ⊔ Subgroup.center X := sup_le_sup_left hker M
    exact eq_top_of_sup_center (Group.isPerfect_def.mp hq.1) hsup
  have hMsolv : Group.IsSolvable ↥(M.map π) := h _ hTY _ hMY hne
  have hkersolv : Group.IsSolvable ↥(π.subgroupMap M).ker := by
    have : IsMulCommutative ↥(π.subgroupMap M).ker := ⟨⟨fun a b => by
      have ha : (a.1 : X) ∈ π.ker := by
        have := a.2
        rw [MonoidHom.mem_ker] at this ⊢
        exact congrArg Subtype.val this
      exact Subtype.ext (Subtype.ext ((Subgroup.mem_center_iff.mp (hker ha)) b.1.1).symm)⟩⟩
    infer_instance
  exact Group.isSolvable_of_ker_le_range (π.subgroupMap M).ker.subtype (π.subgroupMap M)
    (by rw [Subgroup.range_subtype])

theorem hat6 : FamHat6 := by
  intro X _ _ hq h
  obtain ⟨-, -, ⟨e⟩⟩ := h
  let π : X →* ↥A6s := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))
  refine A312For.of_central_quotient hq π
    (e.surjective.comp (QuotientGroup.mk'_surjective _)) ?_ ?_
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    exact (QuotientGroup.eq_one_iff x).mp (e.injective (by rw [map_one]; exact hx))
  · intro T hT M hTM hne
    exact solvable_overgroups_of_isSylowTwoOf isSylowTwoOf_T6 isSolvable_of_overgroup_six hT M hTM
      hne

end CFSG.QuasithinUnique.Vol2Native.A312L
