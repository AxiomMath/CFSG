module

public import CFSG.GH74.GLS.Stage2.Local.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2DihedralSylow
public import CFSG.LinearAlgebra.SL2MinimalFaithfulMatrix
import CFSG.GroupTheory.ABGLocalTools.SL2FieldAut
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Shared.Mathlib.GroupTheory.GroupAction.Basic_2

public section

namespace CFSG.GH74.GLS.Stage2.Local.P27

open Subgroup CFSG CFSG.GH74.GLS CFSG.GorensteinWalter CFSG.Blueprint CFSG.Assembly.LowTwoRank

namespace L4Pgl

section Join

variable {X : Type*} [Group X] {P : Subgroup X} {y : X}

end Join

section SL2

end SL2

end L4Pgl

theorem exists_dihedral_hom_of_pglOver {X : Type} [Group X] [Finite X] {L P : Subgroup X} {y : X}
    {q a : ℕ} (hodd : Odd q) (_hq : 3 < q) (hy2 : y * y = 1)
    (hL : HasSL2Model ↥L (fun s => s = q))
    (hP : CFSG.ABGLocalTools.IsSylowOf 2 P L) (hPcard : Nat.card ↥P = 2 ^ a)
    (hZP : (center ↥L).map L.subtype ≤ P) (hyN : y ∈ normalizer (P : Set X)) (hyL : y ∉ L)
    (h : PGLOver L (zpowers y) q) :
    ∃ (D : Type) (_ : Group D) (f : ↥(P ⊔ zpowers y) →* D),
      Function.Surjective f ∧ f.ker = ((center ↥L).map L.subtype).subgroupOf (P ⊔ zpowers y) ∧
      IVK.IsDihedralTwoGroup D a := by
  classical
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hLcard : Nat.card ↥L = q * (q ^ 2 - 1) := IVK.Proofs2.Ivk93Adapt.card_eq_of_hasSL2Model hL
  have hZle : Nat.card ↥(center ↥L) ≤ 2 := Final.L26.card_center_le_two_of_hasSL2Model hL
  obtain ⟨hZn, F, iF, fF, hFq, ⟨φ⟩⟩ := h
  set Z : Subgroup X := (center ↥L).map L.subtype with hZdef
  set N : Subgroup X := L ⊔ zpowers y with hNdef
  set A : Subgroup X := P ⊔ zpowers y with hAdef
  have hPL : P ≤ L := hP.le
  have hZL : Z ≤ L := Subgroup.map_subtype_le _
  have hLN : L ≤ N := le_sup_left
  have hyN' : y ∈ N := Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
  have hAN : A ≤ N := sup_le (hPL.trans hLN) (Subgroup.zpowers_le.2 hyN')
  have hZA : Z ≤ A := hZP.trans le_sup_left
  have hZN : Z ≤ N := hZL.trans hLN
  have hyP : y ∉ P := fun hy => hyL (hPL hy)
  have hZcard : Nat.card ↥Z = Nat.card ↥(center ↥L) :=
    Subgroup.card_map_of_injective L.subtype_injective
  have hPGL : Nat.card (PGL2 F) = q * (q ^ 2 - 1) := by rw [pgl2_card_formula, hFq]
  have hNcard : Nat.card ↥N = Nat.card ↥Z * (q * (q ^ 2 - 1)) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf N)
    rw [Nat.card_congr φ.toEquiv, hPGL,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZN).toEquiv] at h1
    rw [h1]
    ring
  have hZ2 : Nat.card ↥Z = 2 := by
    have hlt : Nat.card ↥L < Nat.card ↥N := by
      by_contra hge
      push Not at hge
      have hLeq := Subgroup.eq_of_le_of_card_ge hLN hge
      exact hyL (hLeq ▸ hyN')
    rw [hNcard, ← hLcard] at hlt
    have h1 : 1 < Nat.card ↥Z := by
      by_contra hle
      push Not at hle
      have : Nat.card ↥Z * Nat.card ↥L ≤ 1 * Nat.card ↥L := Nat.mul_le_mul_right _ hle
      omega
    omega
  let ψ : ↥N →* PGL2 F := φ.toMonoidHom.comp (QuotientGroup.mk' (Z.subgroupOf N))
  let f₀ : ↥A →* PGL2 F := ψ.comp (Subgroup.inclusion hAN)
  have hker : f₀.ker = Z.subgroupOf A := by
    ext a'
    constructor
    · intro ha
      have h1 : φ (QuotientGroup.mk' (Z.subgroupOf N) (Subgroup.inclusion hAN a')) = 1 := ha
      rw [MulEquiv.map_eq_one_iff] at h1
      have h2' := (QuotientGroup.eq_one_iff _).1 h1
      exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 h2')
    · intro ha
      show φ (QuotientGroup.mk' (Z.subgroupOf N) (Subgroup.inclusion hAN a')) = 1
      rw [MulEquiv.map_eq_one_iff]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 ha))
  have hkercard : Nat.card ↥f₀.ker = 2 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZA).toEquiv]
    exact hZ2
  have hAcard : Nat.card ↥A = 2 * 2 ^ a := by
    rw [hAdef, SeitzReduction.LinearPilot.card_sup_zpowers_eq hy2 hyN hyP, hPcard]
  have hHcard : Nat.card ↥f₀.range = 2 ^ a := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f₀.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f₀).toEquiv, hkercard, hAcard] at h1
    omega
  have hHp : IsPGroup 2 ↥f₀.range := IsPGroup.of_card hHcard
  have hHidx : ¬ 2 ∣ f₀.range.index := by
    have h1 := Subgroup.index_mul_card f₀.range
    rw [hHcard, hPGL, ← hLcard] at h1
    have h3 := Subgroup.index_mul_card (P.subgroupOf L)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPL).toEquiv, hPcard] at h3
    have hpos : 0 < 2 ^ a := by positivity
    have heq : f₀.range.index = (P.subgroupOf L).index :=
      Nat.eq_of_mul_eq_mul_right hpos (h1.trans h3.symm)
    rw [heq]
    exact (CFSG.ABGLocalTools.isSylowOf_iff.1 hP).2.2
  let S : Sylow 2 (PGL2 F) := hHp.toSylow hHidx
  have hS : (S : Subgroup (PGL2 F)) = f₀.range := rfl
  have hFodd : Odd (Nat.card F) := by rw [hFq]; exact hodd
  have hOPP : IsOddPrimePower (Nat.card F) := CFSG.ABGLocalTools.isOddPrimePower_card_of_odd hFodd
  obtain ⟨m, hm, ⟨eS⟩⟩ := pgl2_odd_hasDihedralSylowTwo_model F hOPP S
  have hScard : Nat.card ↥(S : Subgroup (PGL2 F)) = 2 ^ a := by
    rw [hS]
    exact hHcard
  have hDcard : Nat.card (DihedralGroup (2 ^ m)) = 2 * 2 ^ m := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have ham : a = m + 1 := by
    have h1 : 2 ^ a = 2 ^ (m + 1) := by
      rw [← hScard, Nat.card_congr eS.toEquiv, hDcard, pow_succ]
      ring
    exact Nat.pow_right_injective (le_refl 2) h1
  have hmem : ∀ x : ↥A, f₀ x ∈ (S : Subgroup (PGL2 F)) := fun x => ⟨x, rfl⟩
  refine ⟨↥(S : Subgroup (PGL2 F)), inferInstance, f₀.codRestrict (S : Subgroup (PGL2 F)) hmem,
    ?_, ?_, ?_⟩
  · intro s
    obtain ⟨x, hx⟩ := (show (s : PGL2 F) ∈ f₀.range from s.2)
    exact ⟨x, Subtype.ext hx⟩
  · rw [MonoidHom.ker_codRestrict]
    exact hker
  · refine ⟨by omega, 2 ^ m, ?_, ?_, ⟨eS⟩⟩
    · rw [ham, pow_succ]
      ring
    · exact Nat.le_self_pow (by omega) 2

end CFSG.GH74.GLS.Stage2.Local.P27
