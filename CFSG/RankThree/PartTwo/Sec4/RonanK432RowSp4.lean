module

public import CFSG.RankThree.PartTwo.Sec4.RonanK432WeylRoute
public import CFSG.RankThree.PartTwo.Sec4.RonanK432Transport
public import CFSG.RankThree.PartTwo.Sec4.RonanK432Rows
public import CFSG.RankThree.PartTwo.Sec4.Item424Res5ProofSp4
public import CFSG.RankThree.PartTwo.KFacts.K71InnerSp4
public import CFSG.RankThree.PartTwo.Sec4.Item49OddChar
import CFSG.Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432

open CFSG CFSG.RankThree.PartTwo.KFacts
open CFSG.Assembly.RankThreeEven (projSp)
open CFSG.Assembly.LowTwoRank (StatedSp)

theorem listRow_of_cover_pair {X : Type} [Group X] [Finite X] {Y : Type} [Group Y] [Finite Y]
    (π : Y →* X) (hπ : Function.Surjective π) (hker : ∀ z ∈ π.ker, z ^ 4 = 1)
    (hY : ∀ E : Subgroup Y, (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → (∀ x ∈ E, x ^ 3 = 1) →
      Nat.card E = 9 → ∃ g : Y, (∀ x ∈ E, g * x * g⁻¹ ∈ E) ∧
        ∀ x ∈ E, g ^ 2 * x * (g ^ 2)⁻¹ = x⁻¹)
    {a b : Y} (ha3 : a ^ 3 = 1) (ha1 : a ≠ 1) (hb3 : b ^ 3 = 1) (hab : a * b = b * a)
    (hbn : b ∉ Subgroup.zpowers a) : ListRow X := by
  obtain ⟨hx0, hy3, hc, hn⟩ := cover_pair_facts π hker ha3 ha1 hb3 hab hbn
  exact listRow_of_cover_weyl π hπ hker hY hx0 hy3 hc hn

@[expose] noncomputable def projCover (K : Type) [Field K] : StatedSp 2 K →* projSp 2 K :=
  ((Matrix.ProjGenLinGroup.mk : Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) K →* _).comp
    (StatedSp 2 K).subtype).codRestrict
    (projSp 2 K) (fun x => ⟨x, x.2, rfl⟩)

theorem projCover_surjective (K : Type) [Field K] : Function.Surjective (projCover K) := by
  rintro ⟨y, hy⟩
  rw [Item424Res5.projSp_eq_map, Subgroup.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem projCover_ker (K : Type) [Field K] : ∀ z ∈ (projCover K).ker, z ^ 4 = 1 := by
  intro z hz
  have h1 : projCover K z = 1 := MonoidHom.mem_ker.mp hz
  have h2 : z ^ 2 = 1 := Item424Res5.sq_eq_one_of_mk_eq_one (z := z) (congrArg Subtype.val h1)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]

theorem listRow_projSp_two {K : Type} [Field K] [Finite K] (h3 : (3 : K) ≠ 0) :
    ListRow (projSp 2 K) :=
  listRow_of_cover_pair (projCover K) (projCover_surjective K) (projCover_ker K)
    (fun E hc he hcard => Item424Res5.exists_weyl_sp4 h3 E hc he hcard)
    (sp4T_pow_three K) (sp4T_ne_one K) (sp4T'_pow_three K) (sp4T_commute K)
    (sp4T'_not_mem_zpowers K)

theorem outerRow_projSp_two {K : Type} [Field K] [Finite K] (hodd : ringChar K ≠ 2)
    (hK : Subsingleton (K ≃+* K)) : OuterRow (projSp 2 K) :=
  outerRow_of_not_three_dvd_outer (Item49OddChar.not_three_dvd_card_outer_of_mulEquiv
    (CFSG.PGLModel.projSpEquivStatedProj 2 K)
    (Item49OddChar.not_three_dvd_card_outer_psp4 hodd hK))

theorem rowOf_four_Sp : ∀ (p : ℕ) [Fact p.Prime], 3 < p → RowOf (projSp 2 (GaloisField p 1)) := by
  intro p _ hp S _ _ _ _ ⟨e⟩
  have hcard : Nat.card (GaloisField p 1) = p := by
    rw [GaloisField.card p 1 one_ne_zero, pow_one]
  have hodd : ringChar (GaloisField p 1) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 1) p]
    omega
  exact GoodRow.of_mulEquiv e.symm
    ⟨listRow_projSp_two (three_ne_zero_galoisField_of_three_lt p hp),
      outerRow_projSp_two hodd
        (Item49OddChar.subsingleton_ringAut_of_card_prime (Fact.out : p.Prime) hcard)⟩

end CFSG.RankThree.PartTwo.Sec4.RonanK432
