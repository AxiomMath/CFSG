module

public import CFSG.Open.LocalVocabulary
import CFSG.Assembly.Defs
import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.GroupTheory.QuasisimpleCommutingProductBound
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.CardSupOfDisjointNormalizer

namespace CFSG.RankThree.PartTwo.Sec18

public theorem isElemAbelian_sup_of_commute {Q : Type} [Group Q] [Finite Q] {P R : Subgroup Q}
    (hP : CFSG.Open.IsElemAbelian 3 P) (hR : CFSG.Open.IsElemAbelian 3 R)
    (hPR : ∀ x ∈ P, ∀ y ∈ R, x * y = y * x) (hdisj : P ⊓ R = ⊥) :
    CFSG.Open.IsElemAbelian 3 (P ⊔ R) ∧
      Nat.card (P ⊔ R : Subgroup Q) = Nat.card P * Nat.card R := by
  refine ⟨CFSG.Open.IsElemAbelian.sup_of_commute hP hR hPR, ?_⟩
  have hnormal : R ≤ Subgroup.normalizer (P : Set Q) := by
    intro y hy
    apply sixH_mem_normalizer_of_comm
    intro s hs
    exact hPR s hs y hy
  exact CFSG.GorensteinWalter.card_sup_eq_mul_of_disjoint_of_le_normalizer P R hnormal
    (disjoint_iff.mpr hdisj)

end CFSG.RankThree.PartTwo.Sec18

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem s16h_zpowers_sup_noncyclic_of_prime {p : ℕ} (hp : p.Prime) {u v : X}
    (hu : u ^ p = 1) (hv : v ^ p = 1) (hu1 : u ≠ 1) (hv1 : v ≠ 1)
    (hcomm : ∀ x ∈ Subgroup.zpowers u, ∀ y ∈ Subgroup.zpowers v, x * y = y * x)
    (hdisj : Subgroup.zpowers u ⊓ Subgroup.zpowers v = ⊥) :
    IsPGroup p ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers v) ∧
      ¬ IsCyclic ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers v) := by
  have : Fact p.Prime := ⟨hp⟩
  have hS : Nat.card (Subgroup.zpowers u) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hu hu1]
  have hT : Nat.card (Subgroup.zpowers v) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime hv hv1]
  have hcard := (CFSG.GroupTheory.card_sup_mul_card_inf_of_commute
      (Subgroup.zpowers u) (Subgroup.zpowers v) hcomm).1
  rw [hdisj, Subgroup.card_bot, mul_one, hS, hT] at hcard
  have hcardE : Nat.card ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers v) = p ^ 2 := by
    rw [hcard]; ring
  have hEel : CFSG.Open.IsElemAbelian p (Subgroup.zpowers u ⊔ Subgroup.zpowers v) :=
    CFSG.Open.IsElemAbelian.sup_of_commute
      (Quasithin.isElemAbelian_zpowers_of_pow_eq_one (p := p) hu)
      (Quasithin.isElemAbelian_zpowers_of_pow_eq_one (p := p) hv) hcomm
  refine ⟨IsPGroup.of_card (n := 2) hcardE, ?_⟩
  exact s16c7_not_isCyclic_of_elemAbelian (G := X) hp hEel (le_of_eq hcardE.symm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
