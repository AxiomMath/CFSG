module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs2
public import CFSG.Milestones.ASVolI.A2
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup

variable {G : Type} [Group G] [Finite G]

@[expose] def ActsNontrivOnDiagram (L : Subgroup G) (x : G) : Prop :=
  x ∈ normalizer (L : Set G) ∧
    ∃ θ : MulAut (Bar2 L ⧸ Subgroup.center (Bar2 L)), InducedQuot L x θ ∧
      ¬ CFSG.ASVolI.ChA.IsInnDiagFieldAut _ θ

@[expose] def ActsNontrivOnDiagramIn {Y : Type} [Group Y] (X : Subgroup Y) (x : Y) : Prop :=
  x ∈ normalizer (X : Set Y) ∧
    ∃ θ : MulAut (↥X ⧸ Subgroup.center ↥X),
      (∀ a a' : ↥X, (a' : Y) = x * (a : Y) * x⁻¹ → θ (QuotientGroup.mk a) = QuotientGroup.mk a') ∧
        ¬ CFSG.ASVolI.ChA.IsInnDiagFieldAut _ θ

end CFSG.LocalAnalysis.UniquenessCase.UC22

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s16t_a_ieor_of_card {p n : ℕ} [hp : Fact p.Prime] {W : Type} [Group W] [Finite W]
    (hcomm : ∀ a b : W, a * b = b * a) (hpow : ∀ a : W, a ^ p = 1)
    (hcard : Nat.card W = p ^ n) : IsElemAbelianOfRank p n W := by
  let _ : CommGroup W := { (inferInstance : Group W) with mul_comm := hcomm }
  let _ : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (n := p) fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, hpow, ofMul_one]
  have hF : Module.Finite (ZMod p) (Additive W) := Module.Finite.of_finite
  have hFr : Module.Free (ZMod p) (Additive W) := Module.Free.of_divisionRing _ _
  have h := @Module.natCard_eq_pow_finrank (ZMod p) (Additive W) _ _ _ hF
  have hfin : Module.finrank (ZMod p) (Additive W) =
      Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Nat.card_zmod] at h
    rw [Module.finrank_fin_fun]
    exact Nat.pow_right_injective hp.out.two_le (h.symm.trans hcard)
  exact ⟨AddEquiv.toMultiplicativeRight
    (@LinearEquiv.ofFinrankEq (ZMod p) (Additive W) (Fin n → ZMod p) _ _ _ hFr _ _ _ _ hF _
      hfin).toAddEquiv⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.RankThreeUC (uniqueSet)

public theorem k891hrank_le_of_mem_uniqueSet_of_isPGroup {G : Type} [Group G] [Finite G]
    {M E P : Subgroup G} {p : ℕ} [Fact p.Prime]
    (hM : rankThreeIsMaxTwoLocal M) (hE : E ∈ uniqueSet M) (hEP : E ≤ P)
    (hP : IsPGroup p ↥P) : P ≤ M := by
  by_contra hnot
  have hlt : P ⊓ M < P := lt_of_le_of_ne inf_le_left (fun hEq => hnot (hEq ▸ inf_le_right))
  have hgrow : P ⊓ M < P ⊓ Subgroup.normalizer ((P ⊓ M : Subgroup G) : Set G) :=
    fail614_lt_inf_normalizer hP hlt
  have hYU : P ⊓ M ∈ uniqueSet M :=
    CFSG.LocalAnalysis.RankThreeUC.mem_uniqueSet_of_le hE (le_inf hEP hE.1) inf_le_right
  have hNY : Subgroup.normalizer ((P ⊓ M : Subgroup G) : Set G) ≤ M :=
    CFSG.LocalAnalysis.RankThreeUC.normalizer_le_of_mem_uniqueSet hM hYU
  exact (not_lt_of_ge (le_inf inf_le_left (inf_le_right.trans hNY))) hgrow

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem openPRank_map_mulEquiv {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (e : X ≃* Y) (p : ℕ) (H : Subgroup X) :
    CFSG.Open.pRank p (H.map e.toMonoidHom) = CFSG.Open.pRank p H := by
  have h1 := CFSG.pRank_congr_of_mulEquiv
    (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective) p
  simp only [CFSG.SectionRank.pRank_coe_eq_openPRank] at h1
  exact h1.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem openPRank_subgroupOf_eq {X : Type*} [Group X] [Finite X] {p : ℕ}
    {H K : Subgroup X} (h : H ≤ K) :
    CFSG.Open.pRank p (H.subgroupOf K) = CFSG.Open.pRank p H := by
  have h1 := CFSG.pRank_congr_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h) p
  simp only [CFSG.SectionRank.pRank_coe_eq_openPRank] at h1
  exact h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.FinA
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem ne_bot_of_mem_calC {M' Y : Subgroup G} (hY : Y ∈ calC M') : Y ≠ ⊥ := by
  intro hbot
  have : Nontrivial (Bar2 Y ⧸ center (Bar2 Y)) := hY.2.2.2.toNontrivial
  have : Nontrivial (Bar2 Y) := (QuotientGroup.mk'_surjective (center (Bar2 Y))).nontrivial
  have : Nontrivial ↥Y :=
    (QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥Y)).nontrivial
  exact (Subgroup.nontrivial_iff_ne_bot Y).1 inferInstance hbot

end CFSG.LocalAnalysis.UniquenessCase.UC22.FinA
