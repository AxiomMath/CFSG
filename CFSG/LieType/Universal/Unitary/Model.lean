module

public import CFSG.LieType.Universal.Unitary.Comparison
public import CFSG.LieType.CurtisTits.Recognition
public import CFSG.Foundations.QuasisimpleMulEquiv

public section

namespace CFSG.LieType.Universal.Unitary

open CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits CFSG.LieType.CurtisTits

variable {F : Type} [Field F] (n q : ℕ)

theorem statedScalars_subgroupOf_le_center :
    (StatedScalars (Fin n) F).subgroupOf (StatedSU n q F) ≤ Subgroup.center (StatedSU n q F) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  have hx' : (x : GL (Fin n) F) ∈ Subgroup.center (GL (Fin n) F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  exact Subtype.ext (Subgroup.mem_center_iff.mp hx' (y : GL (Fin n) F))

variable {n q}

theorem isQuasisimple_statedSU (hperf : Group.IsPerfect (StatedSU n q F))
    (hsimple : IsSimpleGroup (StatedProj (StatedSU n q F))) :
    IsQuasisimple (StatedSU n q F) ∧
      Subgroup.center (StatedSU n q F) = (StatedScalars (Fin n) F).subgroupOf (StatedSU n q F) := by
  have hnc : ∃ a b : StatedProj (StatedSU n q F), a * b ≠ b * a := by
    by_contra h
    push Not at h
    have : IsMulCommutative (StatedProj (StatedSU n q F)) := ⟨⟨h⟩⟩
    have : Group.IsPerfect (StatedProj (StatedSU n q F)) :=
      Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective _)
    exact Group.IsPerfect.not_isMulCommutative _ ‹_›
  exact ⟨isQuasisimple_of_isSimpleGroup_quotient _ (statedScalars_subgroupOf_le_center n q) hperf
      hsimple hnc,
    center_eq_of_isSimpleGroup_quotient _ (statedScalars_subgroupOf_le_center n q) hsimple hnc⟩

section Finite

variable [Finite F] {p f : ℕ} [Fact p.Prime] [CharP F p]

noncomputable def centerQuotientEquivStatedProj (hF : Nat.card F = (p ^ f) ^ 2)
    (hZ : Subgroup.center (StatedSU n (p ^ f) F) =
      (StatedScalars (Fin n) F).subgroupOf (StatedSU n (p ^ f) F)) :
    SU (unitaryInvolution F p f) n ⧸ Subgroup.center (SU (unitaryInvolution F p f) n) ≃*
      StatedProj (StatedSU n (p ^ f) F) :=
  (QuotientGroup.congr _ _ (equivStatedSU hF n) (ComponentClassification.OuterAutomorphisms.center_map_equiv _)).trans
    (QuotientGroup.quotientMulEquivOfEq hZ)

end Finite

end CFSG.LieType.Universal.Unitary

end

namespace CFSG.LieType.SeitzGeneration.ExcHigh.E8Layer

public theorem openQuasi_of_cfs {G : Type} [Group G] (h : CFSG.IsQuasisimple G) :
    CFSG.Open.IsQuasisimple G :=
  ⟨Group.isPerfect_def.1 h.1, h.2.1⟩

end CFSG.LieType.SeitzGeneration.ExcHigh.E8Layer

namespace CFSG.Quasithin.H13.I51
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22main1_isPGroup_pCoreOf (X : Subgroup G) : IsPGroup 2 (pCoreOf 2 X) := by
  have h := CFSG.pCore_isPGroup (p := 2) (G := ↥X)
  exact h.map X.subtype

end CFSG.Quasithin.H13.I51

namespace CFSG.RankThree.PartTwo.Sec18.Item189O3Proof
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_inSubgroup_pPrimeCore (p : ℕ) (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤
      Subgroup.normalizer (inSubgroup (CFSG.pPrimeCore p) X : Set G) := by
  have : (CFSG.pPrimeCore p X).Characteristic :=
    Subgroup.characteristic_iff_map_eq.mpr fun φ => CFSG.pPrimeCore_map_iso p φ
  exact Holt.General.NoRelevant.normalizer_le_normalizer_map _

end CFSG.RankThree.PartTwo.Sec18.Item189O3Proof

namespace CFSG.RankThree.PartTwo.Late
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_inSubgroup_pPrimeCore (p : ℕ) (X : Subgroup G) :
    X ≤ Subgroup.normalizer (inSubgroup (CFSG.pPrimeCore p) X : Set G) := by
  have : (CFSG.pPrimeCore p X).Characteristic :=
    Subgroup.characteristic_iff_map_eq.mpr fun φ => CFSG.pPrimeCore_map_iso p φ
  exact Subgroup.le_normalizer.trans
    (Holt.General.NoRelevant.normalizer_le_normalizer_map _)

end CFSG.RankThree.PartTwo.Late
