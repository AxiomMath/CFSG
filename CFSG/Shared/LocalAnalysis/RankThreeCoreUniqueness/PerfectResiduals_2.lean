module

public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.PerfectResiduals
import CFSG.Foundations.Basic

namespace CFSG.QuasithinUnique.Id2519
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
open CFSG.RankThreeCoreUniqueness.Helpers in
public theorem le_perfectResidualOf {P X : Subgroup G} (hP : ⁅P, P⁆ = P) (hPX : P ≤ X) :
    P ≤ perfectResidualOf X := by
  set Q : Subgroup ↥X := P.comap X.subtype with hQ
  have hQmap : Q.map X.subtype = P := by
    rw [hQ, Subgroup.map_comap_eq, Subgroup.range_subtype]
    exact inf_eq_right.mpr hPX
  have hQperf : ⁅Q, Q⁆ = Q := by
    apply Subgroup.map_injective X.subtype_injective
    rw [Subgroup.map_commutator, hQmap, hP]
  have hder : ∀ n : ℕ, Q ≤ Subgroup.derivedSeries ↥X n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
        rw [Subgroup.derivedSeries_succ]
        calc Q = ⁅Q, Q⁆ := hQperf.symm
          _ ≤ ⁅Subgroup.derivedSeries ↥X n, Subgroup.derivedSeries ↥X n⁆ :=
            Subgroup.commutator_mono ih ih
  have hle : Q ≤ perfectResidual ↥X := le_iInf hder
  calc P = Q.map X.subtype := hQmap.symm
    _ ≤ (perfectResidual ↥X).map X.subtype := Subgroup.map_mono hle

end CFSG.QuasithinUnique.Id2519
