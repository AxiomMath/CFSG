module

public import CFSG.RankThree.PartTwo.Sec14.Item14ListStatements
public import CFSG.RankThree.PartTwo.Sec17.Item17Setup
import CFSG.RankThree.PartTwo.Sec16.Item166CtrLB
import CFSG.RankThree.PartTwo.Sec16.Item166ThetaCompY

namespace CFSG.RankThree.PartTwo.Sec16.Kd166
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec14
open CFSG.RankThree.PartTwo.Sec15
open CFSG.RankThree.PartTwo.Sec17
open CFSG.RankThree.PartTwo.Sec16
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {c : G} {L : Subgroup G} {Y₀ : Subgroup G}

public theorem theta_lB_eq_pCore_two' (h : Sec17Std G A c L Y₀)
    (hJ : Nonempty (↥L ⧸ aschbacherSolvableCore 3 ↥L ≃* CFSG.Blueprint.NativeSporadic.J2))
    {d : G} (hdA : d ∈ A) (hd1 : d ≠ 1) (hdc : IsThreeCentralIn L d) :
    aschbacherSolvableCore 3 ↥(lB A (Subgroup.closure {c, d})) =
      CFSG.pCore 2 ↥(lB A (Subgroup.closure {c, d})) := by
  set J := lB A (Subgroup.closure {c, d}) with hJdef
  have : Group.IsPerfect ↥J := by
    rw [hJdef, Ctr166.lB_closure_eq_residual h hJ hdA hd1 hdc]
    exact Item148HJ.residual_isPerfect L d
  have htc : Sec4.IsTripleCover (↥J ⧸ CFSG.pCore 2 ↥J) (alternatingGroup (Fin 6)) :=
    Ctr166.isTripleCover_lB h.toSec14Std (Ctr166.isHyperplane_closure_cd h hJ hdA hd1 hdc)
      (Ctr166.isLBConfig_closure_cd_of_threeCentral h hJ hdc)
  obtain ⟨-, -, hθ3, -, -, -, hθO⟩ :=
    solvable_prime_complement_core_characterization (H := ↥J) Nat.prime_three
  set Q := CFSG.pCore 2 ↥J
  have : Q.Normal := CFSG.pCore_normal
  have hO2θ : Q ≤ aschbacherSolvableCore 3 ↥J := hθO 2 Nat.prime_two (by norm_num)
  have hθn : (aschbacherSolvableCore 3 ↥J).Normal := aschbacherSolvableCore_normal 3 ↥J
  let f := QuotientGroup.mk' Q
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective Q
  have hZn : ((aschbacherSolvableCore 3 ↥J).map f).Normal := hθn.map f hf
  have hZ3 : ¬ 3 ∣ Nat.card ((aschbacherSolvableCore 3 ↥J).map f) := fun h3 =>
    hθ3 (h3.trans (Subgroup.card_map_dvd _ f))
  have hZbot : (aschbacherSolvableCore 3 ↥J).map f = ⊥ :=
    ThetaCompY.eq_bot_of_normal_of_not_three_dvd (T := ↥J ⧸ Q)
      (N := (aschbacherSolvableCore 3 ↥J).map f) htc hZ3
  have hθle : aschbacherSolvableCore 3 ↥J ≤ Q := by
    rw [← QuotientGroup.ker_mk' Q]
    exact (Subgroup.map_eq_bot_iff (f := f) _).mp hZbot
  exact le_antisymm hθle hO2θ

end CFSG.RankThree.PartTwo.Sec16.Kd166
