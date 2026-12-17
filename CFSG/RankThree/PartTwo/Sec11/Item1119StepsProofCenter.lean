module

public import CFSG.RankThree.PartTwo.Sec11.LaterSteps
import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.RankThree.PartTwo.Sec13.Item13Models
import CFSG.RankThree.PartTwo.KFacts.K72L3Omega
import CFSG.RankThree.PartTwo.Sec6.Item612Local
import CFSG.RankThree.PartTwo.Sec12.Item123Inputs
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.Sec11

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

namespace Item1119StepsProof

section Centre


theorem center_eq_bot_of_isoGTwo {X : Type} [Group X] (hX : Group.IsPerfect X)
    {q : TauCeti.PrimePower} (h : Sec4.IsoGTwo X q) : Subgroup.center X = ⊥ := by
  obtain ⟨hv, ⟨e⟩⟩ := h
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card q.p q.exponent q.exponent_pos.ne', TauCeti.PrimePower.card_def]
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv
    (GaloisField q.p q.exponent) hK
  have e' := e.trans b.symm
  have hP := Group.IsPerfect.ofSurjective (f := e'.toMonoidHom) e'.surjective
  exact GorensteinWalter.center_eq_bot_of_mulEquiv e'
    (center_quotient_center_eq_bot_of_isPerfect hP)

theorem center_eq_bot_of_isoTrialityD4 {X : Type} [Group X] (hX : Group.IsPerfect X)
    {n : ℕ} (h : Sec8.IsoTrialityD4 X n) : Subgroup.center X = ⊥ := by
  obtain ⟨q, hv, -, -, ⟨e⟩⟩ := h
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p (3 * q.exponent)) =
      q.card ^ CFSG.Blueprint.Chevalley.TwistTag.D4.order := by
    rw [GaloisField.card q.p _ (by have := q.exponent_pos; omega), TauCeti.PrimePower.card_def]
    change q.p ^ (3 * q.exponent) = (q.p ^ q.exponent) ^ 3
    rw [← pow_mul, mul_comm]
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv
    (GaloisField q.p (3 * q.exponent)) hK
    (iterateFrobenius (GaloisField q.p (3 * q.exponent)) q.p q.exponent)
    (fun x => by rw [TauCeti.PrimePower.card_def]; rfl)
  have e' := e.trans b.symm
  have hP := Group.IsPerfect.ofSurjective (f := e'.toMonoidHom) e'.surjective
  exact GorensteinWalter.center_eq_bot_of_mulEquiv e'
    (center_quotient_center_eq_bot_of_isPerfect hP)

end Centre

theorem center_eq_bot_of_isLThreePi {X : Type} [Group X] (hX : IsQuasisimple X)
    (h : Sec13.IsLThreePi X) : Subgroup.center X = ⊥ := by
  obtain ⟨p, e, hp, he, hiso⟩ := h
  rcases hiso with ⟨hq, ⟨φ⟩⟩ | ⟨hq, ⟨φ⟩⟩
  · exact GorensteinWalter.center_eq_bot_of_mulEquiv φ
      (Sec13.isPerfect_center_projSL p e he hq).2
  · by_cases h2 : p ^ e = 2
    · exfalso
      obtain ⟨rfl, rfl⟩ := eq_of_pow_eq_two hp.out h2
      have hsolU := Sec13.isSolvable_projSU_two
      have hsol : Group.IsSolvable X :=
        Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective
      have : Group.IsPerfect X := hX.1
      have : Nontrivial X := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        have hsub : Subsingleton (X ⧸ Subgroup.center X) :=
          Quotient.instSubsingletonQuotient (QuotientGroup.leftRel (Subgroup.center X))
        obtain ⟨u, v, huv⟩ := hX.2.2
        exact huv (hsub.elim _ _)
      exact Group.IsPerfect.not_isSolvable X hsol
    · have hq2 : 2 < p ^ e := by
        have h1 : 2 ≤ p ^ e := hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
        omega
      exact GorensteinWalter.center_eq_bot_of_mulEquiv φ
        (Sec13.isPerfect_center_projSU p e he hq hq2).2

end Item1119StepsProof

section Big


variable {G : Type} [Group G] [Finite G] {A : Subgroup G} {c : G} {L : Subgroup G} {a : G}
  {R Y : Subgroup G} {d x s r g : G}

theorem Sec11Big.center_eq_bot (hbig : Sec11Big G A c L a R Y d x s r g) :
    Subgroup.center (Y ⧸ aschbacherSolvableCore 3 Y) = ⊥ := by
  have hq := Sec12.isQuasisimple_thetaQuot_of_mem hbig.mem_thetaComponentsAt_Y
  rcases hbig.isList with ⟨q, hq'⟩ | ⟨n, hn⟩ | hL
  · exact Item1119StepsProof.center_eq_bot_of_isoGTwo hq.1 hq'
  · exact Item1119StepsProof.center_eq_bot_of_isoTrialityD4 hq.1 hn
  · exact Item1119StepsProof.center_eq_bot_of_isLThreePi hq hL

theorem Sec11Big.a_not_mem_Y (hbig : Sec11Big G A c L a R Y d x s r g) : a ∉ Y := by
  intro haY
  have hYC := Sec6.le_centralizer_of_mem_thetaComponentsAt hbig.mem_thetaComponentsAt_Y
  set y : Y := ⟨a, haY⟩ with hy
  have hcen : (y : Y ⧸ aschbacherSolvableCore 3 Y) ∈
      Subgroup.center (Y ⧸ aschbacherSolvableCore 3 Y) := by
    rw [Subgroup.mem_center_iff]
    intro w
    induction w using QuotientGroup.induction_on with
    | H w =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hy]
      exact Subgroup.mem_centralizer_singleton_iff.mp (hYC w.2)
  rw [hbig.center_eq_bot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hcen
  have h3 := (solvable_prime_complement_core_characterization (H := Y) Nat.prime_three).2.2.1
  apply h3
  have ha3 : a ^ 3 = 1 := hbig.mem_partTwoF.1.2 a hbig.a_mem
  have hord : orderOf a = 3 := orderOf_eq_prime ha3 hbig.a_ne_one
  have h1 := orderOf_dvd_natCard (⟨y, hcen⟩ : aschbacherSolvableCore 3 Y)
  rwa [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hord] at h1

end Big

end CFSG.RankThree.PartTwo.Sec11
