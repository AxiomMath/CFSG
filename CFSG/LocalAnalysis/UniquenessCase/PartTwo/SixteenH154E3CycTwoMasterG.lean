module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3CycTwoCoreBG
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3CycTwoSelfG
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3CycTwoIdx
public import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.Quasithin.Background.A1bPGroups
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open CFSG.Quasithin Subgroup

variable {X : Type} [CommGroup X] {Mb : Subgroup (MulAut X)} {ψ z : MulAut X} {U : Subgroup X}
  {q m : ℕ}

theorem s16h_e3_CycTwoMasterG [Finite X] [Finite (MulAut X)] (hq : q.Prime) (hq2 : q ≠ 2)
    (F : s16h_CycFrameG q m Mb ψ z U) {D : Subgroup (MulAut ↥U)}
    (hDA : D ≤ autSub (s16h_CycN Mb z) U) (hDab : IsElemAbelianOfRank q 2 ↥D)
    (hzD : F.rho ⟨z, F.z_mem_N⟩ ∈ D)
    (hSyl : ∀ a ∈ autSub (s16h_CycN Mb z) U, (∃ k : ℕ, orderOf a = q ^ k) → a ∈ D)
    (hcent : ∀ c ∈ autSub (s16h_CycN Mb z) U,
      c ∈ Subgroup.centralizer (D : Set (MulAut ↥U)) → c ∈ D)
    (hker : Nat.card ↥(F.core D ⊓ centSub U) ≤ q) :
    ∃ P : Subgroup (MulAut X), P ≤ Mb ∧ Mb ≤ Subgroup.normalizer (P : Set (MulAut X)) ∧
      ¬ q ∣ P.relIndex Mb ∧ IsPGroup q ↥P ∧ IsElemAbelianOfRank q 3 ↥P ∧
      Subgroup.centralizer (P : Set (MulAut X)) ⊓ Mb ≤ P := by
  have : Fact q.Prime := ⟨hq⟩
  have hDe : IsElemAbelian q D := WeakClosure81.w16g_isElemAbelian_of_isElemAbelianOfRank hDab
  have hDcard : Nat.card ↥D = q ^ 2 := s16h_e3_CycTwoMasterG_rank_card hDab
  have hPel : IsElemAbelian q (F.core D) := s16h_e3_CycTwoCoreAG_isElemAbelian F hDe
  have hPgrp : IsPGroup q ↥(F.core D) := CFSG.Open.IsElemAbelian.isPGroup hPel
  obtain ⟨hcard, hk⟩ := s16h_e3_CycTwoCoreBG_card hq F hDA hDe hDcard hzD hSyl
  have hker_eq : Nat.card ↥(F.core D ⊓ centSub U) = q := le_antisymm hker hk
  have hcardP : Nat.card ↥(F.core D) = q ^ 3 := by
    rw [hcard, hker_eq]
    ring
  have hrank : IsElemAbelianOfRank q 3 ↥(F.core D) :=
    nonempty_mulEquiv_of_elementary (p := q) (n := 3)
      (fun a b => hPel.1.is_comm.comm a b) (fun x => Subtype.ext (hPel.2 x x.2)) hcardP
  refine ⟨F.core D, F.core_le D, F.core_normalizes D, ?_, hPgrp, hrank, ?_⟩
  · exact s16h_e3_CycTwoIdx_not_dvd hq hq2 (F.core_le_N D) F.N_le F.idx
      (fun n hn hqn => s16h_e3_CycTwoCoreAG_mem_of_prime hq F hSyl hn hqn)
  · exact s16h_e3_CycTwoSelfG_centralizer_le hq F hDA hDe hzD hSyl hcent

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
