module

public import CFSG.CGT.PushingUpLit.BHS.NaturalDefs
public import CFSG.CGT.PushingUpLit.BHS.Offender
public import CFSG.Quasithin.Background.B15P4Layer2Final
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.CGT.PushingUpLit.BHS

open CFSG.Quasithin CFSG.Open
open scoped commutatorElement

theorem isQuasisimple_special_linear_two {F : Type*} [Field F]
    (h4 : ∃ s : Finset F, s.card = 4) :
    CFSG.Open.IsQuasisimple (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have hperf := CFSG.LinearGroups.special_linear_isPerfect (K := F) (n := 2) le_rfl (Or.inr h4)
  obtain ⟨-, hsimple, -⟩ := CFSG.LinearGroups.linear_projective_simple (K := F) (n := 2) le_rfl
    (Or.inr h4)
  exact ⟨Group.isPerfect_def.mp hperf, hsimple⟩

theorem offender_le_normalizer_of_isComponentOf {V : Type} [CommGroup V] [Finite V]
    (hV : ∀ v : V, v ^ 2 = 1) {G A E : Subgroup (MulAut V)} (hA : IsOff A) (hAG : A ≤ G)
    (hE : CFSG.Open.IsComponentOf E G) : A ≤ Subgroup.normalizer (E : Set (MulAut V)) :=
  CFSG.Quasithin.B15P4.asB15Part4 V hV G A (offender_iff.mpr ⟨hAG, hA⟩) E hE

theorem two_sixteen_a_alt {V : Type} [CommGroup V] [Finite V] (hV : ∀ v : V, v ^ 2 = 1) {m : ℕ}
    (hm : 2 ≤ m) {G A E : Subgroup (MulAut V)} {P Z : Subgroup V} (hA : IsOff A) (hAG : A ≤ G)
    (hEG : E ≤ G) (hsub : CFSG.Open.IsSubnormal E G) (hnat : IsAltNatSection E P Z (2 * m + 1)) :
    A ≤ Subgroup.normalizer (E : Set (MulAut V)) := by
  obtain ⟨-, θ, -⟩ := hnat
  have hq : CFSG.Open.IsQuasisimple ↥E :=
    RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv θ.symm (LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen.isQuasisimple_alternatingGroup (by omega))
  exact offender_le_normalizer_of_isComponentOf hV hA hAG ⟨hEG, hsub, hq⟩

theorem two_sixteen_a_sl {V : Type} [CommGroup V] [Finite V] (hV : ∀ v : V, v ^ 2 = 1) {k : ℕ}
    (hk : 2 ≤ k) {G A E : Subgroup (MulAut V)} {P Z : Subgroup V} (hA : IsOff A) (hAG : A ≤ G)
    (hEG : E ≤ G) (hsub : CFSG.Open.IsSubnormal E G) (hnat : IsSLNatSection E P Z k) :
    A ≤ Subgroup.normalizer (E : Set (MulAut V)) := by
  obtain ⟨-, θ, -⟩ := hnat
  have hq : CFSG.Open.IsQuasisimple ↥E :=
    RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv θ.symm
      (isQuasisimple_special_linear_two (exists_finset_card_four_galoisField hk))
  exact offender_le_normalizer_of_isComponentOf hV hA hAG ⟨hEG, hsub, hq⟩

end CFSG.CGT.PushingUpLit.BHS

end

namespace CFSG.CGT.PushingUpLit.BHS6

public theorem isPerfect_sl2_galoisField {n : ℕ} (hn : 2 ≤ n) :
    Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 n)) :=
  CFSG.LinearGroups.special_linear_isPerfect (K := GaloisField 2 n) (n := 2) le_rfl
    (Or.inr (exists_finset_card_four_galoisField hn))

end CFSG.CGT.PushingUpLit.BHS6
