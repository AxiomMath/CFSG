module

public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.GLTwoSL
import CFSG.LocalAnalysis.SectionRank.Ccomm.LinearTwo
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1

theorem res1Cent_rho_eq_one_of_finrank_le_two {L : Type*} [Group L] [Finite L]
    [Group.IsPerfect L] {N : Subgroup L} [N.Normal] (hN : Group.IsSolvable N)
    (hN3 : ¬ 3 ∣ Nat.card N) (hsimple : IsSimpleGroup (L ⧸ N)) {E : Subgroup L}
    (hE : CFSG.Open.IsElemAbelian 3 E) (hE9 : Nat.card E = 9) {K : Type*} [Field K]
    (h3 : (3 : K) ≠ 0) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Module.finrank K V ≤ 2) (ρ : L →* (V →ₗ[K] V)) : ∀ l, ρ l = 1 := by
  by_contra hne
  have hker : ρ.ker ≤ N := ker_le_of_perfect hN hsimple ρ (not_forall.1 hne)
  let ρ' : L →* (V ≃ₗ[K] V) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).toMonoidHom.comp ρ.toHomUnits
  have hdet : ∀ l, LinearEquiv.det (ρ' l) = 1 := fun l =>
    ext_perfect_hom_eq_one (LinearEquiv.det.comp ρ') l
  have := hE.1
  let φ : E →* (V ≃ₗ[K] V) := ρ'.comp E.subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hxker : (x : L) ∈ ρ.ker := by
      rw [MonoidHom.mem_ker]
      refine LinearMap.ext fun v => ?_
      have h1 : ρ' (x : L) v = v := congrArg (fun f : V ≃ₗ[K] V => f v) hx
      exact h1
    exact Subtype.ext (eq_one_of_pow_three_eq_one_of_mem hN3 (hker hxker) (hE.2 x x.2))
  have hcard : Nat.card φ.range = 9 := by
    rw [← hE9]
    exact (Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv).symm
  have hle : Nat.card φ.range ≤ 3 := by
    refine CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.card_le_three_of_det_eq_one h3 hV
      φ.range ?_ ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hx3 : x ^ 3 = 1 := Subtype.ext (hE.2 x x.2)
      rw [← map_pow, hx3, map_one]
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm' x y]
    · rintro _ ⟨x, rfl⟩
      exact hdet x
  omega

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1
