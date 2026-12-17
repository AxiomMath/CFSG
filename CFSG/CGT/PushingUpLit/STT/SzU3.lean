module

public import CFSG.CGT.Timmesfeld75.Defs
public import CFSG.LocalAnalysis.ComponentClassification.Asc76BenderFacts
public import CFSG.LocalAnalysis.ShultStronglyClosedTI.RankOneModelTransport
public import CFSG.LieType.BorelTits.Suzuki
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherKnownGroupFacts
public import CFSG.LocalAnalysis.ComponentClassification.AschbacherTheorem3WeakClosure
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Nilpotent
import CFSG.Shared.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Open.BenderStronglyEmbeddedMilestoneDefs

public section

namespace CFSG.CGT.PushingUpLit.STT

open CFSG CFSG.Open CFSG.Assembly.LowTwoRank CFSG.ComponentClassification.Asc76
  CFSG.ComponentClassification.Asc76X

theorem isSzOrU3_of_stated {G : Type} [Group G]
    (h : (∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ CFSG.Blueprint.LieModel G .twistedB2 0 2 s) ∨
      (∃ s : ℕ, 2 ≤ s ∧ StatedClassicalModel G .PSU 3 2 s)) : IsSzOrU3 G := by
  rcases h with ⟨s, -, -, hL⟩ | ⟨s, hs, hst⟩
  · have hS : CFSG.Blueprint.SuzukiModel G 2 s := by
      rcases hL with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, hS⟩
      · exact absurd ht (by decide)
      · exact absurd ht (by decide)
      · exact absurd ht (by decide)
      · exact hS
    obtain ⟨-, a, ha, K, _, _, rfl, hcard, ⟨e⟩⟩ := hS
    exact Or.inl ⟨a, ha, ⟨e.trans
      ((MulEquiv.subgroupCongr (CFSG.LieType.BorelTits.suzukiGroup_eq_glaSzGroup a K)).trans
        (CFSG.ShultStronglyClosedTI.glaSzEquivNative a ha hcard))⟩⟩
  · obtain ⟨-, K, _, _, hK, ⟨e⟩⟩ := hst
    have hcard : Nat.card K = 2 ^ (2 * s) := by rw [hK, ← pow_mul, mul_comm]
    let e' : G ≃* GLAProj (GLASUGroup (Fin 3) K (2 ^ s)) := e
    exact Or.inr ⟨s, hs, ⟨e'.trans (CFSG.ShultStronglyClosedTI.glaSU3EquivNative s hs hcard)⟩⟩

section Borel

variable {G : Type*} [Group G] [Finite G]

theorem isSolvable_centralizer_of_borel_subgroup {q k : ℕ} (h : fusionBenderBorel G q k)
    {R : Subgroup G} (hR : IsPGroup 2 R) (hR1 : R ≠ ⊥) :
    Group.IsSolvable ↥(Subgroup.centralizer (R : Set G)) := by
  obtain ⟨r, hrR, hr⟩ := ABGTheoremB.exists_orderOf_eq_two hR hR1
  have hs := isSolvable_centralizer_of_borel h hr
  have hle : Subgroup.centralizer (R : Set G) ≤ Subgroup.centralizer ({r} : Set G) :=
    Subgroup.centralizer_le (by simpa using hrR)
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)

end Borel

variable {G : Type} [Group G] [Finite G]

theorem isSolvable_centralizer_of_stated_bender
    (h : (∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ CFSG.Blueprint.LieModel G .twistedB2 0 2 s) ∨
      (∃ s : ℕ, 2 ≤ s ∧ StatedClassicalModel G .PSU 3 2 s))
    {R : Subgroup G} (hR : IsPGroup 2 R) (hR1 : R ≠ ⊥) :
    Group.IsSolvable ↥(Subgroup.centralizer (R : Set G)) := by
  obtain ⟨q, k, -, hB⟩ := exists_fusionBenderBorel_of_isSzOrU3 (isSzOrU3_of_stated h)
  exact isSolvable_centralizer_of_borel_subgroup hB hR hR1

omit [Finite G] in
theorem not_forall_comm_of_borel {q k : ℕ} (h : fusionBenderBorel G q k) :
    ¬ ∀ a b : G, a * b = b * a := by
  intro hcomm
  obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hne : Subgroup.normalizer ((Q : Subgroup G) : Set G) ≠ ⊤ := (h Q).1.1
  apply hne
  rw [Subgroup.normalizer_eq_top_iff]
  exact ⟨fun x hx y => by rwa [hcomm y x, mul_assoc, mul_inv_cancel, mul_one]⟩

theorem not_forall_comm_of_stated_bender
    (h : (∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ CFSG.Blueprint.LieModel G .twistedB2 0 2 s) ∨
      (∃ s : ℕ, 2 ≤ s ∧ StatedClassicalModel G .PSU 3 2 s)) :
    ¬ ∀ a b : G, a * b = b * a := by
  obtain ⟨q, k, -, hB⟩ := exists_fusionBenderBorel_of_isSzOrU3 (isSzOrU3_of_stated h)
  exact not_forall_comm_of_borel hB

end CFSG.CGT.PushingUpLit.STT
