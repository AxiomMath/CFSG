module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith.Frontend

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_of_conj {T X : Subgroup G} (h : ∀ t ∈ T, ∀ x ∈ X, t * x * t⁻¹ ∈ X) :
    T ≤ normalizer (X : Set G) := fun t ht => mem_normalizer_iff.mpr fun x =>
  ⟨h t ht x, fun hx => by simpa [mul_assoc] using h t⁻¹ (inv_mem ht) _ hx⟩

end CFSG

namespace CFSG
open Subgroup
variable {Q : Type*} [Group Q] [Finite Q] {A : Subgroup Q} {A' : Subgroup Q}

omit [Finite Q] in
public theorem le_normalizer_of_elementwise_commute (hc : ∀ a ∈ A, ∀ b ∈ A', a * b = b * a) :
    A' ≤ normalizer (A : Set Q) := fun b hb =>
  Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun a ha => hc a ha b hb)

end CFSG

namespace CFSG
open Subgroup
variable {O : Type*} [Group O] [Finite O] {L : Subgroup O}

omit [Finite O] in
public theorem uq_conj_mem {k y : O} (hk : k ∈ normalizer (L : Set O)) (hy : y ∈ L) :
    k * y * k⁻¹ ∈ L :=
  (mem_normalizer_iff.mp hk y).mp hy

end CFSG

namespace CFSG.Quasithin.A1c
variable {p : ℕ} [hp : Fact p.Prime]

public theorem card_le_of_isCyclic_exponent {K : Type*} [Group K] [Finite K] [IsCyclic K]
    (hK : ∀ k : K, k ^ p = 1) : Nat.card K ≤ p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  have h1 : orderOf g = Nat.card K := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (hK g)
  rw [← h1]
  exact Nat.le_of_dvd hp.out.pos h2

end CFSG.Quasithin.A1c

namespace CFSG
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
omit [Finite G] in
public theorem normalizer_of_commute {J : Subgroup G} {g : G} (h : ∀ w ∈ J, g * w = w * g) :
    g ∈ Subgroup.normalizer (J : Set G) :=
  Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun w hw => (h w hw).symm)

end CFSG
