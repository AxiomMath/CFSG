module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.RankThree.PartOne.S15K
open scoped commutatorElement
open CFSG
variable {I' : Type*} {P : Type*} [Group I'] [Group P]

public theorem exists_fixed_lift [Finite I'] {p : ℕ} (hp : p.Prime) (ψ : I' →* P)
    (hψ : Function.Surjective ψ) (hnd : ¬ p ∣ Nat.card ψ.ker) (σ : MulAut I') (hσp : σ ^ p = 1)
    (β : MulAut P) (hσβ : ∀ y, ψ (σ y) = β (ψ y)) {t : P} (ht : β t = t) :
    ∃ y : I', σ y = y ∧ ψ y = t := by
  obtain ⟨y₀, rfl⟩ := hψ t
  let φ : {y : I' // ψ y = ψ y₀} → {y : I' // ψ y = ψ y₀} :=
    fun s => ⟨σ s.1, by rw [hσβ, s.2, ht]⟩
  have hiter : ∀ (n : ℕ) (s : {y : I' // ψ y = ψ y₀}), (φ^[n] s).1 = (σ ^ n) s.1 := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih s]
  have hφ : φ^[p] = id := by
    funext s
    apply Subtype.ext
    rw [hiter, hσp]
    rfl
  obtain ⟨s, hs⟩ := exists_fixedPoint_of_iterate_eq_id hp φ hφ (by rwa [card_fibre])
  exact ⟨s.1, congrArg Subtype.val hs, s.2⟩

end CFSG.RankThree.PartOne.S15K
