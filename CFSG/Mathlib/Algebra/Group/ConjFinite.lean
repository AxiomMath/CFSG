module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.ConjFinite`

Lemmas about notions from `Mathlib.Algebra.Group.ConjFinite` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

section

open scoped BigOperators
variable {G : Type u} [Group G] [Fintype G]

/-- In a commutative finite group, the number of conjugacy classes is the group
order. -/
public theorem nat_card_conjClasses_eq_card_of_isMulCommutative (G : Type u) [Group G]
    [IsMulCommutative G] [Fintype G] :
    Nat.card (ConjClasses G) = Nat.card G := by
  classical
  let : Finite G := Finite.of_fintype G
  have h := card_comm_eq_card_conjClasses_mul_card G
  have hcomm : Nat.card {p : G × G // Commute p.1 p.2} = Nat.card G * Nat.card G := by
    let e : G × G ≃ {p : G × G // Commute p.1 p.2} := Equiv.ofBijective
      (fun p : G × G => ⟨p, (isMulCommutative_iff.mp (inferInstance : IsMulCommutative G)) p.1 p.2⟩)
      (by
        constructor
        · intro p q hEq
          exact Prod.ext (congrArg (fun x : {p : G × G // Commute p.1 p.2} => x.1.1) hEq)
            (congrArg (fun x : {p : G × G // Commute p.1 p.2} => x.1.2) hEq)
        · intro q
          exact ⟨(q.1.1, q.1.2), rfl⟩)
    exact (Nat.card_congr e).symm.trans (Nat.card_prod G G)
  have h' : Nat.card (ConjClasses G) * Nat.card G = Nat.card G * Nat.card G := by
    rw [← h, hcomm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G)) (by simpa [mul_comm] using h')

end

end CFSG
