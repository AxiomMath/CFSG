module

public import Certificates.Data.Kernel.LocalQT.Core
import Mathlib.Data.Finset.Card

namespace CFSG.KC.J4Q.VOrbTree
open CFSG.KC.LQT.Syl

public theorem mem_dedupS {xs : List Nat} {x : Nat} : x ∈ dedupS xs ↔ x ∈ xs := by
  let go : List Nat → Option Nat → List Nat := fun l =>
    List.rec (motive := fun _ => Option Nat → List Nat) (fun _ => [])
      (fun y _ ih o => Option.rec (y :: ih (some y))
        (fun a => Bool.rec (y :: ih (some y)) (ih (some y)) (Nat.beq y a)) o) l
  have hgo : ∀ l o, (x ∈ go l o ∨ o = some x) ↔ (x ∈ l ∨ o = some x) := by
    intro l
    induction l with
    | nil => intro o; simp [go]
    | cons y ys ih =>
      intro o
      have ht := ih (some y)
      simp only [Option.some.injEq] at ht
      have hxy : x = y ↔ y = x := eq_comm
      cases o with
      | none =>
        change (x ∈ y :: go ys (some y) ∨ (none : Option Nat) = some x) ↔
          (x ∈ y :: ys ∨ (none : Option Nat) = some x)
        simp only [List.mem_cons, reduceCtorEq, or_false]
        tauto
      | some a =>
        change (x ∈ Bool.rec (motive := fun _ => List Nat) (y :: go ys (some y)) (go ys (some y)) (Nat.beq y a) ∨
          some a = some x) ↔ (x ∈ y :: ys ∨ some a = some x)
        cases hb : Nat.beq y a with
        | false =>
          simp only [List.mem_cons, Option.some.injEq]
          tauto
        | true =>
          have hya : y = a := Nat.eq_of_beq_eq_true hb
          simp only [List.mem_cons, Option.some.injEq]
          subst a
          tauto
  change x ∈ go xs none ↔ x ∈ xs
  simpa only [reduceCtorEq, or_false] using hgo xs none

end CFSG.KC.J4Q.VOrbTree
