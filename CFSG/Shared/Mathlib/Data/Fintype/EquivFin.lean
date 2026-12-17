module

public import Init.Prelude
import Mathlib.Data.Fintype.EquivFin

namespace CFSG.KS.PC

public theorem pair_inv {n : Nat} {f g : Nat → Nat} (hf : ∀ x < n, f x < n)
    (hgf : ∀ x < n, g (f x) = x) : ∀ y < n, f (g y) = y := by
  intro y hy
  have hinj : Function.Injective (fun x : Fin n => (⟨f x, hf x x.2⟩ : Fin n)) := by
    intro a b e
    apply Fin.ext
    have := congrArg (fun z : Fin n => g z.val) e
    simpa [hgf a a.2, hgf b b.2] using this
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨y, hy⟩
  have hx' : f x = y := congrArg Fin.val hx
  rw [← hx', hgf x x.2]

end CFSG.KS.PC

namespace CFSG.KC.Co2SmithS

public theorem inj_of_sort {T S : Nat → Nat} {N : Nat} (hs : ∀ k < N, S k < N)
    (hsort : ∀ k, k + 1 < N → T (S k) < T (S (k + 1))) :
    ∀ i < N, ∀ j < N, T i = T j → i = j := by
  have hmono : ∀ a b, a < b → b < N → T (S a) < T (S b) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
      · exact Nat.lt_trans (ih h (by omega)) (hsort b hb)
      · subst h
        exact hsort a hb
  let f : Fin N → Fin N := fun t => ⟨S t.val, hs t.val t.isLt⟩
  have hf : Function.Injective f := by
    intro a b hab
    have e : S a.val = S b.val := congrArg Fin.val hab
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · have := hmono _ _ h b.isLt
      rw [e] at this
      exact absurd this (Nat.lt_irrefl _)
    · exact Fin.ext h
    · have := hmono _ _ h a.isLt
      rw [e] at this
      exact absurd this (Nat.lt_irrefl _)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hf
  intro i hi j hj e
  obtain ⟨a, ha⟩ := hsurj ⟨i, hi⟩
  obtain ⟨b, hb⟩ := hsurj ⟨j, hj⟩
  have ea : S a.val = i := congrArg Fin.val ha
  have eb : S b.val = j := congrArg Fin.val hb
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · have := hmono _ _ h b.isLt
    rw [ea, eb, e] at this
    exact absurd this (Nat.lt_irrefl _)
  · rw [← ea, ← eb, h]
  · have := hmono _ _ h a.isLt
    rw [ea, eb, e] at this
    exact absurd this (Nat.lt_irrefl _)

end CFSG.KC.Co2SmithS
