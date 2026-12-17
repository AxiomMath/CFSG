module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

namespace CFSG
end CFSG
open CFSG

/-!
# Reflection probe for the finite `S₄` certificate

The production theorem uses one monolithic `decide` over structured
permutations.  This probe instead encodes `S₄` as `Fin 4 × Fin 3 × Fin 2`,
evaluates permutation expressions pointwise, and proves a Boolean checker
sound before using it in the theorem proof.
-/

namespace CFSG.GorensteinWalter

private abbrev S4Code := Fin 4 × Fin 3 × Fin 2

private def s2Decode (k : Fin 2) : Equiv.Perm (Fin 2) :=
  Equiv.Perm.decomposeFin.symm (k, 1)

private def s3Decode (c : Fin 3 × Fin 2) : Equiv.Perm (Fin 3) :=
  Equiv.Perm.decomposeFin.symm (c.1, s2Decode c.2)

private def s4Decode (c : S4Code) : Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin.symm (c.1, s3Decode c.2)

private def s4Encode (p : Equiv.Perm (Fin 4)) : S4Code :=
  let p4 := Equiv.Perm.decomposeFin p
  let p3 := Equiv.Perm.decomposeFin p4.2
  let p2 := Equiv.Perm.decomposeFin p3.2
  (p4.1, p3.1, p2.1)

private theorem s4Decode_encode (p : Equiv.Perm (Fin 4)) :
    s4Decode (s4Encode p) = p := by
  let p4 := Equiv.Perm.decomposeFin p
  let p3 := Equiv.Perm.decomposeFin p4.2
  let p2 := Equiv.Perm.decomposeFin p3.2
  change Equiv.Perm.decomposeFin.symm
      (p4.1, Equiv.Perm.decomposeFin.symm
        (p3.1, Equiv.Perm.decomposeFin.symm (p2.1, 1))) = p
  rw [show (1 : Equiv.Perm (Fin 1)) = p2.2 from Subsingleton.elim _ _]
  simp [p4, p3, p2]

private theorem s4Encode_decode (c : S4Code) :
    s4Encode (s4Decode c) = c := by
  simp only [s4Decode, s3Decode, s2Decode, s4Encode, Equiv.apply_symm_apply]

private def s2Act (k : Fin 2) (x : Fin 2) : Fin 2 :=
  Equiv.swap 0 k x

private theorem s2Act_eq_decode (k : Fin 2) (x : Fin 2) :
    s2Act k x = s2Decode k x := by
  simp [s2Act, s2Decode]

private def s3Act (j : Fin 3) (k : Fin 2) (x : Fin 3) : Fin 3 :=
  Fin.cases j (fun y => Equiv.swap 0 j (Fin.succ (s2Act k y))) x

private theorem s3Act_eq_decode (j : Fin 3) (k : Fin 2) (x : Fin 3) :
    s3Act j k x = s3Decode (j, k) x := by
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [s3Act, s3Decode]
  · simp [s3Act, s3Decode, s2Act_eq_decode]

private def s4Act (c : S4Code) (x : Fin 4) : Fin 4 :=
  Fin.cases c.1
    (fun y => Equiv.swap 0 c.1 (Fin.succ (s3Act c.2.1 c.2.2 y))) x

private theorem s4Act_eq_decode (c : S4Code) (x : Fin 4) :
    s4Act c x = s4Decode c x := by
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [s4Act, s4Decode]
  · simp [s4Act, s4Decode, s3Act_eq_decode]

private def actionEqB (f g : Fin 4 → Fin 4) : Bool :=
  (List.finRange 4).all fun i => f i == g i

private theorem actionEqB_eq_true_iff (f g : Fin 4 → Fin 4) :
    actionEqB f g = true ↔ ∀ x, f x = g x := by
  simp [actionEqB]

private theorem actionEqB_eq_false_iff (f g : Fin 4 → Fin 4) :
    actionEqB f g = false ↔ ¬∀ x, f x = g x := by
  constructor
  · intro h hall
    have htrue := (actionEqB_eq_true_iff f g).2 hall
    rw [h] at htrue
    contradiction
  · intro hne
    cases h : actionEqB f g with
    | false => rfl
    | true => exact False.elim (hne ((actionEqB_eq_true_iff f g).1 h))

private def s4PowAct (a : S4Code) : ℕ → Fin 4 → Fin 4
  | 0 => id
  | n + 1 => fun x => s4PowAct a n (s4Act a x)

private theorem s4PowAct_eq_decode_pow (a : S4Code) (n : ℕ) (x : Fin 4) :
    s4PowAct a n x = (s4Decode a ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      change s4PowAct a n (s4Act a x) = (s4Decode a ^ (n + 1)) x
      rw [ih, s4Act_eq_decode, pow_succ, Equiv.Perm.mul_apply]

private def allS4 (p : S4Code → Bool) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 3).all fun j =>
      (List.finRange 2).all fun k => p (i, j, k)

private theorem allS4_eq_true_iff (p : S4Code → Bool) :
    allS4 p = true ↔ ∀ c, p c = true := by
  constructor
  · intro h c
    rcases c with ⟨i, j, k⟩
    simp only [allS4, List.all_eq_true, List.mem_finRange] at h
    exact h i trivial j trivial k trivial
  · intro h
    simpa [allS4] using h

private def boolImp (p q : Bool) : Bool :=
  !p || q

private theorem boolImp_eq_true_iff (p q : Bool) :
    boolImp p q = true ↔ (p = true → q = true) := by
  cases p <;> cases q <;> simp [boolImp]

private def s4OrderPremiseB (n : ℕ) (a : S4Code) : Bool :=
  !actionEqB (s4Act a) id && actionEqB (s4PowAct a n) id

private theorem s4OrderPremiseB_eq_true_iff (n : ℕ) (a : S4Code) :
    s4OrderPremiseB n a = true ↔
      s4Decode a ≠ 1 ∧ s4Decode a ^ n = 1 := by
  rw [s4OrderPremiseB, Bool.and_eq_true]
  constructor
  · rintro ⟨hne, hpow⟩
    have hne' : actionEqB (s4Act a) id = false := by
      cases hEq : actionEqB (s4Act a) id <;> simp_all
    have hnePoint := (actionEqB_eq_false_iff _ _).1 hne'
    have hpowPoint := (actionEqB_eq_true_iff _ _).1 hpow
    constructor
    · intro hEq
      apply hnePoint
      intro x
      rw [s4Act_eq_decode, hEq]
      rfl
    · apply Equiv.ext
      intro x
      rw [← s4PowAct_eq_decode_pow]
      exact hpowPoint x
  · rintro ⟨hne, hpow⟩
    constructor
    · have hfalse : actionEqB (s4Act a) id = false := by
        apply (actionEqB_eq_false_iff _ _).2
        intro hall
        apply hne
        apply Equiv.ext
        intro x
        rw [← s4Act_eq_decode]
        exact hall x
      simp [hfalse]
    · apply (actionEqB_eq_true_iff _ _).2
      intro x
      rw [s4PowAct_eq_decode_pow, hpow]
      rfl

private def s4CommuteB (a b : S4Code) : Bool :=
  actionEqB (fun x => s4Act a (s4Act b x))
    (fun x => s4Act b (s4Act a x))

private theorem s4CommuteB_eq_true_iff (a b : S4Code) :
    s4CommuteB a b = true ↔
      s4Decode a * s4Decode b = s4Decode b * s4Decode a := by
  rw [s4CommuteB, actionEqB_eq_true_iff, Equiv.ext_iff]
  simp only [Equiv.Perm.mul_apply, s4Act_eq_decode]

private def s4ConjugateIntoCyclicThreeB (c a : S4Code) : Bool :=
  actionEqB (fun x => s4Act c (s4Act a x))
      (fun x => s4Act a (s4Act c x)) ||
    actionEqB (fun x => s4Act c (s4Act a x))
      (fun x => s4PowAct a 2 (s4Act c x))

private theorem s4ConjugateIntoCyclicThreeB_eq_true_iff
    (c a : S4Code) :
    s4ConjugateIntoCyclicThreeB c a = true ↔
      s4Decode c * s4Decode a = s4Decode a * s4Decode c ∨
        s4Decode c * s4Decode a = s4Decode a ^ 2 * s4Decode c := by
  simp only [s4ConjugateIntoCyclicThreeB, Bool.or_eq_true,
    actionEqB_eq_true_iff, Equiv.ext_iff, Equiv.Perm.mul_apply,
    s4Act_eq_decode, s4PowAct_eq_decode_pow]

private def s4NormalizerPremiseB (a s : S4Code) : Bool :=
  allS4 fun c => boolImp (s4CommuteB c s) (s4ConjugateIntoCyclicThreeB c a)

private theorem s4NormalizerPremiseB_eq_true_iff (a s : S4Code) :
    s4NormalizerPremiseB a s = true ↔
      ∀ c : S4Code,
        s4Decode c * s4Decode s = s4Decode s * s4Decode c →
          s4Decode c * s4Decode a = s4Decode a * s4Decode c ∨
            s4Decode c * s4Decode a = s4Decode a ^ 2 * s4Decode c := by
  simp only [s4NormalizerPremiseB, allS4_eq_true_iff, boolImp_eq_true_iff,
    s4CommuteB_eq_true_iff, s4ConjugateIntoCyclicThreeB_eq_true_iff]

private def s4CertificateCaseB (a s : S4Code) : Bool :=
  boolImp (s4OrderPremiseB 3 a)
    (boolImp (s4OrderPremiseB 2 s)
      (boolImp (s4NormalizerPremiseB a s) (s4CommuteB a s)))

private theorem s4CertificateCaseB_eq_true_iff (a s : S4Code) :
    s4CertificateCaseB a s = true ↔
      (s4Decode a ≠ 1 ∧ s4Decode a ^ 3 = 1) →
      (s4Decode s ≠ 1 ∧ s4Decode s ^ 2 = 1) →
      (∀ c : S4Code,
        s4Decode c * s4Decode s = s4Decode s * s4Decode c →
          s4Decode c * s4Decode a = s4Decode a * s4Decode c ∨
            s4Decode c * s4Decode a = s4Decode a ^ 2 * s4Decode c) →
      s4Decode a * s4Decode s = s4Decode s * s4Decode a := by
  simp only [s4CertificateCaseB, boolImp_eq_true_iff,
    s4OrderPremiseB_eq_true_iff, s4NormalizerPremiseB_eq_true_iff,
    s4CommuteB_eq_true_iff]

private def s4CertificateB : Bool :=
  allS4 fun a => allS4 fun s => s4CertificateCaseB a s

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
private theorem s4CertificateB_true : s4CertificateB = true := by
  rfl


end CFSG.GorensteinWalter
