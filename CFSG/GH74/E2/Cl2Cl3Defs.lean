module

public import CFSG.GH74.E2.Cl2Defs

public section

namespace CFSG.GH74.E2

open Subgroup

abbrev dsub (Q : Type*) [Group Q] : Subgroup Q := ⁅(⊤ : Subgroup Q), ⊤⁆

structure Cl3 (Q : Type*) [Group Q] (a b : MulAut Q) (N : Subgroup Q) : Prop where
  bpair : BPair Q a b
  four : FourGen Q
  N_central : N ≤ center Q
  N_elem : ∀ n ∈ N, n * n = 1
  N_ne : N ≠ ⊥
  N_inva : ∀ n ∈ N, a n ∈ N
  N_invb : ∀ n ∈ N, b n ∈ N
  N_eq : N = ⁅dsub Q, ⊤⁆
  N_simple : ∀ M : Subgroup Q, M ≤ N → (∀ x ∈ M, a x ∈ M) → (∀ x ∈ M, b x ∈ M) →
    M = ⊥ ∨ M = N

end CFSG.GH74.E2

end

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_N_le (h : Cl3 Q a b N) : N ≤ dsub Q := by
  rw [h.N_eq]
  exact Subgroup.commutator_le_left _ _

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem caseA_dsub (g g' : Q) : ⁅g, g'⁆ ∈ dsub Q :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top g')

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_commN (h : Cl3 Q a b N) {u : Q} (hu : u ∈ dsub Q) (z : Q) : ⁅u, z⁆ ∈ N := by
  rw [h.N_eq]
  exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top z)

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_comm (h : Cl3 Q a b N) {n : Q} (hn : n ∈ N) (q : Q) : q * n = n * q :=
  Subgroup.mem_center_iff.mp (h.N_central hn) q

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_conj (h : Cl3 Q a b N) {n : Q} (hn : n ∈ N) (q : Q) : q * n * q⁻¹ = n := by
  rw [caseA_comm h hn q]
  group

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_commN' (h : Cl3 Q a b N) {u : Q} (hu : u ∈ dsub Q) (z : Q) :
    ⁅z, u⁆ ∈ N := by
  rw [← commutatorElement_inv]
  exact N.inv_mem (caseA_commN h hu z)

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_comm_one (h : Cl3 Q a b N) {n : Q} (hn : n ∈ N) (k : Q) : ⁅n, k⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (caseA_comm h hn k).symm

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_conj' (h : Cl3 Q a b N) {n : Q} (hn : n ∈ N) (q : Q) : n * q * n⁻¹ = q := by
  rw [← caseA_comm h hn q]
  group

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_mul_right (h : Cl3 Q a b N) {g k k' : Q} (hk' : ⁅g, k'⁆ ∈ N) :
    ⁅g, k * k'⁆ = ⁅g, k⁆ * ⁅g, k'⁆ := by
  have h1 := caseA_conj h hk' k
  calc ⁅g, k * k'⁆ = ⁅g, k⁆ * (k * ⁅g, k'⁆ * k⁻¹) := by
        rw [commutatorElement_mul_right_eq_mul_conj]
        simp only [mul_assoc]
    _ = ⁅g, k⁆ * ⁅g, k'⁆ := by rw [h1]

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_mul_left (h : Cl3 Q a b N) {g g' k : Q} (hg' : ⁅g', k⁆ ∈ N) :
    ⁅g * g', k⁆ = ⁅g', k⁆ * ⁅g, k⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, caseA_conj h hg' g]

end CFSG.GH74.E2

namespace CFSG.GH74.E2
open Subgroup
open scoped commutatorElement
variable {Q : Type*} [Group Q] {a : MulAut Q} {b : MulAut Q} {N : Subgroup Q}

public theorem caseA_mul_central_left (h : Cl3 Q a b N) {n : Q} (hn : n ∈ N) (w k : Q) :
    ⁅n * w, k⁆ = ⁅w, k⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, caseA_comm_one h hn k, mul_one,
    caseA_conj' h hn]

end CFSG.GH74.E2
