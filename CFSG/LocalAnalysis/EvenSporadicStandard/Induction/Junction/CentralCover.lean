module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.EvenSporadicStandard.Induction.Junction

open Subgroup
open scoped commutatorElement

section CentralCover

variable {A B : Type*} [Group A] [Group B] (f : A →* B)

@[expose] def ccLift (Q : Subgroup B) : Subgroup A := ⁅Q.comap f, Q.comap f⁆

theorem ccLift_le_comap (Q : Subgroup B) : ccLift f Q ≤ Q.comap f :=
  Subgroup.commutator_le_self _

theorem map_ccLift {Q : Subgroup B} (hQ : ⁅Q, Q⁆ = Q) (hQr : Q ≤ f.range) :
    (ccLift f Q).map f = Q := by
  unfold ccLift
  rw [map_commutator, map_comap_eq, inf_eq_right.2 hQr, hQ]

variable {f}

theorem exists_mul_ker_of_mem_comap {Q : Subgroup B} (hQ : ⁅Q, Q⁆ = Q) (hQr : Q ≤ f.range)
    {x : A} (hx : x ∈ Q.comap f) : ∃ l ∈ ccLift f Q, ∃ z ∈ f.ker, x = l * z := by
  have hmem : f x ∈ (ccLift f Q).map f := by rw [map_ccLift f hQ hQr]; exact hx
  obtain ⟨l, hl, hlx⟩ := hmem
  refine ⟨l, hl, l⁻¹ * x, ?_, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hlx, inv_mul_cancel]

theorem commutator_ccLift_eq (hker : f.ker ≤ center A) {Q : Subgroup B} (hQ : ⁅Q, Q⁆ = Q)
    (hQr : Q ≤ f.range) : ⁅ccLift f Q, ccLift f Q⁆ = ccLift f Q := by
  refine le_antisymm (Subgroup.commutator_le_self _) ?_
  refine commutator_le.2 fun a ha b hb => ?_
  obtain ⟨l, hl, z, hz, rfl⟩ := exists_mul_ker_of_mem_comap hQ hQr ha
  obtain ⟨l', hl', z', hz', rfl⟩ := exists_mul_ker_of_mem_comap hQ hQr hb
  rw [commutator_mul_left_of_commute (mem_center_iff.1 (hker hz) _).symm,
    comm_mul_of_commute (mem_center_iff.1 (hker hz') _)]
  exact commutator_mem_commutator hl hl'

theorem le_of_map_le_of_perfect (hker : f.ker ≤ center A) {P P' : Subgroup A} (hP : ⁅P, P⁆ = P)
    (hP' : ⁅P', P'⁆ = P') (h : P.map f ≤ P'.map f) : P ≤ P' := by
  have key : ∀ a ∈ P, ∃ a' ∈ P', ∃ z ∈ f.ker, a = a' * z := by
    intro a ha
    obtain ⟨a', ha', haa⟩ := h ⟨a, ha, rfl⟩
    refine ⟨a', ha', a'⁻¹ * a, ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, haa, inv_mul_cancel]
  refine le_trans (le_of_eq hP.symm) (commutator_le.2 fun a ha b hb => ?_)
  obtain ⟨a', ha', z, hz, rfl⟩ := key a ha
  obtain ⟨b', hb', w, hw, rfl⟩ := key b hb
  rw [commutator_mul_left_of_commute (mem_center_iff.1 (hker hz) _).symm,
    comm_mul_of_commute (mem_center_iff.1 (hker hw) _)]
  have := commutator_mem_commutator ha' hb'
  rwa [hP'] at this

end CentralCover

end CFSG.EvenSporadicStandard.Induction.Junction
