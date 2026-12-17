module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec4Defs
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
public import Certificates.Data.A5

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup
open scoped CharTwo

variable {G : Type} [Group G]

private instance s8FacX_isEvenVecDecidable {n : ℕ} (v : Fin n → ZMod 2) :
    Decidable (IsEvenVec v) :=
  inferInstanceAs (Decidable (∑ i, v i = 0))

theorem s8FacX_five :
    ∀ (σ : Equiv.Perm (Fin 5)), σ ^ 5 = 1 → σ ≠ 1 →
      ∀ v : Fin 5 → ZMod 2, IsEvenVec v → permVec σ v = v → v = 0 := by
  decide +kernel

private theorem s8FacX_three_card :
    ∀ (σ : Equiv.Perm (Fin 5)), σ ^ 3 = 1 → σ ≠ 1 →
      Fintype.card {v : Fin 5 → ZMod 2 // IsEvenVec v ∧ permVec σ v = v} = 4 := by
  decide +kernel

theorem s8FacX_three (σ : Equiv.Perm (Fin 5)) (h3 : σ ^ 3 = 1) (h1 : σ ≠ 1) :
    Nat.card {v : Fin 5 → ZMod 2 // IsEvenVec v ∧ permVec σ v = v} = 4 := by
  rw [Nat.card_eq_fintype_card]
  exact s8FacX_three_card σ h3 h1

def s8FacX_v0 : Fin 5 → ZMod 2 := fun i => if i = 0 ∨ i = 1 then 1 else 0

theorem s8FacX_isEvenVec_v0 : IsEvenVec s8FacX_v0 := by
  unfold s8FacX_v0 IsEvenVec
  decide

theorem s8FacX_exists_alt_moves :
    ∃ σ : Equiv.Perm (Fin 5), σ ∈ alternatingGroup (Fin 5) ∧ permVec σ s8FacX_v0 ≠ s8FacX_v0 := by
  decide +kernel

theorem s8FacX_phi_zero {φ : (Fin 5 → ZMod 2) → G}
    (hφhom : ∀ v w, IsEvenVec v → IsEvenVec w → φ (v + w) = φ v * φ w) : φ 0 = 1 := by
  have h : φ 0 = φ 0 * φ 0 := by simpa using hφhom 0 0 kl_even_zero kl_even_zero
  exact mul_eq_left.mp h.symm

theorem s8FacX_phi_injective {φ : (Fin 5 → ZMod 2) → G}
    (hφhom : ∀ v w, IsEvenVec v → IsEvenVec w → φ (v + w) = φ v * φ w)
    (hφker : ∀ v, IsEvenVec v → φ v = 1 → v = 0) (hφ0 : φ 0 = 1)
    {v w : Fin 5 → ZMod 2} (hv : IsEvenVec v) (hw : IsEvenVec w) (h : φ v = φ w) : v = w := by
  have hsum : v + w = 0 := by
    apply hφker (v + w) (sec1011_isEvenVec_add hv hw)
    calc φ (v + w) = φ v * φ w := hφhom v w hv hw
      _ = φ v * φ v := by rw [h]
      _ = φ (v + v) := (hφhom v v hv hv).symm
      _ = φ (0 : Fin 5 → ZMod 2) := by rw [CharTwo.add_self_eq_zero v]
      _ = 1 := hφ0
  have hvv : v + v = 0 := CharTwo.add_self_eq_zero v
  exact (add_left_cancel (by rw [hsum, hvv])).symm

theorem s8FacX_conj_pow_phi {φ : (Fin 5 → ZMod 2) → G} {σ : Equiv.Perm (Fin 5)} {x : G}
    (hact : ∀ v, IsEvenVec v → x * φ v * x⁻¹ = φ (permVec σ v)) :
    ∀ (k : ℕ) (v : Fin 5 → ZMod 2), IsEvenVec v →
      x ^ k * φ v * (x ^ k)⁻¹ = φ (permVec (σ ^ k) v) := by
  intro k
  induction k with
  | zero => intro v _; simp [CFSG.OddStandard.SmallF3.Omega.s8_permVec_one]
  | succ k ih =>
      intro v hv
      have hv' : IsEvenVec (permVec (σ ^ k) v) := isEvenVec_permVec_five (σ ^ k) v hv
      calc x ^ (k + 1) * φ v * (x ^ (k + 1))⁻¹
          = x * (x ^ k * φ v * (x ^ k)⁻¹) * x⁻¹ := by group
        _ = x * φ (permVec (σ ^ k) v) * x⁻¹ := by rw [ih v hv]
        _ = φ (permVec σ (permVec (σ ^ k) v)) := hact _ hv'
        _ = φ (permVec (σ ^ (k + 1)) v) := by rw [pow_succ', s8_permVec_mul]

end CFSG.OddStandard.SmallF3.Omega
