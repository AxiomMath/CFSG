module

public import CFSG.LocalAnalysis.ComponentClassification.OutcomeLocalMcLBasic
public import Mathlib.Tactic.Basify
public import Std.Tactic.BVDecide.Normalize.Prop
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.RingTheory.Polynomial.Dickson
import CFSG.Shared.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LargeExtraspecial.S12InspPSL

open Module Submodule CFSG.ComponentClassification.OutcomeLocal

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem exists_functional {U : Submodule (ZMod 2) V} {v : V} (hv : v ∉ U) :
    ∃ ψ : V →ₗ[ZMod 2] ZMod 2, (∀ u ∈ U, ψ u = 0) ∧ ψ v = 1 := by
  obtain ⟨f, hf, hU⟩ := exists_le_ker_of_notMem hv
  exact ⟨f, fun u hu => hU hu, zmod_two_eq_one hf⟩

theorem smul_add_smul_self (r : ZMod 2) (v : V) : r • v + r • v = 0 := f2_add_self _

theorem tv_mul_tv_apply_left {φ ψ : Dual (ZMod 2) V} {a b : V} (h : φ a = 0) (h' : ψ b = 0)
    (w : V) :
    φ (((tv φ a h * tv ψ b h' : LinearMap.GeneralLinearGroup (ZMod 2) V) : V →ₗ[ZMod 2] V) w) =
      φ w + ψ w * φ b := by
  rw [CGT.PushingUpLit.CGT6.tv_mul_tv_apply, map_add, map_add, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero]

theorem tv_mul_tv_apply_right {φ ψ : Dual (ZMod 2) V} {a b : V} (h : φ a = 0) (h' : ψ b = 0)
    (w : V) :
    ψ (((tv φ a h * tv ψ b h' : LinearMap.GeneralLinearGroup (ZMod 2) V) : V →ₗ[ZMod 2] V) w) =
      ψ w + (φ w + ψ w * φ b) * ψ a := by
  rw [CGT.PushingUpLit.CGT6.tv_mul_tv_apply, map_add, map_add, map_smul, map_smul, h', smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero]

theorem tv_mul_tv_pow_six {φ ψ : Dual (ZMod 2) V} {a b : V} (h : φ a = 0) (h' : ψ b = 0)
    (hs : φ b = ψ a) : (tv φ a h * tv ψ b h') ^ 6 = 1 := by
  set T := tv φ a h * tv ψ b h' with hT
  have hTw := CGT.PushingUpLit.CGT6.tv_mul_tv_apply h h'
  have hTl := tv_mul_tv_apply_left h h'
  have hTr := tv_mul_tv_apply_right h h'
  rw [← hT] at hTw hTl hTr
  rcases zmod2_cases (φ b) with h0 | h1
  ·
    have hs0 : ψ a = 0 := hs ▸ h0
    have h2 : T ^ 2 = 1 := by
      refine i285_ext fun w => ?_
      rw [pow_two]
      change (T : V →ₗ[ZMod 2] V) ((T : V →ₗ[ZMod 2] V) w) = w
      rw [hTw ((T : V →ₗ[ZMod 2] V) w), hTl, hTr, hTw w, h0, hs0]
      simp only [mul_zero, add_zero]
      calc w + ψ w • b + φ w • a + ψ w • b + φ w • a
          = w + (ψ w • b + ψ w • b) + (φ w • a + φ w • a) := by abel
        _ = w := by rw [smul_add_smul_self, smul_add_smul_self, add_zero, add_zero]
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, h2, one_pow]
  ·
    have hs1 : ψ a = 1 := hs ▸ h1
    have h3 : T ^ 3 = 1 := by
      refine i285_ext fun w => ?_
      rw [pow_three]
      change (T : V →ₗ[ZMod 2] V) ((T : V →ₗ[ZMod 2] V) ((T : V →ₗ[ZMod 2] V) w)) = w
      have e1 : ∀ v : V, φ ((T : V →ₗ[ZMod 2] V) v) = φ v + ψ v := fun v => by
        rw [hTl, h1, mul_one]
      have e2 : ∀ v : V, ψ ((T : V →ₗ[ZMod 2] V) v) = φ v := fun v => by
        rw [hTr, h1, hs1, mul_one, mul_one, add_comm (φ v) (ψ v), ← add_assoc,
          two_add_self, zero_add]
      have e3 : ∀ v : V, (T : V →ₗ[ZMod 2] V) v = v + ψ v • b + (φ v + ψ v) • a := fun v => by
        rw [hTw, h1, mul_one]
      rw [e3 ((T : V →ₗ[ZMod 2] V) ((T : V →ₗ[ZMod 2] V) w)), e1 ((T : V →ₗ[ZMod 2] V) w),
        e2 ((T : V →ₗ[ZMod 2] V) w), e3 ((T : V →ₗ[ZMod 2] V) w), e1 w, e2 w, e3 w]
      generalize φ w = p
      generalize ψ w = r
      rcases zmod2_cases p with rfl | rfl <;>
        rcases zmod2_cases r with rfl | rfl <;>
        simp only [zero_add, add_zero, zero_smul, one_smul,
          show (1 : ZMod 2) + 1 = 0 from rfl] <;>
        abel_nf <;> simp [two_zsmul, f2_add_self]
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3, one_pow]

end CFSG.LargeExtraspecial.S12InspPSL
