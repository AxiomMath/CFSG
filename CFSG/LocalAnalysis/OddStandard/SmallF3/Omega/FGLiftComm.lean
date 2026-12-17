module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2Sim
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.OddStandard.SmallF3.Omega

open scoped commutatorElement

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

omit [FiniteDimensional (ZMod 3) V] in
theorem fg_projSimActO_eq_of_perfect (P : Subgroup (OGroup Q)) (hperf : Group.IsPerfect ↥P)
    (x : ProjSim Q) (hx : ∀ j ∈ P, toProj Q (projSimActO Q x j) = toProj Q j) :
    ∀ j ∈ P, projSimActO Q x j = j := by
  let φ : ↥P →* OGroup Q := (projSimActO Q x).toMonoidHom.comp P.subtype
  let K : Subgroup ↥P := MonoidHom.eqLocus φ P.subtype
  have hz : ∀ t : OGroup Q, piOrth Q * t = t * piOrth Q :=
    fg_pi_comm
  have hcomm : ⁅(⊤ : Subgroup ↥P), ⊤⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    show φ ⁅a, b⁆ = P.subtype ⁅a, b⁆
    rw [map_commutatorElement φ a b, map_commutatorElement P.subtype a b]
    show ⁅projSimActO Q x (a : OGroup Q), projSimActO Q x (b : OGroup Q)⁆ =
      ⁅(a : OGroup Q), (b : OGroup Q)⁆
    have ha := fg_toProj_eq_or (hx a a.2)
    have hb := fg_toProj_eq_or (hx b b.2)
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [fg_comm_central_right hz]
    · rw [fg_comm_central_left hz]
    · rw [fg_comm_central_left hz, fg_comm_central_right hz]
  have hK : K = ⊤ := by
    have h1 : ⁅(⊤ : Subgroup ↥P), ⊤⁆ = ⊤ := hperf.commutator_eq_top
    rw [h1] at hcomm
    exact top_le_iff.mp hcomm
  intro j hj
  have hmem : (⟨j, hj⟩ : ↥P) ∈ K := by rw [hK]; exact Subgroup.mem_top _
  exact hmem

theorem fg_projSimActO_eq_of_pow_three (hpos : 0 < Module.finrank (ZMod 3) V) (x : ProjSim Q)
    {j : OGroup Q} (hj : j ^ 3 = 1) (hx : toProj Q (projSimActO Q x j) = toProj Q j) :
    projSimActO Q x j = j := by
  rcases fg_toProj_eq_or hx with h | h
  · exact h
  · exfalso
    have h3 : (projSimActO Q x j) ^ 3 = 1 := by rw [← map_pow, hj, map_one]
    rw [h] at h3
    have hc : Commute (piOrth Q) j := fg_pi_comm j
    rw [hc.mul_pow, hj, mul_one] at h3
    have hpi3 : piOrth Q ^ 3 = piOrth Q := by
      rw [pow_succ, pow_two, piOrth_mul_self, one_mul]
    rw [hpi3] at h3
    exact piOrth_ne_one (Q := Q) hpos h3

omit [FiniteDimensional (ZMod 3) V] in
theorem fg_apply_comm_of_simAct [FiniteDimensional (ZMod 3) V] (γ : simGroup Q) {t : OGroup Q} (h : simAct Q γ t = t) (v : V) :
    (γ : V ≃ₗ[ZMod 3] V) ((t : V ≃ₗ[ZMod 3] V) v) =
      (t : V ≃ₗ[ZMod 3] V) ((γ : V ≃ₗ[ZMod 3] V) v) := by
  have h1 := congrArg (fun s : OGroup Q => (s : V ≃ₗ[ZMod 3] V)) h
  simp only [coe_simAct] at h1
  exact congrArg (fun s : V ≃ₗ[ZMod 3] V => s v) (mul_inv_eq_iff_eq_mul.mp h1)

end CFSG.OddStandard.SmallF3.Omega
