module

public import CFSG.HardMathSupport.Dickson.Sec6.I923Fam.TriD4Aux.G2Class
import CFSG.Mathlib.Algebra.Divisibility.Finite
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I2023

open CFSG.LieType.Chevalley (graphFixedRootGroup fieldActor fieldActor_one fieldActor_mul
  ringEquiv_cube_apply_eq)
open CFSG.Blueprint.Chevalley (TwistTag)


theorem sfm4_fieldActor_pow {K : Type} [Field K] [Finite K] (σ δ : K ≃+* K) (n : ℕ) :
    fieldActor (t := TwistTag.D4) σ (δ ^ n) = fieldActor (t := TwistTag.D4) σ δ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, fieldActor_one]
  | succ n ih =>
    rw [pow_succ δ n, fieldActor_mul, ih, pow_succ (fieldActor (t := TwistTag.D4) σ δ) n]

theorem sfm4_fixSubgroup_sq {X : Type} [Group X] (α : MulAut X) (h : α ^ 3 = 1) :
    CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup (α ^ 2) =
      CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup α := by
  ext x
  have h3 : ∀ y, α (α (α y)) = y := fun y => by
    have := congrArg (fun γ : MulAut X => γ y) h
    simpa [pow_succ, MulAut.mul_apply] using this
  show (α ^ 2) x = x ↔ α x = x
  rw [sq, MulAut.mul_apply]
  constructor
  · intro h2
    have := congrArg α h2
    rw [h3 x] at this
    exact this.symm
  · intro h1
    rw [h1, h1]

theorem sfm4_normal_form {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (2 ^ f)) :
    (∀ α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom),
      ∃ (g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom) (δ : K ≃+* K),
        α = MulAut.conj g * fieldActor (t := TwistTag.D4) σ δ) ∧
    (∃ Θ : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) →* (K ≃+* K),
      ∀ (α : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom))
        (g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom) (δ : K ≃+* K),
        α = MulAut.conj g * fieldActor (t := TwistTag.D4) σ δ → Θ α = δ) ∧
    IsCyclic (K ≃+* K) := by
  obtain ⟨-, hu, ⟨Θ, hΘ, -⟩, hcyc, -⟩ :=
    CFSG.LieType.Chevalley.even_triality_exact_automorphism_normal_form hf K hK σ hσ
  exact ⟨fun α => by
      obtain ⟨⟨g, δ⟩, h⟩ := (hu α).exists
      exact ⟨g, δ, h⟩, ⟨Θ, hΘ⟩, hcyc⟩

theorem sfm4_twist {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (2 ^ f))
    (β : MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)) (hβ3 : β ^ 3 = 1)
    (hβi : β ∉ (MulAut.conj : graphFixedRootGroup TwistTag.D4 K σ.toRingHom →*
      MulAut (graphFixedRootGroup TwistTag.D4 K σ.toRingHom)).range) :
    ∃ (g : graphFixedRootGroup TwistTag.D4 K σ.toRingHom) (δ : K ≃+* K),
      (δ = σ ∨ δ = σ ^ 2) ∧ MulAut.conj g * β = fieldActor (t := TwistTag.D4) σ δ := by
  obtain ⟨hdec, ⟨Θ, hΘ⟩, hcyc⟩ := sfm4_normal_form hf K hK σ hσ
  have := hcyc
  have : Finite (K ≃+* K) :=
    Finite.of_injective (fun e : K ≃+* K => (e : K → K)) (fun a b h => RingEquiv.ext fun x => congrFun h x)
  obtain ⟨g₀, δ₀, hβ⟩ := hdec β
  have h3 : δ₀ ^ 3 = 1 := by
    rw [← hΘ β g₀ δ₀ hβ, ← map_pow, hβ3, map_one]
  have hδ1 : δ₀ ≠ 1 := by
    intro h
    apply hβi
    exact MonoidHom.mem_range.2 ⟨g₀, by rw [hβ, h, fieldActor_one, mul_one]⟩
  rcases sfm4_cube_roots_cyclic (sfm4_cube_eq_one hK hσ) (sfm4_frob_ne_one Nat.prime_two hf hK hσ) h3 with
    h | h | h
  · exact absurd h hδ1
  · exact ⟨g₀⁻¹, δ₀, Or.inl h, by rw [hβ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
  · exact ⟨g₀⁻¹, δ₀, Or.inr h, by rw [hβ, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩

theorem sfm4_card_fix {f : ℕ} (hf : 1 ≤ f) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ f) ^ 3) (σ : K ≃+* K) (hσ : ∀ c, σ c = c ^ (2 ^ f))
    {δ : K ≃+* K} (hδ : δ = σ ∨ δ = σ ^ 2) :
    Nat.card ↥(CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
      (fieldActor (t := TwistTag.D4) σ δ)) =
      (2 ^ f) ^ 6 * (((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1)) := by
  have hc := CFSG.HardMathSupport.Dickson.Sec6.I923.TriD4Aux.card_fixSubgroup_fieldActor
    Nat.prime_two hf hK σ hσ
  rcases hδ with rfl | rfl
  · rw [hc]
    simp only [CFSG.ComponentClassification.CatLeaf.lieOrderNumerator, mul_assoc]
  · have h3 : fieldActor (t := TwistTag.D4) σ σ ^ 3 = 1 := by
      rw [← sfm4_fieldActor_pow, sfm4_cube_eq_one hK hσ, fieldActor_one]
    rw [sfm4_fieldActor_pow σ σ 2, sfm4_fixSubgroup_sq _ h3, hc]
    simp only [CFSG.ComponentClassification.CatLeaf.lieOrderNumerator, mul_assoc]

theorem sfm4_factorization_two {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ n) ^ 6 * (((2 ^ n) ^ 6 - 1) * ((2 ^ n) ^ 2 - 1))).factorization 2 = 6 * n := by
  have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h2a : 2 ∣ (2 ^ n) ^ 6 := dvd_trans h2n (dvd_pow_self _ (by norm_num))
  have h2b : 2 ∣ (2 ^ n) ^ 2 := dvd_trans h2n (dvd_pow_self _ (by norm_num))
  have ha1 : 0 < (2 ^ n) ^ 6 := by positivity
  have hb1 : 0 < (2 ^ n) ^ 2 := by positivity
  have hodd1 : Odd ((2 ^ n) ^ 6 - 1) := Nat.odd_iff.2 (by omega)
  have hodd2 : Odd ((2 ^ n) ^ 2 - 1) := Nat.odd_iff.2 (by omega)
  have hodd : Odd (((2 ^ n) ^ 6 - 1) * ((2 ^ n) ^ 2 - 1)) := hodd1.mul hodd2
  have hne : ((2 ^ n) ^ 6 - 1) * ((2 ^ n) ^ 2 - 1) ≠ 0 := hodd.pos.ne'
  have hnd : ¬ 2 ∣ ((2 ^ n) ^ 6 - 1) * ((2 ^ n) ^ 2 - 1) := by
    intro h
    have := Nat.odd_iff.1 hodd
    omega
  rw [Nat.factorization_mul (by positivity) hne, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero, ← pow_mul,
    Nat.Prime.factorization_pow Nat.prime_two]
  simp [mul_comm]

end CFSG.LocalAnalysis.GLTheoremA.I2023

end
