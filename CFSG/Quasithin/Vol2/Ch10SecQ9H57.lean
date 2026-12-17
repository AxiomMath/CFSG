module

public import CFSG.Quasithin.Vol2.Ch1Faithful
public import CFSG.LocalAnalysis.QuasithinUnique.EscapingLocalAux
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
public import CFSG.Quasithin.Vol2.Ch10SecQ9H53

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecB.SL2Inv

open CFSG.Quasithin
open scoped commutatorElement

variable {Y : Type} [Group Y]

theorem map_le_of_fix {K F : Subgroup Y} [F.Normal] (hKF : K ⊔ F = ⊤) (hKp : ⁅K, K⁆ = K)
    {w : Y} (hwK : ∀ k ∈ K, k * w = w * k)
    (hC : ∀ f ∈ F, w * f = f * w → (∀ k ∈ K, f * k = k * f) ∧
      ∀ f' ∈ F, w * f' = f' * w → f * f' = f' * f)
    (φ : MulAut Y) (hφw : φ w = w) : K.map φ.toMonoidHom ≤ K := by
  have hdec : ∀ k ∈ K, ∃ k₀ ∈ K, ∃ f ∈ F, w * f = f * w ∧ φ k = k₀ * f := by
    intro k hk
    have hmem : φ k ∈ ((K ⊔ F : Subgroup Y) : Set Y) := by
      rw [hKF]
      exact Set.mem_univ _
    rw [Subgroup.mul_normal] at hmem
    obtain ⟨k₀, hk₀, f, hf, hkf⟩ := hmem
    refine ⟨k₀, hk₀, f, hf, ?_, hkf.symm⟩
    have h1 : φ k * w = w * φ k := by
      rw [← hφw, ← map_mul, ← map_mul, hwK k hk]
    have h3 : w * k₀⁻¹ = k₀⁻¹ * w := (Commute.inv_right (hwK k₀ hk₀).symm).eq
    have hfe : f = k₀⁻¹ * φ k := by rw [← hkf, inv_mul_cancel_left]
    rw [hfe]
    calc w * (k₀⁻¹ * φ k) = w * k₀⁻¹ * φ k := (mul_assoc _ _ _).symm
      _ = k₀⁻¹ * (w * φ k) := by rw [h3, mul_assoc]
      _ = k₀⁻¹ * (φ k * w) := by rw [h1]
      _ = k₀⁻¹ * φ k * w := (mul_assoc _ _ _).symm
  have hcomm : ∀ a ∈ K.map φ.toMonoidHom, ∀ b ∈ K.map φ.toMonoidHom, ⁅a, b⁆ ∈ K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨k₁, hk₁, f₁, hf₁, hwf₁, he₁⟩ := hdec x hx
    obtain ⟨k₂, hk₂, f₂, hf₂, hwf₂, he₂⟩ := hdec y hy
    simp only [MulEquiv.coe_toMonoidHom]
    rw [he₁, he₂]
    obtain ⟨hf₁K, hf₁f⟩ := hC f₁ hf₁ hwf₁
    obtain ⟨hf₂K, -⟩ := hC f₂ hf₂ hwf₂
    have c12 : f₁ * k₂ = k₂ * f₁ := hf₁K k₂ hk₂
    have d1 : f₂ * f₁⁻¹ = f₁⁻¹ * f₂ := (Commute.inv_left (hf₁f f₂ hf₂ hwf₂)).eq.symm
    have d2 : f₂ * k₁⁻¹ = k₁⁻¹ * f₂ := (Commute.inv_right (hf₂K k₁ hk₁)).eq
    have e : ⁅k₁ * f₁, k₂ * f₂⁆ = ⁅k₁, k₂⁆ := by
      calc ⁅k₁ * f₁, k₂ * f₂⁆
          = k₁ * (f₁ * k₂) * (f₂ * f₁⁻¹) * k₁⁻¹ * f₂⁻¹ * k₂⁻¹ := by
            rw [commutatorElement_def]
            group
        _ = k₁ * (k₂ * f₁) * (f₁⁻¹ * f₂) * k₁⁻¹ * f₂⁻¹ * k₂⁻¹ := by rw [c12, d1]
        _ = k₁ * k₂ * (f₂ * k₁⁻¹) * f₂⁻¹ * k₂⁻¹ := by group
        _ = k₁ * k₂ * (k₁⁻¹ * f₂) * f₂⁻¹ * k₂⁻¹ := by rw [d2]
        _ = ⁅k₁, k₂⁆ := by
            rw [commutatorElement_def]
            group
    rw [e]
    exact hKp ▸ Subgroup.commutator_mem_commutator hk₁ hk₂
  have hperf : ⁅K.map φ.toMonoidHom, K.map φ.toMonoidHom⁆ = K.map φ.toMonoidHom := by
    rw [← Subgroup.map_commutator, hKp]
  rw [← hperf, Subgroup.commutator_le]
  exact hcomm

theorem fix_of_inf_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (e : Y ⧸ CFSG.oddCore Y ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {R : Subgroup Y}
    (hRF : R ⊓ CFSG.oddCore Y = ⊥) (φ : MulAut Y) (hφR : ∀ r ∈ R, φ r ∈ R) {w : Y}
    (hwR : w ∈ R) (hw2 : w * w = 1) (hw1 : w ≠ 1) : φ w = w := by
  have hRF' : ∀ x ∈ R, x ∈ CFSG.oddCore Y → x = 1 := fun x hxR hxF => by
    have h : x ∈ R ⊓ CFSG.oddCore Y := ⟨hxR, hxF⟩
    rwa [hRF, Subgroup.mem_bot] at h
  have hinv : ∀ x ∈ R, x * x = 1 → x ≠ 1 →
      e (x : Y ⧸ CFSG.oddCore Y) ^ 2 = 1 ∧ e (x : Y ⧸ CFSG.oddCore Y) ≠ 1 := by
    intro x hxR hx2 hx1
    refine ⟨by rw [pow_two, ← map_mul, ← QuotientGroup.mk_mul, hx2, QuotientGroup.mk_one,
      map_one], ?_⟩
    intro h
    have h' : (x : Y ⧸ CFSG.oddCore Y) = 1 := e.injective (h.trans (map_one e).symm)
    exact hx1 (hRF' x hxR ((QuotientGroup.eq_one_iff x).mp h'))
  have hφw2 : φ w * φ w = 1 := by rw [← map_mul, hw2, map_one]
  have hφw1 : φ w ≠ 1 := fun h => hw1 (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨a1, a2⟩ := hinv w hwR hw2 hw1
  obtain ⟨b1, b2⟩ := hinv (φ w) (hφR w hwR) hφw2 hφw1
  have hpi : (w : Y ⧸ CFSG.oddCore Y) = (φ w : Y ⧸ CFSG.oddCore Y) :=
    e.injective (eq_of_sq_eq_one hp2 a1 a2 b1 b2)
  have hmem : w⁻¹ * φ w ∈ CFSG.oddCore Y := QuotientGroup.eq.mp hpi
  have h := hRF' _ (R.mul_mem (R.inv_mem hwR) (hφR w hwR)) hmem
  rw [inv_mul_eq_one] at h
  exact h.symm

end CFSG.Quasithin.Vol2.Ch10.SecB.SL2Inv
