module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSInputs

public section

namespace CFSG.StandardType.ZS

variable {p : ℕ} {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

theorem diagMap_mul (b : Module.Basis (Fin n) (ZMod p) U) (d d' : Fin n → (ZMod p)ˣ) :
    diagMap p b d * diagMap p b d' = diagMap p b (d * d') := by
  refine b.ext' fun k => ?_
  rw [mul_apply_eq_comp, wMon_diagMap_apply, map_smul, wMon_diagMap_apply,
    wMon_diagMap_apply, Pi.mul_apply, Units.val_mul, mul_comm (d k : ZMod p) (d' k), smul_smul]

theorem diagMap_one (b : Module.Basis (Fin n) (ZMod p) U) : diagMap p b 1 = 1 := by
  refine b.ext' fun k => ?_
  rw [wMon_diagMap_apply]
  simp

theorem permMap_mul (b : Module.Basis (Fin n) (ZMod p) U) (σ τ : Equiv.Perm (Fin n)) :
    permMap p b σ * permMap p b τ = permMap p b (σ * τ) := by
  refine b.ext' fun k => ?_
  rw [mul_apply_eq_comp, HdRo7C.hdRo7CGenAux_permMap_apply, HdRo7C.hdRo7CGenAux_permMap_apply, HdRo7C.hdRo7CGenAux_permMap_apply]
  rfl

theorem permMap_mul_diagMap_mul_inv (b : Module.Basis (Fin n) (ZMod p) U)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → (ZMod p)ˣ) :
    permMap p b σ * diagMap p b d * (permMap p b σ)⁻¹ = diagMap p b (d ∘ σ.symm) := by
  have h : permMap p b σ * diagMap p b d = diagMap p b (d ∘ σ.symm) * permMap p b σ := by
    refine b.ext' fun k => ?_
    simp only [mul_apply_eq_comp, wMon_diagMap_apply, map_smul, HdRo7C.hdRo7CGenAux_permMap_apply,
      Function.comp_apply, Equiv.symm_apply_apply]
  calc permMap p b σ * diagMap p b d * (permMap p b σ)⁻¹
      = (diagMap p b (d ∘ σ.symm) * permMap p b σ) * (permMap p b σ)⁻¹ := by rw [h]
    _ = diagMap p b (d ∘ σ.symm) * (permMap p b σ * (permMap p b σ)⁻¹) := by rw [mul_assoc]
    _ = diagMap p b (d ∘ σ.symm) := by rw [mul_inv_cancel, mul_one]

theorem eq_diagMap_mul_permMap (b : Module.Basis (Fin n) (ZMod p) U) {g : U ≃ₗ[ZMod p] U}
    (σ : Equiv.Perm (Fin n)) (c : Fin n → (ZMod p)ˣ)
    (hg : ∀ i, g (b i) = (c i : ZMod p) • b (σ i)) :
    g = diagMap p b (c ∘ σ.symm) * permMap p b σ := by
  refine b.ext' fun i => ?_
  simp only [hg i, mul_apply_eq_comp, HdRo7C.hdRo7CGenAux_permMap_apply, wMon_diagMap_apply,
    Function.comp_apply, Equiv.symm_apply_apply]

theorem pairUnit_mul (i j : Fin n) (c c' : (ZMod p)ˣ) :
    pairUnit p i j (c * c') = pairUnit p i j c * pairUnit p i j c' := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [pairUnit]
  · by_cases hkj : k = j
    · subst hkj; simp [pairUnit, hki, mul_comm]
    · simp [pairUnit, hki, hkj]

theorem pairUnit_one (i j : Fin n) : pairUnit p i j 1 = 1 := by
  funext k
  by_cases hki : k = i
  · simp [pairUnit, hki]
  · by_cases hkj : k = j
    · simp [pairUnit, hkj]
    · simp [pairUnit, hki, hkj]

end CFSG.StandardType.ZS

end

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem zsmd_diagMap_pow (f : Module.Basis (Fin n) (ZMod p) U)
    (d : Fin n → (ZMod p)ˣ) (m : ℕ) :
    (diagMap p f d) ^ m = diagMap p f (d ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, diagMap_one]
  | succ m ih => rw [pow_succ, ih, diagMap_mul, pow_succ]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem diagMap_sign_mul_self (b : Module.Basis (Fin n) (ZMod p) U) (i : Fin n) :
    diagMap p b (fun j => if j = i then (-1 : (ZMod p)ˣ) else 1) *
      diagMap p b (fun j => if j = i then (-1 : (ZMod p)ˣ) else 1) = 1 := by
  rw [diagMap_mul]
  have h : (fun j => if j = i then (-1 : (ZMod p)ˣ) else 1) *
      (fun j => if j = i then (-1 : (ZMod p)ˣ) else 1) = 1 := by
    funext j
    by_cases hji : j = i <;> simp [Pi.mul_apply, hji]
  rw [h, diagMap_one]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem diagMap_mul_permMap_eq (f : Module.Basis (Fin n) (ZMod p) U)
    {d d' : Fin n → (ZMod p)ˣ} {σ σ' : Equiv.Perm (Fin n)}
    (h : diagMap p f d * permMap p f σ = diagMap p f d' * permMap p f σ') :
    d = d' ∧ σ = σ' := by
  have happ : ∀ i : Fin n,
      (d (σ i) : ZMod p) • f (σ i) = (d' (σ' i) : ZMod p) • f (σ' i) := by
    intro i
    have h' := congrArg (fun g : U ≃ₗ[ZMod p] U => g (f i)) h
    simpa only [mul_apply_eq_comp, HdRo7C.hdRo7CGenAux_permMap_apply, wMon_diagMap_apply] using h'
  have hσd : ∀ i : Fin n, σ i = σ' i ∧ d (σ i) = d' (σ' i) := by
    intro i
    have hrepr : (Finsupp.single (σ i) (↑(d (σ i))) : Fin n →₀ ZMod p) =
        Finsupp.single (σ' i) (↑(d' (σ' i))) := by
      have h' := congrArg f.repr (happ i)
      simpa [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul] using h'
    rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hrepr with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, Units.ext h2⟩
    · exact absurd h1 (Units.ne_zero (d (σ i)))
  have hσfun : ∀ i : Fin n, σ i = σ' i := fun i => (hσd i).1
  have hσ : σ = σ' := Equiv.ext hσfun
  have hd : d = d' := by
    funext k
    obtain ⟨i, rfl⟩ := σ.surjective k
    have h1 := (hσd i).2
    rw [← hσfun i] at h1
    exact h1
  exact ⟨hd, hσ⟩

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem twist_apply_basis_of_ne (b : Module.Basis (Fin n) (ZMod p) U) {a₁ a₂ k : Fin n}
    (h₁ : k ≠ a₁) (h₂ : k ≠ a₂) (ζ : (ZMod p)ˣ) :
    (diagMap p b (pairUnit p a₁ a₂ ζ) * permMap p b (Equiv.swap a₁ a₂)) (b k) = b k := by
  rw [mul_apply_eq_comp, HdRo7C.hdRo7CGenAux_permMap_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂,
    wMon_diagMap_apply]
  have h : pairUnit p a₁ a₂ ζ k = 1 := by simp only [pairUnit, h₁, h₂, ite_false]
  rw [h, Units.val_one, one_smul]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem zsmd_perm_pow_three (f : Module.Basis (Fin n) (ZMod p) U)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ^ 3 = 1) (d : Fin n → (ZMod p)ˣ) :
    (diagMap p f d * permMap p f τ) ^ 3 =
      diagMap p f (fun l => d l * d (τ l) * d (τ (τ l))) := by
  refine f.ext' fun l => ?_
  have hτl : τ (τ (τ l)) = l := by
    have := congrFun (congrArg (fun e : Equiv.Perm (Fin n) => (e : Fin n → Fin n)) hτ) l
    simpa [pow_three, Equiv.Perm.mul_apply] using this
  rw [pow_three]
  simp only [mul_apply_eq_comp, wMon_diagMap_apply, HdRo7C.hdRo7CGenAux_permMap_apply, map_smul, smul_smul]
  rw [hτl]
  congr 1
  simp only [Units.val_mul]
  ring

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem zsPermMapConjPairUnit (b : Module.Basis (Fin n) (ZMod p) U)
    {i₀ i₁ i j : Fin n} (τ : Equiv.Perm (Fin n)) (hτ₀ : τ i₀ = i) (hτ₁ : τ i₁ = j)
    (c : (ZMod p)ˣ) :
    permMap p b τ * diagMap p b (pairUnit p i₀ i₁ c) * (permMap p b τ)⁻¹ =
      diagMap p b (pairUnit p i j c) := by
  rw [permMap_mul_diagMap_mul_inv]
  congr 1
  funext k
  simp only [Function.comp_apply, pairUnit, Equiv.symm_apply_eq, hτ₀, hτ₁]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem zsmd_diagMap_pow_eq_one (f : Module.Basis (Fin n) (ZMod p) U)
    (d : Fin n → (ZMod p)ˣ) (m : ℕ) (hd : ∀ k, (d k) ^ m = 1) :
    (diagMap p f d) ^ m = 1 := by
  rw [zsmd_diagMap_pow]
  have : d ^ m = 1 := by funext k; exact hd k
  rw [this, diagMap_one]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] {n : ℕ}

public theorem zsmd_sign_sign_pow_two (f : Module.Basis (Fin n) (ZMod p) U) (k l : Fin n) :
    (diagMap p f (fun j => if j = k then (-1 : (ZMod p)ˣ) else 1) *
      diagMap p f (fun j => if j = l then (-1 : (ZMod p)ˣ) else 1)) ^ 2 = 1 := by
  rw [diagMap_mul]
  apply zsmd_diagMap_pow_eq_one
  intro m
  rw [Pi.mul_apply, mul_pow]
  by_cases hmk : m = k <;> by_cases hml : m = l <;>
    simp [hmk, hml]

end CFSG.StandardType.ZS
