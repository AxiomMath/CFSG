module

public import CFSG.HardMathSupport.Timmesfeld.Torality.FamilyBruhat
public import CFSG.LieType.Chevalley.KernelComponentRoots
public import CFSG.HardMathSupport.Timmesfeld.Torality.FamilyCover
import CFSG.Mathlib.Algebra.Group.Int.Defs

public section

namespace CFSG.StandardType

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.HardMathSupport.Timmesfeld.Torality Matrix
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

private theorem ggKGEa_symmetrizedCartan_eq_smul (τ : Tag) :
    ∃ c : ℚ, 0 < c ∧ CFSG.LieType.RootSystem.symmetrized (isFiniteType_cartan τ) =
      c • τ.symmetrizedCartan.map (Int.cast : ℤ → ℚ) := by
  obtain ⟨c, hc, hd⟩ := LieType.Chevalley.exists_symmetrizer_eq τ
  refine ⟨c, hc, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, LieType.Chevalley.symmetrized_cartan_apply,
    LieType.Chevalley.symmetrizedCartan_apply, hd i, smul_eq_mul]
  push_cast
  ring

private theorem ggKGEa_noG2 {τ : Tag}
    (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4) : NoG2 τ := by
  rcases hτ with rfl | rfl | rfl | rfl <;> (intro i; fin_cases i <;> decide)

private theorem ggKGEa_iform_sq_le {τ : Tag} {β γ : Fin τ.rank → ℤ} :
    iform β γ ^ 2 ≤ iform β β * iform γ γ := by
  by_cases h0 : β = 0
  · subst h0
    simp [iform]
  · have ha : 0 < iform β β := LieType.Steinberg.Adjoint.iform_self_pos h0
    have hx := SeitzReduction.EPilot.iform_self_nonneg (iform β γ • β - iform β β • γ)
    have expand : iform (iform β γ • β - iform β β • γ) (iform β γ • β - iform β β • γ) =
        iform β β * (iform β β * iform γ γ - iform β γ ^ 2) := by
      simp only [LieType.Steinberg.Adjoint.iform_sub_left, LieType.Steinberg.Adjoint.iform_sub_right, LieType.Steinberg.Adjoint.iform_smul_left,
        LieType.Steinberg.Adjoint.iform_smul_right]
      rw [LieType.Steinberg.Adjoint.iform_comm γ β]
      ring
    rw [expand] at hx
    nlinarith

private theorem ggKGEa_iform_self_ge_two {τ : Tag} {x : Fin τ.rank → ℤ} (hx : x ≠ 0) :
    2 ≤ iform x x := by
  have hpos := LieType.Steinberg.Adjoint.iform_self_pos hx
  obtain ⟨c, hc⟩ := LieType.Steinberg.CentralExt.FieldThree.two_dvd_iform_self x
  omega

private theorem ggKGEa_self_ge_two_sq_of_dvd {τ : Tag} {p : ℕ} {δ : Fin τ.rank → ℤ} (hδ : δ ≠ 0)
    (hdvd : ∀ i, (p : ℤ) ∣ δ i) : 2 * (p : ℤ) ^ 2 ≤ iform δ δ := by
  obtain ⟨ε, hε⟩ : ∃ ε, δ = (p : ℤ) • ε := by
    choose ε hε using hdvd
    exact ⟨ε, funext fun i => by rw [hε i, Pi.smul_apply, smul_eq_mul]⟩
  have hεne : ε ≠ 0 := by
    rintro rfl
    exact hδ (by rw [hε, smul_zero])
  have h2 : (2 : ℤ) ≤ iform ε ε := ggKGEa_iform_self_ge_two hεne
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  rw [hε, LieType.Steinberg.Adjoint.iform_smul_left, LieType.Steinberg.Adjoint.iform_smul_right]
  nlinarith [h2, hp0]

private theorem ggKGEa_norm_modEq {τ : Tag} {p : ℕ} {β γ : Fin τ.rank → ℤ} {c : ℤ}
    (h : ∀ i, (p : ℤ) ∣ β i - c * γ i) :
    (p : ℤ) ∣ iform β β - c ^ 2 * iform γ γ := by
  have h' : ∀ i, (p : ℤ) ∣ (β - c • γ) i := by
    intro i
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h i
  choose δ hδ using h'
  have hδeq : β - c • γ = (p : ℤ) • δ := funext fun i => by
    rw [hδ i, Pi.smul_apply, smul_eq_mul]
  have hβ : β = c • γ + (p : ℤ) • δ := by
    rw [← hδeq]
    abel
  exact ⟨2 * c * iform γ δ + p * iform δ δ, by
    rw [hβ]
    simp only [LieType.Steinberg.Adjoint.iform_add_left, LieType.Steinberg.Adjoint.iform_add_right, LieType.Steinberg.Adjoint.iform_smul_left,
      LieType.Steinberg.Adjoint.iform_smul_right]
    rw [LieType.Steinberg.Adjoint.iform_comm δ γ]
    ring⟩

private theorem ggKGEa_inner_modEq {τ : Tag} {p : ℕ} {β γ : Fin τ.rank → ℤ} {c : ℤ}
    (h : ∀ i, (p : ℤ) ∣ β i - c * γ i) :
    (p : ℤ) ∣ iform β γ - c * iform γ γ := by
  have h' : ∀ i, (p : ℤ) ∣ (β - c • γ) i := by
    intro i
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h i
  choose δ hδ using h'
  have hδeq : β - c • γ = (p : ℤ) • δ := funext fun i => by
    rw [hδ i, Pi.smul_apply, smul_eq_mul]
  have hβ : β = c • γ + (p : ℤ) • δ := by
    rw [← hδeq]
    abel
  exact ⟨iform δ γ, by
    rw [hβ]
    simp only [LieType.Steinberg.Adjoint.iform_add_left, LieType.Steinberg.Adjoint.iform_smul_left]
    ring⟩

private theorem ggKGEa_eq_of_dvd_add_smul {p : ℕ} (hp3 : 3 ≤ p)
    {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4)
    {β γ : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hγ : IsRoot τ γ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ i, (p : ℤ) ∣ β i + ε * γ i) :
    β = -ε • γ := by
  by_contra hne
  have hdvd : ∀ i, (p : ℤ) ∣ (β + ε • γ) i := by
    intro i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h i
  have hne0 : β + ε • γ ≠ 0 := by
    intro h0
    exact hne (by
      have : β = -(ε • γ) := eq_neg_of_add_eq_zero_left h0
      simpa [neg_smul] using this)
  have hge := ggKGEa_self_ge_two_sq_of_dvd hne0 hdvd
  have ha := ExcSplitRootGen.iform_self_root_cases hτ hβ
  have hb := ExcSplitRootGen.iform_self_root_cases hτ hγ
  have hexp : iform (β + ε • γ) (β + ε • γ) =
      iform β β + 2 * ε * iform β γ + iform γ γ := by
    rcases hε with rfl | rfl
    · simp only [LieType.Steinberg.Adjoint.iform_add_left, LieType.Steinberg.Adjoint.iform_add_right, LieType.Steinberg.Adjoint.iform_smul_left,
        LieType.Steinberg.Adjoint.iform_smul_right]
      rw [LieType.Steinberg.Adjoint.iform_comm γ β]
      ring
    · simp only [LieType.Steinberg.Adjoint.iform_add_left, LieType.Steinberg.Adjoint.iform_add_right, LieType.Steinberg.Adjoint.iform_smul_left,
        LieType.Steinberg.Adjoint.iform_smul_right]
      rw [LieType.Steinberg.Adjoint.iform_comm γ β]
      ring
  have hexp2 : iform (β - ε • γ) (β - ε • γ) =
      iform β β - 2 * ε * iform β γ + iform γ γ := by
    rcases hε with rfl | rfl
    · simp only [LieType.Steinberg.Adjoint.iform_sub_left, LieType.Steinberg.Adjoint.iform_sub_right, LieType.Steinberg.Adjoint.iform_smul_left,
        LieType.Steinberg.Adjoint.iform_smul_right]
      rw [LieType.Steinberg.Adjoint.iform_comm γ β]
      ring
    · simp only [LieType.Steinberg.Adjoint.iform_sub_left, LieType.Steinberg.Adjoint.iform_sub_right, LieType.Steinberg.Adjoint.iform_smul_left,
        LieType.Steinberg.Adjoint.iform_smul_right]
      rw [LieType.Steinberg.Adjoint.iform_comm γ β]
      ring
  have hle : iform (β + ε • γ) (β + ε • γ) ≤ 16 := by
    have hnn := SeitzReduction.EPilot.iform_self_nonneg (β - ε • γ)
    rw [hexp2] at hnn
    rw [hexp]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> nlinarith
  have hp9 : (9 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    nlinarith
  nlinarith [hge, hle, hp9]

private theorem ggKGEa_eq_of_dvd_sub {p : ℕ} (hp3 : 3 ≤ p)
    {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4)
    {β γ : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hγ : IsRoot τ γ)
    (h : ∀ i, (p : ℤ) ∣ β i - γ i) : β = γ := by
  have h' : ∀ i, (p : ℤ) ∣ β i + (-1 : ℤ) * γ i := by
    intro i
    rw [neg_one_mul]
    exact h i
  have := ggKGEa_eq_of_dvd_add_smul hp3 hτ hβ hγ (Or.inr rfl) h'
  simpa using this

private theorem ggKGEa_eq_neg_of_dvd_add {p : ℕ} (hp3 : 3 ≤ p)
    {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4)
    {β γ : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hγ : IsRoot τ γ)
    (h : ∀ i, (p : ℤ) ∣ β i + γ i) : β = -γ := by
  have h' : ∀ i, (p : ℤ) ∣ β i + (1 : ℤ) * γ i := by
    intro i
    rw [one_mul]
    exact h i
  have := ggKGEa_eq_of_dvd_add_smul hp3 hτ hβ hγ (Or.inl rfl) h'
  simpa using this

private theorem ggKGEa_prime_not_dvd_two {p : ℕ} (hp3 : 3 ≤ p) :
    ¬ (p : ℤ) ∣ (2 : ℤ) := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h'
  omega

private theorem ggKGEa_prime_not_dvd_four {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ (p : ℤ) ∣ (4 : ℤ) := by
  intro h
  have h4 : p ∣ 4 := by exact_mod_cast h
  have h' : p ∣ 2 * 2 := by rwa [show (4 : ℕ) = 2 * 2 from rfl] at h4
  rcases (hp.dvd_mul).1 h' with h2 | h2 <;> have := Nat.le_of_dvd (by norm_num) h2 <;> omega

theorem ggKGExc_root_not_dvd {τ : Tag} {p : ℕ}
    (hp : 2 ≤ p) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) : ¬ ∀ i, (p : ℤ) ∣ α i := by
  intro hdvd
  obtain ⟨δ, hδ⟩ : ∃ δ, α = (p : ℤ) • δ := by
    choose δ hδ using hdvd
    exact ⟨δ, funext fun i => by rw [hδ i, Pi.smul_apply, smul_eq_mul]⟩
  have hp1 : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := IsRoot.eq_one_or_neg_one_of_eq_smul hα hδ
  have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  omega

theorem ggKGExc_root_eq_of_modEq {τ : Tag} (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) {β γ : Fin τ.rank → ℤ} (hβ : IsRoot τ β) (hγ : IsRoot τ γ)
    {c : ℤ} (h : ∀ i, (p : ℤ) ∣ β i - c * γ i) : β = γ ∨ β = -γ := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnorm := ggKGEa_norm_modEq h
  have hinner := ggKGEa_inner_modEq h
  have ha := ExcSplitRootGen.iform_self_root_cases hτ hβ
  have hb := ExcSplitRootGen.iform_self_root_cases hτ hγ
  have hda : iform β β ∣ 2 * iform β γ := LieType.Steinberg.Adjoint.iform_dvd_of_isRoot hβ γ
  have hdb : iform γ γ ∣ 2 * iform β γ := by
    have := LieType.Steinberg.Adjoint.iform_dvd_of_isRoot hγ β
    rwa [LieType.Steinberg.Adjoint.iform_comm γ β] at this
  by_cases hab : iform β β = iform γ γ
  · have hfac : (p : ℤ) ∣ (c - 1) * (c + 1) := by
      have h1 : (p : ℤ) ∣ iform β β * (1 - c ^ 2) := by
        have e : iform β β - c ^ 2 * iform γ γ = iform β β * (1 - c ^ 2) := by
          rw [← hab]; ring
        rwa [e] at hnorm
      have hpa : ¬ (p : ℤ) ∣ iform β β := by
        rcases ha with ha | ha
        · rw [ha]; exact ggKGEa_prime_not_dvd_two hp3
        · rw [ha]; exact ggKGEa_prime_not_dvd_four hp hp3
      have h1' : (p : ℤ) ∣ 1 - c ^ 2 := ((hpp.dvd_mul).1 h1).resolve_left hpa
      have e2 : 1 - c ^ 2 = -((c - 1) * (c + 1)) := by ring
      rwa [e2, dvd_neg] at h1'
    rcases (hpp.dvd_mul).1 hfac with hc1 | hc1
    · left
      apply ggKGEa_eq_of_dvd_sub hp3 hτ hβ hγ
      intro i
      have : (p : ℤ) ∣ β i - c * γ i + (c - 1) * γ i :=
        dvd_add (h i) (dvd_mul_of_dvd_left hc1 (γ i))
      rwa [show β i - c * γ i + (c - 1) * γ i = β i - γ i by ring] at this
    · right
      apply ggKGEa_eq_neg_of_dvd_add hp3 hτ hβ hγ
      intro i
      have : (p : ℤ) ∣ β i - c * γ i + (c + 1) * γ i :=
        dvd_add (h i) (dvd_mul_of_dvd_left hc1 (γ i))
      rwa [show β i - c * γ i + (c + 1) * γ i = β i + γ i by ring] at this
  · exfalso
    have h8 : iform β β * iform γ γ = 8 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
      · exact absurd rfl hab
      · norm_num
      · norm_num
      · exact absurd rfl hab
    have h4 : (4 : ℤ) ∣ 2 * iform β γ := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb] at hab; exact absurd rfl hab
      · rwa [hb] at hdb
      · rwa [ha] at hda
      · rw [ha, hb] at hab; exact absurd rfl hab
    have hs : (p : ℤ) ∣ iform β β * iform γ γ - iform β γ ^ 2 := by
      have h1 : (p : ℤ) ∣ iform γ γ * (iform β β - c ^ 2 * iform γ γ) :=
        dvd_mul_of_dvd_right hnorm (iform γ γ)
      have h2a : (p : ℤ) ∣ c * iform γ γ - iform β γ := by
        simpa [neg_sub] using (dvd_neg.mpr hinner)
      have h2 : (p : ℤ) ∣ (c * iform γ γ - iform β γ) * (c * iform γ γ + iform β γ) :=
        dvd_mul_of_dvd_left h2a _
      have hsum := dvd_add h1 h2
      rwa [show iform γ γ * (iform β β - c ^ 2 * iform γ γ) +
          (c * iform γ γ - iform β γ) * (c * iform γ γ + iform β γ) =
          iform β β * iform γ γ - iform β γ ^ 2 by ring] at hsum
    obtain ⟨k, hk⟩ := h4
    have hsk : iform β γ = 2 * k := by linarith
    have hk2 : k ^ 2 ≤ 2 := by
      have := ggKGEa_iform_sq_le (β := β) (γ := γ)
      rw [h8, hsk] at this
      nlinarith
    have hz : (p : ℤ) ∣ 8 - iform β γ ^ 2 := by
      rw [← h8]; exact hs
    have hz4 : (p : ℤ) ∣ 4 * (2 - k ^ 2) := by
      rw [hsk] at hz
      have e : 8 - (2 * k) ^ 2 = 4 * (2 - k ^ 2) := by ring
      rwa [e] at hz
    have hpk : (p : ℤ) ∣ 2 - k ^ 2 :=
      ((hpp.dvd_mul).1 hz4).resolve_left (ggKGEa_prime_not_dvd_four hp hp3)
    have hge0 : 0 ≤ 2 - k ^ 2 := by nlinarith [hk2]
    have hlt : 2 - k ^ 2 < (p : ℤ) := by
      have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      have : 2 - k ^ 2 ≤ 2 := by nlinarith [sq_nonneg k]
      linarith
    have hz0 : 2 - k ^ 2 = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hge0 hlt hpk
    exact ggKGEa_sq_ne_two k (by linarith)

end CFSG.StandardType
