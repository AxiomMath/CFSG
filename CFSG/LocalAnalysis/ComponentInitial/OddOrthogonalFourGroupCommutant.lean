module

public import CFSG.LocalAnalysis.ComponentInitial.OddQuadraticEmptyLayer
public import CFSG.LocalAnalysis.ComponentInitial.LinearOrthogonalCommutant
public import CFSG.LocalAnalysis.ComponentInitial.LinearTraceZero
public import CFSG.LocalAnalysis.ComponentInitial.CommutingBlock
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalAssemblyAllDimensions
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public noncomputable section

namespace CFSG.LocalAnalysis.ComponentInitial

open Module QuadraticMap Subgroup
open TauCeti.QuadraticMap (orthogonalGroup)
open CFSG.ComponentClassification

section Groups

variable {G : Type*} [Group G]

variable [Finite G]

theorem eq_or_eq_of_isComponent_of_commutator_eq_sup {B L₁ L₂ : Subgroup G}
    (hB : CFSG.IsComponent B) (hsup : commutator G = L₁ ⊔ L₂) (hq₁ : CFSG.IsQuasisimple L₁)
    (hq₂ : CFSG.IsQuasisimple L₂) (hn₁ : (L₁.subgroupOf (commutator G)).Normal)
    (hn₂ : (L₂.subgroupOf (commutator G)).Normal) : B = L₁ ∨ B = L₂ := by
  have hL₁ : L₁ ≤ commutator G := by rw [hsup]; exact le_sup_left
  have hL₂ : L₂ ≤ commutator G := by rw [hsup]; exact le_sup_right
  rcases CFSG.LocalCores.distinct_components_commute hB
      (isComponent_of_le_of_normal hq₁ hL₁ hn₁) with h₁ | h₁
  · exact Or.inl h₁
  rcases CFSG.LocalCores.distinct_components_commute hB
      (isComponent_of_le_of_normal hq₂ hL₂ hn₂) with h₂ | h₂
  · exact Or.inr h₂
  refine absurd ?_ (not_le_centralizer_self_of_isQuasisimple
    ((AssemblyBPredicates.isQuasisimple_iff_native B).2 hB.1))
  have h₁' : L₁ ≤ centralizer (B : Set G) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm]
    exact h₁
  have h₂' : L₂ ≤ centralizer (B : Set G) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm]
    exact h₂
  exact (le_commutator_of_isPerfect hB.1.1).trans (hsup ▸ sup_le h₁' h₂')

end Groups

section SpecialLinear

variable {K : Type*} [Field K]

theorem card_le_two_of_le_range {M : Type*} [Group M] (h2 : (2 : K) ≠ 0)
    (φ : Matrix.SpecialLinearGroup (Fin 2) K →* M) (hφ : Function.Injective φ)
    {E : Subgroup M} (hE : E ≤ φ.range) (hsq : ∀ x ∈ E, x ^ 2 = 1) : Nat.card E ≤ 2 := by
  have hsub : (E : Set M) ⊆ {1, φ (-1)} := by
    intro x hx
    obtain ⟨A, rfl⟩ := hE hx
    have hA : A ^ 2 = 1 := hφ (by rw [map_pow, map_one]; exact hsq _ hx)
    rcases specialLinear_two_eq_one_or_neg_one h2 hA with rfl | rfl
    · simp
    · simp
  calc Nat.card E = (E : Set M).ncard := Nat.card_coe_set_eq _
    _ ≤ ({1, φ (-1)} : Set M).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({φ (-1)} : Set M).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

end SpecialLinear

section Commutant

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem natural_commutant_of_le {N B : Subgroup (V ≃ₗ[k] V)} (hNB : N ≤ B)
    (h : (centralizer (N : Set (V ≃ₗ[k] V)) : Set (V ≃ₗ[k] V)) =
        {g | ∃ a : kˣ, ∀ v, g v = (a : k) • v} ∧
      {v : V | ∀ g ∈ N, g v = v} = {0} ∧
      ∀ f : Module.Dual k V, (∀ g ∈ N, ∀ v, f (g v) = f v) → f = 0) :
    (centralizer (B : Set (V ≃ₗ[k] V)) : Set (V ≃ₗ[k] V)) =
        {g | ∃ a : kˣ, ∀ v, g v = (a : k) • v} ∧
      {v : V | ∀ g ∈ B, g v = v} = {0} ∧
      ∀ f : Module.Dual k V, (∀ g ∈ B, ∀ v, f (g v) = f v) → f = 0 := by
  obtain ⟨hc, hfix, hfun⟩ := h
  refine ⟨Set.ext fun g => ⟨fun hg => ?_, ?_⟩, Set.ext fun v => ⟨fun hv => ?_, ?_⟩,
    fun f hf => hfun f fun g hg => hf g (hNB hg)⟩
  · rw [← hc]
    exact Subgroup.centralizer_le hNB hg
  · rintro ⟨a, ha⟩
    refine Subgroup.mem_centralizer_iff.mpr fun h _ => LinearEquiv.ext fun v => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ha, ha, map_smul]
  · rw [← hfix]
    exact fun g hg => hv g (hNB hg)
  · rintro rfl g _
    exact map_zero g

theorem natural_commutant_of_traceZeroConj (hk : ringChar k ≠ 2) {B : Subgroup (V ≃ₗ[k] V)}
    (ψ : V ≃ₗ[k] traceZeroMatrices k)
    (hB : ∀ S : Matrix.SpecialLinearGroup (Fin 2) k, ∃ b ∈ B, ∀ v,
      ψ (b v) = (traceZeroConj k S : traceZeroMatrices k →ₗ[k] traceZeroMatrices k) (ψ v)) :
    (centralizer (B : Set (V ≃ₗ[k] V)) : Set (V ≃ₗ[k] V)) =
        {g | ∃ a : kˣ, ∀ v, g v = (a : k) • v} ∧
      {v : V | ∀ g ∈ B, g v = v} = {0} ∧
      ∀ f : Module.Dual k V, (∀ g ∈ B, ∀ v, f (g v) = f v) → f = 0 := by
  obtain ⟨hc, hfix, hfun⟩ := trace_zero_natural_SL2_commutant k hk
  refine ⟨Set.ext fun g => ⟨fun hg => ?_, ?_⟩, Set.ext fun v => ⟨fun hv => ?_, ?_⟩,
    fun f hf => ?_⟩
  ·
    let A : LinearMap.GeneralLinearGroup k (traceZeroMatrices k) :=
      LinearMap.GeneralLinearGroup.ofLinearEquiv ((ψ.symm.trans g).trans ψ)
    have hA : A ∈ Subgroup.centralizer ((traceZeroConj k).range : Set _) := by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨S, rfl⟩
      obtain ⟨b, hb, hbS⟩ := hB S
      have hgb : ∀ x, b (g x) = g (b x) := fun x =>
        LinearEquiv.congr_fun (Subgroup.mem_centralizer_iff.mp hg b hb) x
      refine Units.ext (LinearMap.ext fun X => ?_)
      change (traceZeroConj k S : traceZeroMatrices k →ₗ[k] traceZeroMatrices k)
          (ψ (g (ψ.symm X))) =
        ψ (g (ψ.symm ((traceZeroConj k S : traceZeroMatrices k →ₗ[k] traceZeroMatrices k) X)))
      have h1 := hbS (g (ψ.symm X))
      have h2 := hbS (ψ.symm X)
      rw [LinearEquiv.apply_symm_apply] at h2
      rw [← h1, ← h2, LinearEquiv.symm_apply_apply, hgb]
    obtain ⟨a, ha⟩ := (hc A).mp hA
    refine ⟨a, fun v => ψ.injective ?_⟩
    have h := LinearMap.congr_fun ha (ψ v)
    change ψ (g (ψ.symm (ψ v))) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h, map_smul]
    rfl
  · rintro ⟨a, ha⟩
    refine Subgroup.mem_centralizer_iff.mpr fun h _ => LinearEquiv.ext fun v => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ha, ha, map_smul]
  ·
    have hψv : ψ v ∈ {X : traceZeroMatrices k | ∀ d ∈ (traceZeroConj k).range,
        (d : traceZeroMatrices k →ₗ[k] traceZeroMatrices k) X = X} := by
      rintro _ ⟨S, rfl⟩
      obtain ⟨b, hb, hbS⟩ := hB S
      rw [← hbS v, hv b hb]
    rw [hfix, Set.mem_singleton_iff] at hψv
    rw [Set.mem_singleton_iff]
    exact (LinearEquiv.map_eq_zero_iff ψ).mp hψv
  · rintro rfl g _
    exact map_zero g
  ·
    have hφ : f ∘ₗ (ψ.symm : traceZeroMatrices k →ₗ[k] V) ∈
        {φ : Module.Dual k (traceZeroMatrices k) | ∀ d ∈ (traceZeroConj k).range,
          φ ∘ₗ (d : traceZeroMatrices k →ₗ[k] traceZeroMatrices k) = φ} := by
      rintro _ ⟨S, rfl⟩
      obtain ⟨b, hb, hbS⟩ := hB S
      refine LinearMap.ext fun X => ?_
      have h := hbS (ψ.symm X)
      rw [LinearEquiv.apply_symm_apply] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [← h, LinearEquiv.symm_apply_apply]
      exact hf b hb _
    rw [hfun, Set.mem_singleton_iff] at hφ
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hφ (ψ v)
    simpa using h

end Commutant

section Orthogonal

variable {k : Type*} [Field k] [Finite k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem odd_orthogonal_component_with_four_group_natural_commutant (hk : ringChar k ≠ 2)
    (Q : QuadraticForm k V) (hQ : (polarBilin Q).Nondegenerate) {B₀ : Subgroup (V ≃ₗ[k] V)}
    (hB₀ : CFSG.Assembly.IsComponentOf B₀ (orthogonalGroup Q))
    (hE : ∃ E : Subgroup (V ≃ₗ[k] V), E ≤ B₀ ∧ CFSG.Assembly.IsElemAbelian 2 E ∧
      Nat.card E = 4) :
    3 ≤ finrank k V ∧
      (centralizer (B₀ : Set (V ≃ₗ[k] V)) : Set (V ≃ₗ[k] V)) =
        {g | ∃ a : kˣ, ∀ v, g v = (a : k) • v} ∧
      {v : V | ∀ g ∈ B₀, g v = v} = {0} ∧
      ∀ f : Module.Dual k V, (∀ g ∈ B₀, ∀ v, f (g v) = f v) → f = 0 := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have hodd : Odd (Nat.card k) := by
    have : Fintype k := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, Nat.odd_iff]
    exact FiniteField.odd_card_of_char_ne_two hk
  have hK2 : Nat.card k ≠ 2 := fun h => by rw [h] at hodd; exact absurd hodd (by decide)
  set O := orthogonalGroup Q with hO
  have : Finite V := Module.finite_of_finite k
  have : Finite O := Finite.of_injective (fun g : O => fun x : V => g.val x)
    fun g h hgh => Subtype.ext (LinearEquiv.ext (congrFun hgh))
  set B := B₀.subgroupOf O with hBdef
  have hB : CFSG.IsComponent B := (isComponentOf_iff_isComponent_subgroupOf hB₀.1).1 hB₀
  have hB₀eq : B.map O.subtype = B₀ := Subgroup.map_subgroupOf_eq_of_le hB₀.1
  have hns : ¬ Group.IsSolvable O := fun h => by
    have := h
    exact GH74.Uniqueness.SU.SU0.not_isComponent_of_isSolvable B hB
  have hcov := orthogonal_low_dimensional_fixed_derived_component_coverage Q hQ
  have h3 : 3 ≤ finrank k V := by
    by_contra h
    exact hns ((CatalogueBOrthogonalAssembly.odd_orthogonal_all_dimensional_isometry_p_components
      hodd Q hQ).2 (by omega)).1
  refine ⟨h3, ?_⟩
  rcases h3.lt_or_eq with h4 | h3
  ·
    have hBc : B = commutator O := by
      by_cases hT : ∃ T : Submodule k V, finrank k T = 3 ∧ ∀ x ∈ T, Q x = 0
      · obtain ⟨T, hTdim, hTQ⟩ := hT
        exact SeitzReduction.LinearPilot.eq_commutator_of_isComponent_of_isQuasisimple hB
          (CatalogueBOrthogonal.derived_quasisimple Q h2 hQ hTdim.ge hTQ)
      have h6 := (finite_odd_quadratic_low_Witt_dimension_bound hodd Q hQ).2.2 hT
      rcases (show finrank k V = 4 ∨ finrank k V = 5 ∨ finrank k V = 6 by omega) with
        hd | hd | hd
      · by_cases hS : ∃ S : Submodule k V, finrank k S = 2 ∧ ∀ x ∈ S, Q x = 0
        ·
          exfalso
          obtain ⟨S, hSdim, hSQ⟩ := hS
          have hK3 : Nat.card k ≠ 3 := fun hK => hns
            (CatalogueBOrthogonalFourSplitComponents.orthogonal_four_split_three_solvable hK Q
              hQ hd S hSdim hSQ)
          obtain ⟨-, e, -, -, hsup, hq₁, hq₂, hn₁, hn₂, -⟩ :=
            (hcov (Or.inl ⟨hodd, Or.inr (Or.inl hd)⟩)).2.2.2.1 hd ⟨S, hSdim, hSQ⟩ hK2 hK3
          obtain ⟨E, hEB, hEab, hEcard⟩ := hE
          have key : ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →*
              CatalogueBOrthogonalFourSplit.DeterminantIsometries k, Function.Injective φ →
              B = φ.range.map e.symm.toMonoidHom → False := by
            intro φ hφ hBφ
            let ψ := O.subtype.comp (e.symm.toMonoidHom.comp φ)
            have hψ : Function.Injective ψ :=
              O.subtype_injective.comp (e.symm.injective.comp hφ)
            have hle : E ≤ ψ.range := by
              refine hEB.trans ?_
              rw [← hB₀eq, hBφ]
              rintro _ ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
              exact ⟨A, rfl⟩
            have hc := card_le_two_of_le_range h2 ψ hψ hle fun x hx => hEab.2 x hx
            omega
          rcases eq_or_eq_of_isComponent_of_commutator_eq_sup hB hsup hq₁ hq₂ hn₁ hn₂ with h | h
          · exact key _ specialRho_inl_injective h
          · exact key _ specialRho_inr_injective h
        · obtain ⟨-, -, -, -, -, -, -, -, hq⟩ :=
            (hcov (Or.inl ⟨hodd, Or.inr (Or.inl hd)⟩)).2.2.2.2.1 hodd hd hS
          exact SeitzReduction.LinearPilot.eq_commutator_of_isComponent_of_isQuasisimple hB hq
      · obtain ⟨-, -, -, -, -, -, hq⟩ :=
          (hcov (Or.inl ⟨hodd, Or.inr (Or.inr hd)⟩)).2.2.2.2.2.1 hodd hd
        exact SeitzReduction.LinearPilot.eq_commutator_of_isComponent_of_isQuasisimple hB hq
      · obtain ⟨-, -, -, -, -, -, -, -, hq⟩ :=
          (hcov (Or.inr (Or.inl ⟨hodd, hd, hT⟩))).2.2.2.2.2.2 hodd hd hT
        exact SeitzReduction.LinearPilot.eq_commutator_of_isComponent_of_isQuasisimple hB hq
    have hD : ⁅⁅O, O⁆, ⁅O, O⁆⁆ ≤ B₀ := by
      rw [← hB₀eq, hBc, Subgroup.map_subtype_commutator]
      exact Subgroup.commutator_le_self _
    exact natural_commutant_of_le hD
      (odd_orthogonal_second_derived_natural_commutant hk (by omega) Q hQ)
  ·
    have hd : finrank k V = 3 := h3.symm
    have hK3 : Nat.card k ≠ 3 := fun hK => hns (CatalogueBOrthogonal.orthogonal_three_solvable hK Q hQ hd)
    obtain ⟨-, ψ, e, -, he, hc, hq⟩ := (hcov (Or.inl ⟨hodd, Or.inl hd⟩)).2.2.1 hodd hd hK3
    have hBc : B = commutator O := SeitzReduction.LinearPilot.eq_commutator_of_isComponent_of_isQuasisimple hB hq
    refine natural_commutant_of_traceZeroConj hk ψ fun S => ?_
    let y := CatalogueBOrthogonal.traceZeroOrthogonalAction (Matrix.SpecialLinearGroup.toGL S)
    refine ⟨O.subtype (e.symm y), ?_, fun v => ?_⟩
    · rw [← hB₀eq, hBc, hc]
      exact Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ ⟨S, rfl⟩)
    · have h := he (e.symm y) (ψ v)
      rw [MulEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
      change ψ ((e.symm y).val v) = _
      rw [← h]
      rfl

end Orthogonal

end CFSG.LocalAnalysis.ComponentInitial
