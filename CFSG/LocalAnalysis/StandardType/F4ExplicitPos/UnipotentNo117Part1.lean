module

public import CFSG.LocalAnalysis.StandardType.F4ExplicitPos.Sp6Port419ReadyPart21
import CFSG.Mathlib.Data.Int.Init

@[expose] public section

public noncomputable section

namespace CFSG.StandardType.F4ExplicitPos.UnipotentNo117

open CFSG.Blueprint.Chevalley CFSG.LieType CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg.Adjoint

variable {τ : Tag}

variable {R : Type} [CommRing R] {φ : (Fin τ.rank → ℤ) →+ ℤ}

theorem D_raises_w
    (F : RootOperatorFamily τ) (α : Root τ) {k : ℕ} (hk : 1 ≤ k) :
    Raises φ (k * φ α.1) (F.D R α k) := by
  have := Raises.of_mapsLabelWt (φ := φ) (F.mapsLabelWt_D (R := R) α hk)
  rwa [map_nsmul, nsmul_eq_mul] at this

theorem elt_sub_one_w
    (F : RootOperatorFamily τ) (α : Root τ) (c : R) :
    F.elt R α c - 1 = ∑ k ∈ Finset.Ico 1 4, c ^ k • F.D R α k := by
  rw [RootOperatorFamily.elt, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num),
    pow_zero, one_smul, F.D_zero, add_sub_cancel_left]

theorem elt_sub_one_raises_w
    (F : RootOperatorFamily τ) (α : Root τ) (hα : 0 ≤ φ α.1) (c : R) :
    Raises φ (φ α.1) (F.elt R α c - 1) := by
  rw [elt_sub_one_w]
  refine Raises.sum _ fun k hk => Raises.mono
    (Raises.smul (D_raises_w F α (Finset.mem_Ico.1 hk).1) (c ^ k)) ?_
  have : (1 : ℤ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
  nlinarith

theorem elt_neg_sub_one_raises_w
    (F : RootOperatorFamily τ) (α : Root τ) (hα : 0 ≤ φ α.1)
    (c : R) : Raises φ (φ α.1) (F.elt R α (-c) - 1) :=
  elt_sub_one_raises_w F α hα (-c)

theorem D_apply_eq_zero_of_shift_w
    (F : RootOperatorFamily τ) (α : Root τ) {k : ℕ}
    (hk : k ≠ 1) {a b : Label τ} (hab : labelWt τ a = labelWt τ b + α.1) :
    F.D R α k (Finsupp.single b 1) a = 0 := by
  by_contra hne
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [F.D_zero, one_apply_eq_self, Finsupp.single_apply] at hne
    split_ifs at hne with hba
    · subst hba
      have : α.1 = 0 := by simpa using hab
      exact α.2.ne_zero this
    · exact hne rfl
  · have h := F.mapsLabelWt_D (R := R) α hk0 a b hne
    rw [hab] at h
    have h' : (k - 1 : ℤ) • α.1 = 0 := by
      have := congrArg (· - labelWt τ b) h
      simp only [add_sub_cancel_left] at this
      rw [sub_smul, one_smul, natCast_zsmul, ← this, sub_self]
    rcases smul_eq_zero.1 h' with h0 | h0
    · omega
    · exact α.2.ne_zero h0

theorem elt_apply_of_shift_w
    (F : RootOperatorFamily τ) (α : Root τ) (c : R) {a b : Label τ}
    (hab : labelWt τ a = labelWt τ b + α.1) :
    F.elt R α c (Finsupp.single b 1) a = c * F.D R α 1 (Finsupp.single b 1) a := by
  rw [RootOperatorFamily.elt, LinearMap.sum_apply, sum_apply,
    Finset.sum_eq_single 1]
  · rw [pow_one, LinearMap.smul_apply, smul_apply, smul_eq_mul]
  · intro k _ hk
    rw [LinearMap.smul_apply, smul_apply, D_apply_eq_zero_of_shift_w F α hk hab,
      smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by norm_num)) h

theorem eltOr_of_isRoot_w
    (F : RootOperatorFamily τ) {R : Type} [CommRing R]
    {γ : Fin τ.rank → ℤ} (h : IsRoot τ γ) (c : R) :
    RootOperatorFamily'.eltOr F R γ c = F.elt R ⟨γ, h⟩ c := by
  classical
  exact dite_eq_left h

theorem eltOr_of_not_isRoot_w
    (F : RootOperatorFamily τ) {R : Type} [CommRing R]
    {γ : Fin τ.rank → ℤ} (h : ¬IsRoot τ γ) (c : R) :
    RootOperatorFamily'.eltOr F R γ c = 1 := by
  classical
  exact dite_eq_right h

theorem eltOr_sub_one_raises_w
    (F : RootOperatorFamily τ) {γ : Fin τ.rank → ℤ}
    (hγ : 0 ≤ φ γ) (c : R) :
    Raises φ (φ γ) (RootOperatorFamily'.eltOr F R γ c - 1) := by
  by_cases h : IsRoot τ γ
  · rw [eltOr_of_isRoot_w F h]
    exact elt_sub_one_raises_w F ⟨γ, h⟩ hγ c
  · rw [eltOr_of_not_isRoot_w F h, sub_self]
    exact Raises.zero _

theorem prod_sub_one_raises_w
    (F : RootOperatorFamily τ) {s : ℤ} (hs : 0 ≤ s)
    (c : (Fin τ.rank → ℤ) → R) :
    ∀ L : List (Fin τ.rank → ℤ), (∀ γ ∈ L, s ≤ φ γ) →
      Raises φ s ((L.map fun γ => RootOperatorFamily'.eltOr F R γ (c γ)).prod - 1)
  | [], _ => by simpa using Raises.zero (R := R) (τ := τ) (φ := φ) s
  | γ :: L, hL => by
    rw [List.map_cons, List.prod_cons, RootOperatorFamily'.mul_sub_one]
    have h1 := Raises.mono
      (eltOr_sub_one_raises_w F (le_trans hs (hL γ (List.mem_cons_self))) (c γ))
      (hL γ List.mem_cons_self)
    have h2 := prod_sub_one_raises_w F hs c L fun δ hδ => hL δ (List.mem_cons_of_mem _ hδ)
    exact Raises.add (Raises.add h1 h2) (Raises.mono (Raises.mul h1 h2) (by omega))

theorem prod_sub_one_apply_eq_zero_w
    (F : RootOperatorFamily τ) {γ₀ : Fin τ.rank → ℤ}
    (h₀ : IsRoot τ γ₀) (h₀φ : 1 ≤ φ γ₀) (c : (Fin τ.rank → ℤ) → R) {a b : Label τ}
    (hab : labelWt τ a = labelWt τ b + γ₀) :
    ∀ L : List (Fin τ.rank → ℤ), (∀ γ ∈ L, γ ≠ γ₀ ∧ φ γ₀ ≤ φ γ) →
      ((L.map fun γ => RootOperatorFamily'.eltOr F R γ (c γ)).prod - 1)
        (Finsupp.single b 1) a = 0
  | [], _ => by simp
  | γ :: L, hL => by
    have hφab : φ (labelWt τ a) = φ (labelWt τ b) + φ γ₀ := by rw [hab, map_add]
    rw [List.map_cons, List.prod_cons, RootOperatorFamily'.mul_sub_one, LinearMap.add_apply,
      LinearMap.add_apply, add_apply, add_apply,
      prod_sub_one_apply_eq_zero_w F h₀ h₀φ c hab L fun δ hδ => hL δ (List.mem_cons_of_mem _ hδ),
      add_zero]
    obtain ⟨hγne, hγφ⟩ := hL γ List.mem_cons_self
    have h2 := prod_sub_one_raises_w F (by omega : (0 : ℤ) ≤ φ γ₀) c L
      fun δ hδ => (hL δ (List.mem_cons_of_mem _ hδ)).2
    have h1 := Raises.mono (eltOr_sub_one_raises_w F (by omega : 0 ≤ φ γ) (c γ)) hγφ
    rw [Raises.apply_eq_zero (Raises.mul h1 h2) (by omega), add_zero]
    by_cases hγ : IsRoot τ γ
    · rw [eltOr_of_isRoot_w F hγ, elt_sub_one_w, LinearMap.sum_apply,
        sum_apply]
      refine Finset.sum_eq_zero fun k hk => ?_
      obtain ⟨hk1, hk4⟩ := Finset.mem_Ico.1 hk
      rw [LinearMap.smul_apply, smul_apply]
      by_contra hne
      have hD := F.mapsLabelWt_D (R := R) ⟨γ, hγ⟩ hk1 a b (right_ne_zero_of_smul hne)
      rw [hab] at hD
      have hv : γ₀ = k • γ := add_left_cancel hD
      have hφv : φ γ₀ = k * φ γ := by rw [hv, map_nsmul, nsmul_eq_mul]
      have hk1' : k = 1 := by
        have : (k : ℤ) * φ γ ≤ φ γ := by rw [← hφv]; exact hγφ
        have hk : (k : ℤ) ≤ 1 := by nlinarith
        omega
      subst hk1'
      exact hγne (by rw [hv, one_nsmul])
    · rw [eltOr_of_not_isRoot_w F hγ, sub_self, LinearMap.zero_apply,
        zero_apply]

theorem prod_apply_of_shift_w
    (F : RootOperatorFamily τ) {γ₀ : Fin τ.rank → ℤ}
    (h₀ : IsRoot τ γ₀) (h₀φ : 1 ≤ φ γ₀) (c : (Fin τ.rank → ℤ) → R) {a b : Label τ}
    (hab : labelWt τ a = labelWt τ b + γ₀) (L : List (Fin τ.rank → ℤ))
    (hL : ∀ γ ∈ L, γ ≠ γ₀ ∧ φ γ₀ ≤ φ γ) :
    ((γ₀ :: L).map fun γ => RootOperatorFamily'.eltOr F R γ (c γ)).prod
        (Finsupp.single b 1) a =
      c γ₀ * F.D R ⟨γ₀, h₀⟩ 1 (Finsupp.single b 1) a := by
  rw [List.map_cons, List.prod_cons]
  have hXP : ∀ X P : Module.End R (RootModule τ R), X * P = X + (P - 1) + (X - 1) * (P - 1) := by
    intro X P
    simp only [mul_sub, sub_mul, one_mul, mul_one]
    abel
  have hφab : φ (labelWt τ a) = φ (labelWt τ b) + φ γ₀ := by rw [hab, map_add]
  have h2 := prod_sub_one_raises_w F (by omega : (0 : ℤ) ≤ φ γ₀) c L fun δ hδ => (hL δ hδ).2
  have h1 := eltOr_sub_one_raises_w F (by omega : 0 ≤ φ γ₀) (c γ₀)
  rw [hXP, LinearMap.add_apply, LinearMap.add_apply, add_apply, add_apply,
    prod_sub_one_apply_eq_zero_w F h₀ h₀φ c hab L hL,
    Raises.apply_eq_zero (Raises.mul h1 h2) (by omega), add_zero, add_zero,
    eltOr_of_isRoot_w F h₀, elt_apply_of_shift_w F ⟨γ₀, h₀⟩ (c γ₀) hab]

theorem exists_D_one_apply_ne_zero_w
    (F : RootOperatorFamily τ) [Nontrivial R] (α : Root τ) :
    ∃ a b : Label τ, F.D R α 1 (Finsupp.single b 1) a ≠ 0 := by
  by_contra h
  push Not at h
  have hD0 : F.D R α 1 = 0 :=
    Finsupp.lhom_ext' fun b => LinearMap.ext_ring (Finsupp.ext fun a => by simpa using h a b)
  obtain ⟨j, ε, w, hε, hw⟩ := RootOperatorFamily'.exists_D_eq_word F α
  set W := (w.map fun i => weylElt τ R i 1).prod
  have h1 : (W : Module.End R (RootModule τ R)) * xCoeff τ R j 1 *
      ((W⁻¹ : (Module.End R (RootModule τ R))ˣ) : Module.End R (RootModule τ R)) = 0 := by
    have := hw R 1
    rw [hD0, pow_one] at this
    have h2 := congrArg (((ε : ℤ) : R) • ·) this
    simp only [smul_zero, smul_smul, ← Int.cast_mul, show ε * ε = 1 by
      rcases hε with rfl | rfl <;> norm_num, Int.cast_one, one_smul] at h2
    exact h2.symm
  have h3 : xCoeff τ R j 1 = 0 := by
    have := congrArg (fun A => ((W⁻¹ : (Module.End R (RootModule τ R))ˣ) :
      Module.End R (RootModule τ R)) * A * (W : Module.End R (RootModule τ R))) h1
    simpa [mul_assoc] using this
  have h4 := congrArg (fun A : Module.End R (RootModule τ R) =>
    A (rootVec τ R (-Pi.single j 1)) (Sum.inl j)) h3
  simp [xCoeff_one, infE_rootVec_neg_single, hVec] at h4

theorem prod_eltOr_injective_w
    (F : RootOperatorFamily τ) {K : Type} [Field K] :
    ∀ L : List (Fin τ.rank → ℤ), L.Nodup → (∀ γ ∈ L, IsRoot τ γ ∧ 0 < φ γ) →
      L.Pairwise (fun γ δ => φ γ ≤ φ δ) → ∀ c c' : (Fin τ.rank → ℤ) → K,
        (L.map fun γ => RootOperatorFamily'.eltOr F K γ (c γ)).prod =
          (L.map fun γ => RootOperatorFamily'.eltOr F K γ (c' γ)).prod →
          ∀ γ ∈ L, c γ = c' γ
  | [], _, _, _, _, _, _ => by simp
  | γ₀ :: L, hnd, hL, hsort, c, c', heq => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hsort₀, hsort'⟩ := List.pairwise_cons.1 hsort
    obtain ⟨h₀, h₀φ⟩ := hL γ₀ List.mem_cons_self
    have hL' : ∀ γ ∈ L, γ ≠ γ₀ ∧ φ γ₀ ≤ φ γ := fun γ hγ =>
      ⟨fun h => hnot (h ▸ hγ), hsort₀ γ hγ⟩
    obtain ⟨a, b, hab⟩ := exists_D_one_apply_ne_zero_w F (R := K) ⟨γ₀, h₀⟩
    have hshift : labelWt τ a = labelWt τ b + γ₀ := by
      have := F.mapsLabelWt_D (R := K) ⟨γ₀, h₀⟩ le_rfl a b hab
      rwa [one_nsmul] at this
    have hc₀ : c γ₀ = c' γ₀ := by
      have := congrArg (fun A : Module.End K (RootModule τ K) => A (Finsupp.single b 1) a) heq
      rw [prod_apply_of_shift_w F h₀ h₀φ c hshift L hL',
        prod_apply_of_shift_w F h₀ h₀φ c' hshift L hL'] at this
      exact mul_right_cancel₀ hab this
    have heq' : (L.map fun γ => RootOperatorFamily'.eltOr F K γ (c γ)).prod =
        (L.map fun γ => RootOperatorFamily'.eltOr F K γ (c' γ)).prod := by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hc₀] at heq
      have := congrArg (fun A => F.elt K ⟨γ₀, h₀⟩ (-c' γ₀) * A) heq
      simp only [eltOr_of_isRoot_w F h₀, ← mul_assoc, F.elt_neg_mul_elt,
        one_mul] at this
      exact this
    intro γ hγ
    rcases List.mem_cons.1 hγ with rfl | hγ
    · exact hc₀
    · exact prod_eltOr_injective_w F L hnd' (fun δ hδ => hL δ (List.mem_cons_of_mem _ hδ))
        hsort' c c' heq' γ hγ

end CFSG.StandardType.F4ExplicitPos.UnipotentNo117
end

end
