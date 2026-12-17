module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Frame
public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Step3
public import CFSG.LieType.Chevalley.GraphFixedF4GroupDescent
public import CFSG.RankThree.PartOne.KE.A2Shape
import CFSG.Shared.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Coordinates
import CFSG.Shared.Mathlib.LinearAlgebra.Dual.Lemmas

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

set_option linter.unusedSectionVars false


variable {τ : Tag} {K L : Type} [Field K] [Field L]

theorem coord_frob (Fr : L →+* L) {q : ModGL τ L} (hq : q ∈ Qθ τ L) :
    Units.map (entrywiseHom Fr) q ∈ Qθ τ L ∧
      heisCoord τ L (Units.map (entrywiseHom Fr) q) = fun β => Fr (heisCoord τ L q β) := by
  have e : Units.map (entrywiseHom Fr) q = baseChangeGL Fr q := Units.ext rfl
  rw [e]
  exact coord_baseChange Fr hq

theorem scalarTorus_conj_Qθ (c : Kˣ) {q : ModGL τ K} (hq : q ∈ Qθ τ K) :
    rootTorusSL2 τ K (highRoot τ) c * q * (rootTorusSL2 τ K (highRoot τ) c)⁻¹ ∈ Qθ τ K ∧
      heisCoord τ K (rootTorusSL2 τ K (highRoot τ) c * q * (rootTorusSL2 τ K (highRoot τ) c)⁻¹) =
        (c : K) • heisCoord τ K q := by
  set h := rootTorusSL2 τ K (highRoot τ) c
  refine IrredF4Aux.Aux5.Qθ_ind (P := fun x => h * x * h⁻¹ ∈ Qθ τ K ∧
      heisCoord τ K (h * x * h⁻¹) = (c : K) • heisCoord τ K x) ?_ ?_ ?_ ?_ ?_ q hq
  · rw [mul_one, mul_inv_cancel, heisCoord_one, smul_zero]
    exact ⟨one_mem _, rfl⟩
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, ?_⟩
    rw [e, (heisCoord_spec τ K).mul _ hxQ _ hyQ, (heisCoord_spec τ K).mul _ hx _ hy, hxc, hyc,
      smul_add]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, hxc, smul_neg]
  · intro β hβ t
    have hconj := ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ) (CoordAux.mem_Deg1.1 hβ).1
      c t
    rw [ScalarTorusAux.exponent_of_Deg1 hβ, zpow_one] at hconj
    rw [hconj]
    refine ⟨pinnedX_mem_Qθ_of_Deg1 hβ _, ?_⟩
    rw [(heisCoord_spec τ K).pinnedX_deg1 β hβ, (heisCoord_spec τ K).pinnedX_deg1 β hβ]
    ext γ
    by_cases hγ : γ = β
    · subst hγ
      simp
    · simp [hγ]
  · intro t
    rw [ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ) (isRoot_highRoot τ) c t]
    refine ⟨IrredF4Aux.Aux5.Xθ_mem _, ?_⟩
    rw [(heisCoord_spec τ K).pinnedX_highRoot, (heisCoord_spec τ K).pinnedX_highRoot, smul_zero]

theorem levi_conj_pinnedX_Deg1 {l : ModGL τ L} (hl : l ∈ Lθ τ L) {β : Fin τ.rank → ℤ}
    (hβ : β ∈ Deg1 τ) (z : L) :
    l * pinnedX τ L β z * l⁻¹ ∈ Qθ τ L ∧
      heisCoord τ L (l * pinnedX τ L β z * l⁻¹) =
        z • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
  have hQ1 : l * pinnedX τ L β 1 * l⁻¹ ∈ Qθ τ L :=
    Lθ_conj_mem_Qθ hl (pinnedX_mem_Qθ_of_Deg1 hβ 1)
  by_cases hz : z = 0
  · subst hz
    rw [pinnedX_zero, mul_one, mul_inv_cancel, heisCoord_one, zero_smul]
    exact ⟨one_mem _, rfl⟩
  · set h := rootTorusSL2 τ L (highRoot τ) (Units.mk0 z hz)
    have hconj := ScalarTorusAux.torus_conj_pinnedX (isRoot_highRoot τ)
      (CoordAux.mem_Deg1.1 hβ).1 (Units.mk0 z hz) 1
    rw [ScalarTorusAux.exponent_of_Deg1 hβ, zpow_one, Units.val_mk0, mul_one] at hconj
    have hc : l * h = h * l := IrE8.HeisActAux.comm_torus hl _
    have e : l * pinnedX τ L β z * l⁻¹ = h * (l * pinnedX τ L β 1 * l⁻¹) * h⁻¹ := by
      rw [← hconj]
      calc l * (h * pinnedX τ L β 1 * h⁻¹) * l⁻¹
          = (l * h) * pinnedX τ L β 1 * (l * h)⁻¹ := by group
        _ = (h * l) * pinnedX τ L β 1 * (h * l)⁻¹ := by rw [hc]
        _ = h * (l * pinnedX τ L β 1 * l⁻¹) * h⁻¹ := by group
    obtain ⟨hs1, hs2⟩ := scalarTorus_conj_Qθ (Units.mk0 z hz) hQ1
    rw [e]
    exact ⟨hs1, by rw [hs2, Units.val_mk0]⟩

theorem levi_action {l : ModGL τ L} (hl : l ∈ Lθ τ L) :
    ∃ f : ((Fin τ.rank → ℤ) → L) →ₗ[L] ((Fin τ.rank → ℤ) → L), ∀ q ∈ Qθ τ L,
      l * q * l⁻¹ ∈ Qθ τ L ∧ heisCoord τ L (l * q * l⁻¹) = f (heisCoord τ L q) := by
  classical
  let F : ((Fin τ.rank → ℤ) → L) →ₗ[L] ((Fin τ.rank → ℤ) → L) :=
    ∑ β ∈ rootFinset τ, (LinearMap.proj β : ((Fin τ.rank → ℤ) → L) →ₗ[L] L).smulRight
      (heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹))
  have hF : ∀ v : (Fin τ.rank → ℤ) → L, F v =
      ∑ β ∈ rootFinset τ, v β • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
    intro v
    simp [F, LinearMap.sum_apply]
  have hFsingle : ∀ β ∈ Deg1 τ, ∀ z : L, F (Pi.single β z) =
      z • heisCoord τ L (l * pinnedX τ L β 1 * l⁻¹) := by
    intro β hβ z
    rw [hF, Finset.sum_eq_single β]
    · rw [Pi.single_eq_same]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, zero_smul]
    · intro h
      exact absurd (mem_rootFinset.2 (CoordAux.mem_Deg1.1 hβ).1) h
  refine ⟨F, IrredF4Aux.Aux5.Qθ_ind (P := fun q => l * q * l⁻¹ ∈ Qθ τ L ∧
      heisCoord τ L (l * q * l⁻¹) = F (heisCoord τ L q)) ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨by rw [mul_one, mul_inv_cancel]; exact one_mem _, ?_⟩
    rw [mul_one, mul_inv_cancel, heisCoord_one, map_zero]
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : l * (x * y) * l⁻¹ = (l * x * l⁻¹) * (l * y * l⁻¹) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, ?_⟩
    rw [e, (heisCoord_spec τ L).mul _ hxQ _ hyQ, (heisCoord_spec τ L).mul _ hx _ hy, hxc, hyc,
      map_add]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : l * x⁻¹ * l⁻¹ = (l * x * l⁻¹)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, hxc, map_neg]
  · intro β hβ t
    obtain ⟨h1, h2⟩ := levi_conj_pinnedX_Deg1 hl hβ t
    refine ⟨h1, ?_⟩
    rw [h2, (heisCoord_spec τ L).pinnedX_deg1 β hβ, hFsingle β hβ t]
  · intro t
    have hU : l * pinnedX τ L (highRoot τ) t * l⁻¹ ∈ Uθ τ L :=
      Lθ_conj_mem_Uθ hl (mem_rootSubgroup.2 ⟨t, rfl⟩)
    obtain ⟨t', ht'⟩ := mem_rootSubgroup.1 hU
    rw [← ht']
    refine ⟨IrredF4Aux.Aux5.Xθ_mem _, ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_highRoot, (heisCoord_spec τ L).pinnedX_highRoot, map_zero]

open Classical in
theorem coord_conj_n {w : WeylGroup τ} (hw : w • highRoot τ = highRoot τ) :
    ∃ ε : (Fin τ.rank → ℤ) → L, (∀ α, IsRoot τ α → ε α * ε α = 1) ∧
      ∀ q ∈ Qθ τ L,
        (canonicalRep (coxeterSystem τ) L w)⁻¹ * q * canonicalRep (coxeterSystem τ) L w ∈ Qθ τ L ∧
        ∀ α, heisCoord τ L
            ((canonicalRep (coxeterSystem τ) L w)⁻¹ * q * canonicalRep (coxeterSystem τ) L w) α =
          if α ∈ Deg1 τ then ε α * heisCoord τ L q (w • α) else 0 := by
  have hex : ∀ β : Fin τ.rank → ℤ, ∃ e : L, IsRoot τ β → e * e = 1 ∧ ∀ c : L,
      canonicalRep (coxeterSystem τ) L w * pinnedX τ L β c *
        (canonicalRep (coxeterSystem τ) L w)⁻¹ = pinnedX τ L (w • β) (e * c) := by
    intro β
    by_cases hβ : IsRoot τ β
    · obtain ⟨e, he, hc⟩ := exists_canonicalRep_mul_pinnedX_mul_inv L w hβ
      exact ⟨e, fun _ => ⟨he, hc⟩⟩
    · exact ⟨1, fun h => absurd h hβ⟩
  choose ε hε using hex
  refine ⟨ε, fun β hβ => (hε β hβ).1, ?_⟩
  generalize canonicalRep (coxeterSystem τ) L w = n at hε ⊢
  have hw' : w⁻¹ • highRoot τ = highRoot τ := inv_smul_eq_iff.2 hw.symm
  have hconj : ∀ μ : Fin τ.rank → ℤ, IsRoot τ μ → ∀ c : L,
      n⁻¹ * pinnedX τ L μ c * n = pinnedX τ L (w⁻¹ • μ) (ε (w⁻¹ • μ) * c) := by
    intro μ hμ c
    have hα : IsRoot τ (w⁻¹ • μ) := IsRoot.smul hμ w⁻¹
    obtain ⟨hεε, hεc⟩ := hε _ hα
    have h1 := hεc (ε (w⁻¹ • μ) * c)
    rw [smul_inv_smul, ← mul_assoc, hεε, one_mul] at h1
    rw [← h1]
    group
  refine IrredF4Aux.Aux5.Qθ_ind ?_ ?_ ?_ ?_ ?_
  · refine ⟨by rw [mul_one, inv_mul_cancel]; exact one_mem _, fun α => ?_⟩
    rw [mul_one, inv_mul_cancel, heisCoord_one, Pi.zero_apply, Pi.zero_apply, mul_zero, ite_self]
  · rintro x y hx hy ⟨hxQ, hxc⟩ ⟨hyQ, hyc⟩
    have e : n⁻¹ * (x * y) * n = (n⁻¹ * x * n) * (n⁻¹ * y * n) := by group
    refine ⟨by rw [e]; exact mul_mem hxQ hyQ, fun α => ?_⟩
    rw [e, (heisCoord_spec τ L).mul _ hxQ _ hyQ, (heisCoord_spec τ L).mul _ hx _ hy, Pi.add_apply,
      Pi.add_apply, hxc α, hyc α]
    by_cases hα : α ∈ Deg1 τ
    · rw [ite_eq_left hα, ite_eq_left hα, ite_eq_left hα, mul_add]
    · rw [ite_eq_right hα, ite_eq_right hα, ite_eq_right hα, add_zero]
  · rintro x hx ⟨hxQ, hxc⟩
    have e : n⁻¹ * x⁻¹ * n = (n⁻¹ * x * n)⁻¹ := by group
    refine ⟨by rw [e]; exact inv_mem hxQ, fun α => ?_⟩
    rw [e, heisCoord_inv hxQ, heisCoord_inv hx, Pi.neg_apply, Pi.neg_apply, hxc α]
    by_cases hα : α ∈ Deg1 τ
    · rw [ite_eq_left hα, ite_eq_left hα, mul_neg]
    · rw [ite_eq_right hα, ite_eq_right hα, neg_zero]
  · intro μ hμ t
    have hμr : IsRoot τ μ := (CoordAux.mem_Deg1.1 hμ).1
    have hαD : w⁻¹ • μ ∈ Deg1 τ :=
      CoordAux.mem_Deg1.2 ⟨IsRoot.smul hμr w⁻¹, by
        rw [CoordsAux.degθ_smul_of_fix hw' μ]; exact (CoordAux.mem_Deg1.1 hμ).2⟩
    rw [hconj μ hμr t]
    refine ⟨pinnedX_mem_Qθ_of_Deg1 hαD _, fun γ => ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_deg1 _ hαD, (heisCoord_spec τ L).pinnedX_deg1 μ hμ]
    by_cases hγ : γ = w⁻¹ • μ
    · subst hγ
      rw [ite_eq_left hαD, Pi.single_eq_same, smul_inv_smul, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hγ]
      by_cases hγD : γ ∈ Deg1 τ
      · have hne : w • γ ≠ μ := fun h => hγ (by rw [← h, inv_smul_smul])
        rw [ite_eq_left hγD, Pi.single_eq_of_ne hne, mul_zero]
      · rw [ite_eq_right hγD]
  · intro t
    have hθ := isRoot_highRoot τ
    rw [hconj _ hθ t, hw']
    refine ⟨IrredF4Aux.Aux5.Xθ_mem _, fun γ => ?_⟩
    rw [(heisCoord_spec τ L).pinnedX_highRoot, (heisCoord_spec τ L).pinnedX_highRoot,
      Pi.zero_apply, Pi.zero_apply, mul_zero, ite_self]

theorem sep_inj {E M ι : Type*} [Field E] [AddCommGroup M] [Module E M] [Fintype ι]
    (N : Submodule E M) (A : Finset E) (d : ℕ) (hA : d < A.card) (ex : ι → ℕ)
    (hex : Function.Injective ex) (hd : ∀ i, ex i ≤ d) (z : ι → M)
    (h : ∀ a ∈ A, ∑ i, a ^ ex i • z i ∈ N) : ∀ i, z i ∈ N := by
  classical
  intro i
  have hw := sep N A d hA (fun k => ∑ j, if ex j = k then z j else 0) (fun a ha => ?_) (ex i) (hd i)
  · have hzi : (∑ j, if ex j = ex i then z j else 0) = z i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hex.eq_iff, hj]
      · simp
    simpa [hzi] using hw
  · have hsum : ∑ k ∈ Finset.range (d + 1), a ^ k • (∑ j, if ex j = k then z j else 0) =
        ∑ j, a ^ ex j • z j := by
      simp only [Finset.smul_sum, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp [Nat.lt_add_one_iff.2 (hd j)]
    rw [hsum]
    exact h a ha

theorem exists_two_indep {E : Type} [Field E] (q : ℕ) (hq : 2 ≤ q) (e : E) (he : e ≠ 0)
    (A : Finset E) (hA : q < A.card) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ * (e * a₂ ^ q) - a₂ * (e * a₁ ^ q) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a₁, ha₁, ha₁0⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) (0 : E)
  have hq1 : a₁ ^ q = a₁ * a₁ ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp : (Polynomial.X ^ q - Polynomial.C (a₁ ^ (q - 1)) * Polynomial.X : Polynomial E) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A (fun a₂ ha₂ => ?_) ?_
    · have h0 := hcon a₁ ha₁ a₂ ha₂
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [hq1] at h0
      have h1 : (a₁ * e) * (a₂ ^ q - a₁ ^ (q - 1) * a₂) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero ha₁0 he)
    · refine lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)) hA
      · simp
      · have h1 : (Polynomial.C (a₁ ^ (q - 1)) * Polynomial.X : Polynomial E).natDegree ≤ 1 := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (a₁ ^ (q - 1)) 1
        omega
  have h1 := congrArg (fun p => p.coeff q) hp
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_zero] at h1
  rw [ite_eq_right (by omega)] at h1
  simp at h1

theorem exists_finset_pow_eq {E : Type} [Field E] [IsAlgClosed E] (m : ℕ) (hm : 2 ≤ m)
    (hm0 : (m : E) = 0) (e : E) (he : e ≠ 0) :
    ∃ A : Finset E, m ≤ A.card ∧ ∀ a ∈ A, e * a ^ m = a := by
  classical
  set p : Polynomial E := Polynomial.C e * Polynomial.X ^ m - Polynomial.X with hp
  have hdeg : p.natDegree = m := by
    rw [hp, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow m e he
    · rw [Polynomial.natDegree_C_mul_X_pow m e he, Polynomial.natDegree_X]
      omega
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
    omega
  have hder : Polynomial.derivative p = -1 := by
    rw [hp, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_X,
      hm0, mul_zero, Polynomial.C_0, zero_mul, zero_sub]
  have hsep : p.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  refine ⟨p.roots.toFinset, ?_, fun a ha => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def] at ha
    simpa [hp, sub_eq_zero] using ha

theorem exists_root_pow {E : Type} [Field E] [IsAlgClosed E] (m : ℕ) (hm : 2 ≤ m) (e : E)
    (he : e ≠ 0) (κ : E) : ∃ c : E, e * c ^ m + κ = c := by
  classical
  set p : Polynomial E := Polynomial.C e * Polynomial.X ^ m - Polynomial.X + Polynomial.C κ with hp
  have hdeg : p.natDegree = m := by
    rw [hp, Polynomial.natDegree_add_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow m e he
    · rw [Polynomial.natDegree_C_mul_X_pow m e he, Polynomial.natDegree_X]
      omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree (p := p) (by
      intro h
      rw [h] at hdeg
      simp at hdeg
      omega), hdeg]
    exact_mod_cast (by omega : m ≠ 0))
  refine ⟨c, ?_⟩
  simp only [hp, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hc
  linear_combination hc

theorem natCast_card_eq_zero (F : Type) [Field F] [Finite F] (E : Type) [Field E] [Algebra F E] :
    ((Nat.card F : ℕ) : E) = 0 := by
  have : Fintype F := Fintype.ofFinite F
  have h : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero F
  rw [← map_natCast (algebraMap F E), h, map_zero]

theorem exists_rational_Qθ {F : Type} [Field F] [Finite F] {w : WeylGroup τ} (D : LangLevi τ F w)
    {y : ModGL τ D.L} (hy : y ∈ Qθ τ D.L) (hfix : Units.map (entrywiseHom D.Fr) y = y) :
    ∃ y₀ ∈ Qθ τ F, baseChangeGL (algebraMap F D.L) y₀ = y := by
  classical
  obtain ⟨l, hl, hlS⟩ := exists_radList τ
  have hpos : ∀ α ∈ l, IsRoot τ α ∧ 0 < height α := fun α hα => ((hlS α).1 hα).1
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq D.L (S := parabolicRadicalRoots τ (Jθ τ))
    (fun α hα => hα.1)
    (fun α hα β hβ a b ha hb hr => add_mem_parabolicRadicalRoots hα.1 hβ ha hb hr) hl hlS hy
  have hFy : (l.map fun α => pinnedX τ D.L α (D.Fr (c α))).prod = y := by
    rw [← hfix, ← hc, map_list_prod, List.map_map]
    congr 2
    funext α
    simp [Function.comp, CFSG.RankThree.PartOne.KE.units_map_entrywiseHom_pinnedX]
  have heq := pinnedX_list_prod_injective l hl hpos (fun α => D.Fr (c α)) c (hFy.trans hc.symm)
  have hrat : ∀ α ∈ l, ∃ d : F, algebraMap F D.L d = c α := fun α hα =>
    mem_range_algebraMap_of_pow_card_eq (by rw [← D.hFr]; exact heq α hα)
  choose! d hd using hrat
  refine ⟨(l.map fun α => pinnedX τ F α (d α)).prod, ?_, ?_⟩
  · refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx
    exact pinnedX_mem_rootSpan ((hlS α).1 hα) (d α)
  · rw [map_list_prod, List.map_map, ← hc]
    congr 1
    refine List.map_congr_left fun α hα => ?_
    simp only [Function.comp, baseChangeGL_pinnedX, hd α hα]


end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux
