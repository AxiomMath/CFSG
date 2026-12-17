module

public import CFSG.LieType.CurtisTits.RootData
public import CFSG.LieType.RootSystem.Parabolic
import CFSG.Mathlib.Algebra.Order.Star.Basic

public section

namespace CFSG.LieType.RootSystem

open CFSG.LieType.CurtisTits

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ} (hA : TauCeti.IsFiniteType A)

theorem isCTRootSystem (D : Set I) :
    IsCTRootSystem (coxeterMatrix hA).toCoxeterSystem (weylAction hA) (roots hA D) where
  single_mem i := Or.inl ⟨1, i, by simp⟩
  smul_mem w _ hγ := weylAction_mem_roots hA w hγ
  exists_eq γ hγ := by
    rcases hγ with ⟨w, i, rfl⟩ | ⟨w, i, -, rfl⟩
    · exact ⟨w, i, 1, one_ne_zero, (one_smul ℤ _).symm⟩
    · exact ⟨w, i, 2, two_ne_zero, by rw [two_nsmul, two_zsmul]⟩
  simple_single i := weylAction_simple_single hA i
  simple_apply_of_ne i v _ hj := weylAction_simple_apply_of_ne hA i v hj
  not_isLeftDescent v k hk hdesc := weylAction_single_ne_zero hA v⁻¹ k <|
    le_antisymm ((isRightDescent_iff hA v⁻¹ k).mp
      ((coxeterMatrix hA).toCoxeterSystem.isRightDescent_inv_iff.mpr hdesc)) hk
  eq_single J u i hJ hsupp := eq_single_of_forall_not_isLeftDescent hA J u i hJ hsupp
  exists_parabolic J w i hsupp := exists_parabolic_of_support hA J w i hsupp

omit [DecidableEq I] in
private theorem exists_toRat_eq_smul (x : I → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : I → ℤ, toRat z = (N : ℚ) • x := by
  classical
  refine ⟨∏ k, (x k).den, Finset.prod_pos fun k _ => (x k).pos,
    fun k => (x k).num * ∏ l ∈ Finset.univ.erase k, ((x l).den : ℤ), funext fun k => ?_⟩
  simp only [toRat_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun l => ((x l).den : ℚ)) (Finset.mem_univ k),
    ← Rat.mul_den_eq_num]
  ring

private theorem exists_orthogonal {a b g : I → ℚ} (ha : a ≠ 0)
    (hg : ∀ p q : ℚ, g ≠ p • a + q • b) :
    ∃ y, form hA y a = 0 ∧ form hA y b = 0 ∧ form hA y g ≠ 0 := by
  have haa := form_pos hA ha
  set b' := b - (form hA b a / form hA a a) • a with hb'
  have hb'a : form hA b' a = 0 := by
    simp only [hb', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hab' : form hA a b' = 0 := by rw [form_comm]; exact hb'a
  set y := g - (form hA g a / form hA a a) • a - (form hA g b' / form hA b' b') • b' with hy
  have hya : form hA y a = 0 := by
    simp only [hy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hb'a]
    field_simp
    ring
  have hyb' : form hA y b' = 0 := by
    simp only [hy, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hab']
    by_cases hbb : form hA b' b' = 0
    · have hb0 : b' = 0 := by
        by_contra h
        exact (form_pos hA h).ne' hbb
      simp [hb0]
    · field_simp
      ring
  have hyb : form hA y b = 0 := by
    have hb : b = b' + (form hA b a / form hA a a) • a := by rw [hb']; abel
    rw [hb, map_add, map_smul, hyb', hya, smul_zero, add_zero]
  have hgy : g = y + (form hA g a / form hA a a) • a + (form hA g b' / form hA b' b') • b' := by
    rw [hy]; abel
  have hyne : y ≠ 0 := by
    intro h0
    apply hg (form hA g a / form hA a a - form hA g b' / form hA b' b' *
      (form hA b a / form hA a a)) (form hA g b' / form hA b' b')
    linear_combination (norm := module) hgy + h0 + (form hA g b' / form hA b' b') • hb'
  refine ⟨y, hya, hyb, ?_⟩
  have hyg : form hA y g = form hA y y := by
    conv_lhs => rw [hgy]
    rw [map_add, map_add, map_smul, map_smul, hya, hyb', smul_zero, smul_zero, add_zero, add_zero]
  rw [hyg]
  exact (form_pos hA hyne).ne'

private theorem exists_generic (D : Set I) {α β : I → ℤ} (hα : α ∈ roots hA D) :
    ∃ x : I → ℤ, form hA (toRat x) (toRat α) = 0 ∧ form hA (toRat x) (toRat β) = 0 ∧
      ∀ δ ∈ roots hA D, (¬ ∃ a b : ℚ, ∀ k, (δ k : ℚ) = a * α k + b * β k) →
        form hA (toRat x) (toRat δ) ≠ 0 := by
  classical
  have hα0 : toRat α ≠ 0 := fun h =>
    ne_zero_of_mem_roots hA D hα (toRat_injective (by rw [h, map_zero]))
  obtain ⟨y, ⟨hya, hyb⟩, hyF⟩ := exists_forall_ne_zero
    (fun y => form hA y (toRat α) = 0 ∧ form hA y (toRat β) = 0) ⟨by simp, by simp⟩
    (fun x y c hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
    (fun δ y => form hA y (toRat δ)) (fun t x y c => by simp)
    ((finite_roots hA D).toFinset.filter
      fun δ => ¬ ∃ a b : ℚ, ∀ k, (δ k : ℚ) = a * α k + b * β k) fun δ hδ => by
    obtain ⟨-, hδU⟩ := Finset.mem_filter.mp hδ
    obtain ⟨y, h1, h2, h3⟩ := exists_orthogonal hA hα0 (g := toRat δ) (b := toRat β)
      fun p q h => hδU ⟨p, q, fun k => by simpa using congrFun h k⟩
    exact ⟨y, ⟨h1, h2⟩, h3⟩
  obtain ⟨N, hN, z, hz⟩ := exists_toRat_eq_smul y
  refine ⟨z, ?_, ?_, fun δ hδ hδU => ?_⟩
  · rw [hz, map_smul, LinearMap.smul_apply, hya, smul_zero]
  · rw [hz, map_smul, LinearMap.smul_apply, hyb, smul_zero]
  · rw [hz, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero (by positivity)
      (hyF δ (Finset.mem_filter.mpr ⟨(finite_roots hA D).mem_toFinset.mpr hδ, hδU⟩))

private noncomputable def ratExt (f : Module.End ℤ (I → ℤ)) : Module.End ℚ (I → ℚ) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (Int.cast : ℤ → ℚ))

private theorem ratExt_toRat (f : Module.End ℤ (I → ℤ)) (v : I → ℤ) :
    ratExt f (toRat v) = toRat (f v) := by
  funext k
  rw [ratExt, Matrix.toLin'_apply', Matrix.mulVecLin_apply, toRat_apply, ← LinearMap.toMatrix'_mulVec f v]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, toRat_apply]
  push_cast
  rfl

omit [DecidableEq I] in
private theorem card_le_two_of_linearIndependent {ι : Type*} [Fintype ι] {f : ι → I → ℚ}
    (hf : LinearIndependent ℚ f) {a b : I → ℚ} (hab : ∀ l, ∃ p q : ℚ, f l = p • a + q • b) :
    Fintype.card ι ≤ 2 := by
  classical
  have hmem : ∀ l, f l ∈ Submodule.span ℚ ({a, b} : Set (I → ℚ)) := fun l => by
    obtain ⟨p, q, h⟩ := hab l
    exact Submodule.mem_span_pair.mpr ⟨p, q, h.symm⟩
  have hf' : LinearIndependent ℚ fun l => (⟨f l, hmem l⟩ : Submodule.span ℚ ({a, b} : Set _)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hf
  have h1 := hf'.fintype_card_le_finrank
  have h2 := finrank_span_finset_le_card (R := ℚ) ({a, b} : Finset (I → ℚ))
  simp only [Finset.coe_insert, Finset.coe_singleton] at h2
  have h3 : ({a, b} : Finset (I → ℚ)).card ≤ 2 := Finset.card_le_two
  exact h1.trans (h2.trans h3)

theorem exists_weylAction_support_subset (D : Set I) {α β : I → ℤ} (hα : α ∈ roots hA D)
    (hβ : β ∈ roots hA D) :
    ∃ (u : (coxeterMatrix hA).Group) (J : Finset I), J.card ≤ 2 ∧
      ∀ γ ∈ roots hA D, (∃ a b : ℚ, ∀ k, (γ k : ℚ) = a * α k + b * β k) →
        ∀ k ∉ J, weylAction hA u γ k = 0 := by
  classical
  have _ := hβ
  obtain ⟨x, hxα, hxβ, hxgen⟩ := exists_generic hA D hα (β := β)
  obtain ⟨u, hu⟩ := StandardType.exists_dominant hA x
  refine ⟨u, Finset.univ.filter fun l => ∃ a b : ℚ, ∀ k,
    (weylAction hA u⁻¹ (Pi.single l 1) k : ℚ) = a * α k + b * β k, ?_, ?_⟩
  · set J := Finset.univ.filter fun l => ∃ a b : ℚ, ∀ k,
      (weylAction hA u⁻¹ (Pi.single l 1) k : ℚ) = a * α k + b * β k
    have hli : LinearIndependent ℚ fun l : J =>
        toRat (weylAction hA u⁻¹ (Pi.single (l : I) 1)) := by
      apply LinearIndependent.of_comp (ratExt (weylAction hA u))
      have h : (ratExt (weylAction hA u)) ∘ (fun l : J => toRat (weylAction hA u⁻¹
          (Pi.single (l : I) 1))) = fun l : J => Pi.basisFun ℚ I l := by
        funext l
        simp [ratExt_toRat, toRat_single]
      rw [h]
      exact (Pi.basisFun ℚ I).linearIndependent.comp _ Subtype.val_injective
    have := card_le_two_of_linearIndependent hli (a := toRat α) (b := toRat β) fun l => by
      obtain ⟨a, b, hab⟩ := (Finset.mem_filter.mp l.2).2
      exact ⟨a, b, funext fun k => by simp [hab k]⟩
    simpa using this
  · intro γ hγ hγU k hk
    have h0 : form hA (toRat (weylAction hA u x)) (toRat (weylAction hA u γ)) = 0 := by
      rw [form_weylAction]
      obtain ⟨a, b, hab⟩ := hγU
      have : toRat γ = a • toRat α + b • toRat β := funext fun k => by simp [hab k]
      rw [this, map_add, map_smul, map_smul, hxα, hxβ, smul_zero, smul_zero, add_zero]
    have hterm : ∀ l, 0 ≤ form hA (toRat (weylAction hA u x)) (Pi.single l 1) := fun l => by
      rw [form_single_right]
      have h := hu l
      rw [coroot_apply] at h
      refine mul_nonneg (symmetrizer_pos hA l).le ?_
      simp only [toRat_apply]
      exact_mod_cast h
    rw [form_eq_sum] at h0
    by_contra hne
    have hl : form hA (toRat (weylAction hA u x)) (Pi.single k 1) = 0 := by
      rcases nonneg_or_nonpos hA D (weylAction_mem_roots hA u hγ) with hs | hs
      · have h := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg
          (by simpa using hs l) (hterm l)).mp h0 k (Finset.mem_univ k)
        exact (mul_eq_zero.mp h).resolve_left (by simpa using hne)
      · have h := (Finset.sum_eq_zero_iff_of_nonpos fun l _ => mul_nonpos_of_nonpos_of_nonneg
          (by simpa using hs l) (hterm l)).mp h0 k (Finset.mem_univ k)
        exact (mul_eq_zero.mp h).resolve_left (by simpa using hne)
    apply hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hkU
    apply hxgen _ (Or.inl ⟨u⁻¹, k, rfl⟩) hkU
    rw [← form_weylAction hA u, weylAction_apply_inv_apply, toRat_single]
    exact hl

end CFSG.LieType.RootSystem

end

namespace CFSG.RankThree.PartOne.K159.Klein
open Matrix
open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem center_sl4_eq_bot : Subgroup.center (SpecialLinearGroup (Fin 4) K) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  rw [Fintype.card_fin] at hr
  have e : (r + 1) ^ 4 = r ^ 4 + 1 := by
    calc (r + 1) ^ 4 = ((r + 1) ^ 2) ^ 2 := by ring
      _ = (r ^ 2 + 1 ^ 2) ^ 2 := by rw [CharTwo.add_sq]
      _ = (r ^ 2) ^ 2 + (1 ^ 2) ^ 2 := CharTwo.add_sq _ _
      _ = r ^ 4 + 1 := by ring
  have h4 : (r + 1) ^ 4 = 0 := by
    rw [e, hr]
    exact CharTwo.add_self_eq_zero 1
  have h1 : r + 1 = 0 := (pow_eq_zero_iff (by norm_num)).1 h4
  have hr1 : r = 1 := CharTwo.add_eq_zero.1 h1
  apply Subtype.ext
  rw [← hrz, hr1, map_one]
  rfl

end CFSG.RankThree.PartOne.K159.Klein

namespace CFSG
open scoped Classical
open Module
open QuadraticMap
universe u v
variable {K : Type} [Field K] [Finite K] [CharP K 2] {U : Type} [AddCommGroup U] [Module K U] {Q : QuadraticForm K U}

omit [Finite K] [CharP K 2] in
public theorem exists_map_ne_zero_plane (hU : Module.finrank K U = 2)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) : ∃ u : U, Q u ≠ 0 := by
  classical
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (by rw [hU]; norm_num)
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  refine hu (hQ.1 u fun v => ?_)
  simp [polarBilin_apply_apply, polar, h]

end CFSG

namespace CFSG.AGLEmbedding
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 2]

public theorem _root_.CFSG.c8_zero_or_one (hK : Nat.card K = 2) (c : K) : c = 0 ∨ c = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card c
  rw [← Nat.card_eq_fintype_card, hK, sq] at h
  have h' : c * (c - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.Vol2.Ch11.SecA
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem card_center_SL_three_le :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) K)) ≤ 3 := by
  rw [Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 3)).toEquiv]
  have := card_rootsOfUnity (R := K) (Fintype.card (Fin 3))
  simpa using this

end CFSG.Quasithin.Vol2.Ch11.SecA

namespace CFSG.LieType.Chevalley
variable {k : Type} {L : Type} [Field k] [Finite k] [Field L] [Algebra k L]

public theorem mem_range_algebraMap_of_pow_card_eq {c : L} (hc : c ^ Nat.card k = c) :
    c ∈ Set.range (algebraMap k L) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hc
  have hq1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hP0 : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (R := L) hq1
  have hroot : ∀ x : L, x ^ Fintype.card k = x →
      x ∈ (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset :=
    fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  have hS : Finset.univ.image (algebraMap k L) ⊆
      (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hcard : (Polynomial.X ^ Fintype.card k - Polynomial.X : Polynomial L).roots.toFinset.card ≤
      (Finset.univ.image (algebraMap k L)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap k L).injective, Finset.card_univ]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_X_pow_sub_X (R := L) hq1).le)
  have hc' := hroot c hc
  rw [← Finset.eq_of_subset_of_card_le hS hcard] at hc'
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hc'
  exact ⟨a, ha⟩

end CFSG.LieType.Chevalley

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD.charP_two_of_card_D21 {k : Type} [Field k] [Finite k] {m : ℕ} (hm : m ≠ 0)
    (hk : Nat.card k = 2 ^ m) : CharP k 2 := by
  have : Fintype k := Fintype.ofFinite k
  have h : ((Fintype.card k : ℕ) : k) = 0 := Nat.cast_card_eq_zero k
  rw [← Nat.card_eq_fintype_card, hk, Nat.cast_pow, Nat.cast_ofNat] at h
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (pow_eq_zero_iff hm |>.mp h)

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
open scoped Matrix
variable {L : Type} [Field L] [Finite L] {ℓ : ℕ} {f : ℕ}

public theorem psu_two_le (hL : Nat.card L = (ℓ ^ f) ^ 2) : 2 ≤ ℓ ^ f := by
  have h1 : 1 < Nat.card L := Finite.one_lt_card
  rw [hL] at h1
  by_contra h
  have h2 : ℓ ^ f ≤ 1 := by omega
  have h3 : (ℓ ^ f) ^ 2 ≤ 1 := by
    calc (ℓ ^ f) ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 1 := by norm_num
  omega

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

namespace CFSG

public theorem eq_one_of_mem_center_sl2' {K : Type*} [Field K] [CharP K 2]
    {A : Matrix.SpecialLinearGroup (Fin 2) K}
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) : A = 1 := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have h2 : r ^ 2 = 1 := by simpa using hr
  have h3 : (r + 1) ^ 2 = 0 := by
    rw [add_sq, h2, one_pow, mul_one, CharTwo.two_eq_zero, zero_mul, add_zero,
      CharTwo.add_self_eq_zero]
  have h4 : r = 1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
    rw [CharTwo.add_eq_zero] at this
    exact this
  subst h4
  ext i j
  have := congrFun (congrFun hrA i) j
  simpa [Matrix.scalar_apply, Matrix.one_apply] using this.symm

end CFSG

namespace CFSG
open scoped MatrixGroups
variable {K : Type} [Field K] [Finite K]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureThree.exists_orderOf_eq_of_dvd_card_sub_one {d : ℕ} (hd : d ∣ Nat.card K - 1) : ∃ x : Kˣ, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [← Nat.card_units, ← hord] at hd
  exact ⟨g ^ (orderOf g / d), orderOf_pow_orderOf_div (orderOf_pos g).ne' hd⟩

end CFSG

namespace CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem eq_zero_or_one_of_card_two (hK : Nat.card K = 2) (c : K) : c = 0 ∨ c = 1 := by
  obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (0 : K)).mp hK
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr ((huniq c hc).trans (huniq 1 one_ne_zero).symm)

end CFSG.ClassicalInvolution.WeakCT

namespace CFSG.ClassicalInvolution.ModelFacts.Orth15.OuterL4
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem _root_.CFSG.ComponentClassification.GSThmB.Catalog7L4.det_ne_zero_GL (A : GL (Fin 4) F) : (A : Matrix (Fin 4) (Fin 4) F).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero

end CFSG.ClassicalInvolution.ModelFacts.Orth15.OuterL4

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.CatB.U42Cat.E81C.ringEquiv_eq_one {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2)
    (ρ : K ≃+* K) : ρ = 1 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have huniv : ({0, 1} : Finset K) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_pair zero_ne_one, ← Nat.card_eq_fintype_card, hK])
  refine RingEquiv.ext fun x => ?_
  have hx : x ∈ ({0, 1} : Finset K) := huniv ▸ Finset.mem_univ x
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact map_zero ρ
  · exact map_one ρ

end CFSG

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux

public theorem card_ge_two (K : Type) [Field K] [Finite K] : 2 ≤ Nat.card K := Finite.one_lt_card

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
open scoped Matrix
variable {L : Type} [Field L] [Finite L] {ℓ : ℕ} {f : ℕ} {p : ℕ}

public theorem psu_exists_zeta (hp : p.Prime) (hL : Nat.card L = (ℓ ^ f) ^ 2)
    (hpq1 : p ∣ ℓ ^ f + 1) : ∃ ζ : Lˣ, orderOf ζ = p := by
  have : Fact p.Prime := ⟨hp⟩
  refine exists_prime_orderOf_dvd_card' p ?_
  rw [Nat.card_units, hL]
  refine hpq1.trans ⟨ℓ ^ f - 1, ?_⟩
  have h2 := psu_two_le hL
  obtain ⟨m, hm⟩ : ∃ m, ℓ ^ f = m + 1 := ⟨ℓ ^ f - 1, by omega⟩
  rw [hm]
  apply Nat.sub_eq_of_eq_add
  simp only [Nat.add_sub_cancel]
  ring

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

namespace CFSG.LocalAnalysis.WeakClosure81.SpSeitz
variable {K : Type} [Field K]

public theorem exists_sq_add_sq [Finite K] (h2K : (2 : K) ≠ 0) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (γ : K) : ∃ s t : K, α * s ^ 2 + β * t ^ 2 + γ = 0 := by
  classical
  have := Fintype.ofFinite K
  have hch : ringChar K ≠ 2 := fun h => h2K (by
    have := ringChar.spec K 2
    exact_mod_cast this.2 (by rw [h]))
  obtain ⟨s, t, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C γ)
    (g := Polynomial.C β * Polynomial.X ^ 2) (by compute_degree!) (by compute_degree!)
    (FiniteField.odd_card_of_char_ne_two hch)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  exact ⟨s, t, by linear_combination h⟩

end CFSG.LocalAnalysis.WeakClosure81.SpSeitz
