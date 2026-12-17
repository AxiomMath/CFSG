module

public import CFSG.LocalAnalysis.StandardType.GGQTwoModel
public import CFSG.LocalAnalysis.StandardType.GGQTwoReflLin

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module QTwoLin

structure GGQ2Lin (p : ℕ) [Fact p.Prime] where
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  coxeter : CoxeterMatrix ι
  cartan : Matrix ι ι ℤ
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module (ZMod p) V]
  coroot : ι → V
  root : ι → Dual (ZMod p) V
  a : ι
  b : ι
  a_ne_b : a ≠ b
  a_leaf : ∃! c, c ≠ a ∧ cartan a c ≠ 0
  isWeyl : GGIsWeylMatrix coxeter
  isCartan : GGIntCartan coxeter cartan
  pairing : ∀ i j, root i (coroot j) = (cartan i j : ZMod p)

attribute [instance] GGQ2Lin.instFintype GGQ2Lin.instDecEq GGQ2Lin.instAddCommGroup
  GGQ2Lin.instModule

namespace GGQ2Lin

theorem root_coroot_self {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) (i : D.ι) :
    D.root i (D.coroot i) = 2 := by
  rw [D.pairing, D.isCartan.1]; norm_num

@[expose] noncomputable def simpleRefl {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) (k : D.ι) :
    D.V ≃ₗ[ZMod p] D.V :=
  Module.reflection (D.root_coroot_self k)

@[expose] noncomputable def parab {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) (S : Set D.ι) :
    Subgroup (D.V ≃ₗ[ZMod p] D.V) :=
  Subgroup.closure (D.simpleRefl '' S)

@[expose] noncomputable def weyl {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) :
    Subgroup (D.V ≃ₗ[ZMod p] D.V) :=
  D.parab Set.univ

@[expose] def rootPairs {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) : Set (Dual (ZMod p) D.V × D.V) :=
  {q | ∃ (k : D.ι) (w : D.V ≃ₗ[ZMod p] D.V), w ∈ D.weyl ∧ q.2 = w (D.coroot k) ∧
    q.1 = (D.root k).comp (w.symm : D.V →ₗ[ZMod p] D.V)}

@[expose] def Basis {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) : Prop :=
  LinearIndependent (ZMod p) D.coroot ∧ Fintype.card D.ι = finrank (ZMod p) D.V

@[expose] def CaseII {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) : Prop :=
  Fintype.card D.ι = finrank (ZMod p) D.V ∧
    LinearIndependent (ZMod p) (fun k : {k // k ≠ D.a} => D.coroot k) ∧
      ¬ LinearIndependent (ZMod p) D.coroot

end GGQ2Lin

@[expose] def IsReflLin {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (t : V ≃ₗ[ZMod p] V) : Prop :=
  ∃ (c : V) (φ : Dual (ZMod p) V) (h : φ c = 2), t = Module.reflection h

@[expose] def reflGp {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (A : Subgroup (V ≃ₗ[ZMod p] V)) : Subgroup (V ≃ₗ[ZMod p] V) :=
  Subgroup.closure {t | t ∈ A ∧ IsReflLin t}

@[expose] def GGQ2Lin.FCell {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p)
    (A : Subgroup (D.V ≃ₗ[ZMod p] D.V)) : Prop :=
  Fintype.card D.ι = 4 ∧ Nat.card (reflGp A) = 1152

section Model

@[expose] def GGQTwoModel.toLin {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) : GGQ2Lin p where
  ι := M.ι
  coxeter := M.coxeter
  cartan := M.cartan
  V := M.V
  coroot := M.coroot
  root := M.root
  a := M.a
  b := M.b
  a_ne_b := M.a_ne_b
  a_leaf := M.a_leaf
  isWeyl := M.isWeyl
  isCartan := M.isCartan
  pairing := M.pairing

@[expose] noncomputable def GGQTwoModel.parabL {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K)
    (S : Set M.ι) : Subgroup (M.V ≃ₗ[ZMod p] M.V) :=
  M.toLin.parab S

@[expose] noncomputable def GGQTwoModel.linGroup {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) :
    Subgroup (M.V ≃ₗ[ZMod p] M.V) :=
  (ggAutomizer ⊤ Bs).map (ggLin (p := p) M.model)

@[expose] noncomputable def GGQTwoModel.xV {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) : M.V :=
  M.model (Additive.ofMul ⟨x, M.hx⟩)

@[expose] noncomputable def GGQTwoModel.yV {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) : M.V :=
  M.model (Additive.ofMul ⟨y, M.hy⟩)

end Model

end CFSG.StandardType

end

namespace CFSG.StandardType

public lemma ggQ2x_simpleRefl_mem_weyl (D : GGQ2Lin 3) (k : D.ι) :
    D.simpleRefl k ∈ D.weyl :=
  Subgroup.subset_closure ⟨k, trivial, rfl⟩

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2x_lin_simple {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) (k : M.ι) :
    ggLin (p := p) M.model (M.simple k) = M.toLin.simpleRefl k :=
  ggLin_eq_reflection (p := p) M.model (M.toLin.root_coroot_self k) (M.simple_apply k)

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xKDb_isReflLin_form {U : Type} [AddCommGroup U] [Module (ZMod 3) U]
    (t : U ≃ₗ[ZMod 3] U) (ht : IsReflLin t) :
    ∃ (v : U) (f : Module.Dual (ZMod 3) U), ∀ x, t x = x - f x • v := by
  obtain ⟨c, φ, hφ, rfl⟩ := ht
  exact ⟨c, φ, fun x => Module.reflection_apply x hφ⟩

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xKDb_sq_of_isReflLin {U : Type} [AddCommGroup U] [Module (ZMod 3) U]
    (t : U ≃ₗ[ZMod 3] U) (ht : IsReflLin t) : t ^ 2 = 1 := by
  obtain ⟨c, φ, hφ, rfl⟩ := ht
  ext x
  rw [pow_two, mul_apply_eq_comp]
  simpa using Module.involutive_reflection hφ x

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open Module
open QTwoLin

public theorem ggWAutP_transvectionFree {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ι : Additive ↥Bs ≃+ V) (hNT : GGNoTransvection p Bs) :
    TransvectionFree ((ggAutomizer ⊤ Bs).map (ggLin (p := p) ι)) := by
  rintro g hg ⟨u, ψ, hu, hψ, hψu, hgv⟩
  rw [Subgroup.mem_map] at hg
  obtain ⟨φ, hφ, rfl⟩ := hg
  obtain ⟨k, -, hkN, hkφ⟩ := mem_ggAutomizer_iff.mp hφ
  exact hNT φ ⟨k, Subgroup.mem_top k, hkN, hkφ⟩
    (ggIsTransvection_of_apply ι hu hψ hψu hgv)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xTLe_cartan_of_labels (D : GGQ2Lin 3) {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (e : Γ ≃ D.ι) {M : CoxeterMatrix Γ} (hM : D.coxeter = M.reindex e)
    (hM23 : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) (C : Matrix Γ Γ ℤ)
    (hC0 : ∀ i j, i ≠ j → M i j = 2 → C i j = 0)
    (hC3 : ∀ i j, i ≠ j → M i j = 3 → C i j = -1) (hCii : ∀ i, C i i = 2) (i j : Γ) :
    D.cartan (e i) (e j) = C i j := by
  by_cases hij : i = j
  · subst hij
    rw [D.isCartan.1, hCii]
  · have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hcox : D.coxeter (e i) (e j) = M i j := by
      rw [hM, CoxeterMatrix.reindex_apply]
      simp
    rcases hM23 i j hij with h2 | h3
    · rw [hC0 i j hij h2]
      rcases D.isCartan.2 (e i) (e j) hne with ⟨hm, h1, -⟩ | ⟨hm, -, -⟩ |
        ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
      · exact h1
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega
    · rw [hC3 i j hij h3]
      rcases D.isCartan.2 (e i) (e j) hne with ⟨hm, -, -⟩ | ⟨hm, h1, -⟩ |
        ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
      · rw [hcox] at hm; omega
      · exact h1
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xQ_inv_simpleRefl (D : GGQ2Lin 3) (k : D.ι) :
    (D.simpleRefl k)⁻¹ = D.simpleRefl k := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext v
  exact Module.involutive_reflection (D.root_coroot_self k) v

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCN_simpleRefl_apply (D : GGQ2Lin 3) (k : D.ι) (v : D.V) :
    D.simpleRefl k v = v - D.root k v • D.coroot k := by
  rw [show D.simpleRefl k = Module.reflection (D.root_coroot_self k) from rfl]
  exact Module.reflection_apply v (D.root_coroot_self k)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_cartan_A (D : GGQ2Lin 3) {m : ℕ} (e : Fin m ≃ D.ι)
    (he : D.coxeter = (CoxeterMatrix.A m).reindex e) (i j : Fin m) :
    D.cartan (e i) (e j) = CartanMatrix.A m i j := by
  by_cases hij : i = j
  · subst hij
    rw [D.isCartan.1 (e i)]
    simp [CartanMatrix.A]
  · have hne : e i ≠ e j := fun h => hij (e.injective h)
    have hcox : D.coxeter (e i) (e j) = (CoxeterMatrix.A m) i j := by
      rw [he, CoxeterMatrix.reindex_apply]
      simp
    have hlabel : (CoxeterMatrix.A m) i j = 2 ∨ (CoxeterMatrix.A m) i j = 3 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply]
      rw [ite_eq_right hij]
      by_cases h : (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
    rcases hlabel with h2 | h3
    · have hA0 : CartanMatrix.A m i j = 0 := by
        simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hij]
        split_ifs with hh
        · exfalso
          have hcontra : (CoxeterMatrix.A m) i j = 3 := by
            simp only [CoxeterMatrix.A, Matrix.of_apply, ite_eq_right hij]
            exact ite_eq_left (Or.symm hh)
          omega
        · rfl
      rcases D.isCartan.2 (e i) (e j) hne with ⟨hm, h1, -⟩ | ⟨hm, -, -⟩ |
        ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
      · rw [h1, hA0]
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega
    · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
        by_contra hh
        have hcontra : (CoxeterMatrix.A m) i j = 2 := by
          simp only [CoxeterMatrix.A, Matrix.of_apply, ite_eq_right hij]
          exact ite_eq_right (fun hD => hh (Or.symm hD))
        omega
      have hAneg : CartanMatrix.A m i j = -1 := by
        simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hij]
        exact ite_eq_left hadj
      rcases D.isCartan.2 (e i) (e j) hne with ⟨hm, -, -⟩ | ⟨hm, h1, -⟩ |
        ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
      · rw [hcox] at hm; omega
      · rw [h1, hAneg]
      · rw [hcox] at hm; omega
      · rw [hcox] at hm; omega

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xE7_weyl_le_reflGp (D : GGQ2Lin 3) (A : Subgroup (D.V ≃ₗ[ZMod 3] D.V))
    (hW : D.weyl ≤ A) : D.weyl ≤ reflGp A := by
  unfold GGQ2Lin.weyl GGQ2Lin.parab
  rw [Subgroup.closure_le]
  rintro _ ⟨k, -, rfl⟩
  exact Subgroup.subset_closure ⟨hW (Subgroup.subset_closure ⟨k, Set.mem_univ k, rfl⟩),
    D.coroot k, D.root k, D.root_coroot_self k, rfl⟩

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_label2 (D : GGQ2Lin 3) {i j : D.ι} (hij : i ≠ j)
    (h : D.coxeter i j = 2) : D.cartan i j = 0 := by
  rcases D.isCartan.2 i j hij with ⟨hm, h1, -⟩ | ⟨hm, -, -⟩ | ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
  · exact h1
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · rw [h] at hm; omega

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xF4a_label3 (D : GGQ2Lin 3) {i j : D.ι} (hij : i ≠ j)
    (h : D.coxeter i j = 3) : D.cartan i j = -1 := by
  rcases D.isCartan.2 i j hij with ⟨hm, -, -⟩ | ⟨hm, h1, -⟩ | ⟨hm, -, -, -⟩ | ⟨hm, -, -, -⟩
  · rw [h] at hm; omega
  · exact h1
  · rw [h] at hm; omega
  · rw [h] at hm; omega

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_label4 (D : GGQ2Lin 3) {i j : D.ι} (hij : i ≠ j)
    (h : D.coxeter i j = 4) :
    (D.cartan i j = -1 ∧ D.cartan j i = -2) ∨ (D.cartan i j = -2 ∧ D.cartan j i = -1) := by
  rcases D.isCartan.2 i j hij with ⟨hm, -, -⟩ | ⟨hm, -, -⟩ | ⟨hm, h1, h2, h3⟩ | ⟨hm, -, -, -⟩
  · rw [h] at hm; omega
  · rw [h] at hm; omega
  · set C := D.cartan i j with hCdef
    have hle : -2 ≤ C := by nlinarith [h1, h2, h3]
    interval_cases C <;> omega
  · rw [h] at hm; omega

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2x_image_eq {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) (S : Set M.ι) :
    ggLin (p := p) M.model '' (M.simple '' S) = M.toLin.simpleRefl '' S := by
  ext t
  constructor
  · rintro ⟨φ, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, (ggQ2x_lin_simple M k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨M.simple k, ⟨k, hk, rfl⟩, ggQ2x_lin_simple M k⟩

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2x_mem_closure_iff {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K) (d : ↥Bs) :
    (d : G) ∈ Subgroup.closure ({x, y} : Set G) ↔
      M.model (Additive.ofMul d) ∈ Submodule.span (ZMod p) {M.xV, M.yV} := by
  have hmap : Subgroup.map (Subgroup.subtype Bs)
      (Subgroup.closure ({⟨x, M.hx⟩, ⟨y, M.hy⟩} : Set ↥Bs)) =
      Subgroup.closure ({x, y} : Set G) := by
    rw [MonoidHom.map_closure]
    congr 1
    ext g
    constructor
    · rintro ⟨s, hs, hsx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs
      · rw [← hsx, hs]; simp
      · rw [← hsx, hs]; simp
    · intro hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · exact ⟨⟨x, M.hx⟩, by simp, hg.symm⟩
      · exact ⟨⟨y, M.hy⟩, by simp, hg.symm⟩
  have hmem : (d : G) ∈ Subgroup.closure ({x, y} : Set G) ↔
      d ∈ Subgroup.closure ({⟨x, M.hx⟩, ⟨y, M.hy⟩} : Set ↥Bs) := by
    rw [← hmap, Subgroup.mem_map]
    constructor
    · rintro ⟨e, he, heq⟩
      have hed : e = d := Subtype.ext heq
      rw [hed] at he
      exact he
    · intro hd
      exact ⟨d, hd, rfl⟩
  rw [hmem]
  constructor
  · intro hd
    refine Subgroup.closure_induction
      (p := fun g _ => M.model (Additive.ofMul g) ∈ Submodule.span (ZMod p) {M.xV, M.yV})
      ?_ ?_ ?_ ?_ hd
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · change M.xV ∈ Submodule.span (ZMod p) {M.xV, M.yV}
        exact Submodule.mem_span_of_mem (by simp)
      · change M.yV ∈ Submodule.span (ZMod p) {M.xV, M.yV}
        exact Submodule.mem_span_of_mem (by simp)
    · rw [show Additive.ofMul (1 : ↥Bs) = 0 from rfl, map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [ofMul_mul, map_add]
      exact Submodule.add_mem _ ha hb
    · intro a _ ha
      rw [ofMul_inv, map_neg]
      exact Submodule.neg_mem _ ha
  · intro hd
    rw [Submodule.mem_span_pair] at hd
    obtain ⟨c, e, hce⟩ := hd
    have h1 : c • M.xV = M.model (Additive.ofMul ((⟨x, M.hx⟩ : ↥Bs) ^ c.val)) := by
      rw [show M.xV = M.model (Additive.ofMul (⟨x, M.hx⟩ : ↥Bs)) from rfl]
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      rw [Nat.cast_smul_eq_nsmul, ← ggQ2x_model_nsmul M c.val (⟨x, M.hx⟩ : ↥Bs),
        ← ofMul_pow]
    have h2 : e • M.yV = M.model (Additive.ofMul ((⟨y, M.hy⟩ : ↥Bs) ^ e.val)) := by
      rw [show M.yV = M.model (Additive.ofMul (⟨y, M.hy⟩ : ↥Bs)) from rfl]
      conv_lhs => rw [← ZMod.natCast_zmod_val e]
      rw [Nat.cast_smul_eq_nsmul, ← ggQ2x_model_nsmul M e.val (⟨y, M.hy⟩ : ↥Bs),
        ← ofMul_pow]
    have h3 : M.model (Additive.ofMul
        ((⟨x, M.hx⟩ : ↥Bs) ^ c.val * (⟨y, M.hy⟩ : ↥Bs) ^ e.val)) =
        M.model (Additive.ofMul d) := by
      rw [ofMul_mul, map_add, ← h1, ← h2, hce]
    have h4 : (⟨x, M.hx⟩ : ↥Bs) ^ c.val * (⟨y, M.hy⟩ : ↥Bs) ^ e.val = d :=
      Additive.ofMul.injective (M.model.injective h3)
    have hsx : (⟨x, M.hx⟩ : ↥Bs) ∈
        Subgroup.closure ({⟨x, M.hx⟩, ⟨y, M.hy⟩} : Set ↥Bs) :=
      Subgroup.mem_closure_of_mem (by simp)
    have hsy : (⟨y, M.hy⟩ : ↥Bs) ∈
        Subgroup.closure ({⟨x, M.hx⟩, ⟨y, M.hy⟩} : Set ↥Bs) :=
      Subgroup.mem_closure_of_mem (by simp)
    rw [← h4]
    exact Subgroup.mul_mem _ (pow_mem hsx c.val) (pow_mem hsy e.val)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_cartan_E7 (D : GGQ2Lin 3) (e : Fin 7 ≃ D.ι)
    (hE : D.coxeter = CoxeterMatrix.E₇.reindex e) (i j : Fin 7) :
    D.cartan (e i) (e j) = CartanMatrix.E 7 i j :=
  ggQ2xTLe_cartan_of_labels D e hE
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₇])
    (CartanMatrix.E 7)
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₇, CartanMatrix.E])
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₇, CartanMatrix.E])
    (by intro i; fin_cases i <;> decide) i j

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_cartan_E8 (D : GGQ2Lin 3) (e : Fin 8 ≃ D.ι)
    (hE : D.coxeter = CoxeterMatrix.E₈.reindex e) (i j : Fin 8) :
    D.cartan (e i) (e j) = CartanMatrix.E 8 i j :=
  ggQ2xTLe_cartan_of_labels D e hE
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₈])
    (CartanMatrix.E 8)
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₈, CartanMatrix.E])
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₈, CartanMatrix.E])
    (by intro i; fin_cases i <;> decide) i j

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2xCT_cartan_E6 (D : GGQ2Lin 3) (e : Fin 6 ≃ D.ι)
    (hE : D.coxeter = CoxeterMatrix.E₆.reindex e) (i j : Fin 6) :
    D.cartan (e i) (e j) = CartanMatrix.E 6 i j :=
  ggQ2xTLe_cartan_of_labels D e hE
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₆])
    (CartanMatrix.E 6)
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₆, CartanMatrix.E])
    (by
      intro i j hij h
      fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.E₆, CartanMatrix.E])
    (by intro i; fin_cases i <;> decide) i j

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggQ2fd_parabL_eq {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {D L J K : Subgroup G} (M : GGQTwoModel p Bs x y D L J K)
    (S : Set M.ι) :
    M.parabL S = (Subgroup.closure (M.simple '' S)).map (ggLin (p := p) M.model) := by
  rw [show M.parabL S = Subgroup.closure (M.toLin.simpleRefl '' S) from rfl,
    MonoidHom.map_closure, ggQ2x_image_eq]
  rfl

end CFSG.StandardType
