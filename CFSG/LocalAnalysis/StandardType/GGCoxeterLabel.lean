module

public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelAut
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.StandardType

open Module CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def GGIntCartan {Γ : Type*} (M : CoxeterMatrix Γ) (C : Matrix Γ Γ ℤ) : Prop :=
  (∀ i, C i i = 2) ∧ ∀ i j, i ≠ j →
    (M i j = 2 ∧ C i j = 0 ∧ C j i = 0) ∨ (M i j = 3 ∧ C i j = -1 ∧ C j i = -1) ∨
      (M i j = 4 ∧ C i j * C j i = 2 ∧ C i j < 0 ∧ C j i < 0) ∨
      (M i j = 6 ∧ C i j * C j i = 3 ∧ C i j < 0 ∧ C j i < 0)

theorem GGIntCartan.eq_zero_symm {Γ : Type*} {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (hC : GGIntCartan M C) {a b : Γ} (hab : a ≠ b) (h : C b a = 0) : C a b = 0 := by
  rcases hC.2 a b hab with ⟨-, h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
  · exact h1
  · rw [h] at h2; exact absurd h2 (by norm_num)
  · rw [h] at h2; exact absurd h2 (lt_irrefl 0)
  · rw [h] at h2; exact absurd h2 (lt_irrefl 0)

section Lift

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Type*}

theorem isLiftable_reflection_of_intCartan {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (hC : GGIntCartan M C) (h : Γ → V) (α : Γ → Module.Dual R V) (hα : ∀ i, α i (h i) = 2)
    (hP : ∀ i j, α i (h j) = (C i j : R)) :
    M.IsLiftable (fun i => reflection (hα i)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one]
    exact LinearEquiv.ext fun z => involutive_reflection (hα i) z
  · rcases hC.2 i j hij with ⟨hm, h1, h2⟩ | ⟨hm, h1, h2⟩ | ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩
    · rw [hm]
      exact reflection_mul_reflection_pow_two _ _ (by rw [hP, h1, Int.cast_zero])
        (by rw [hP, h2, Int.cast_zero])
    · rw [hm]
      exact reflection_mul_reflection_pow_three _ _ (by rw [hP, hP, h1, h2]; norm_num)
    · rw [hm]
      exact reflection_mul_reflection_pow_four _ _ (by rw [hP, hP, ← Int.cast_mul, h1]; norm_num)
    · rw [hm]
      exact reflection_mul_reflection_pow_six _ _ (by rw [hP, hP, ← Int.cast_mul, h1]; norm_num)

end Lift

section Recognition

variable {G : Type} [Group G] {p : ℕ} {Bs : Subgroup G}

theorem ggWeylReflectionGroup_of_lift {Γ : Type} {M : CoxeterMatrix Γ} (hM : GGIsWeylMatrix M)
    (φ : Γ → MulAut ↥Bs) (hφ : M.IsLiftable φ) (hrefl : ∀ i, GGIsReflection p (φ i))
    (hinj : Function.Injective (M.toCoxeterSystem.lift ⟨φ, hφ⟩)) :
    GGWeylReflectionGroup p (Subgroup.closure (Set.range φ)) := by
  set F := M.toCoxeterSystem.lift ⟨φ, hφ⟩ with hF
  have hsimple : ∀ i, F (M.simple i) = φ i := fun i => by
    rw [← CoxeterMatrix.toCoxeterSystem_simple, hF, CoxeterSystem.lift_apply_simple]
  have hrange : F.range = Subgroup.closure (Set.range φ) := by
    rw [MonoidHom.range_eq_map, ← M.toCoxeterSystem.subgroupClosure_range_simple,
      MonoidHom.map_closure, ← Set.range_comp]
    rw [show (⇑F ∘ M.toCoxeterSystem.simple) = φ from funext hsimple]
  refine ⟨Γ, M, hM, (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange),
    fun i => ?_⟩
  have hval : (((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
      (M.simple i) : ↥(Subgroup.closure (Set.range φ))) : MulAut ↥Bs) = φ i := by
    rw [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply,
      hsimple]
  rw [hval]
  exact hrefl i

end Recognition

@[expose] def GGCartanFaithfulInput : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (Γ : Type) (M : CoxeterMatrix Γ) (C : Matrix Γ Γ ℤ),
    GGIsWeylMatrix M → ∀ (hC : GGIntCartan M C) (V : Type) [AddCommGroup V] [Module (ZMod p) V]
      (h : Γ → V) (α : Γ → Module.Dual (ZMod p) V) (hα : ∀ i, α i (h i) = 2)
      (hP : ∀ i j, α i (h j) = (C i j : ZMod p)), LinearIndependent (ZMod p) h →
      Function.Injective (M.toCoxeterSystem.lift
        ⟨fun i => reflection (hα i), isLiftable_reflection_of_intCartan hC h α hα hP⟩)

section Main

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}

theorem ggReflection_linearIndependent_of_noTransvection (hp2 : p ≠ 2)
    (hNT : GGNoTransvection p Bs) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ι : Additive ↥Bs ≃+ V) {φ ψ : MulAut ↥Bs} (hφ : φ ∈ ggInduced ⊤ Bs)
    (hψ : ψ ∈ ggInduced ⊤ Bs) (hne : φ ≠ ψ) {x y : V} {f g : Module.Dual (ZMod p) V}
    (hfx : f x = 2) (hgy : g y = 2) (hLφ : ggLin (p := p) ι φ = reflection hfx)
    (hLψ : ggLin (p := p) ι ψ = reflection hgy) :
    LinearIndependent (ZMod p) ![x, y] ∧ LinearIndependent (ZMod p) ![f, g] := by
  have : NeZero (2 : ZMod p) := ⟨two_ne_zero_of_ne_two hp2⟩
  rcases linearIndependent_and_or_exists_transvection hfx hgy with hind | ⟨w, θ, hθw, hT⟩
  · exact hind
  · exfalso
    have key : w = 0 ∨ θ = 0 → False := by
      intro h0
      have h1 : ggLin (p := p) ι (φ * ψ) = 1 := by
        refine LinearEquiv.ext fun v => ?_
        rw [map_mul, hLφ, hLψ, hT]
        rcases h0 with rfl | rfl <;> simp
      have h2 : ggLin (p := p) ι (ψ * ψ) = 1 := by
        refine LinearEquiv.ext fun v => ?_
        rw [map_mul, hLψ, mul_apply_eq_comp, involutive_reflection hgy v]
        rfl
      have e1 : φ * ψ = 1 := ggLin_injective ι (by rw [h1, map_one])
      have e2 : ψ * ψ = 1 := ggLin_injective ι (by rw [h2, map_one])
      exact hne (by rw [eq_inv_of_mul_eq_one_left e1, inv_eq_of_mul_eq_one_left e2])
    by_cases hw : w = 0
    · exact key (Or.inl hw)
    by_cases hθ : θ = 0
    · exact key (Or.inr hθ)
    exact hNT (φ * ψ) (mul_mem_ggInduced hφ hψ)
      (ggIsTransvection_of_apply ι hw hθ hθw fun v => by rw [map_mul, hLφ, hLψ, hT])

theorem ggReflection_mul_pow_eq_one_iff (hp2 : p ≠ 2) (hNT : GGNoTransvection p Bs)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (ι : Additive ↥Bs ≃+ V)
    {φ ψ : MulAut ↥Bs} (hφ : φ ∈ ggInduced ⊤ Bs) (hψ : ψ ∈ ggInduced ⊤ Bs) (hne : φ ≠ ψ)
    {x y : V} {f g : Module.Dual (ZMod p) V} (hfx : f x = 2) (hgy : g y = 2)
    (hLφ : ggLin (p := p) ι φ = reflection hfx) (hLψ : ggLin (p := p) ι ψ = reflection hgy)
    (hu : f y ≠ 0) (hv : g x ≠ 0) (m : ℕ) :
    (φ * ψ) ^ m = 1 ↔
      ggCoxA (ZMod p) m (f y * g x - 2) = 0 ∧ ggCoxB (ZMod p) m (f y * g x - 2) = 0 := by
  obtain ⟨hxy, hfg⟩ := ggReflection_linearIndependent_of_noTransvection hp2 hNT ι hφ hψ hne hfx
    hgy hLφ hLψ
  rw [← reflection_mul_reflection_pow_eq_one_iff_of_ne_zero hfx hgy hxy hfg hu hv m, ← hLφ, ← hLψ,
    ← map_mul, ← map_pow]
  exact ⟨fun h => by rw [h, map_one], fun h => ggLin_injective ι (by rw [h, map_one])⟩

theorem ggWeylReflectionGroup_of_label (hp2 : p ≠ 2) (hNT : GGNoTransvection p Bs)
    (hF : GGCartanFaithfulInput) {Γ : Type} {M : CoxeterMatrix Γ} (hM : GGIsWeylMatrix M)
    {C : Matrix Γ Γ ℤ} (hC : GGIntCartan M C) (φ : Γ → MulAut ↥Bs)
    (hφ : ∀ i, φ i ∈ ggInduced ⊤ Bs) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (ι : Additive ↥Bs ≃+ V) (h : Γ → V) (α : Γ → Module.Dual (ZMod p) V)
    (hα : ∀ i, α i (h i) = 2) (hlin : ∀ i, ggLin (p := p) ι (φ i) = reflection (hα i))
    (hind : LinearIndependent (ZMod p) h) (a b : Γ)
    (hP : ∀ i j, (i, j) ≠ (b, a) → α i (h j) = (C i j : ZMod p)) (hCba : C b a = 0) :
    GGWeylReflectionGroup p (Subgroup.closure (Set.range φ)) := by
  have hPall : ∀ i j, α i (h j) = (C i j : ZMod p) := by
    intro i j
    by_cases hij : (i, j) = (b, a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      by_cases hab : j = i
      · subst hab
        rw [hα, hC.1]
        norm_num
      · have hu : α j (h i) = 0 := by
          rw [hP j i (fun h' => hab (Prod.mk.inj h').1), hC.eq_zero_symm hab hCba,
            Int.cast_zero]
        rw [hCba, Int.cast_zero]
        exact ggCross_eq_zero_of_noTransvection hp2 hNT ι (hφ j) (hφ i) (hα j) (hα i)
          (hlin j) (hlin i) hu
    · exact hP i j hij
  have hlinL := isLiftable_reflection_of_intCartan hC h α hα hPall
  have hφL : M.IsLiftable φ := by
    intro i j
    apply ggLin_injective (p := p) ι
    rw [map_pow, map_mul, hlin, hlin, map_one]
    exact hlinL i j
  refine ggWeylReflectionGroup_of_lift hM φ hφL
    (fun i => ggIsReflection_of_eq_reflection hp2 ι (hα i) (hlin i)) ?_
  have hinjL := hF p Fact.out hp2 Γ M C hM hC V h α hα hPall hind
  have hcomp : (ggLin (p := p) ι).comp (M.toCoxeterSystem.lift ⟨φ, hφL⟩) =
      M.toCoxeterSystem.lift ⟨_, hlinL⟩ := by
    refine M.toCoxeterSystem.ext_simple fun i => ?_
    rw [MonoidHom.comp_apply, CoxeterSystem.lift_apply_simple, CoxeterSystem.lift_apply_simple,
      hlin]
  intro w₁ w₂ hw
  apply hinjL
  rw [← hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, hw]

theorem ggWeylReflectionGroup_sup_of_label (hp2 : p ≠ 2) (hNT : GGNoTransvection p Bs)
    (hF : GGCartanFaithfulInput) {Λ : Type} {M : CoxeterMatrix (Option Λ)}
    (hM : GGIsWeylMatrix M) {C : Matrix (Option Λ) (Option Λ) ℤ} (hC : GGIntCartan M C)
    (φ : Option Λ → MulAut ↥Bs) (hφ : ∀ i, φ i ∈ ggInduced ⊤ Bs) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (ι : Additive ↥Bs ≃+ V) (h : Option Λ → V)
    (α : Option Λ → Module.Dual (ZMod p) V) (hα : ∀ i, α i (h i) = 2)
    (hlin : ∀ i, ggLin (p := p) ι (φ i) = reflection (hα i))
    (hind : LinearIndependent (ZMod p) h) (b : Λ)
    (hP : ∀ i j, (i, j) ≠ (some b, none) → α i (h j) = (C i j : ZMod p))
    (hCba : C (some b) none = 0) {L K : Subgroup G}
    (hL : ggAutomizer L Bs = Subgroup.closure (Set.range fun i : Λ => φ (some i)))
    (hK : ggAutomizer K Bs = Subgroup.closure
      (Set.range (fun j : {j : Λ // j ≠ b} => φ (some j)) ∪ {φ none})) :
    GGWeylReflectionGroup p (ggAutomizer L Bs ⊔ ggAutomizer K Bs) := by
  have hrange : (Set.range fun i : Λ => φ (some i)) ∪
      (Set.range (fun j : {j : Λ // j ≠ b} => φ (some j)) ∪ {φ none}) = Set.range φ := by
    ext ψ
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Subtype.exists]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, -, rfl⟩ | rfl)
      · exact ⟨some i, rfl⟩
      · exact ⟨some j, rfl⟩
      · exact ⟨none, rfl⟩
    · rintro ⟨i | i, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨i, rfl⟩
  rw [hL, hK, ← Subgroup.closure_union, hrange]
  exact ggWeylReflectionGroup_of_label hp2 hNT hF hM hC φ hφ ι h α hα hlin hind none (some b) hP
    hCba

end Main

end CFSG.StandardType

end

namespace CFSG.StandardType.FrameRoute

public theorem ggIntCartan_transpose {Γ : Type*} {M : CoxeterMatrix Γ} {C : Matrix Γ Γ ℤ}
    (h : GGIntCartan M C) : GGIntCartan M C.transpose := by
  refine ⟨fun i => by simpa using h.1 i, fun i j hij => ?_⟩
  simp only [Matrix.transpose_apply]
  rcases h.2 i j hij with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h3, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by rw [mul_comm]; exact h2, h4, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, by rw [mul_comm]; exact h2, h4, h3⟩))

end CFSG.StandardType.FrameRoute

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem pnx_ggIntCartan_F4 : GGIntCartan CoxeterMatrix.F₄ (Tag.cartan .F4) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end CFSG.StandardType

namespace CFSG.StandardType
variable {ι : Type}

public theorem ggIntCartan_three {M : CoxeterMatrix ι} {C : Matrix ι ι ℤ} (hC : GGIntCartan M C)
    {a b : ι} (hab : a ≠ b) (hm : M a b = 3) : C a b = -1 ∧ C b a = -1 := by
  rcases hC.2 a b hab with ⟨h2, -⟩ | ⟨-, h1, h2⟩ | ⟨h4, -, -, -⟩ | ⟨h6, -, -, -⟩
  · exfalso; omega
  · exact ⟨h1, h2⟩
  · exfalso; omega
  · exfalso; omega

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem pnx_ggIntCartan_E8 : GGIntCartan CoxeterMatrix.E₈ (Tag.cartan .E8) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem pnx_ggIntCartan_E7 : GGIntCartan CoxeterMatrix.E₇ (Tag.cartan .E7) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end CFSG.StandardType

namespace CFSG.StandardType

public theorem l6aF_ggIntCartan_two {ι : Type} {M : CoxeterMatrix ι} {C : Matrix ι ι ℤ}
    (hC : GGIntCartan M C) {a b : ι} (hab : a ≠ b) (hm : M a b = 2) :
    C a b = 0 ∧ C b a = 0 := by
  rcases hC.2 a b hab with ⟨-, h1, h2⟩ | ⟨h3, -, -⟩ | ⟨h4, -, -, -⟩ | ⟨h6, -, -, -⟩
  · exact ⟨h1, h2⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end CFSG.StandardType

namespace CFSG.StandardType

public theorem l05nTn_cartan_eq_zero_iff {Λ : Type} {M : CoxeterMatrix Λ} {C : Matrix Λ Λ ℤ}
    (hC : GGIntCartan M C) {i j : Λ} (hij : i ≠ j) : C i j = 0 ↔ M.M i j = 2 := by
  constructor
  · intro h
    rcases hC.2 i j hij with ⟨hm, -⟩ | ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩
    · exact hm
    · rw [h] at h1; exact absurd h1 (by norm_num)
    · rw [h, zero_mul] at h1; exact absurd h1 (by norm_num)
    · rw [h, zero_mul] at h1; exact absurd h1 (by norm_num)
  · intro h
    rcases hC.2 i j hij with ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩ | ⟨hm, h1, -⟩
    · exact h1
    · exact absurd (hm.symm.trans h) (by norm_num)
    · exact absurd (hm.symm.trans h) (by norm_num)
    · exact absurd (hm.symm.trans h) (by norm_num)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem pnx_ggIntCartan_E6 : GGIntCartan CoxeterMatrix.E₆ (Tag.cartan .E6) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2gc_F4_coxeter {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : CoxeterMatrix ι) (C : Matrix ι ι ℤ) (h : GGIntCartan N C)
    (a : ι) (e : Fin 4 ≃ {k // k ≠ a})
    (hC : (∀ i j : Fin 4, C (e i) (e j) = CartanMatrix.F₄ i j) ∨
          (∀ i j : Fin 4, C (e i) (e j) = CartanMatrix.F₄ j i)) :
    ∀ i j : Fin 4, N (e i) (e j) = CoxeterMatrix.F₄ i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    exact (CoxeterMatrix.diagonal N (e i)).trans
      (CoxeterMatrix.diagonal CoxeterMatrix.F₄ i).symm
  · have hne : (e i : ι) ≠ (e j : ι) := fun hh => hij (e.injective (Subtype.ext hh))
    have h2 := h.2 (e i) (e j) hne
    rcases hC with hC | hC <;>
      (fin_cases i <;> fin_cases j <;>
        (rcases h2 with ⟨hm, hcond⟩ | ⟨hm, hcond⟩ | ⟨hm, hcond⟩ | ⟨hm, hcond⟩ <;>
          first
            | (rw [hm]; decide +kernel)
            | (exfalso; simp only [hC] at hcond; revert hcond; decide +kernel)))

end CFSG.StandardType
