module

public import CFSG.LocalAnalysis.StandardType.GGQTwoModel
public import CFSG.LocalAnalysis.StandardType.GGQTwoPairsDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

structure GGQ2LDatum (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (Bs L : Subgroup G) (x : G) where
  Λ : Type
  [instFintype : Fintype Λ]
  [instDecEq : DecidableEq Λ]
  coxeter : CoxeterMatrix Λ
  cartan : Matrix Λ Λ ℤ
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module (ZMod p) V]
  model : Additive ↥Bs ≃+ V
  hx : x ∈ Bs
  simple : Λ → MulAut ↥Bs
  coroot : Λ → V
  root : Λ → Module.Dual (ZMod p) V
  isWeyl : GGIsWeylMatrix coxeter
  isCartan : GGIntCartan coxeter cartan
  pairing : ∀ i j, root i (coroot j) = (cartan i j : ZMod p)
  simple_apply : ∀ i w, ggLin (p := p) model (simple i) w = w - root i w • coroot i
  automizer_L : ggAutomizer L Bs = Subgroup.closure (Set.range simple)
  fixed_x : ggFixedSubmodule (p := p) model (ggAutomizer L Bs) =
    Submodule.span (ZMod p) {model (Additive.ofMul ⟨x, hx⟩)}

attribute [instance] GGQ2LDatum.instFintype GGQ2LDatum.instDecEq GGQ2LDatum.instAddCommGroup
  GGQ2LDatum.instModule

@[expose] def GGQ2LDatum.xV {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Bs L : Subgroup G}
    {x : G} (M : GGQ2LDatum p Bs L x) : M.V :=
  M.model (Additive.ofMul ⟨x, M.hx⟩)

@[expose] def GGQ2LDatum.coSpan {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Bs L : Subgroup G}
    {x : G} (M : GGQ2LDatum p Bs L x) : Submodule (ZMod p) M.V :=
  Submodule.span (ZMod p) (Set.range M.coroot)

@[expose] def GGQ2LDatum.rootMap {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Bs L : Subgroup G}
    {x : G} (M : GGQ2LDatum p Bs L x) : M.V →ₗ[ZMod p] (M.Λ → ZMod p) :=
  LinearMap.pi M.root

@[expose] def GGQ2LDatum.ShapeFull {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  x ∉ L ∧ LinearIndependent (ZMod p) M.coroot ∧ M.xV ∉ M.coSpan ∧
    M.coSpan ⊔ Submodule.span (ZMod p) {M.xV} = ⊤

@[expose] def GGQ2LDatum.ShapeA {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  x ∈ L ∧ LinearIndependent (ZMod p) M.coroot ∧ M.xV ∈ M.coSpan ∧
    Module.finrank (ZMod p) M.V = Fintype.card M.Λ + 1 ∧ Function.Surjective M.rootMap

@[expose] def GGQ2LDatum.ShapeB {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  x ∉ L ∧ Module.finrank (ZMod p) M.coSpan + 1 = Fintype.card M.Λ ∧ M.xV ∉ M.coSpan ∧
    M.coSpan ⊔ Submodule.span (ZMod p) {M.xV} = ⊤

@[expose] def GGQ2LDatum.ShapeC {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  x ∉ L ∧ Module.finrank (ZMod p) M.coSpan + 1 = Fintype.card M.Λ ∧ M.xV ∉ M.coSpan ∧
    Module.finrank (ZMod p) M.V = Fintype.card M.Λ + 1 ∧ Function.Surjective M.rootMap

@[expose] def GGQ2LDatum.ShapeD {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  x ∈ L ∧ LinearIndependent (ZMod p) M.coroot ∧ M.coSpan = ⊤

@[expose] def GGQ2LDatum.Shape {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Bs L : Subgroup G}
    {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  M.ShapeFull ∨ M.ShapeA ∨ M.ShapeB ∨ M.ShapeC ∨ M.ShapeD

@[expose] def GGQ2LDatum.HeartShape {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Bs L : Subgroup G} {x : G} (M : GGQ2LDatum p Bs L x) : Prop :=
  M.ShapeB ∨ M.ShapeD

@[expose] def GGQ2TBLabel (lab : LargeEvenLabel) : Prop :=
  (lab.tag = .twA ∧ 4 ≤ lab.rank) ∨ ((lab.tag = .B ∨ lab.tag = .C) ∧ 4 ≤ lab.rank) ∨
    (lab.tag = .D ∧ Even lab.rank ∧ 4 ≤ lab.rank) ∨ (lab.tag = .twD ∧ Odd lab.rank ∧ 4 ≤ lab.rank) ∨
    lab.tag = .F4 ∨ lab.tag = .twE6 ∨ lab.tag = .E7 ∨ lab.tag = .E8

@[expose] def GGQ2LabelWeyl (lab : LargeEvenLabel) {ι : Type} (M : CoxeterMatrix ι) : Prop :=
  match lab.tag with
  | .twA => ∃ e : Fin lab.rank ≃ ι, M = (CoxeterMatrix.A lab.rank).reindex e
  | .B | .C => ∃ e : Fin lab.rank ≃ ι, M = (CoxeterMatrix.B lab.rank).reindex e
  | .D | .twD => ∃ e : Fin lab.rank ≃ ι, M = (ggCoxeterMatrixD lab.rank).reindex e
  | .F4 => ∃ e : Fin 4 ≃ ι, M = CoxeterMatrix.F₄.reindex e
  | .twE6 => ∃ e : Fin 6 ≃ ι, M = CoxeterMatrix.E₆.reindex e
  | .E7 => ∃ e : Fin 7 ≃ ι, M = CoxeterMatrix.E₇.reindex e
  | .E8 => ∃ e : Fin 8 ≃ ι, M = CoxeterMatrix.E₈.reindex e
  | _ => False

@[expose] def GGQ2TableBI1Fail : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G},
    GGQTwoSetting p B Bs x L D J → p = 3 → ¬ GGQTwoI1 Bs D J → ∀ [Fact p.Prime],
      ∃ labL : LargeEvenLabel, GGLabQTwo p labL ∧ GGQ2TBLabel labL ∧
        LargeEvenMarking L (fun lab _ _ _ _ _ => lab = labL) ∧
        ∃ M : GGQ2LDatum p Bs L x, GGQ2LabelWeyl labL M.coxeter ∧ M.Shape ∧
          (Module.finrank (ZMod p) M.V ≤ Fintype.card M.Λ →
            (labL.tag = .twA ∧ 3 ∣ labL.rank + 1) ∨ labL.tag = .twE6)

end CFSG.StandardType

end

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public theorem ggQ2s08rN_coroot_ne_zero (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) :
    M.coroot i ≠ 0 := by
  intro h
  have h2 : M.root i (M.coroot i) = 0 := by rw [h, map_zero]
  rw [M.pairing, M.isCartan.1 i] at h2
  have h3 : ((2 : ℤ) : ZMod 3) = (2 : ZMod 3) := by norm_num
  rw [h3] at h2
  exact (by decide : (2 : ZMod 3) ≠ 0) h2

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public lemma ggQ2S08_root_xV (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) : M.root i M.xV = 0 := by
  have hxV_fixed : M.xV ∈ ggFixedSubmodule (p := 3) M.model (ggAutomizer L Bs) := by
    rw [M.fixed_x]
    exact Submodule.subset_span (Set.mem_singleton M.xV)
  have hmem : M.simple i ∈ ggAutomizer L Bs := by
    rw [M.automizer_L]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  have hfix : ggLin (p := 3) M.model (M.simple i) M.xV = M.xV :=
    (mem_ggFixedSubmodule_iff.mp hxV_fixed) (M.simple i) hmem
  rw [M.simple_apply i M.xV] at hfix
  have h0 : (M.root i M.xV) • M.coroot i = 0 := sub_eq_self.mp hfix
  have h2 : (M.root i M.xV) * (M.cartan i i : ZMod 3) = 0 := by
    have := congrArg (fun w => M.root i w) h0
    simpa [map_smul, M.pairing i i, smul_eq_mul, RingHom.id_apply] using this
  have hc2 : (M.cartan i i : ZMod 3) = 2 := by
    rw [M.isCartan.1 i]
    norm_num
  rw [hc2] at h2
  exact (mul_eq_zero.mp h2).resolve_right (by decide : (2 : ZMod 3) ≠ 0)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public theorem ggQ2s08rN_cartan_eq_neg_one_of_cox_three (M : GGQ2LDatum 3 Bs L x)
    {i j : M.Λ} (hij : i ≠ j) (h : M.coxeter i j = 3) :
    M.cartan i j = -1 ∧ M.cartan j i = -1 := by
  rcases M.isCartan.2 i j hij with ⟨h2, -, -⟩ | ⟨-, h1, h2⟩ | ⟨h2, -, -⟩ | ⟨h2, -, -⟩
  · exfalso; omega
  · exact ⟨h1, h2⟩
  · exfalso; omega
  · exfalso; omega

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public theorem ggQ2s08rN_mem_automizer (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) :
    M.simple i ∈ ggAutomizer L Bs := by
  rw [M.automizer_L]
  exact Subgroup.subset_closure (Set.mem_range_self i)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public theorem ggQ2s08rN_cartan_eq_zero_of_cox_two (M : GGQ2LDatum 3 Bs L x)
    {i j : M.Λ} (hij : i ≠ j) (h : M.coxeter i j = 2) :
    M.cartan i j = 0 ∧ M.cartan j i = 0 := by
  rcases M.isCartan.2 i j hij with ⟨-, h1, h2⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨h3, -, -⟩
  · exact ⟨h1, h2⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public lemma ggQ2S08_mem_span_xV (M : GGQ2LDatum 3 Bs L x) (v : M.V)
    (h : ∀ i, M.root i v = 0) : v ∈ Submodule.span (ZMod 3) {M.xV} := by
  have hfix : ∀ i, ggLin (p := 3) M.model (M.simple i) v = v := by
    intro i
    rw [M.simple_apply i v, h i, zero_smul, sub_zero]
  let H : Subgroup (MulAut ↥Bs) :=
    { carrier := {φ | ggLin (p := 3) M.model φ v = v}
      one_mem' := by
        simp only [Set.mem_ofPred_eq]
        rw [map_one]
        rfl
      mul_mem' := by
        intro φ ψ hφ hψ
        simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
        rw [map_mul, mul_apply_eq_comp, hψ, hφ]
      inv_mem' := by
        intro φ hφ
        simp only [Set.mem_ofPred_eq] at hφ ⊢
        apply (ggLin (p := 3) M.model φ).injective
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        rw [hφ]
        rfl }
  have hle : Subgroup.closure (Set.range M.simple) ≤ H := by
    rw [Subgroup.closure_le]
    rintro φ ⟨i, rfl⟩
    exact hfix i
  have hmem : v ∈ ggFixedSubmodule (p := 3) M.model (ggAutomizer L Bs) := by
    rw [mem_ggFixedSubmodule_iff]
    intro φ hφ
    rw [M.automizer_L] at hφ
    exact hle hφ
  rw [M.fixed_x] at hmem
  exact hmem

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public lemma ggQ2S08_root_sum (M : GGQ2LDatum 3 Bs L x) {ℓ : ℕ} (e : Fin ℓ ≃ M.Λ)
    (C₀ : Matrix (Fin ℓ) (Fin ℓ) ℤ) (hC : ∀ i j, M.cartan (e i) (e j) = C₀ i j)
    (y : Fin ℓ → ZMod 3) (i : Fin ℓ) :
    M.root (e i) (∑ j, y j • M.coroot (e j)) = ∑ j, (C₀ i j : ZMod 3) * y j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, M.pairing, hC, smul_eq_mul, mul_comm]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggNG_card_Bs {G : Type} [Group G] [Finite G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) :
    Nat.card ↥Bs = 3 ^ Module.finrank (ZMod 3) M.V := by
  have hE : Finite (Additive ↥Bs) :=
    Finite.of_injective (Additive.ofMul.symm : Additive ↥Bs → ↥Bs)
      Additive.ofMul.symm.injective
  have hVfin : Finite M.V :=
    Finite.of_injective (M.model.toEquiv.symm : M.V → Additive ↥Bs)
      M.model.toEquiv.symm.injective
  have hVft : Fintype M.V := Fintype.ofFinite M.V
  have hNZ : NeZero 3 := ⟨by norm_num⟩
  have hcard : Nat.card ↥Bs = Nat.card M.V :=
    Nat.card_congr (Additive.ofMul.trans M.model.toEquiv)
  rw [hcard, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public theorem ggQ2s08rN_coroot_not_mem (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) :
    M.coroot i ∉ Submodule.span (ZMod 3) {M.xV} := by
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h2 : M.root i (M.coroot i) = 0 := by
    rw [← hc, map_smul, ggQ2S08_root_xV M i, smul_zero]
  rw [M.pairing, M.isCartan.1 i] at h2
  have h3 : ((2 : ℤ) : ZMod 3) = (2 : ZMod 3) := by norm_num
  rw [h3] at h2
  exact (by decide : (2 : ZMod 3) ≠ 0) h2

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G} {L : Subgroup G} {x : G}

public lemma _root_.CFSG.StandardType.GGQ2LDatum.exists_cartan_ker_of_xV_mem (M : GGQ2LDatum 3 Bs L x)
    (hx0 : M.xV ≠ 0) (hxH : M.xV ∈ M.coSpan) :
    ∃ c : M.Λ → ZMod 3, c ≠ 0 ∧
      ∀ i, ∑ j, (M.cartan i j : ZMod 3) * c j = 0 := by
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp hxH
  have hc0 : c ≠ 0 := by
    intro h0
    apply hx0
    have h := hc_eq
    rw [h0] at h
    simpa using h.symm
  refine ⟨c, hc0, ?_⟩
  intro i
  have h := congrArg (M.root i) hc_eq
  rw [ggQ2S08_root_xV M i, map_sum] at h
  rw [Finset.sum_congr rfl (fun j _ => by rw [map_smul, M.pairing, smul_eq_mul])] at h
  rw [Finset.sum_congr rfl (fun j _ => by rw [mul_comm])] at h
  exact h

end CFSG.StandardType
