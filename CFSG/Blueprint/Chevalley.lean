module

public import Mathlib

public noncomputable section

namespace CFSG.Blueprint.Chevalley

inductive Tag
  | G2 | F4 | D4 | E6 | E7 | E8
  deriving DecidableEq, Repr

namespace Tag

@[expose] def rank : Tag → ℕ
  | G2 => 2
  | F4 => 4
  | D4 => 4
  | E6 => 6
  | E7 => 7
  | E8 => 8

@[expose] def cartanE (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j =>
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 3) ∨
        (i.val = 3 ∧ j.val = 1) ∨ (2 ≤ i.val ∧ j.val = i.val + 1) ∨
        (2 ≤ j.val ∧ i.val = j.val + 1) then -1
    else 0

@[expose] def cartan : (τ : Tag) → Matrix (Fin τ.rank) (Fin τ.rank) ℤ
  | G2 => !![2, -1; -3, 2]
  | F4 => !![2, -1, 0, 0; -1, 2, -1, 0; 0, -2, 2, -1; 0, 0, -1, 2]
  | D4 => !![2, 0, -1, 0; 0, 2, -1, 0; -1, -1, 2, -1; 0, 0, -1, 2]
  | E6 => cartanE 6
  | E7 => cartanE 7
  | E8 => cartanE 8

@[expose] def symmetrizer : (τ : Tag) → Matrix (Fin τ.rank) (Fin τ.rank) ℤ
  | G2 => Matrix.diagonal ![3, 1]
  | F4 => Matrix.diagonal ![2, 2, 1, 1]
  | D4 => 1
  | E6 => 1
  | E7 => 1
  | E8 => 1

@[expose] def symmetrizedCartan (τ : Tag) : Matrix (Fin τ.rank) (Fin τ.rank) ℤ :=
  τ.symmetrizer * τ.cartan

end Tag

@[expose] def reflect (τ : Tag) (i : Fin τ.rank) (v : Fin τ.rank → ℤ) : Fin τ.rank → ℤ :=
  v - (∑ j, τ.cartan i j * v j) • Pi.single i 1

inductive IsRoot (τ : Tag) : (Fin τ.rank → ℤ) → Prop
  | basis (j : Fin τ.rank) : IsRoot τ (Pi.single j 1)
  | reflect (i : Fin τ.rank) {v : Fin τ.rank → ℤ} : IsRoot τ v → IsRoot τ (reflect τ i v)

@[expose] def height {τ : Tag} (v : Fin τ.rank → ℤ) : ℤ :=
  ∑ j, v j

abbrev Label (τ : Tag) : Type :=
  Fin τ.rank ⊕ {v : Fin τ.rank → ℤ // IsRoot τ v}

abbrev RootModule (τ : Tag) (R : Type*) [CommRing R] : Type _ :=
  Label τ →₀ R

@[expose] def Label.weight {τ : Tag} : Label τ → ℤ
  | .inl _ => 0
  | .inr α => height α.1

@[expose] def Label.Precedes {τ : Tag} (a b : Label τ) : Prop :=
  b.weight < a.weight ∨
    (a.weight = b.weight ∧
      match a, b with
      | .inl i, .inl j => i < j
      | .inr α, .inr β => toLex α.1 < toLex β.1
      | _, _ => False)

variable (τ : Tag) (R : Type*) [CommRing R]

@[expose] def hVec (i : Fin τ.rank) : RootModule τ R :=
  Finsupp.single (Sum.inl i) 1

open Classical in
@[expose] def rootVec (β : Fin τ.rank → ℤ) : RootModule τ R :=
  if h : IsRoot τ β then Finsupp.single (Sum.inr ⟨β, h⟩) 1 else 0

@[expose] def stringUp (i : Fin τ.rank) (α : Fin τ.rank → ℤ) : ℕ :=
  sSup {k : ℕ | IsRoot τ (α + (k : ℤ) • Pi.single i 1)}

@[expose] def stringDown (i : Fin τ.rank) (α : Fin τ.rank → ℤ) : ℕ :=
  sSup {k : ℕ | IsRoot τ (α - (k : ℤ) • Pi.single i 1)}

open Classical in
@[expose] def xOp (i : Fin τ.rank) (c : R) : Module.End R (RootModule τ R) :=
  Finsupp.linearCombination R fun b =>
    match b with
    | .inl j => hVec τ R j + (((τ.cartan j i).natAbs : R) * c) • rootVec τ R (Pi.single i 1)
    | .inr α =>
      if α.1 = Pi.single i 1 then Finsupp.single (Sum.inr α) 1
      else if α.1 = -Pi.single i 1 then
        Finsupp.single (Sum.inr α) 1 + c • hVec τ R i + c ^ 2 • rootVec τ R (Pi.single i 1)
      else
        ∑ k ∈ Finset.range (stringUp τ i α.1 + 1),
          (((stringDown τ i α.1 + k).choose k : R) * c ^ k) •
            rootVec τ R (α.1 + (k : ℤ) • Pi.single i 1)

open Classical in
@[expose] def yOp (i : Fin τ.rank) (c : R) : Module.End R (RootModule τ R) :=
  Finsupp.linearCombination R fun b =>
    match b with
    | .inl j => hVec τ R j + (((τ.cartan j i).natAbs : R) * c) • rootVec τ R (-Pi.single i 1)
    | .inr α =>
      if α.1 = -Pi.single i 1 then Finsupp.single (Sum.inr α) 1
      else if α.1 = Pi.single i 1 then
        Finsupp.single (Sum.inr α) 1 + c • hVec τ R i + c ^ 2 • rootVec τ R (-Pi.single i 1)
      else
        ∑ k ∈ Finset.range (stringDown τ i α.1 + 1),
          (((stringUp τ i α.1 + k).choose k : R) * c ^ k) •
            rootVec τ R (α.1 - (k : ℤ) • Pi.single i 1)

abbrev ModGL (K : Type*) [Field K] : Type _ :=
  LinearMap.GeneralLinearGroup K (RootModule τ K)

@[expose] def adjointGroup (K : Type*) [Field K] : Subgroup (ModGL τ K) :=
  Subgroup.closure {g | ∃ (i : Fin τ.rank) (c : K),
    (g : Module.End K (RootModule τ K)) = xOp τ K i c ∨
      (g : Module.End K (RootModule τ K)) = yOp τ K i c}

inductive TwistTag
  | E6 | D4
  deriving DecidableEq, Repr

namespace TwistTag

@[expose] def tag : TwistTag → Tag
  | E6 => .E6
  | D4 => .D4

@[expose] def perm : (t : TwistTag) → Equiv.Perm (Fin t.tag.rank)
  | E6 => (Equiv.swap 0 5 * Equiv.swap 2 4 : Equiv.Perm (Fin 6))
  | D4 => (Equiv.swap 0 1 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))

@[expose] def order : TwistTag → ℕ
  | E6 => 2
  | D4 => 3

end TwistTag

@[expose] def permLattice {τ : Tag} (π : Equiv.Perm (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    Fin τ.rank → ℤ :=
  v ∘ π.symm

theorem permLattice_single {τ : Tag} (π : Equiv.Perm (Fin τ.rank)) (i : Fin τ.rank) :
    permLattice π (Pi.single i 1) = Pi.single (π i) 1 := by
  ext j
  simp only [permLattice, Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

theorem permLattice_reflect {τ : Tag} {π : Equiv.Perm (Fin τ.rank)}
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    permLattice π (reflect τ i v) = reflect τ (π i) (permLattice π v) := by
  have hsum : ∑ j, τ.cartan (π i) j * (v ∘ π.symm) j = ∑ j, τ.cartan i j * v j := by
    rw [← Equiv.sum_comp π]
    simp [hπ]
  simp only [reflect, permLattice, hsum]
  ext j
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Equiv.symm_apply_eq]

theorem IsRoot.permLattice {τ : Tag} {π : Equiv.Perm (Fin τ.rank)}
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) :
    IsRoot τ (Chevalley.permLattice π v) := by
  induction hv with
  | basis j => rw [permLattice_single]; exact .basis _
  | reflect i _ ih => rw [permLattice_reflect hπ]; exact .reflect _ ih

theorem cartan_perm_symm {τ : Tag} {π : Equiv.Perm (Fin τ.rank)}
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) (i j : Fin τ.rank) :
    τ.cartan (π.symm i) (π.symm j) = τ.cartan i j := by
  simpa using (hπ (π.symm i) (π.symm j)).symm

theorem TwistTag.cartan_submatrix (t : TwistTag) :
    t.tag.cartan.submatrix t.perm t.perm = t.tag.cartan := by
  cases t <;> decide

theorem TwistTag.cartan_perm (t : TwistTag) (i j : Fin t.tag.rank) :
    t.tag.cartan (t.perm i) (t.perm j) = t.tag.cartan i j :=
  congrFun (congrFun t.cartan_submatrix i) j

@[expose] def labelPerm {τ : Tag} (π : Equiv.Perm (Fin τ.rank))
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j) : Label τ ≃ Label τ where
  toFun
    | .inl i => .inl (π i)
    | .inr α => .inr ⟨permLattice π α.1, α.2.permLattice hπ⟩
  invFun
    | .inl i => .inl (π.symm i)
    | .inr α => .inr ⟨permLattice π.symm α.1, α.2.permLattice (cartan_perm_symm hπ)⟩
  left_inv := by
    rintro (i | ⟨α, hα⟩)
    · simp
    · simp only [Sum.inr.injEq, Subtype.mk.injEq]
      ext j; simp [permLattice]
  right_inv := by
    rintro (i | ⟨α, hα⟩)
    · simp
    · simp only [Sum.inr.injEq, Subtype.mk.injEq]
      ext j; simp [permLattice]

@[expose] def diagramMap (t : TwistTag) (K : Type*) [Field K] : ModGL t.tag K :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (Finsupp.domLCongr (labelPerm t.perm t.cartan_perm))

theorem diagramMap_hVec (t : TwistTag) (K : Type*) [Field K] (i : Fin t.tag.rank) :
    (diagramMap t K : Module.End K (RootModule t.tag K)) (hVec t.tag K i) =
      hVec t.tag K (t.perm i) := by
  simp [diagramMap, hVec, labelPerm]

theorem diagramMap_rootVec (t : TwistTag) (K : Type*) [Field K] (α : Fin t.tag.rank → ℤ)
    (hα : IsRoot t.tag α) :
    (diagramMap t K : Module.End K (RootModule t.tag K)) (rootVec t.tag K α) =
      rootVec t.tag K (permLattice t.perm α) := by
  simp [diagramMap, rootVec, hα, hα.permLattice t.cartan_perm, labelPerm]

variable {τ R}

@[expose] def entrywise (σ : R →+* R) (A : Module.End R (RootModule τ R)) :
    Module.End R (RootModule τ R) :=
  Finsupp.linearCombination R fun b => Finsupp.mapRange σ σ.map_zero (A (Finsupp.single b 1))

theorem entrywise_single (σ : R →+* R) (A : Module.End R (RootModule τ R)) (b : Label τ) :
    entrywise σ A (Finsupp.single b 1) =
      Finsupp.mapRange σ σ.map_zero (A (Finsupp.single b 1)) := by
  simp [entrywise]

theorem entrywise_apply_mapRange (σ : R →+* R) (A : Module.End R (RootModule τ R))
    (x : RootModule τ R) :
    entrywise σ A (Finsupp.mapRange σ σ.map_zero x) =
      Finsupp.mapRange σ σ.map_zero (A x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add σ), map_add, hx, hy, map_add,
      Finsupp.mapRange_add (map_add σ)]
  | single b r =>
    have h1 : Finsupp.mapRange σ σ.map_zero (Finsupp.single b r) =
        σ r • Finsupp.single b (1 : R) := by
      simp
    have h2 : Finsupp.single b r = r • Finsupp.single b (1 : R) := by simp
    rw [h1, map_smul, entrywise_single, h2, map_smul]
    ext l
    simp

theorem entrywise_one (σ : R →+* R) :
    entrywise σ (1 : Module.End R (RootModule τ R)) = 1 := by
  apply Finsupp.lhom_ext'
  intro b
  ext l
  simp [entrywise]

theorem entrywise_mul (σ : R →+* R) (A B : Module.End R (RootModule τ R)) :
    entrywise σ (A * B) = entrywise σ A * entrywise σ B := by
  apply Finsupp.lhom_ext'
  intro b
  ext l
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp]
  rw [entrywise_single, entrywise_single, entrywise_apply_mapRange, mul_apply_eq_comp]

@[expose] def entrywiseHom (σ : R →+* R) :
    Module.End R (RootModule τ R) →* Module.End R (RootModule τ R) where
  toFun := entrywise σ
  map_one' := entrywise_one σ
  map_mul' := entrywise_mul σ

@[expose] def twistHom (t : TwistTag) (K : Type*) [Field K] (σ : K →+* K) :
    ModGL t.tag K →* ModGL t.tag K :=
  (MulAut.conj (diagramMap t K)).toMonoidHom.comp (Units.map (entrywiseHom σ))

theorem coe_twistHom (t : TwistTag) (K : Type*) [Field K] (σ : K →+* K) (g : ModGL t.tag K) :
    ((twistHom t K σ g : ModGL t.tag K) : Module.End K (RootModule t.tag K)) =
      (diagramMap t K : Module.End K (RootModule t.tag K)) *
        entrywise σ (g : Module.End K (RootModule t.tag K)) *
          ((diagramMap t K)⁻¹ : ModGL t.tag K) := by
  simp [twistHom, MulAut.conj_apply, entrywiseHom]

end CFSG.Blueprint.Chevalley

end

namespace CFSG

public theorem card_GL_eight :
    Nat.card (GL (Fin 8) (ZMod 2)) = 5348063769211699200 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

end CFSG

namespace CFSG

public theorem _root_.CFSG.RankThree.PartOne.KD4L.isAlgebraic_zmod_of_isAlgClosure' (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Finite K]
    [CharP K p] (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] [CharP L p] :
    letI := ZMod.algebra L p; Algebra.IsAlgebraic (ZMod p) L := by
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : algebraMap (ZMod p) L = (algebraMap K L).comp (algebraMap (ZMod p) K) :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun h x
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  have : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  exact Algebra.IsAlgebraic.trans (ZMod p) K L

end CFSG

namespace CFSG.HardMathSupport.Lang.TwE6Step3
open Matrix
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem E6_cartan_transpose : Tag.E6.cartanᵀ = Tag.E6.cartan := by
  ext i j
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> rfl

end CFSG.HardMathSupport.Lang.TwE6Step3

namespace CFSG.StandardType.TableBExc.E6Three
open scoped Matrix
open CFSG.Blueprint.Chevalley

public lemma _root_.CFSG.LieType.SeitzGeneration.ExcWideThree.rf_cartan_symm (i j : Fin Tag.E6.rank) : Tag.E6.cartan i j = Tag.E6.cartan j i := by
  fin_cases i <;> fin_cases j <;> decide

end CFSG.StandardType.TableBExc.E6Three

namespace CFSG.ASVolI
open CFSG.Blueprint.Chevalley

public theorem burnsideF4gG2_height_single (index : Fin Tag.G2.rank) :
    height (τ := Tag.G2) (Pi.single index 1 : Fin Tag.G2.rank → ℤ) = 1 := by
  simp [height]

end CFSG.ASVolI

namespace CFSG.ComponentClassification.CatFC.DS81.Ex
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem _root_.CFSG.StandardType.ggKGEb_sum_single_mul (j : Fin τ.rank) (β : Fin τ.rank → ℤ) :
    ∑ i, (Pi.single j (1 : ℤ) : Fin τ.rank → ℤ) i * β i = β j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end CFSG.ComponentClassification.CatFC.DS81.Ex

namespace CFSG.LieType.Chevalley.E6SignedGraph
open CFSG.Blueprint.Chevalley

public theorem perm_symm_symm (j : Fin TwistTag.E6.tag.rank) :
    TwistTag.E6.perm.symm (TwistTag.E6.perm.symm j) = j := by
  revert j
  decide

end CFSG.LieType.Chevalley.E6SignedGraph

namespace CFSG.KC.E6TT
open CFSG
open CFSG.Blueprint.Chevalley

public theorem rho_sum (ρ : Equiv.Perm (Fin Tag.E6.rank → ℤ)) (hadd : ∀ x y, ρ (x + y) = ρ x + ρ y)
    (x : Fin Tag.E6.rank → ℤ) : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
  let ρA : (Fin Tag.E6.rank → ℤ) ≃+ (Fin Tag.E6.rank → ℤ) :=
    { toFun := ρ, invFun := ρ.symm, left_inv := ρ.left_inv, right_inv := ρ.right_inv,
      map_add' := hadd }
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin Tag.E6.rank → ℤ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Pi.single_eq_of_ne (Ne.symm hbj)]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hx]
  change ρA (∑ i, x i • (Pi.single i 1)) = ∑ i, x i • ρA (Pi.single i 1)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul ρA (x i) (Pi.single i 1)

end CFSG.KC.E6TT

namespace CFSG.RankThree.GF2n.Smith81.E7X
open CFSG.Blueprint.Chevalley

public theorem mon_reflect_neg (i : Fin (Tag.rank .E7)) (u : Fin (Tag.rank .E7) → ℤ) :
    reflect .E7 i (-u) = -reflect .E7 i u := by
  funext j
  simp only [reflect, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib]
  ring

end CFSG.RankThree.GF2n.Smith81.E7X

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley

public theorem cast_sum_cartan (i : Fin Tag.E6.rank) (x : Fin Tag.E6.rank → ℤ) :
    (∑ k, (x k : ZMod 3) * (Tag.E6.cartan i k : ZMod 3)) =
      ((∑ l, Tag.E6.cartan i l * x l : ℤ) : ZMod 3) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul]
  ring

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.NTPlane
open CFSG.Blueprint.Chevalley

public theorem pi_eq_sum (v : Fin Tag.E6.rank → ℤ) :
    v = ∑ i, v i • (Pi.single i 1 : Fin Tag.E6.rank → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end CFSG.StandardType.NTPlane

namespace CFSG.Monster.B.Classical.E6Adjoint
open CFSG.Blueprint.Chevalley
variable {R : Type*} [CommRing R]

public theorem _root_.CFSG.LieType.Chevalley.C2E6Std.rootVec_eq_zero_of_not {β : Fin Tag.E6.rank → ℤ} (hβ : ¬IsRoot Tag.E6 β) :
    rootVec Tag.E6 R β = 0 :=
  dite_eq_right hβ

end CFSG.Monster.B.Classical.E6Adjoint

namespace CFSG.LieType.Chevalley.TwistedE6FieldTwoCover
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem _root_.CFSG.StandardType.F4ExplicitPos.PositiveNo117.f4_height_nsmul_add_nsmul (a b : ℕ) (α β : Fin Tag.F4.rank → ℤ) :
    height (a • α + b • β) = a * height α + b * height β := by
  unfold height
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [nsmul_eq_mul]

end CFSG.LieType.Chevalley.TwistedE6FieldTwoCover

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.Blueprint.Chevalley
open Matrix

public theorem kr_symmetrizer {τ : Tag} (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (j : Fin τ.rank) :
    τ.symmetrizer j j = 1 := by
  rcases hτ with rfl | rfl | rfl | rfl <;> simp [Tag.symmetrizer]

end CFSG.LieType.SeitzGeneration.ExcHighThree

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Matrix
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.LieType.SeitzGeneration.ExcHighThree.mr_E6_simplyLaced : Tag.E6 = .D4 ∨ Tag.E6 = .E6 ∨ Tag.E6 = .E7 ∨ Tag.E6 = .E8 :=
  Or.inr (Or.inl rfl)

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrredE6Aux

namespace CFSG.Blueprint.Chevalley
open scoped Nat
variable {τ : Tag} {R : Type*} [CommRing R]

public theorem _root_.CFSG.Blueprint.Chevalley.rootVec_eq_basisVec_of_isRoot {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) :
    rootVec τ R β = Finsupp.single (Sum.inr ⟨β, hβ⟩) 1 :=
  dite_eq_left hβ

end CFSG.Blueprint.Chevalley

namespace CFSG.LocalAnalysis.ComponentInitial
open Matrix

public theorem center_SL_three_zmod_two_eq_bot :
    Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 2)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Subgroup.mem_bot]
  have key : ∀ s : ZMod 2, s ^ 3 = 1 → s = 1 := by decide
  rw [Fintype.card_fin] at hr
  have hr1 : r = 1 := key r hr
  rw [hr1, map_one] at hA'
  exact Subtype.ext hA'.symm

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.Quasithin.Vol2.Ch10.CW

public theorem nonempty_mulEquiv_zmod_prod_aux {p : ℕ} [hp : Fact p.Prime] {X : Type*}
    [CommGroup X] [Finite X] [Module (ZMod p) (Additive X)] (hcard : Nat.card X = p ^ 2) :
    Nonempty (X ≃* Multiplicative (ZMod p × ZMod p)) := by
  have : Module.Finite (ZMod p) (Additive X) := Module.Finite.of_finite
  have hfin : Module.finrank (ZMod p) (Additive X) =
      Module.finrank (ZMod p) (ZMod p × ZMod p) := by
    have h1 := FiniteField.pow_finrank_eq_natCard p (Additive X)
    have h2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by simp
    rw [h2]
    have h3 : Nat.card (Additive X) = p ^ 2 := hcard
    rw [h3] at h1
    exact Nat.pow_right_injective hp.out.two_le h1
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := ZMod p) hfin
  exact ⟨MulEquiv.toAdditiveLeft.symm e.toAddEquiv⟩

end CFSG.Quasithin.Vol2.Ch10.CW

namespace CFSG.TauCetiBridge.Twisted
open CFSG.Blueprint.Chevalley

public theorem cartan_D4_off (i j : Fin (Tag.rank .D4)) (hij : i ≠ j) :
    Tag.cartan .D4 i j = 0 ∨ Tag.cartan .D4 i j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (left; rfl) | (right; rfl)

end CFSG.TauCetiBridge.Twisted

namespace CFSG.ClassicalInvolution.ModelFacts
open CFSG.Blueprint.Chevalley

public theorem d4_symmetrizedCartan : Tag.D4.symmetrizedCartan = Tag.D4.cartan := by
  change Tag.D4.symmetrizer * Tag.D4.cartan = Tag.D4.cartan
  rw [show Tag.D4.symmetrizer = 1 from rfl, one_mul]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.SeitzReduction
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem twKill_height_perm (v : Fin TwistTag.E6.tag.rank → ℤ) :
    height (permLattice TwistTag.E6.perm v) = height v :=
  Equiv.sum_comp TwistTag.E6.perm.symm v

end CFSG.SeitzReduction

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem e6_symmetrizer_one (i : Fin Tag.E6.rank) : Tag.E6.symmetrizer i i = 1 := by
  simp [Tag.symmetrizer]

end CFSG.StandardType

namespace CFSG.KC.TcRes
open CFSG.Blueprint.Chevalley

end CFSG.KC.TcRes

namespace CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem _root_.CFSG.LieType.Chevalley.sum_cartan_mul_pi_single (i k : Fin τ.rank) :
    ∑ j, τ.cartan i j * (Pi.single k (1 : ℤ) : Fin τ.rank → ℤ) j = τ.cartan i k := by
  simp [Pi.single_apply]

end CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

namespace CFSG.RankThree.PartOne.KGD
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Matrix Polynomial

public theorem _root_.CFSG.HardMathSupport.Seitz.TrialityOdd.Inner.permLattice_D4_permLattice_symm (y : Fin TwistTag.D4.tag.rank → ℤ) :
    permLattice TwistTag.D4.perm (permLattice TwistTag.D4.perm.symm y) = y := by
  funext i
  change y (TwistTag.D4.perm (TwistTag.D4.perm.symm i)) = y i
  rw [Equiv.apply_symm_apply]

end CFSG.RankThree.PartOne.KGD

namespace CFSG

public theorem center_eq_bot_five {N : Type*} [Group N] (e : N ≃* alternatingGroup (Fin 5)) :
    Subgroup.center N = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  have h1 : e z ∈ Subgroup.center (alternatingGroup (Fin 5)) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨g', rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g']
  rw [alternatingGroup.center_eq_bot (by simp), Subgroup.mem_bot] at h1
  exact e.injective (h1.trans (map_one e).symm)

end CFSG

namespace CFSG.RankThree.PartOne.KE
open CFSG.Blueprint.Chevalley
open Matrix
open scoped commutatorElement Pointwise

public theorem e8_cartan_eq : Tag.cartan .E8 = CartanMatrix.E 8 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end CFSG.RankThree.PartOne.KE

namespace CFSG.ComponentClassification.RankTwoExceptional.E8
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.RankThree.Chevalley.sixTorus_isRoot_foldr {τ : Tag} (ω : List (Fin τ.rank)) {σ : Fin τ.rank → ℤ}
    (hσ : IsRoot τ σ) : IsRoot τ (ω.foldr (reflect τ) σ) := by
  induction ω with
  | nil => exact hσ
  | cons j ω ih => exact IsRoot.reflect j ih

end CFSG.ComponentClassification.RankTwoExceptional.E8

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem sl2_exists_not_comm : ∃ x y : SL(2, F), x * y ≠ y * x := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, fun h => ?_⟩
  have h0 := congrArg (fun m : SL(2, F) => (m : Matrix (Fin 2) (Fin 2) F) 0 0) h
  change (( !![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F)) 0 0 =
    (( !![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F)) 0 0 at h0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h0

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.ComponentClassification.CatLeafProof
open CFSG
open CFSG.Blueprint.Chevalley
open scoped MatrixGroups

public theorem e7_neighbour : ∀ i : Fin (Tag.rank .E7), ∃ l,
    Tag.cartan .E7 i l = -1 ∧ Tag.cartan .E7 l i = -1 := by
  intro i
  fin_cases i <;> decide

end CFSG.ComponentClassification.CatLeafProof

namespace CFSG.LieType.SeitzGeneration.ExcWideThree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem permLattice_add_E6 (x y : Fin TwistTag.E6.tag.rank → ℤ) :
    permLattice TwistTag.E6.perm (x + y) =
      permLattice TwistTag.E6.perm x + permLattice TwistTag.E6.perm y := rfl

end CFSG.LieType.SeitzGeneration.ExcWideThree

namespace CFSG.LocalAnalysis.SymplecticFourStandard.RootStandard
open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
public theorem _root_.CFSG.k328r3p_zero_of {x u v : K} (h : x * u = v * x) (huv : u ≠ v) : x = 0 := by
  have h1 : x * (u - v) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr huv)

end CFSG.LocalAnalysis.SymplecticFourStandard.RootStandard

namespace CFSG.Blueprint.Chevalley

public theorem single_ne_neg_single {τ : Tag} (i : Fin τ.rank) :
    (Pi.single i 1 : Fin τ.rank → ℤ) ≠ -Pi.single i 1 := by
  intro h
  have := congrFun h i
  simp at this

end CFSG.Blueprint.Chevalley

namespace CFSG.StandardType.ExcFramesHalf
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem symmetrizer_diag (hτ : τ = .E7 ∨ τ = .E8) (i : Fin τ.rank) : τ.symmetrizer i i = 1 := by
  rcases hτ with rfl | rfl <;> revert i <;> decide

end CFSG.StandardType.ExcFramesHalf

namespace CFSG.ClassicalInvolution.ModelFacts
open CFSG.Blueprint.Chevalley

public theorem e7_symmetrizedCartan : Tag.E7.symmetrizedCartan = Tag.E7.cartan := by
  change Tag.E7.symmetrizer * Tag.E7.cartan = Tag.E7.cartan
  rw [show Tag.E7.symmetrizer = 1 from rfl, one_mul]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.HeisA
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.StandardType.RCKRP.rckTwAut_permLattice_apply_symm (ρ : Equiv.Perm (Fin Tag.E6.rank)) (v : Fin Tag.E6.rank → ℤ) :
    permLattice ρ (permLattice ρ.symm v) = v := by
  ext i
  simp [permLattice]

end CFSG.LieType.SeitzGeneration.ExcWideThree.HeisA

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.HeisA
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.StandardType.RCKRP.rckTwAut_permLattice_symm_apply (ρ : Equiv.Perm (Fin Tag.E6.rank)) (v : Fin Tag.E6.rank → ℤ) :
    permLattice ρ.symm (permLattice ρ v) = v := by
  ext i
  simp [permLattice]

end CFSG.LieType.SeitzGeneration.ExcWideThree.HeisA

namespace CFSG.LieType.Chevalley.ToralSign
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem _root_.CFSG.LieType.Chevalley.permLattice_symm_permLattice (π : Equiv.Perm (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    permLattice π.symm (permLattice π v) = v := by
  ext j
  simp [permLattice]

end CFSG.LieType.Chevalley.ToralSign

namespace CFSG.StandardType.F4ExplicitPos.FiveToralKernel
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.StandardType.RCKRP.spB2_ncard_pair (j : Fin Tag.F4.rank) :
    ({Pi.single j 1, -Pi.single j 1} : Set (Fin Tag.F4.rank → ℤ)).ncard = 2 := by
  rw [Set.ncard_pair]
  intro h
  have := congrFun h j
  simp at this

end CFSG.StandardType.F4ExplicitPos.FiveToralKernel

namespace CFSG.SeitzReduction
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem twKill_height_add (u v : Fin TwistTag.E6.tag.rank → ℤ) :
    height (u + v) = height u + height v := by
  simp [height, Finset.sum_add_distrib]

end CFSG.SeitzReduction

namespace CFSG.StandardType.GGQ2Frame.ExcRaw.RootFacts

public theorem int_emod_three_eq_zero_iff (z : ℤ) : z % 3 = 0 ↔ (z : ZMod 3) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

end CFSG.StandardType.GGQ2Frame.ExcRaw.RootFacts

namespace CFSG

public theorem card_GL_four_three : Nat.card (GL (Fin 4) (ZMod 3)) = 24261120 := by
  rw [Matrix.card_GL_field, ZMod.card]
  decide

end CFSG

namespace CFSG.RankThree.PartOne.KE
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Matrix Polynomial

public theorem e6_perm_symm_apply (i : Fin TwistTag.E6.tag.rank) :
    TwistTag.E6.perm.symm i = TwistTag.E6.perm i := by
  revert i
  decide

end CFSG.RankThree.PartOne.KE

namespace CFSG.ComponentClassification.RankTwoExcHypII
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem _root_.CFSG.SeitzReduction.twistedE6_perm_perm (i : Fin TwistTag.E6.tag.rank) :
    TwistTag.E6.perm (TwistTag.E6.perm i) = i := by
  revert i
  decide

end CFSG.ComponentClassification.RankTwoExcHypII

namespace CFSG.StandardType.E6ThreeModel
open CFSG
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.LieType.Chevalley.E6_perm_symm_eq : TwistTag.E6.perm.symm = TwistTag.E6.perm := by
  ext i
  fin_cases i <;> rfl

end CFSG.StandardType.E6ThreeModel

namespace CFSG.HardMathSupport.Dickson.I271.TabBThreeL1
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem permLattice_perm_perm (v : Fin TwistTag.E6.tag.rank → ℤ) :
    permLattice TwistTag.E6.perm (permLattice TwistTag.E6.perm v) = v := by
  funext j
  simp only [permLattice, Function.comp_apply]
  congr 1
  revert j
  decide

end CFSG.HardMathSupport.Dickson.I271.TabBThreeL1

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

public lemma two_mul_card_alt (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.StandardType.RCKRP
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem rckTwAut_permLattice_e6Rho_involutive (v : Fin Tag.E6.rank → ℤ) :
    permLattice (τ := Tag.E6) TwistTag.E6.perm
      (permLattice (τ := Tag.E6) TwistTag.E6.perm v) = v := by
  ext j
  simp only [permLattice, Function.comp_apply]
  congr 1
  fin_cases j <;> decide

end CFSG.StandardType.RCKRP

namespace CFSG.ClassicalInvolution.Q3
open CFSG.Blueprint.Chevalley

end CFSG.ClassicalInvolution.Q3

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem height_sub (u v : Fin τ.rank → ℤ) : height (u - v) = height u - height v := by
  simp only [height, Pi.sub_apply, Finset.sum_sub_distrib]

end CFSG.LieType.Chevalley

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem height_zsmul (c : ℤ) (v : Fin τ.rank → ℤ) : height (c • v) = c * height v := by
  simp only [height, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

end CFSG.LieType.Chevalley

namespace CFSG.StandardType.TableBExc.E6Three
open scoped Matrix
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.StandardType.RCKRP.rckIo_cartan_diag_E6 (i : Fin Tag.E6.rank) : Tag.E6.cartan i i = 2 := by
  revert i
  decide

end CFSG.StandardType.TableBExc.E6Three

namespace CFSG.StandardType.AutSt
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem exists_nbr_E7 : ∀ k : Fin (Tag.rank .E7), ∃ l, Tag.cartan .E7 k l = -1 := by
  intro k
  fin_cases k <;> decide

end CFSG.StandardType.AutSt

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
open Matrix

public theorem famD4Index_det_std_E8 : (Tag.symmetrizedCartan Tag.E8).det = 1 := by
  have h : Tag.symmetrizedCartan Tag.E8 = Tag.cartan Tag.E8 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [h]
  have hdet : (Tag.cartan Tag.E8).det = (CartanMatrix.E 8).det := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hdet, CartanMatrix.E_det (show 3 ≤ 8 by norm_num)]
  norm_num

end CFSG.StandardType.TableCRes

namespace CFSG.ComponentClassification.AS81.Qbar
variable {W : Type*} [Group W]

public theorem isSolvable_mulAut_of_card_le_four [Finite W] (hW : Nat.card W ≤ 4) :
    Group.IsSolvable (MulAut W) := by
  have : Group.IsSolvable (Equiv.Perm W) := Equiv.Perm.isSolvable hW
  exact Group.isSolvable_of_isSolvable_injective (f := MulAut.toPerm W) fun a b h =>
    MulEquiv.ext fun x => congrArg (fun e : Equiv.Perm W => e x) h

end CFSG.ComponentClassification.AS81.Qbar

namespace CFSG.ComponentClassification.RankTwoExceptional.E6Sec8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem _root_.CFSG.KC.E6Syl3.ofFn_inj' {a b : Fin Tag.E6.rank → ℤ} (h : List.ofFn a = List.ofFn b) : a = b :=
  List.ofFn_injective h

end CFSG.ComponentClassification.RankTwoExceptional.E6Sec8

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.KC.E6Syl3.getD_ofFn6 (γ : Fin Tag.E6.rank → ℤ) (i : Fin Tag.E6.rank) :
    (List.ofFn γ).getD i.val 0 = γ i := by
  rw [List.getD_eq_getElem (l := List.ofFn γ) (n := i.val) (d := 0) (by simp)]
  rw [List.getElem_ofFn]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TwE6SplitFold
open CFSG.Blueprint.Chevalley

public theorem tf_symmetrizedCartan_perm (i j : Fin TwistTag.E6.tag.rank) :
    TwistTag.E6.tag.symmetrizedCartan (TwistTag.E6.perm i) (TwistTag.E6.perm j) =
      TwistTag.E6.tag.symmetrizedCartan i j := by
  have h : TwistTag.E6.tag.symmetrizer = 1 := rfl
  simp only [Tag.symmetrizedCartan, h, Matrix.one_mul]
  exact TwistTag.cartan_perm TwistTag.E6 i j

end CFSG.StandardType.TwE6SplitFold

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem pnx_sum_single {τ : Tag} (v : Fin τ.rank → ℤ) :
    ∑ i, v i • (Pi.single i 1 : Fin τ.rank → ℤ) = v := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  · intro hj
    simp at hj

end CFSG.StandardType

namespace CFSG.StandardType.LieCore
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.StandardType

public theorem f4Symm_symm (i j : Fin Tag.F4.rank) :
    Tag.F4.symmetrizedCartan i j = Tag.F4.symmetrizedCartan j i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end CFSG.StandardType.LieCore

namespace CFSG.KC.TcRes
open CFSG.Blueprint.Chevalley
open Matrix

public theorem e8_sym : ∀ i j : Fin Tag.E8.rank, Tag.E8.symmetrizedCartan i j = Tag.E8.cartan i j := by
  intro i j
  change ((1 : Matrix (Fin Tag.E8.rank) (Fin Tag.E8.rank) ℤ) * Tag.E8.cartan) i j = _
  rw [one_mul]

end CFSG.KC.TcRes

namespace CFSG.AGLEmbeddingD2.Tits.GN516.Fam
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem f4_edge_of_adj : ∀ u v : Fin 4, u ≠ v → (Tag.cartan .F4 u v : ℤ) ≠ 0 →
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

end CFSG.AGLEmbeddingD2.Tits.GN516.Fam

namespace CFSG.ComponentClassification.CatLeafProof
open CFSG
open CFSG.Blueprint.Chevalley
open scoped MatrixGroups

public theorem e6_neighbour : ∀ i : Fin (Tag.rank .E6), ∃ l,
    Tag.cartan .E6 i l = -1 ∧ Tag.cartan .E6 l i = -1 := by
  intro i
  fin_cases i <;> decide

end CFSG.ComponentClassification.CatLeafProof

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.Assembly.e6Symm (i j : Fin Tag.E6.rank) :
    Tag.E6.symmetrizedCartan i j = Tag.E6.symmetrizedCartan j i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end CFSG.StandardType.TablePThreeKG

namespace CFSG.HardMathSupport.Meierfrankenfeld.E7Curtis
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem getD_ofFn7 (x : Fin Tag.E7.rank → ℤ) (l : Fin Tag.E7.rank) : (List.ofFn x).getD l 0 = x l := by
  simp [List.getD_eq_getElem?_getD]

end CFSG.HardMathSupport.Meierfrankenfeld.E7Curtis

namespace CFSG.SeitzReduction
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem twKill_perm_single (i : Fin TwistTag.E6.tag.rank) :
    permLattice TwistTag.E6.perm (Pi.single i 1 : Fin TwistTag.E6.tag.rank → ℤ) =
      Pi.single (TwistTag.E6.perm i) 1 :=
  permLattice_single _ i

end CFSG.SeitzReduction

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem reflect_comb (i : Fin τ.rank) (a b : ℤ) (x y : Fin τ.rank → ℤ) :
    reflect τ i (a • x - b • y) = a • reflect τ i x - b • reflect τ i y := by
  have hs : ∑ j, τ.cartan i j * (a • x - b • y) j =
      a * ∑ j, τ.cartan i j * x j - b * ∑ j, τ.cartan i j * y j := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold reflect
  rw [hs]
  ext c
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem reflect_dvd (i : Fin τ.rank) (d : ℤ) (x : Fin τ.rank → ℤ) (h : ∀ c, d ∣ x c) :
    ∀ c, d ∣ reflect τ i x c := by
  intro c
  unfold reflect
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact dvd_sub (h c) (dvd_mul_of_dvd_left
    (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _) _)

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3

public theorem _root_.CFSG.prime_dvd_multiset_lcm {q : ℕ} (hq : q.Prime) (s : Multiset ℕ)
    (h : q ∣ s.lcm) : ∃ a ∈ s, q ∣ a := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.lcm_zero] at h
    exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | cons a s ih =>
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm] at h
    rcases hq.dvd_lcm.mp h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨b, hb, hqb⟩ := ih hs
      exact ⟨b, Multiset.mem_cons_of_mem hb, hqb⟩

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG.HardMathSupport.Malle.SeitzCube
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Matrix

public theorem symmetrizer_E7 : ∀ i, Tag.E7.symmetrizer i i = 1 := fun i => by simp [Tag.symmetrizer]

end CFSG.HardMathSupport.Malle.SeitzCube

namespace CFSG.OddStandard.SmallF3.FritzII

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley

public theorem length_ofFn_six (γ : Fin Tag.E6.rank → ℤ) : (List.ofFn γ).length = 6 := by
  rw [List.length_ofFn]
  rfl

end CFSG.StandardType.TablePThreeKG

namespace CFSG.LocalAnalysis.GLTheoremA.LevelLieSp4E

public theorem _root_.CFSG.k328r7f_charP (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 8) :
    CharP K 2 := by
  obtain ⟨p, hc, n, hp, hn⟩ := FiniteField.card' K
  have h8 : p ∣ 8 := by
    rw [← h, hn]
    exact dvd_pow_self p (PNat.ne_zero n)
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact h8)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
  subst hp2
  exact hc

end CFSG.LocalAnalysis.GLTheoremA.LevelLieSp4E

namespace CFSG.RankThree.PartTwo.Sec6.BThreeCensus

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328.k328dpso_monoidHom_eq_one_of_isPerfect {Y A : Type*} [Group Y] [Group A] [IsMulCommutative A]
    (hY : Group.IsPerfect Y) (f : Y →* A) (y : Y) : f y = 1 := by
  have h := Group.Abelianization.commutator_le_ker f
  rw [hY.commutator_eq_top] at h
  exact h (Subgroup.mem_top y)

end CFSG.RankThree.PartTwo.Sec6.BThreeCensus

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open CFSG.Blueprint.Chevalley

public theorem d4MnFL_diagramMap_inv_rootVec_perm {L : Type} [Field L]
    {γ : Fin TwistTag.D4.tag.rank → ℤ} (hγ : IsRoot TwistTag.D4.tag γ) :
    ((diagramMap TwistTag.D4 L)⁻¹ : ModGL TwistTag.D4.tag L).val
        (rootVec TwistTag.D4.tag L (permLattice TwistTag.D4.perm γ)) =
      rootVec TwistTag.D4.tag L γ := by
  rw [← diagramMap_rootVec TwistTag.D4 L γ hγ]
  have h2 : (((diagramMap TwistTag.D4 L)⁻¹ * diagramMap TwistTag.D4 L : ModGL TwistTag.D4.tag L) :
      Module.End L (RootModule TwistTag.D4.tag L)) (rootVec TwistTag.D4.tag L γ) =
      rootVec TwistTag.D4.tag L γ := by
    rw [inv_mul_cancel]
    rfl
  exact h2

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open CFSG.Blueprint.Chevalley
open scoped Matrix

public theorem symmetrizer_D4_diag (j : Fin Tag.D4.rank) : Tag.D4.symmetrizer j j = 1 := by
  fin_cases j <;> simp [Tag.symmetrizer]

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.LieType.Chevalley.RootTorus
open CFSG.Blueprint.Chevalley

public theorem symmetrizer_E6 (i : Fin TwistTag.E6.tag.rank) : TwistTag.E6.tag.symmetrizer i i = 1 := by
  revert i
  decide

end CFSG.LieType.Chevalley.RootTorus

namespace CFSG.LieType.Steinberg.Adjoint
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {i : Fin τ.rank} {k : Fin τ.rank}

public theorem single_ne_neg_single_of (k i : Fin τ.rank) :
    (Pi.single k 1 : Fin τ.rank → ℤ) ≠ -Pi.single i 1 := fun h' => by
  have := congrFun h' k
  by_cases hki : k = i
  · subst hki
    simp at this
  · simp [hki] at this

end CFSG.LieType.Steinberg.Adjoint

namespace CFSG.StandardType.GGK0LQ
open CFSG
open CFSG.Blueprint.Chevalley

end CFSG.StandardType.GGK0LQ

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.Export
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem cartan_mul_perm {τ : Tag} {π π' : Equiv.Perm (Fin τ.rank)}
    (hπ : ∀ i j, τ.cartan (π i) (π j) = τ.cartan i j)
    (hπ' : ∀ i j, τ.cartan (π' i) (π' j) = τ.cartan i j) :
    ∀ i j, τ.cartan ((π * π') i) ((π * π') j) = τ.cartan i j := fun i j => by
  simp only [Equiv.Perm.mul_apply]
  rw [hπ, hπ']

end CFSG.HardMathSupport.Dickson.DefCharOuter.Export

namespace CFSG.StandardType.NTPlane
open CFSG.Blueprint.Chevalley

public theorem rank_e6 : Tag.E6.rank = 6 := rfl

end CFSG.StandardType.NTPlane

namespace CFSG.SeitzReduction
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem twKill_single_ne {i j : Fin TwistTag.E6.tag.rank} (h : i ≠ j) :
    (Pi.single i 1 : Fin TwistTag.E6.tag.rank → ℤ) ≠ Pi.single j 1 := fun e => by
  have := congrFun e i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
  exact one_ne_zero this

end CFSG.SeitzReduction

namespace CFSG.LieType.SeitzGeneration.ExcHigh.E7S
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.StandardType.TableBExc.Three.cartan_symm_E7 : ∀ i j : Fin Tag.E7.rank, Tag.cartan Tag.E7 i j = Tag.cartan Tag.E7 j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end CFSG.LieType.SeitzGeneration.ExcHigh.E7S

namespace CFSG.ComponentClassification.RankTwoExceptional.E6Sec8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem ne_of_ofFn {a b : Fin Tag.E6.rank → ℤ} (h : List.ofFn a ≠ List.ofFn b) : a ≠ b :=
  fun e => h (congrArg List.ofFn e)

end CFSG.ComponentClassification.RankTwoExceptional.E6Sec8

namespace CFSG.KC.E7T3
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint

public theorem cartanE7_apply : ∀ i j : Fin 7, Tag.E7.cartan i j =
    ![![2, 0, -1, 0, 0, 0, 0], ![0, 2, 0, -1, 0, 0, 0], ![-1, 0, 2, -1, 0, 0, 0],
      ![0, -1, -1, 2, -1, 0, 0], ![0, 0, 0, -1, 2, -1, 0], ![0, 0, 0, 0, -1, 2, -1],
      ![0, 0, 0, 0, 0, -1, 2]] i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end CFSG.KC.E7T3

namespace CFSG.StandardType.SCFourCover
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.StandardType.NTPlane.n1d1_prod_zpow_eq {G : Type*} [CommGroup G] (y : G) (e : Fin Tag.E6.rank → ℤ) :
    ∏ k, y ^ e k = y ^ ∑ k, e k := by
  have h : ∀ n : ℤ, y ^ n = zpowersHom G y (Multiplicative.ofAdd n) := fun _ => rfl
  simp only [h, ofAdd_sum, map_prod]

end CFSG.StandardType.SCFourCover

namespace CFSG.StandardType.MaxRankE8Weyl
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint.Chevalley
open scoped MatrixGroups

public theorem e8_symmetrizer_self (i : Fin Tag.E8.rank) :
    (Tag.symmetrizer .E8) i i = 1 := by
  simp [Tag.symmetrizer]

end CFSG.StandardType.MaxRankE8Weyl

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley

public theorem l6m8_symmetrizedCartan_E8 :
    (Tag.E8).symmetrizedCartan = (CartanMatrix.E 8) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end CFSG.StandardType

namespace CFSG.TauCetiBridge.Twisted
open CFSG.Blueprint.Chevalley
open scoped Matrix

public theorem cartan_E6_off (i j : Fin 6) (hij : i ≠ j) :
    Tag.cartan .E6 i j = 0 ∨ Tag.cartan .E6 i j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (left; rfl) | (right; rfl)

end CFSG.TauCetiBridge.Twisted

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
variable {K : Type} [Field K]

public theorem Psi.diagramMap_apply_labelPerm (y : RootModule TwistTag.E6.tag K)
    (b : Label TwistTag.E6.tag) :
    (diagramMap TwistTag.E6 K : Module.End K (RootModule TwistTag.E6.tag K)) y
      (labelPerm TwistTag.E6.perm TwistTag.E6.cartan_perm b) = y b := by
  simp [diagramMap, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

end CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot

namespace CFSG.StandardType.NoOffE6Three
open CFSG.Blueprint.Chevalley

public theorem card_multiplicative_pi_zmod :
    Nat.card (Multiplicative (Fin Tag.E6.rank → ZMod 3)) = 3 ^ 6 := by
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin Tag.E6.rank → ZMod 3) ≃ _),
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  rfl

end CFSG.StandardType.NoOffE6Three

namespace CFSG.ComponentClassification.RankTwoExceptional.E8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem getD_ofFn_e8 (v : Fin Tag.E8.rank → ℤ) (k : Fin Tag.E8.rank) :
    (List.ofFn v).getD k 0 = v k := by
  simp

end CFSG.ComponentClassification.RankTwoExceptional.E8

namespace CFSG

public theorem perfect_of_equiv_alt6 {S : Type*} [Group S] (D : Subgroup S)
    (e : ↥D ≃* alternatingGroup (Fin 6)) : ⁅D, D⁆ = D := by
  have h1 : commutator ↥D = ⊤ := by
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [show commutator ↥D = ⁅(⊤ : Subgroup ↥D), ⊤⁆ from rfl,
      Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.2 e.surjective]
    exact commutator_alternatingGroup_eq_top (by simp)
  rw [← Subgroup.map_subtype_commutator, h1, Subgroup.map_top, Subgroup.range_subtype]

end CFSG

namespace CFSG.LieType.Chevalley.ConnSubsys
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {τ : Tag}

public theorem height_reflect (j : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    height (reflect τ j v) = height v - ∑ k, τ.cartan j k * v k := by
  simp [reflect, height, Finset.sum_sub_distrib, Pi.single_apply]

end CFSG.LieType.Chevalley.ConnSubsys

namespace CFSG.ComponentClassification.RankTwoExceptional.E8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem symmetrizedCartan_e8 : Tag.E8.symmetrizedCartan = Tag.E8.cartan :=
  Matrix.one_mul _

end CFSG.ComponentClassification.RankTwoExceptional.E8

namespace CFSG.StandardType.E6GraphNoneSteps
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.LieType.SeitzGeneration.ExcWideThree.TwE6LongRoot.Psi.permLattice_neg_aux (v : Fin TwistTag.E6.tag.rank → ℤ) :
    permLattice TwistTag.E6.perm (-v) = -permLattice TwistTag.E6.perm v := rfl

end CFSG.StandardType.E6GraphNoneSteps

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
variable {τ : Tag}

public theorem symmetrizedCartan_eq_of_E (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8) :
    τ.symmetrizedCartan = τ.cartan := by
  rcases hτ with rfl | rfl | rfl <;> simp [Tag.symmetrizedCartan, Tag.symmetrizer]

end CFSG.LieType.Chevalley

namespace CFSG.StandardType.TableBExc.Three
open CFSG.Blueprint.Chevalley

public theorem cartan_symm_E8 : ∀ i j : Fin Tag.E8.rank, Tag.E8.cartan i j = Tag.E8.cartan j i := by
  have h : ∀ i j : Fin 8, decide (Tag.cartanE 8 i j = Tag.cartanE 8 j i) = true := by decide
  exact fun i j => of_decide_eq_true (h i j)

end CFSG.StandardType.TableBExc.Three

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.F4Exc
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false

public theorem getD_ofFn4 (v : Fin Tag.F4.rank → ℤ) (k : Fin Tag.F4.rank) : (List.ofFn v).getD k 0 = v k := by
  simp [List.getD_eq_getElem?_getD]

end CFSG.HardMathSupport.Cooperstein.Coordinator.F4Exc

namespace CFSG.QuasithinUnique.Bridge

public theorem alt_isSimple {m : ℕ} (hm : 5 ≤ m) : IsSimpleGroup (alternatingGroup (Fin m)) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)

end CFSG.QuasithinUnique.Bridge

namespace CFSG

public theorem card_sl_four {F : Type} [Field F] [Finite F] (h : Nat.card F = 2) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 4) F) = 20160 := by
  have : Fintype F := Fintype.ofFinite _
  rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, h]
  decide

end CFSG

namespace CFSG
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem exists_sq_unit (x : Kˣ) : ∃ y : Kˣ, y ^ 2 = x := by
  obtain ⟨r, hr⟩ := isSquare_of_charTwo' (x : K)
  have hr0 : r ≠ 0 := fun h0 => x.ne_zero (by rw [hr, h0, mul_zero])
  exact ⟨Units.mk0 r hr0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, sq, hr])⟩

end CFSG

namespace CFSG.ClassicalInvolution.ModelFacts
open CFSG.Blueprint.Chevalley
open scoped Matrix

public theorem _root_.CFSG.StandardType.cartan_E6_symm : ∀ i j : Fin 6, (Tag.cartan .E6) i j = (Tag.cartan .E6) j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.Quasithin.H13

public theorem nonempty_mulEquiv_zmod_prod {p : ℕ} [hp : Fact p.Prime] {X : Type*} [Group X] [Finite X]
    (hcard : Nat.card X = p ^ 2) (hexp : ∀ x : X, x ^ p = 1) :
    Nonempty (X ≃* Multiplicative (ZMod p × ZMod p)) := by
  let _ : CommGroup X := IsPGroup.commGroupOfCardEqPrimeSq hcard
  have hA : ∀ a : Additive X, p • a = 0 := fun a => by
    change Additive.ofMul ((Additive.toMul a) ^ p) = Additive.ofMul 1
    rw [hexp]
  exact @Vol2.Ch10.CW.nonempty_mulEquiv_zmod_prod_aux p hp X (IsPGroup.commGroupOfCardEqPrimeSq hcard) _
    (AddCommGroup.zmodModule hA) hcard

end CFSG.Quasithin.H13

namespace CFSG.ClassicalInvolution.Q3.Q3Z

public theorem natCard_galoisField_three : Nat.card (GaloisField 3 1) = 3 := by
  simpa using GaloisField.card 3 1 one_ne_zero

end CFSG.ClassicalInvolution.Q3.Q3Z

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

public lemma card_alt_ge {m : ℕ} (hm : 5 ≤ m) : 60 ≤ Nat.card (alternatingGroup (Fin m)) := by
  have h := two_mul_card_alt m (by omega)
  have hf : (5 : ℕ).factorial ≤ m.factorial := Nat.factorial_le hm
  have h5 : (5 : ℕ).factorial = 120 := by decide
  omega

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem height_add (u v : Fin τ.rank → ℤ) : height (u + v) = height u + height v := by
  simp only [height, Pi.add_apply, Finset.sum_add_distrib]

end CFSG.LieType.Chevalley

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328
open Matrix
open scoped commutatorElement

public theorem k328r3p_block_diag {F : Type} [Field F] {ω : F} (h21 : ω ^ 2 ≠ ω) (h10 : ω ≠ 1)
    (h20 : ω ^ 2 ≠ 1)
    {g : Matrix (Fin 3 ⊕ Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 3 ⊕ Fin 2) F}
    (hg : g * Matrix.diagonal (Sum.elim ![ω, ω, ω] (Sum.elim ![ω ^ 2, ω ^ 2, ω ^ 2] ![1, 1])) =
      Matrix.diagonal (Sum.elim ![ω, ω, ω] (Sum.elim ![ω ^ 2, ω ^ 2, ω ^ 2] ![1, 1])) * g) :
    g = fromBlocks (Matrix.of fun a b => g (Sum.inl a) (Sum.inl b)) 0 0
      (fromBlocks (Matrix.of fun a b => g (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b))) 0 0
        (Matrix.of fun a b => g (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)))) := by
  have hd : (Sum.elim ![ω, ω, ω] (Sum.elim ![ω ^ 2, ω ^ 2, ω ^ 2] ![1, 1]) :
      Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F) =
      Sum.elim (fun _ => ω) (Sum.elim (fun _ => ω ^ 2) fun _ => 1) := by
    funext i
    rcases i with i | i | i <;> fin_cases i <;> rfl
  rw [hd] at hg
  have hent : ∀ i j, g i j * (Sum.elim (fun _ : Fin 3 => ω) (Sum.elim (fun _ : Fin 3 => ω ^ 2)
      fun _ : Fin 2 => (1 : F)) : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F) j =
      (Sum.elim (fun _ : Fin 3 => ω) (Sum.elim (fun _ : Fin 3 => ω ^ 2)
        fun _ : Fin 2 => (1 : F)) : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → F) i * g i j := fun i j => by
    have := congrFun (congrFun hg i) j
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  ext i j
  rcases i with a | a | a <;> rcases j with b | b | b
  · simp
  · simpa using k328r3p_zero_of (hent (Sum.inl a) (Sum.inr (Sum.inl b))) h21
  · simpa using k328r3p_zero_of (hent (Sum.inl a) (Sum.inr (Sum.inr b))) h10.symm
  · simpa using k328r3p_zero_of (hent (Sum.inr (Sum.inl a)) (Sum.inl b)) h21.symm
  · simp
  · simpa using k328r3p_zero_of (hent (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b))) h20.symm
  · simpa using k328r3p_zero_of (hent (Sum.inr (Sum.inr a)) (Sum.inl b)) h10
  · simpa using k328r3p_zero_of (hent (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b))) h20
  · simp

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.LieType.Chevalley.ToralSign
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem height_permLattice (π : Equiv.Perm (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    height (permLattice π v) = height v := by
  simp only [height, permLattice, Function.comp_apply]
  exact Equiv.sum_comp π.symm v

end CFSG.LieType.Chevalley.ToralSign

namespace CFSG

public theorem e6Line_exists_pow_eq_of_pow_three_eq_one {L : Type} [Field L] {ζ : Lˣ} (hζ3 : ζ ^ 3 = 1)
    (hζ1 : ζ ≠ 1) {x : Lˣ} (hx3 : x ^ 3 = 1) : ∃ m : ℕ, m < 3 ∧ x = ζ ^ m := by
  have hζprim : IsPrimitiveRoot ζ 3 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf ζ ∣ 3 := orderOf_dvd_iff_pow_eq_one.2 hζ3
    rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd (orderOf ζ) hdvd with h | h
    · rw [orderOf_eq_one_iff] at h
      exact absurd h hζ1
    · exact h
  have hxmem : x ∈ rootsOfUnity 3 L := (mem_rootsOfUnity 3 x).mpr hx3
  obtain ⟨m, hm, hmx⟩ := hζprim.eq_pow_of_mem_rootsOfUnity hxmem
  exact ⟨m, hm, hmx.symm⟩

end CFSG

namespace CFSG.ComponentClassification.GSThmB
open Subgroup

end CFSG.ComponentClassification.GSThmB

namespace CFSG.Blueprint.Chevalley.TwistTag
open Matrix
variable (t : TwistTag)

public theorem symmetrizedCartan_tag : t.tag.symmetrizedCartan = t.tag.cartan := by
  cases t <;> exact one_mul _

end CFSG.Blueprint.Chevalley.TwistTag

namespace CFSG.LieType.Chevalley.ToralSign
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
variable {τ : Tag}

public theorem permLattice_injective (π : Equiv.Perm (Fin τ.rank)) :
    Function.Injective (permLattice (τ := τ) π) := fun u v h => by
  rw [← permLattice_symm_permLattice π u, h, permLattice_symm_permLattice]

end CFSG.LieType.Chevalley.ToralSign

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

public lemma alt_deg_eq {n m : ℕ} (hn : 5 ≤ n) (hm : 5 ≤ m)
    (e : alternatingGroup (Fin n) ≃* alternatingGroup (Fin m)) : n = m := by
  have hc : Nat.card (alternatingGroup (Fin n)) = Nat.card (alternatingGroup (Fin m)) :=
    Nat.card_congr e.toEquiv
  have h1 := two_mul_card_alt n (by omega)
  have h2 := two_mul_card_alt m (by omega)
  have hf : n.factorial = m.factorial := by omega
  exact (Nat.factorial_inj (by omega)).1 hf

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv

namespace CFSG

public theorem ncard_biUnion_const {ι α : Type*} [Finite α] {t : Set ι} (ht : t.Finite)
    {s : ι → Set α} (hd : t.PairwiseDisjoint s) {m : ℕ} (hm : ∀ i ∈ t, (s i).ncard = m) :
    (⋃ i ∈ t, s i).ncard = t.ncard * m := by
  rw [ht.ncard_biUnion (fun _ _ => Set.toFinite _) hd, finsum_mem_congr rfl hm,
    finsum_mem_eq_finite_toFinset_sum _ ht, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card t ht]

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive
open CFSG.Blueprint.Chevalley

public lemma ne_of_list_ne {α β : Fin Tag.E7.rank → ℤ}
    (h : List.ofFn α ≠ List.ofFn β) : α ≠ β := fun e => h (by rw [e])

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.TenFive

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.TauCetiBridge.GeckRoots.rootVec_apply_inr {τ : Tag} {R : Type*} [CommRing R] (β : Fin τ.rank → ℤ)
    (γ : {v : Fin τ.rank → ℤ // IsRoot τ v}) :
    rootVec τ R β (.inr γ) = if γ.1 = β then 1 else 0 := by
  unfold rootVec
  split_ifs with hβ hγ hγ
  · subst hγ
    simp
  · have hne : (Sum.inr ⟨β, hβ⟩ : Label τ) ≠ Sum.inr γ := fun h =>
      hγ (congrArg Subtype.val (Sum.inr.inj h)).symm
    simp [hne]
  · exact absurd (hγ ▸ γ.2) hβ
  · rfl

end CFSG.LieType.Chevalley

namespace CFSG.Monster.B.Classical.E6Adjoint
open CFSG.Blueprint.Chevalley
variable {R : Type*} [CommRing R]

public theorem rootVec_eq_single {β : Fin Tag.E6.rank → ℤ} (hβ : IsRoot Tag.E6 β) :
    rootVec Tag.E6 R β = Finsupp.single (Sum.inr ⟨β, hβ⟩) 1 :=
  dite_eq_left hβ

end CFSG.Monster.B.Classical.E6Adjoint

namespace CFSG.ClassicalInvolution.ModelFacts
variable {p : ℕ} {e : ℕ} [Fact p.Prime]

public theorem ringChar_galoisField_ne_two (hp2 : p ≠ 2) : ringChar (GaloisField p e) ≠ 2 := by
  rw [ringChar.eq (GaloisField p e) p]
  exact hp2

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.StandardType.GGFinModel
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem permLattice_one_aux {τ : Tag} (u : Fin τ.rank → ℤ) :
    permLattice (1 : Equiv.Perm (Fin τ.rank)) u = u :=
  rfl

end CFSG.StandardType.GGFinModel

namespace CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof
variable {Z : Type} [Group Z] [Finite Z]

omit [Finite Z] in
public theorem eq_bot_of_isPerfect_of_isSolvable {J : Subgroup Z} (hJp : Group.IsPerfect J)
    (hJs : Group.IsSolvable J) : J = ⊥ := by
  obtain ⟨n, hn⟩ := hJs.solvable
  have hd : ∀ k, Subgroup.derivedSeries J k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, hJp.commutator_eq_top]
  rw [hd n] at hn
  rw [eq_bot_iff]
  intro j hj
  have : (⟨j, hj⟩ : J) ∈ (⊤ : Subgroup J) := Subgroup.mem_top _
  rw [hn, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot]
  exact congrArg Subtype.val this

end CFSG.RankThree.PartTwo.Sec11.KS11Lie4Proof

namespace CFSG.KC.EvenSporG24Hex

public theorem getD_toArray (L : List ℕ) (i : ℕ) : L.toArray.getD i 0 = L.getD i 0 := by
  simp only [Array.getD, List.size_toArray]
  split <;> simp_all

end CFSG.KC.EvenSporG24Hex

namespace CFSG.StandardType.TwE6Per
open CFSG.Blueprint.Chevalley

public theorem reflect_neg (i : Fin (Tag.rank .E6)) (v : Fin (Tag.rank .E6) → ℤ) :
    reflect .E6 i (-v) = -reflect .E6 i v := by
  funext j
  simp only [reflect, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, neg_mul]
  ring

end CFSG.StandardType.TwE6Per

namespace CFSG.LieType.Ree
open CFSG.Blueprint.Chevalley
variable {τ : Tag} (R : Type*) [CommRing R]

public theorem rootVec_eq_single {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) :
    rootVec τ R β = Finsupp.single (Sum.inr ⟨β, hβ⟩) 1 :=
  dite_eq_left hβ

end CFSG.LieType.Ree

namespace CFSG.LieType.Ree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type} [Field K] (σ : K →+* K)

public theorem mapRange_smul_ringHom (r : K) (x : RootModule τ K) :
    Finsupp.mapRange σ σ.map_zero (r • x) = σ r • Finsupp.mapRange σ σ.map_zero x := by
  ext a
  simp

end CFSG.LieType.Ree

namespace CFSG.HardMathSupport.Timmesfeld.Tables.T1b
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem eq_sum_single (v : Fin τ.rank → ℤ) :
    v = ∑ i, v i • (Pi.single i 1 : Fin τ.rank → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end CFSG.HardMathSupport.Timmesfeld.Tables.T1b

namespace CFSG.RankThree.PartOne.KFCL
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem subgroupOf_iSup {ι : Sort*} {C : Subgroup G} (X : ι → Subgroup G) (hX : ∀ i, X i ≤ C) :
    (⨆ i, X i).subgroupOf C = ⨆ i, (X i).subgroupOf C := by
  apply Subgroup.map_injective C.subtype_injective
  rw [Subgroup.map_subgroupOf_eq_of_le (iSup_le hX), Subgroup.map_iSup]
  exact iSup_congr fun i => (Subgroup.map_subgroupOf_eq_of_le (hX i)).symm

end CFSG.RankThree.PartOne.KFCL

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {F : Type} [Field F]

public theorem rootVec_inl (α : Fin τ.rank → ℤ) (k : Fin τ.rank) :
    (rootVec τ F α : RootModule τ F) (Sum.inl k) = 0 := by
  unfold rootVec
  split_ifs <;> simp

end CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors

namespace CFSG.Quasithin.G112A2

public theorem not_dvd_card_GL {k : ℕ} (hk : k ≤ 5) : ¬ 27 ∣ Nat.card (GL (Fin k) (ZMod 2)) := by
  rw [Matrix.card_GL_field, ZMod.card]
  interval_cases k <;> norm_num [Fin.prod_univ_succ]

end CFSG.Quasithin.G112A2

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley

public theorem rootVec_apply_inl {τ : Tag} {R : Type*} [CommRing R] (β : Fin τ.rank → ℤ)
    (i : Fin τ.rank) : rootVec τ R β (.inl i) = 0 := by
  unfold rootVec
  split_ifs
  · simp
  · rfl

end CFSG.LieType.Chevalley

namespace CFSG.ClassicalInvolution.Q3
variable {p : ℕ} {f : ℕ} [hpf : Fact p.Prime]

public theorem two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : GaloisField p f) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p f) p 2).1 (by exact_mod_cast h0)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hdvd)

end CFSG.ClassicalInvolution.Q3

namespace CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag} {K : Type*} [Field K]

public theorem rootVec_eq_single {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    rootVec τ K α = Finsupp.single (Sum.inr ⟨α, hα⟩) 1 :=
  dite_eq_left hα

end CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
