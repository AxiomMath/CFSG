module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.lemma_1_22
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.CyclicQuotientExtension
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.SolvableDimension
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.LinearAlgebra.PrimitiveRootEigenspaces
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.ExtraspecialFixedPoints
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.TwoDimensionalOddOrder
public import Mathlib.Algebra.CharP.LinearMaps
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.ZMod.Torsion
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.CriticalSubgroupLemmas
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Burnside.NormalComplement
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Extraspecial
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.LinearAlgebra.BlockElementaryMap
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.ConjugateRep
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection2.EndFieldRep
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Centralizer
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.CoprimeHall
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.CentralizerControl
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Faithful
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.Maschke
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.CompleteReducibility
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.RepEquiv
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.kerRepresentation
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.SubrepresentationLattice
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConjAction

namespace CFSG
end CFSG
open CFSG

open scoped FixedPoints TensorProduct Pointwise

/-! # Statements from BG Section 3 -/

namespace Subgroup

/-- The conjugate of a subgroup by an element. -/
@[expose] public def conjBy {G : Type*} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

end Subgroup

/-- The centralizer of a subgroup `S` inside a subgroup `H`. -/
@[expose] public def CFSG.subgroupCentralizerIn {G : Type*} [Group G] (H S : Subgroup G) : Subgroup G :=
  H ⊓ Subgroup.centralizer (S : Set G)

/-- The centralizer of an element `x` inside a subgroup `H`. -/
@[expose] public def CFSG.elementCentralizerIn {G : Type*} [Group G] (H : Subgroup G) (x : G) : Subgroup G :=
  H ⊓ Subgroup.centralizer ({x} : Set G)

namespace Representation

/-- The fixed-point subspace of a subgroup under a representation. -/
@[expose] public noncomputable def fixedSubspace {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) : Submodule F V :=
  Representation.invariants (ρ.comp H.subtype)

/-- The subgroup of `H` acting trivially under a representation. -/
@[expose] public def centralizerIn {F G V : Type*} [Field F] [Group G] [AddCommGroup V]
    [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) : Subgroup G :=
  H ⊓ ρ.ker

end Representation

/-- The subgroup of `H` fixing every element of the acted-on group. -/
@[expose] public def CFSG.actionCentralizerIn {A G : Type*} [Group A] [Group G] [MulAction A G]
    (H : Subgroup A) : Subgroup A := by
  let _ := (inferInstance : Group G)
  exact H ⊓ fixingSubgroupOf A G Set.univ

/-- A Frobenius group with kernel `K` and complement `R`. -/
@[expose] public def CFSG.IsFrobeniusGroupWithKernelComplement {G : Type*} [Group G]
    (K R : Subgroup G) : Prop :=
  K.Normal ∧ K.IsComplement' R ∧
    (∀ g : G, g ∉ R → Disjoint R (R.conjBy g)) ∧
      K ≠ ⊥ ∧ R ≠ ⊥

public theorem CFSG.IsFrobeniusGroupWithKernelComplement.normal {G : Type*} [Group G]
    {K R : Subgroup G} (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    K.Normal :=
  hfrob.1

public theorem CFSG.IsFrobeniusGroupWithKernelComplement.isComplement' {G : Type*} [Group G]
    {K R : Subgroup G} (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    K.IsComplement' R :=
  hfrob.2.1

public theorem CFSG.IsFrobeniusGroupWithKernelComplement.disjoint_conjBy {G : Type*} [Group G]
    {K R : Subgroup G} (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    ∀ g : G, g ∉ R → Disjoint R (R.conjBy g) :=
  hfrob.2.2.1

public theorem CFSG.IsFrobeniusGroupWithKernelComplement.kernel_ne_bot {G : Type*} [Group G]
    {K R : Subgroup G} (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    K ≠ ⊥ :=
  hfrob.2.2.2.1

public theorem CFSG.IsFrobeniusGroupWithKernelComplement.complement_ne_bot {G : Type*} [Group G]
    {K R : Subgroup G} (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    R ≠ ⊥ :=
  hfrob.2.2.2.2


/-- Transport a Frobenius kernel/complement decomposition across a group
equivalence. -/
public theorem CFSG.IsFrobeniusGroupWithKernelComplement.map_mulEquiv
    {A B : Type*} [Group A] [Group B]
    {K R : Subgroup A}
    (hFrob : IsFrobeniusGroupWithKernelComplement K R)
    (e : A ≃* B) :
    IsFrobeniusGroupWithKernelComplement
      (K.map e.toMonoidHom) (R.map e.toMonoidHom) := by
  rcases hFrob with ⟨hKnorm, hComp, hDisj, hKne, hRne⟩
  have hKmap_ne : K.map e.toMonoidHom ≠ ⊥ := by
    intro hbot
    exact hKne
      ((Subgroup.map_eq_bot_iff_of_injective
        (H := K) (f := e.toMonoidHom) e.injective).1 hbot)
  have hRmap_ne : R.map e.toMonoidHom ≠ ⊥ := by
    intro hbot
    exact hRne
      ((Subgroup.map_eq_bot_iff_of_injective
        (H := R) (f := e.toMonoidHom) e.injective).1 hbot)
  have hKmap_norm : (K.map e.toMonoidHom).Normal :=
    hKnorm.map e.toMonoidHom e.surjective
  have hCompMap :
      (K.map e.toMonoidHom).IsComplement' (R.map e.toMonoidHom) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      intro x hxK hxR
      rcases Subgroup.mem_map.mp hxK with ⟨k, hkK, hkx⟩
      rcases Subgroup.mem_map.mp hxR with ⟨r, hrR, hrx⟩
      have hkr : k = r := e.injective (hkx.trans hrx.symm)
      have hkbot : k ∈ (⊥ : Subgroup A) :=
        hComp.disjoint.le_bot ⟨hkK, by simpa [hkr] using hrR⟩
      have hxone : x = 1 := by
        rw [← hkx]
        simpa using congrArg e hkbot
      simp [hxone]
    · rw [Set.eq_univ_iff_forall]
      intro b
      let a : A := e.symm b
      rcases hComp.2 a with ⟨kr, hkr⟩
      rcases kr with ⟨k, r⟩
      rcases k with ⟨k, hkK⟩
      rcases r with ⟨r, hrR⟩
      refine ⟨e k, Subgroup.mem_map.mpr ⟨k, hkK, rfl⟩,
        e r, Subgroup.mem_map.mpr ⟨r, hrR, rfl⟩, ?_⟩
      calc
        e k * e r = e (k * r) := (e.map_mul k r).symm
        _ = e a := by
          have hkrA : k * r = a := by simpa using hkr
          rw [hkrA]
        _ = b := e.apply_symm_apply b
  have hDisjMap :
      ∀ b : B, b ∉ R.map e.toMonoidHom →
        Disjoint (R.map e.toMonoidHom)
          ((R.map e.toMonoidHom).conjBy b) := by
    intro b hb
    let a : A := e.symm b
    have ha : a ∉ R := by
      intro haR
      apply hb
      exact Subgroup.mem_map.mpr ⟨a, haR, e.apply_symm_apply b⟩
    rw [Subgroup.disjoint_def]
    intro x hxR hxConj
    rcases Subgroup.mem_map.mp hxR with ⟨r, hrR, hrx⟩
    rw [Subgroup.conjBy, Subgroup.mem_map] at hxConj
    rcases hxConj with ⟨y, hyR, hyx⟩
    rcases Subgroup.mem_map.mp hyR with ⟨s, hsR, hsy⟩
    have hrs : r = a * s * a⁻¹ := by
      apply e.injective
      calc
        e r = x := hrx
        _ = b * y * b⁻¹ := by
          simpa [MulAut.conj_apply] using hyx.symm
        _ = e a * e s * (e a)⁻¹ := by
          have hmapped :=
            congrArg (fun z : B => b * z * b⁻¹) hsy.symm
          simpa only [a, e.apply_symm_apply, MulEquiv.coe_toMonoidHom] using hmapped
        _ = e (a * s * a⁻¹) := by simp
    have hrConj : r ∈ R.conjBy a := by
      rw [Subgroup.conjBy, Subgroup.mem_map]
      exact ⟨s, hsR, by simpa [MulAut.conj_apply] using hrs.symm⟩
    have hrBot : r ∈ (⊥ : Subgroup A) :=
      (Subgroup.disjoint_def.mp (hDisj a ha)) hrR hrConj
    have hrOne : r = 1 := by simpa using hrBot
    have hxOne : x = 1 := by
      rw [← hrx, hrOne]
      simp
    simp [hxOne]
  exact ⟨hKmap_norm, hCompMap, hDisjMap, hKmap_ne, hRmap_ne⟩

/-- An action is regular if every nonidentity actor has trivial fixed-point subgroup. -/
@[expose] public def CFSG.ActsRegularly (A G : Type*) [Group A] [Group G]
    [MulDistribMulAction A G] : Prop :=
  ∀ a : A, a ≠ 1 → fixedPointSubgroup (↥(Subgroup.zpowers a)) G = ⊥

namespace CFSG.Section8
universe u

public theorem theorem_8_8_mem_normalizer_of_conjBy_le_self
    {G : Type u} [Group G] [Finite G] {H : Subgroup G} {g : G}
    (hg : H.conjBy g ≤ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hcard : Nat.card (H.conjBy g) = Nat.card H := by
    simpa [Subgroup.conjBy] using
      (Subgroup.card_map_of_injective (K := H) (f := (MulAut.conj g).toMonoidHom)
        (hf := EquivLike.injective (MulAut.conj g)))
  have hEq : H.conjBy g = H := Subgroup.eq_of_le_of_card_ge hg (by simp [hcard])
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hx' : g * x * g⁻¹ ∈ H.conjBy g := by
      refine Subgroup.mem_map.mpr ?_
      exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
    simpa [hEq] using hx'
  · intro hx
    have hx' : g * x * g⁻¹ ∈ H.conjBy g := by
      simpa [hEq] using hx
    rcases Subgroup.mem_map.mp hx' with ⟨y, hy, hyx⟩
    have hxy : x = y := by
      calc
        x = g⁻¹ * (g * x * g⁻¹) * g := by group
        _ = g⁻¹ * (g * y * g⁻¹) * g := by
          rw [show g * x * g⁻¹ = g * y * g⁻¹ by
            simpa [MulAut.conj_apply] using hyx.symm]
        _ = y := by group
    simpa [hxy] using hy

end CFSG.Section8

namespace CFSG.BenderSuzuki.External
universe u

public theorem natCard_conjBy_eq
    {G : Type u} [Group G] [Finite G] (H : Subgroup G) (g : G) :
    Nat.card (H.conjBy g) = Nat.card H := by
  simpa [Subgroup.conjBy] using
    Subgroup.card_map_of_injective (K := H)
      (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective

end CFSG.BenderSuzuki.External

namespace CFSG.BenderSuzuki.External
universe u

public theorem normalizer_conjBy
    {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    Subgroup.normalizer (H.conjBy g : Set G) =
      (Subgroup.normalizer (H : Set G)).conjBy g := by
  simpa [Subgroup.conjBy] using
    (Subgroup.map_normalizer_eq_of_bijective H
      (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).bijective).symm

end CFSG.BenderSuzuki.External

namespace CFSG.GorensteinWalter
universe u

public theorem _root_.CFSG.section11_card_conjBy
    {G : Type u} [Group G] (A : Subgroup G) (g : G) :
    Nat.card (A.conjBy g) = Nat.card A := by
  simpa [Subgroup.conjBy] using
    (Subgroup.card_map_of_injective
      (K := A) (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective)

end CFSG.GorensteinWalter

section

public theorem CFSG.elementCentralizerIn_eq_subgroupCentralizerIn_of_zpowers_eq_top
    {R : Type*} [Group R] (K R₀ : Subgroup R) (v : R₀)
    (hvgen : Subgroup.zpowers v = ⊤) :
    elementCentralizerIn K (v : R) = subgroupCentralizerIn K R₀ := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    change x ∈ Subgroup.centralizer (R₀ : Set R)
    rw [Subgroup.mem_centralizer_iff]
    intro r hrR₀
    have hrmem : (⟨r, hrR₀⟩ : R₀) ∈ Subgroup.zpowers v := by
      simp [hvgen]
    rcases Subgroup.mem_zpowers_iff.mp hrmem with ⟨m, hm⟩
    have hv_comm : (v : R) * x = x * (v : R) := by
      exact (Subgroup.mem_centralizer_singleton_iff.mp hx.2).symm
    have hcomm : Commute (v : R) x := by
      exact commutatorElement_eq_one_iff_commute.mp
        ((commutatorElement_eq_one_iff_mul_comm.mpr hv_comm))
    have hr_comm : ((v : R) ^ m) * x = x * ((v : R) ^ m) := by
      exact (Commute.zpow_left hcomm m).eq
    have hrv : r = (v : R) ^ m := by
      simpa using congrArg Subtype.val hm.symm
    simpa [hrv] using hr_comm
  · intro hx
    refine ⟨hx.1, ?_⟩
    change x ∈ Subgroup.centralizer ({(v : R)} : Set R)
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact ((Subgroup.mem_centralizer_iff.mp hx.2) (v : R) v.2).symm

end

section

public theorem CFSG.omega₁_card_eq_card_quotient_frattini_of_commutative_local
    {p : ℕ} [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] [IsMulCommutative G] [Fact (IsPGroup p G)] :
    Nat.card (omega₁ (G := G) (p := p)) = Nat.card (G ⧸ frattini G) := by
  classical
  let : CommGroup G := IsMulCommutative.instCommGroup
  let φ : G →* G := powMonoidHom p
  have hφker : φ.ker = omega₁ (G := G) (p := p) := by
    ext x
    constructor
    · intro hx
      change x ∈ Subgroup.closure {y : G | y ^ (p ^ 1) = 1}
      refine Subgroup.subset_closure ?_
      simpa [φ, pow_one] using hx
    · intro hx
      refine
        Subgroup.closure_induction (k := {y : G | y ^ (p ^ 1) = 1})
          (p := fun z _hz => z ∈ φ.ker) (x := x) (by
            intro y hy
            simpa [φ, pow_one] using hy) (by simp [φ]) (by
            intro y z _ _ hy hz
            have hy' : y ^ p = 1 := by simpa [φ] using hy
            have hz' : z ^ p = 1 := by simpa [φ] using hz
            simp [φ, mul_pow, hy', hz']) (by
            intro y _ hy
            exact φ.ker.inv_mem hy) hx
  have hφrange : φ.range = frattini G := by
    have hcomm_top :
        (⊤ : Subgroup G) ≤ Subgroup.centralizer (((⊤ : Subgroup G) : Set G)) := by
      intro x _hx
      rw [Subgroup.mem_centralizer_iff]
      intro y _hy
      exact mul_comm y x
    have hcomm_bot : _root_.commutator G = ⊥ := by
      have htop_comm_bot : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊥ :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer).2 hcomm_top
      simpa [_root_.commutator_def] using htop_comm_bot
    have hderived_bot : derivedSubgroup G = ⊥ := by
      change _root_.commutator G = ⊥
      exact hcomm_bot
    have hrange :
        Set.range (fun x : G => x ^ p) = ((φ.range : Subgroup G) : Set G) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, by simp [φ]⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, by simpa [φ] using hx⟩
    have hfrattini : frattini G = φ.range := by
      calc
        frattini G =
            Subgroup.closure ((derivedSubgroup G : Set G) ∪ Set.range (fun x : G => x ^ p)) := by
              simpa using (lemma_1_7_d (R := G) (p := p))
        _ = Subgroup.closure (Set.range (fun x : G => x ^ p)) := by
              rw [hderived_bot]
              simp
        _ = Subgroup.closure ((φ.range : Subgroup G) : Set G) := by rw [hrange]
        _ = φ.range := by simpa using (Subgroup.closure_eq (K := φ.range))
    exact hfrattini.symm
  have hcard_range :
      Nat.card (G ⧸ φ.ker) = Nat.card φ.range := by
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hmul_ker :
      Nat.card G = Nat.card (frattini G) * Nat.card (omega₁ (G := G) (p := p)) := by
    calc
      Nat.card G = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup (s := φ.ker)
      _ = Nat.card φ.range * Nat.card φ.ker := by rw [hcard_range]
      _ = Nat.card (frattini G) * Nat.card (omega₁ (G := G) (p := p)) := by
        rw [hφrange, hφker]
  have hmul_frattini :
      Nat.card G = Nat.card (frattini G) * Nat.card (G ⧸ frattini G) := by
    calc
      Nat.card G = Nat.card (G ⧸ frattini G) * Nat.card (frattini G) :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup (s := frattini G)
      _ = Nat.card (frattini G) * Nat.card (G ⧸ frattini G) := by
        rw [Nat.mul_comm]
  have hΦpos : 0 < Nat.card (frattini G) := by
    exact Nat.card_pos (α := frattini G)
  have hmul_eq :
      Nat.card (frattini G) * Nat.card (omega₁ (G := G) (p := p)) =
        Nat.card (frattini G) * Nat.card (G ⧸ frattini G) := by
    exact hmul_ker.symm.trans hmul_frattini
  exact Nat.eq_of_mul_eq_mul_left hΦpos hmul_eq

end

namespace CFSG.BenderSuzuki.External
universe u

public theorem _root_.CFSG.section14_centralizer_conjBy
    {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    (Subgroup.centralizer (H : Set G)).conjBy g =
      Subgroup.centralizer (H.conjBy g : Set G) := by
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [Subgroup.mem_centralizer_iff] at hy ⊢
    intro z hz
    rcases Subgroup.mem_map.mp hz with ⟨w, hw, rfl⟩
    have hcomm := hy w hw
    have := congrArg (fun t : G ↦ g * t * g⁻¹) hcomm
    simpa [mul_assoc] using this
  · intro hx
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * x * g, ?_, by
      simp [MulAut.conj_apply, mul_assoc]⟩
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro y hy
    have hyg : g * y * g⁻¹ ∈ H.conjBy g :=
      Subgroup.mem_map.mpr ⟨y, hy, by simp [MulAut.conj_apply, mul_assoc]⟩
    have hcomm := hx (g * y * g⁻¹) hyg
    have := congrArg (fun t : G ↦ g⁻¹ * t * g) hcomm
    simpa [mul_assoc] using this

end CFSG.BenderSuzuki.External

section

public theorem CFSG.theorem_3_5_coind_sumBase_mem_fixedSubspace
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G] {H R : Subgroup G}
    [H.Normal] [Fintype R] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F H V) (v : V) :
    (∑ r : R, coindBaseFunctionAt (ρ := ρ) (r : G) v) ∈
      (coindRep (ρ := ρ)).fixedSubspace R := by
  classical
  change ∀ r : R,
      coindRep (ρ := ρ) r (∑ s : R, coindBaseFunctionAt (ρ := ρ) (s : G) v) =
        ∑ s : R, coindBaseFunctionAt (ρ := ρ) (s : G) v
  intro r
  rw [map_sum]
  calc
    ∑ s : R, coindRep (ρ := ρ) r (coindBaseFunctionAt (ρ := ρ) (s : G) v) =
        ∑ s : R, coindBaseFunctionAt (ρ := ρ) ((s : G) * (r : G)⁻¹) v := by
          apply Fintype.sum_congr
          intro s
          simpa using
            CFSG.theorem_3_5_coind_apply_baseFunctionAt (ρ := ρ) (g := (s : G)) (x := (r : G)) v
    _ = ∑ s : R, coindBaseFunctionAt (ρ := ρ) (s : G) v := by
          let e : R → R := fun s => s * r⁻¹
          have he : Function.Bijective e := Group.mulRight_bijective r⁻¹
          simpa [e] using
            (Fintype.sum_bijective e he
              (fun s : R => coindBaseFunctionAt (ρ := ρ) ((s : G) * (r : G)⁻¹) v)
              (fun s : R => coindBaseFunctionAt (ρ := ρ) (s : G) v)
              (fun s => rfl))

end
