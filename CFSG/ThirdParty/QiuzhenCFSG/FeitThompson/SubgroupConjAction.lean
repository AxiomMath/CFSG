module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG
end CFSG
open CFSG

/-!
# Conjugation actions on subgroups

This file provides a small piece of infrastructure: if a subgroup `A ≤ G` normalizes a subgroup
`K ≤ G`, then the group `↥A` acts on the group `↥K` by conjugation.

This is useful for applying coprime-action lemmas (e.g. invariant Hall subgroups) inside a subgroup
of `G` which is stable under conjugation by `A`.
-/

namespace Subgroup

section ConjAction

variable {G : Type*} [Group G]

/-- `A` normalizes `K`, i.e. `A` is contained in the normalizer of `K`. -/
public class Normalizes (A K : Subgroup G) : Prop where
  le_normalizer : A ≤ normalizer K

/-- If `A ≤ normalizer K`, then `↥A` acts on `↥K` by conjugation inside `G`. -/
@[reducible, expose]
public def conjMulDistribMulActionOfLeNormalizer (A K : Subgroup G)
    (hAK : A ≤ normalizer K) :
    MulDistribMulAction (↥A) (↥K) :=
  let smulFun : (↥A) → (↥K) → (↥K) :=
    fun a k =>
      ⟨(a : G) * (k : G) * (a : G)⁻¹,
        (mem_normalizer_iff.mp (hAK a.property) (k : G)).1 k.property⟩
  { smul := smulFun
    one_smul := by
      intro k
      change smulFun (1 : (↥A)) k = k
      apply Subtype.ext
      simp [smulFun]
    mul_smul := by
      intro a b k
      change smulFun (a * b) k = smulFun a (smulFun b k)
      apply Subtype.ext
      simp [smulFun, mul_assoc]
    smul_mul := by
      intro a x y
      change smulFun a (x * y) = smulFun a x * smulFun a y
      apply Subtype.ext
      simp [smulFun, mul_assoc]
    smul_one := by
      intro a
      change smulFun a (1 : (↥K)) = 1
      apply Subtype.ext
      simp [smulFun] }

public theorem conjMulDistribMulActionOfLeNormalizer_smul_coe_explicit
    (A K : Subgroup G) (hAK : A ≤ normalizer K) (a : A) (k : K) :
    (((conjMulDistribMulActionOfLeNormalizer A K hAK).smul a k : K) : G) =
      (a : G) * (k : G) * (a : G)⁻¹ := rfl

-- When K is normal, every A normalizes it
public instance (priority := high) (A K : Subgroup G) [K.Normal] : Normalizes A K :=
  ⟨le_normalizer_of_normal (H := K)⟩

-- From a Fact hypothesis
public instance (A K : Subgroup G) [Fact (A ≤ normalizer K)] : Normalizes A K :=
  ⟨Fact.out⟩

-- The global MulDistribMulAction instance
@[reducible]
public instance (A K : Subgroup G) [Normalizes A K] : MulDistribMulAction (↥A) (↥K) :=
  conjMulDistribMulActionOfLeNormalizer A K Normalizes.le_normalizer

@[simp] public theorem conjMulDistribMulActionOfLeNormalizer_smul_coe
    (A K : Subgroup G) [Normalizes A K] (a : A) (k : K) :
    ((a • k : K) : G) = (a : G) * (k : G) * (a : G)⁻¹ := by
  calc
    ((a • k : K) : G) = ((conjMulDistribMulActionOfLeNormalizer A K Normalizes.le_normalizer).smul a k : G) := rfl
    _ = (a : G) * (k : G) * (a : G)⁻¹ := rfl

@[simp] public theorem conjMulDistribMulActionOfNormal_smul_coe
    (A K : Subgroup G) [K.Normal] (a : A) (k : K) :
    ((a • k : K) : G) = (a : G) * (k : G) * (a : G)⁻¹ :=
  conjMulDistribMulActionOfLeNormalizer_smul_coe A K a k

end ConjAction

end Subgroup

namespace CFSG.Quasithin.QA25
variable {Y : Type} [Group Y]

public theorem mem_normalizer_map_equiv {Y' : Type} [Group Y'] (f : Y ≃* Y') (H : Subgroup Y) (x : Y) :
    f x ∈ Subgroup.normalizer ((H.map f.toMonoidHom : Subgroup Y') : Set Y') ↔
      x ∈ Subgroup.normalizer (H : Set Y) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    have := h (f y)
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv] at this
    simpa using this
  · intro h y'
    obtain ⟨y, rfl⟩ := f.surjective y'
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    simpa using h y

end CFSG.Quasithin.QA25

namespace CFSG.OddStandard.AltStdSec.SwapPattern

end CFSG.OddStandard.AltStdSec.SwapPattern

namespace CFSG.OddStandard.Solomon75
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.Solomon75.normalizer_map_mulEquiv (φ : G ≃* G) (L : Subgroup G) :
    normalizer ((L.map φ.toMonoidHom : Subgroup G) : Set G) =
      (normalizer (L : Set G)).map φ.toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq L φ).symm

end CFSG.OddStandard.Solomon75

namespace CFSG

public theorem mem_map_subtype_iff_exists_mem {X : Type*} [Group X] {H : Subgroup X} {K : Subgroup H} {x : X} :
    x ∈ K.map H.subtype ↔ ∃ hx : x ∈ H, (⟨x, hx⟩ : H) ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hxK⟩
    exact ⟨⟨x, hx⟩, hxK, rfl⟩

end CFSG

namespace CFSG

/-- The normalizer of a subgroup is transported along a group isomorphism. -/
public theorem normalizer_map_eq_of_equiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (P : Subgroup G) :
    (Subgroup.normalizer (P : Set G)).map e.toMonoidHom =
      Subgroup.normalizer ((P.map e.toMonoidHom : Subgroup G') : Set G') := by
  simpa using (Subgroup.map_equiv_normalizer_eq P e)

end CFSG

namespace CFSG.StandardType.TablePThreeKG

public theorem uniShapeR_normalizes_of_mem_normalizer {G : Type} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer H) : ∀ k ∈ H, g * k * g⁻¹ ∈ H :=
  fun k hk => (Subgroup.mem_normalizer_iff.mp hg k).mp hk

end CFSG.StandardType.TablePThreeKG

namespace CFSG

/-- The subgroup of `d`-th powers in a commutative group is characteristic. -/
public theorem characteristic_range_powMonoidHom
    {H : Type*} [CommGroup H] (d : Nat) :
    ((powMonoidHom d : H →* H).range).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro e
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases MonoidHom.mem_range.mp hy with ⟨z, rfl⟩
    exact MonoidHom.mem_range.mpr ⟨e z, by simp [powMonoidHom_apply]⟩
  · intro hx
    rcases MonoidHom.mem_range.mp hx with ⟨y, rfl⟩
    refine Subgroup.mem_map.mpr ⟨(e.symm y) ^ d, ?_, ?_⟩
    · exact MonoidHom.mem_range.mpr ⟨e.symm y, rfl⟩
    · simp [powMonoidHom_apply]

end CFSG

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp
variable {X : Type*} {T : Type*} [Group X] [Group T]

public theorem _root_.CFSG.normal_map_subgroupOf_map_c2 (π : X →* T) {A L : Subgroup X}
    (hL : ∀ c ∈ A, ∀ g ∈ L, c * g * c⁻¹ ∈ L) :
    ((L.map π).subgroupOf (A.map π)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨c, hc, hcg⟩ := g.2
  refine ⟨c * f * c⁻¹, hL c hc f hf, ?_⟩
  simp only [map_mul, map_inv, hcg, hfx, Subgroup.coe_mul, Subgroup.coe_inv]

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21bAbsProof

end CFSG.LocalAnalysis.RankThreeUC.S15.K21bAbsProof

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
variable {G : Type} {H : Type} [Group G] [Group H]

public theorem w183finSp44Pair_normalizer_map (σ : G ≃* H) (B : Subgroup G) :
    Subgroup.normalizer (((B.map σ.toMonoidHom : Subgroup H)) : Set H) =
      (Subgroup.normalizer (B : Set G)).map σ.toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq B σ).symm

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.EvenSporadicStandard.M24Std.Sym6

public theorem _root_.CFSG.KC.LQT.PH.pIA24 (f : Equiv.Perm (Fin 24)) (x : Fin 24) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

end CFSG.EvenSporadicStandard.M24Std.Sym6

namespace CFSG.EvenSporadicStandard.M24Std.Sym6

public theorem _root_.CFSG.KC.LQT.PH.pAI24 (f : Equiv.Perm (Fin 24)) (x : Fin 24) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

end CFSG.EvenSporadicStandard.M24Std.Sym6

namespace CFSG.StandardType.E6PhiThree

public theorem _root_.CFSG.twHeisThree_shuffle {G : Type*} [Group G] {a b c d e f : G} (hbc : Commute b c)
    (hbe : Commute b e) (hde : Commute d e) :
    a * b * (c * d) * (e * f) = a * c * e * (b * d * f) := by
  calc a * b * (c * d) * (e * f) = a * (b * c) * d * e * f := by simp only [mul_assoc]
    _ = a * (c * b) * d * e * f := by rw [hbc.eq]
    _ = a * c * (b * (d * e)) * f := by simp only [mul_assoc]
    _ = a * c * (b * (e * d)) * f := by rw [hde.eq]
    _ = a * c * ((b * e) * d) * f := by simp only [mul_assoc]
    _ = a * c * ((e * b) * d) * f := by rw [hbe.eq]
    _ = a * c * e * (b * d * f) := by simp only [mul_assoc]

end CFSG.StandardType.E6PhiThree

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81.Reifart
open Subgroup
variable {G : Type} [Group G] {H : Subgroup G}

end CFSG.EvenSporadicStandard.TwoFi22.DS81.Reifart

namespace CFSG.RankThree.PartTwo.Sec18.Item187Proof

public theorem _root_.CFSG.uc22pwex_mem_normalizer_subgroupOf {G : Type} [Group G] {Y K : Subgroup G}
    {x : ↥Y} (hx : (x : G) ∈ Subgroup.normalizer (K : Set G)) :
    x ∈ Subgroup.normalizer ((K.subgroupOf Y : Subgroup ↥Y) : Set ↥Y) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact Subgroup.mem_normalizer_iff.mp hx (h : G)

end CFSG.RankThree.PartTwo.Sec18.Item187Proof

namespace CFSG

public theorem nonempty_equiv_map_of_inf_ker {H N : Type*} [Group H] [Group N]
    (π : H →* N) (Hh : Subgroup H) (h : Hh ⊓ π.ker = ⊥) : Nonempty (Hh ≃* Hh.map π) := by
  have hinj : Function.Injective (π.comp Hh.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hmem : (x : H) ∈ Hh ⊓ π.ker := ⟨x.2, hx⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have h2 : (π.comp Hh.subtype).range = Hh.map π := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr h2)⟩

end CFSG

namespace CFSG

public theorem normal_inf_subgroupOf_self {G : Type} [Group G] {A Q : Subgroup G}
    (hA : A ≤ Subgroup.normalizer (Q : Set G)) : ((A ⊓ Q).subgroupOf A).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨hn1, hn2⟩ := Subgroup.mem_inf.mp hn
    exact Subgroup.mem_inf.mpr ⟨A.mul_mem (A.mul_mem g.2 hn1) (A.inv_mem g.2),
      (Subgroup.mem_normalizer_iff.mp (hA g.2) (n : G)).mp hn2⟩

end CFSG

namespace CFSG

public lemma spinAt_congr_apply {W W' : Type} [CommGroup W] [CommGroup W'] (e : W ≃* W')
    (φ : MulAut W) (x : W) : MulAut.congr e φ (e x) = e (φ x) := by
  simp [MulAut.congr, MulEquiv.trans_apply]

end CFSG

namespace CFSG.RankThree.PartOne.KFCL
variable {Γ : Type} [Group Γ]

public theorem _root_.CFSG.fcc_conj_mul (w w' : Γ) :
    (MulAut.conj (w * w')).toMonoidHom = (MulAut.conj w).toMonoidHom.comp (MulAut.conj w').toMonoidHom := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

end CFSG.RankThree.PartOne.KFCL

namespace CFSG

public theorem top_le_normalizer_of_normal {G : Type} [Group G] (V : Subgroup G) [V.Normal] :
    (⊤ : Subgroup G) ≤ Subgroup.normalizer (V : Set G) :=
  (Subgroup.normalizer_eq_top_iff.mpr inferInstance : Subgroup.normalizer (V : Set G) = ⊤).ge

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open Subgroup
variable {G : Type} {H : Type} [Group G] [Group H]

public theorem _root_.CFSG.kfl3_map_conj_map (ψ : G ≃* H) (D : Subgroup G) (n : G) :
    (D.map (MulAut.conj n).toMonoidHom).map ψ.toMonoidHom =
      (D.map ψ.toMonoidHom).map (MulAut.conj (ψ n)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext g
  simp [MulAut.conj_apply, map_mul]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

namespace CFSG.ClassicalInvolution.ModelFacts

public theorem _root_.CFSG.k330c_map_conj_map {K Γ : Type} [Group K] [Group Γ] (θ : K →* Γ) (x : K) (R : Subgroup K) :
    (R.map (MulAut.conj x).toMonoidHom).map θ = (R.map θ).map (MulAut.conj (θ x)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun y => ?_
  simp [MulAut.conj_apply]

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral

public theorem _root_.CFSG.sq_eq_one_comm {Y : Type} [Group Y] {T : Subgroup Y} (hT2 : ∀ x ∈ T, x ^ 2 = 1) :
    ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := by
  intro x hx y hy
  have h1 := hT2 x hx
  have h2 := hT2 y hy
  have h3 := hT2 (x * y) (T.mul_mem hx hy)
  rw [sq] at h1 h2 h3
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_right h1
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_right h2
  have ixy : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right h3
  rw [← ixy, mul_inv_rev, ix, iy]

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG.Quasithin.AppendixH.H12.Trans
variable {V' : Type*} {V : Type*} [CommGroup V'] [CommGroup V]

public lemma congr_apply_mulAut (β : V' ≃* V) (a : MulAut V') (v : V') :
    (MulAut.congr β a) (β v) = β (a v) := by
  rw [MulAut.congr_apply]
  simp

end CFSG.Quasithin.AppendixH.H12.Trans

namespace CFSG.StandardType
variable {G : Type} [Group G]

end CFSG.StandardType

namespace CFSG.Quasithin.H13

public theorem _root_.CFSG.StandardType.RCKRP.irgOP_map_map_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (α : MulAut X)
    (H : Subgroup X) :
    (H.map α.toMonoidHom).map e.toMonoidHom =
      (H.map e.toMonoidHom).map (MulAut.congr e α).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.congr_apply]

end CFSG.Quasithin.H13

namespace CFSG

public theorem burnsideAut_map_le_normalizer_map {H₁ H₂ : Type*} [Group H₁] [Group H₂] (f : H₁ →* H₂)
    {X Y : Subgroup H₁} (hY : Y ≤ Subgroup.normalizer (X : Set H₁)) :
    Y.map f ≤ Subgroup.normalizer ((X.map f : Subgroup H₂) : Set H₂) := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' := hY hy
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hy'
  conv_rhs => rw [← hy']
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end CFSG

namespace CFSG

public theorem mem_normalizer_subgroupOf_of {G : Type} [Group G]
    {Bs L : Subgroup G} {g : G} (hg : g ∈ L)
    (hgN : g ∈ Subgroup.normalizer (Bs : Set G)) :
    (⟨g, hg⟩ : ↥L) ∈ Subgroup.normalizer ((Bs.subgroupOf L : Subgroup ↥L) : Set ↥L) := by
  rw [Subgroup.mem_normalizer_iff] at hgN ⊢
  intro x
  constructor
  · intro hx
    refine Subgroup.mem_subgroupOf.mpr ?_
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using
      (hgN (x : G)).mp (Subgroup.mem_subgroupOf.mp hx)
  · intro hx
    refine Subgroup.mem_subgroupOf.mpr ((hgN (x : G)).mpr ?_)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using Subgroup.mem_subgroupOf.mp hx

end CFSG

namespace CFSG
variable {G' : Type} [Group G']

public theorem map_subgroupOf_subtype {K D : Subgroup G'} (hDK : D ≤ K) :
    (D.subgroupOf K).map K.subtype = D := Subgroup.map_subgroupOf_eq_of_le hDK

end CFSG

namespace CFSG

public theorem _root_.CFSG.LieType.SeitzGeneration.not_le_range_conj_map_congr {X Y : Type*} [Group X] [Group Y] (ψ : X ≃* Y)
    {E : Subgroup (MulAut X)} (hout : ¬ E ≤ (MulAut.conj : X →* MulAut X).range) :
    ¬ E.map (MulAut.congr ψ).toMonoidHom ≤ (MulAut.conj : Y →* MulAut Y).range := by
  intro hle
  apply hout
  intro φ hφ
  obtain ⟨y, hy⟩ := hle ⟨φ, hφ, rfl⟩
  refine ⟨ψ.symm y, MulEquiv.ext fun x => ?_⟩
  have h := congrArg (fun χ : MulAut Y => χ (ψ x)) hy
  simp only [MulAut.conj_apply] at h
  change ψ.symm y * x * (ψ.symm y)⁻¹ = φ x
  apply ψ.injective
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, h]
  change ψ (φ (ψ.symm (ψ x))) = ψ (φ x)
  rw [MulEquiv.symm_apply_apply]

end CFSG

namespace CFSG.Quasithin.St84
variable {G : Type*} [Group G]

public theorem _root_.CFSG.subgroupOf_map_subtype_eq_ef36 {N : Subgroup G} {A : Subgroup N} :
    (A.map N.subtype).subgroupOf N = A := by
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_subgroupOf] at hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    have : y = x := Subtype.ext hyx
    simpa [this] using hy
  · intro hx
    rw [Subgroup.mem_subgroupOf]
    exact Subgroup.mem_map_of_mem N.subtype hx

end CFSG.Quasithin.St84

namespace CFSG.Section6
universe u

end CFSG.Section6

namespace CFSG
open Subgroup
variable {W : Type} [CommGroup W]

public theorem f4e_map_conj_eq {X : Subgroup (MulAut W)} {x : MulAut W}
    (hx : x ∈ normalizer (X : Set (MulAut W))) : X.map (MulAut.conj x).toMonoidHom = X := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hx z).mp hz
  · intro hy
    refine ⟨x⁻¹ * y * x, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    have h := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hx) y).mp hy
    simpa using h

end CFSG

namespace CFSG
universe u
variable {N : Type*} [Group N]

public theorem ggL45L976_pow_mapsTo {γ : MulAut N} {U : Subgroup N} (hU : ∀ u ∈ U, γ u ∈ U) (n : ℕ) :
    ∀ u ∈ U, (γ ^ n) u ∈ U := by
  induction n with
  | zero => intro u hu; simpa using hu
  | succ n ih =>
    intro u hu
    rw [pow_succ', MulAut.mul_apply]
    exact hU _ (ih u hu)

end CFSG

namespace CFSG

public theorem abelian_of_le {G : Type*} [Group G] {H N : Subgroup G} (hHN : H ≤ N)
    (hN : IsMulCommutative N) : IsMulCommutative H :=
  ⟨⟨fun a b => Subtype.ext (by
    have h := hN.is_comm.comm ⟨a, hHN a.2⟩ ⟨b, hHN b.2⟩
    exact congrArg (fun x : N => (x : G)) h)⟩⟩

end CFSG

namespace CFSG

public theorem shapeConj_mem_normalizer_conj_iff {G : Type} [Group G] {H : Subgroup G} {m c : G}
    (hm : m ∈ Subgroup.normalizer (H : Set G)) :
    m⁻¹ * c * m ∈ Subgroup.normalizer (H : Set G) ↔
      c ∈ Subgroup.normalizer (H : Set G) := by
  constructor
  · intro hc
    have h1 : m * (m⁻¹ * c * m) * m⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
      Subgroup.mul_mem (Subgroup.normalizer (H : Set G))
        (Subgroup.mul_mem (Subgroup.normalizer (H : Set G)) hm hc)
        (Subgroup.inv_mem (Subgroup.normalizer (H : Set G)) hm)
    simpa [mul_assoc] using h1
  · intro hc
    exact Subgroup.mul_mem (Subgroup.normalizer (H : Set G))
      (Subgroup.mul_mem (Subgroup.normalizer (H : Set G))
        (Subgroup.inv_mem (Subgroup.normalizer (H : Set G)) hm) hc) hm

end CFSG

namespace CFSG.Quasithin.H13.NQCat.LieCentral

public theorem conj_eq_of_commute {G : Type*} [Group G] {g h : G} (hc : Commute g h) :
    MulAut.conj g h = h := by
  rw [MulAut.conj_apply, hc.eq, mul_inv_cancel_right]

end CFSG.Quasithin.H13.NQCat.LieCentral

namespace CFSG.LocalAnalysis.WeakClosure81.NGM
open Subgroup
variable {X : Type} [Group X]

public theorem map_conj_eq_self_iff {g : X} {H : Subgroup X} :
    H.map (MulAut.conj g).toMonoidHom = H ↔ g ∈ normalizer (H : Set X) :=
  mem_normalizer_iff_map_conj_eq.symm

end CFSG.LocalAnalysis.WeakClosure81.NGM

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem map_conj_le_map_conj_iff {H K : Subgroup G} (g : G) :
    H.map (MulAut.conj g).toMonoidHom ≤ K.map (MulAut.conj g).toMonoidHom ↔ H ≤ K :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective

end CFSG.StandardType

namespace CFSG.Quasithin.C2A3Orbits
variable {Q : Type} [Group Q]

public theorem map_conj_map {Q' : Type} [Group Q'] (π : Q →* Q') (K : Subgroup Q) (g : Q) :
    (K.map π).map (MulAut.conj (π g)).toMonoidHom =
      (K.map (MulAut.conj g).toMonoidHom).map π := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end CFSG.Quasithin.C2A3Orbits

namespace CFSG.RankThree.Chevalley.SteinbergBT.TrialityPlane

public theorem conj_eq_of_mul_eq {G : Type*} [Group G] {x u : G} (h : u * x = x * u) :
    x * u * x⁻¹ = u := by
  rw [← h, mul_inv_cancel_right]

end CFSG.RankThree.Chevalley.SteinbergBT.TrialityPlane

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs141c
variable {Q : Type} [Group Q] {Q' : Type} [Group Q']

public theorem map_map_symm (e : Q ≃* Q') (H : Subgroup Q) :
    (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs141c

namespace CFSG.RankThree.PartTwo.Sec10.Sec10XProof
variable {G : Type} [Group G]

public theorem mem_normalizer_subgroupOf_of_mem_normalizer {K H : Subgroup G} {x : H}
    (hx : (x : G) ∈ Subgroup.normalizer (K : Set G)) :
    x ∈ Subgroup.normalizer ((K.subgroupOf H : Subgroup H) : Set H) := by
  rw [Subgroup.mem_normalizer_iff] at hx ⊢
  intro y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  simpa using hx y

end CFSG.RankThree.PartTwo.Sec10.Sec10XProof

namespace CFSG.Quasithin.X1469.Irr
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.normalizer_conj_mem {N : Subgroup G} {g n : G} (hg : g ∈ Subgroup.normalizer (N : Set G))
    (hn : n ∈ N) : g * n * g⁻¹ ∈ N :=
  (Subgroup.mem_normalizer_iff.1 hg n).1 hn

end CFSG.Quasithin.X1469.Irr

namespace CFSG

public theorem _root_.CFSG.OddStandard.AltStdSec.SwapPartner.mem_closure_pair_of_commute {G : Type*} [Group G] {x y z : G}
    (hxy : Commute x y) :
    z ∈ Subgroup.closure ({x, y} : Set G) ↔ ∃ m n : ℤ, x ^ m * y ^ n = z := by
  have hmul : ∀ m n p q : ℤ, x ^ (m + p) * y ^ (n + q) = x ^ m * y ^ n * (x ^ p * y ^ q) := by
    intro m n p q
    rw [mul_assoc, ← mul_assoc (y ^ n) (x ^ p) (y ^ q), (hxy.symm.zpow_zpow n p).eq,
      mul_assoc (x ^ p) (y ^ n) (y ^ q), ← mul_assoc (x ^ m) (x ^ p) (y ^ n * y ^ q),
      ← zpow_add, ← zpow_add]
  constructor
  · intro hz
    let S : Subgroup G :=
      { carrier := {z | ∃ m n : ℤ, x ^ m * y ^ n = z}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro a b ⟨m, n, rfl⟩ ⟨p, q, rfl⟩
          exact ⟨m + p, n + q, hmul m n p q⟩
        inv_mem' := by
          rintro a ⟨m, n, rfl⟩
          refine ⟨-m, -n, ?_⟩
          rw [mul_inv_rev, zpow_neg, zpow_neg]
          exact ((hxy.zpow_zpow m n).inv_inv).eq }
    exact (Subgroup.closure_le S).mpr (by
      intro w hw
      rcases hw with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩) hz
  · rintro ⟨m, n, rfl⟩
    exact mul_mem
      (Subgroup.zpow_mem (K := Subgroup.closure ({x, y} : Set G))
        (Subgroup.subset_closure (by simp)) m)
      (Subgroup.zpow_mem (K := Subgroup.closure ({x, y} : Set G))
        (Subgroup.subset_closure (by simp)) n)

end CFSG

namespace CFSG.ComponentClassification.Sol78.F514

public theorem conj_inv_zpow {G : Type} [Group G] (g x : G) (i : ℤ) :
    (g⁻¹ * x * g) ^ i = g⁻¹ * x ^ i * g := by
  have := conj_zpow (a := g⁻¹) (b := x) (i := i)
  simpa using this

end CFSG.ComponentClassification.Sol78.F514

namespace CFSG.Quasithin.H13.S126C
variable {M : Type} [Group M]

public theorem map_eq_of_fix {U : Subgroup M} {ν : MulAut M} (hfix : ∀ u ∈ U, ν u = u) :
    U.map ν.toMonoidHom = U := by
  ext x
  refine ⟨?_, fun hx => ⟨x, hx, hfix x hx⟩⟩
  rintro ⟨u, hu, rfl⟩
  change ν u ∈ U
  rw [hfix u hu]
  exact hu

end CFSG.Quasithin.H13.S126C

namespace CFSG.Quasithin.CaseIISec
variable {V : Type} [CommGroup V] {D : Subgroup (MulAut V)} {A : Subgroup (MulAut V)}

public theorem _root_.CFSG.Quasithin.S1549D.le_normalizer_of_conj (hAD : ∀ a ∈ A, ∀ y ∈ D, a * y * a⁻¹ ∈ D) :
    A ≤ Subgroup.normalizer (D : Set (MulAut V)) := by
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨fun hy => hAD a ha y hy, fun hy => ?_⟩
  have h := hAD a⁻¹ (A.inv_mem ha) _ hy
  simpa [mul_assoc] using h

end CFSG.Quasithin.CaseIISec

namespace CFSG.LocalAnalysis.ComponentInitial.GL3TwoFixedModel
open Subgroup
variable {M : Type*} [Group M]

public theorem mem_map_conj_inv {g x : M} {T : Subgroup M} :
    x ∈ T.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * x * g⁻¹ ∈ T := by
  rw [mem_map_equiv, MulAut.conj_symm_apply, inv_inv]

end CFSG.LocalAnalysis.ComponentInitial.GL3TwoFixedModel

namespace CFSG.ComponentClassification.Foote47
variable {H : Type} [Group H]

public theorem isConj_conj (x g : H) : IsConj x (g * x * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩

end CFSG.ComponentClassification.Foote47

namespace CFSG.ClassicalInvolution.Asc77.C5O
variable {G : Type} [Group G]

public theorem conj_zpow_of_inv {z c : G} (hc : z * c * z⁻¹ = c⁻¹) (n : ℤ) :
    z * c ^ n * z⁻¹ = c ^ (-n) := by
  rw [← conj_zpow, hc, inv_zpow, zpow_neg]

end CFSG.ClassicalInvolution.Asc77.C5O

namespace CFSG.LocalAnalysis.GLTheoremA.I141F

public theorem mem_map_subtype_iff {G : Type} [Group G] {K : Subgroup G} (M : Subgroup ↥K) (y : ↥K) :
    (y : G) ∈ M.map K.subtype ↔ y ∈ M := by
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.1 h
    have : z = y := Subtype.ext hzy
    rwa [this] at hz
  · intro h
    exact Subgroup.mem_map.2 ⟨y, h, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA.I141F

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81
open Subgroup
variable {G : Type} [Group G] {L : Subgroup G}

public theorem mem_map_subtype_iff {E' : Subgroup L} (y : L) :
    (y : G) ∈ E'.map L.subtype ↔ y ∈ E' :=
  Subgroup.mem_map_iff_mem L.subtype_injective

end CFSG.EvenSporadicStandard.TwoFi22.DS81

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup

public theorem characteristic_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    {D : Subgroup A} [hD : D.Characteristic] : (D.map e.toMonoidHom).Characteristic := by
  rw [characteristic_iff_map_le]
  intro φ
  have h1 := (characteristic_iff_map_le.mp hD) ((e.trans φ).trans e.symm)
  rw [map_map]
  calc D.map (φ.toMonoidHom.comp e.toMonoidHom) =
        (D.map ((e.trans φ).trans e.symm).toMonoidHom).map e.toMonoidHom := by
        rw [map_map]
        congr 1
        ext x
        simp
    _ ≤ D.map e.toMonoidHom := map_mono h1

end CFSG.Quasithin.H13.NQRigid

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S3.exists_ne_one_of_ne_bot {H : Subgroup G} (h : H ≠ ⊥) : ∃ a ∈ H, a ≠ 1 := by
  obtain ⟨⟨a, ha⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  exact ⟨a, ha, fun h1 => ha1 (Subtype.ext h1)⟩

end CFSG

namespace CFSG.Quasithin.B42Alt6
open Equiv
open Equiv.Perm

public theorem exists_perm_pair {c d : Fin 6} (hcd : c ≠ d) : ∃ g : Perm (Fin 6), g 0 = c ∧ g 1 = d := by
  set d' := swap 0 c d with hd'
  have hd'0 : d' ≠ 0 := by
    rw [hd']
    intro h
    have : d = c := by
      have h2 := congrArg (swap 0 c) h
      simpa using h2
    exact hcd this.symm
  refine ⟨swap 0 c * swap 1 d', ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by decide) hd'0.symm, swap_apply_left]
  · rw [Perm.mul_apply, swap_apply_left, hd', swap_apply_self]

end CFSG.Quasithin.B42Alt6

namespace CFSG.Quasithin.MS93.S46

public theorem _root_.CFSG.StandardType.le_normalizer_of_map_conj_le {𝔾 : Type} [Group 𝔾] {K N : Subgroup 𝔾}
    (h : ∀ k ∈ K, N.map (MulAut.conj k).toMonoidHom ≤ N) :
    K ≤ Subgroup.normalizer (N : Set 𝔾) := by
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨fun hn => h k hk ⟨n, hn, rfl⟩, fun hn => ?_⟩
  have := h k⁻¹ (K.inv_mem hk) ⟨k * n * k⁻¹, hn, rfl⟩
  simpa [mul_assoc] using this

end CFSG.Quasithin.MS93.S46

namespace CFSG.Walter.W67.JROut

public theorem conj_mul_eq {G : Type*} [Group G] (φ : MulAut G) (g : G) :
    MulAut.conj g * φ = φ * MulAut.conj (φ⁻¹ g) := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

end CFSG.Walter.W67.JROut

namespace CFSG.GH74.GLS.TwoThin
open Subgroup
open CFSG.ComponentClassification
open CFSG.LocalAnalysis.ComponentInitial
variable {H : Type*} [Group H]

omit [Group H] in
public theorem map_conj_eq_of_mem {H : Type*} [Group H] (L : Subgroup H) {l : H} (hl : l ∈ L) :
    L.map (MulAut.conj l).toMonoidHom = L := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact mul_mem (mul_mem hl ha) (inv_mem hl)
  · intro hz
    exact ⟨l⁻¹ * z * l, mul_mem (mul_mem (inv_mem hl) hz) hl,
      by simp [MulAut.conj_apply, mul_assoc]⟩

end CFSG.GH74.GLS.TwoThin

namespace CFSG.QuasithinUnique.Unc25Small
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem mem_map_iff (e : X ≃* Y) {P : Subgroup X} (x : X) :
    e x ∈ P.map e.toMonoidHom ↔ x ∈ P := by
  rw [Subgroup.mem_map_equiv]
  simp

end CFSG.QuasithinUnique.Unc25Small

namespace CFSG.Monster.B.CTIB
variable {A : Type*} [Group A]

public theorem commute_of_conj_eq {a y : A} (h : a * y * a⁻¹ = y) : Commute a y := by
  rw [mul_inv_eq_iff_eq_mul] at h
  exact h

end CFSG.Monster.B.CTIB

namespace CFSG.ComponentClassification.AschbacherStrongEmbedding.Lemma34
variable {G : Type*} [Group G]

public theorem le_or_le_of_subset_union {Y A B : Subgroup G} (h : (Y : Set G) ⊆ (A : Set G) ∪ B) :
    Y ≤ A ∨ Y ≤ B := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨y₁, hy₁Y, hy₁A⟩ := Set.not_subset.mp hcon.1
  obtain ⟨y₂, hy₂Y, hy₂B⟩ := Set.not_subset.mp hcon.2
  have hy₁B : y₁ ∈ B := (h hy₁Y).resolve_left hy₁A
  have hy₂A : y₂ ∈ A := (h hy₂Y).resolve_right hy₂B
  rcases h (Y.mul_mem hy₁Y hy₂Y) with hA | hB
  · apply hy₁A
    have := A.mul_mem hA (A.inv_mem hy₂A)
    rwa [mul_inv_cancel_right] at this
  · apply hy₂B
    have := B.mul_mem (B.inv_mem hy₁B) hB
    rwa [inv_mul_cancel_left] at this

end CFSG.ComponentClassification.AschbacherStrongEmbedding.Lemma34

namespace CFSG.AGLEmbedding
open CFSG.Quasithin
open CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem map_inclusion_subgroupOf {X L M : Subgroup G} (hXL : X ≤ L) (hLM : L ≤ M) :
    (X.subgroupOf L).map (Subgroup.inclusion hLM) = X.subgroupOf M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hXL hx⟩, hx, rfl⟩

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.EvenBN.Tits.I21.BranchZ
open Subgroup
variable {G : Type} [Group G]

public theorem isMulCommutative_subgroupOf {M L : Subgroup G} (hab : IsMulCommutative M) :
    IsMulCommutative (M.subgroupOf L) :=
  IsMulCommutative.of_comm fun a b => by
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg (Subtype.val : M → G)
      (isMulCommutative_iff.mp hab ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)

end CFSG.LocalAnalysis.EvenBN.Tits.I21.BranchZ

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs245.conj_pow_eq_one {p : ℕ} {b : G} (hb : b ^ p = 1) (k : G) : (k⁻¹ * b * k) ^ p = 1 := by
  have h := map_pow (MulAut.conj k⁻¹) b p
  simp only [MulAut.conj_apply, inv_inv] at h
  rw [← h, hb, mul_one, inv_mul_cancel]

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec10.Item107Proof
variable {W : Type*} {T : Type*} [Group W] [Group T]

public theorem comap_le_of_le_map (π : W →* T) {K : Subgroup W} (hK : π.ker ≤ K) {J : Subgroup T}
    (hJ : J ≤ K.map π) : J.comap π ≤ K := by
  intro w hw
  obtain ⟨k, hkK, hk⟩ := hJ hw
  have h1 : k⁻¹ * w ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hk, inv_mul_cancel]
  have h2 := K.mul_mem hkK (hK h1)
  rwa [mul_inv_cancel_left] at h2

end CFSG.RankThree.PartTwo.Sec10.Item107Proof

namespace CFSG.StandardType.GGL48
variable {G : Type} [Group G]

public theorem inv_mul_pow_mul (x y : G) (k : ℕ) : x⁻¹ * y ^ k * x = (x⁻¹ * y * x) ^ k := by
  have h := conj_pow (a := x⁻¹) (b := y) (i := k)
  rw [inv_inv] at h
  exact h.symm

end CFSG.StandardType.GGL48

namespace CFSG.GroupTheory
open Subgroup
variable {H : Type*} [Group H]

public theorem normalizer_le_of_map_conj_le {M X : Subgroup H} {n : H} (hn : n ∈ M)
    (h : Subgroup.normalizer ((X.map (MulAut.conj n).toMonoidHom : Subgroup H) : Set H) ≤ M) :
    Subgroup.normalizer (X : Set H) ≤ M := by
  intro x hx
  have hmap : n * x * n⁻¹ ∈
      Subgroup.normalizer ((X.map (MulAut.conj n).toMonoidHom : Subgroup H) : Set H) := by
    have hx' : (MulAut.conj n).toMonoidHom x ∈
        (Subgroup.normalizer (X : Set H)).map (MulAut.conj n).toMonoidHom :=
      Subgroup.mem_map_of_mem (MulAut.conj n).toMonoidHom hx
    rwa [Subgroup.map_equiv_normalizer_eq] at hx'
  have hxM : n * x * n⁻¹ ∈ M := h hmap
  have hxeq : x = n⁻¹ * (n * x * n⁻¹) * n := by
    symm
    calc n⁻¹ * (n * x * n⁻¹) * n
        = n⁻¹ * ((n * x) * n⁻¹) * n := by rw [mul_assoc]
      _ = (n⁻¹ * (n * x)) * n⁻¹ * n := by rw [← mul_assoc]
      _ = x * n⁻¹ * n := by rw [inv_mul_cancel_left]
      _ = x * (n⁻¹ * n) := by rw [mul_assoc]
      _ = x * 1 := by rw [inv_mul_cancel]
      _ = x := by rw [mul_one]
  rw [hxeq]
  exact M.mul_mem (M.mul_mem (M.inv_mem hn) hxM) hn

end CFSG.GroupTheory

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K64
variable {V : Type} [CommGroup V] {τ : MulAut V}

public theorem inv_eq_of_mul_self (hτ2 : τ * τ = 1) : τ⁻¹ = τ :=
  (eq_inv_of_mul_eq_one_left hτ2).symm

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K64

namespace CFSG.OddTranspositions.PartThree.WreathEndgame
variable {G : Type*} [Group G]

public theorem isConj_map_iff {H : Type*} [Group H] (Φ : G ≃* H) {a b : G} :
    IsConj (Φ a) (Φ b) ↔ IsConj a b := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨Φ.symm c, Φ.injective ?_⟩
    simpa using hc
  · exact fun h => Φ.toMonoidHom.map_isConj h

end CFSG.OddTranspositions.PartThree.WreathEndgame

namespace CFSG.QuasiDihedralFusion
universe u v
variable {A : Type u} {B : Type v} [Group A] [Group B]

public theorem map_symm_eq_of_map_eq (e : A ≃* B) {P : Subgroup A} {P' : Subgroup B}
    (h : P.map e.toMonoidHom = P') : P'.map e.symm.toMonoidHom = P := by
  rw [← h, Subgroup.map_map]
  have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A :=
    MonoidHom.ext fun x => by simp
  rw [hid, Subgroup.map_id]

end CFSG.QuasiDihedralFusion

namespace CFSG.LocalAnalysis.RankThreeUC.S15.two_le_pRank_centralizer_of_pComponent_aux

public theorem mem_normalizer_of_subgroupOf {X : Type} [Group X] {C I : Subgroup X} (hI : I ≤ C) {e : X}
    (heC : e ∈ C)
    (h : (⟨e, heC⟩ : ↥C) ∈ Subgroup.normalizer ((I.subgroupOf C : Subgroup ↥C) : Set ↥C)) :
    e ∈ Subgroup.normalizer (I : Set X) := by
  rw [Subgroup.mem_normalizer_iff] at h ⊢
  intro x
  constructor
  · intro hx
    exact (h ⟨x, hI hx⟩).1 hx
  · intro hx
    have hxC : x ∈ C := by
      have h1 : e * x * e⁻¹ ∈ C := hI hx
      have h2 := C.mul_mem (C.mul_mem (C.inv_mem heC) h1) heC
      simpa [mul_assoc] using h2
    exact (h ⟨x, hxC⟩).2 hx

end CFSG.LocalAnalysis.RankThreeUC.S15.two_le_pRank_centralizer_of_pComponent_aux

namespace CFSG.EvenSporadicStandard.Induction.Junction
open Subgroup
open CFSG.EvenSporadicStandard.Induction
variable {H : Type} [Group H] (Y : Subgroup H)

public theorem map_subtype_conj (Lt : Subgroup ↥Y) (s : ↥Y) :
    (Lt.map (MulAut.conj s).toMonoidHom).map Y.subtype =
      (Lt.map Y.subtype).map (MulAut.conj (s : H)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.EvenSporadicStandard.Induction.Junction

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open Subgroup
variable {G : Type} [Group G] {A : Subgroup G} {D : Subgroup G}

public theorem map_conj_map_subtype (hD : D ≤ A) (n : A) :
    ((D.subgroupOf A).map (MulAut.conj n).toMonoidHom).map A.subtype =
      D.map (MulAut.conj (n : G)).toMonoidHom := by
  have hcomp : A.subtype.comp (MulAut.conj n).toMonoidHom =
      (MulAut.conj (n : G)).toMonoidHom.comp A.subtype := by
    ext a
    simp [MulAut.conj_apply]
  rw [Subgroup.map_map]
  rw [hcomp]
  rw [← Subgroup.map_map]
  rw [Subgroup.map_subgroupOf_eq_of_le hD]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

namespace CFSG.LieType.HighestRoot

public theorem map_conj_subgroupOf {G : Type*} [Group G] {H X : Subgroup G} (n : H) :
    (X.subgroupOf H).map (MulAut.conj n).toMonoidHom =
      (X.map (MulAut.conj (n : G)).toMonoidHom).subgroupOf H := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

end CFSG.LieType.HighestRoot
