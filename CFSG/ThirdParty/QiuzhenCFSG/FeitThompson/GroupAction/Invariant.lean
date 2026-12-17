module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Defs

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace CFSG
end CFSG
open CFSG

open scoped commutatorElement

public lemma CFSG.isInvariant_of_characteristic {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H : Subgroup G) [H.Characteristic] : IsInvariant A G H := by
  refine ⟨?_⟩
  intro a g
  have hfixed :
      H.comap (MulDistribMulAction.toMulAut A G a).toMonoidHom = H :=
    (inferInstance : H.Characteristic).fixed (MulDistribMulAction.toMulAut A G a)
  constructor
  · intro hg
    have hg' : g ∈ H.comap (MulDistribMulAction.toMulAut A G a).toMonoidHom := by
      rw [hfixed]
      exact hg
    simpa [Subgroup.mem_comap] using hg'
  · intro hg
    have hg' : g ∈ H.comap (MulDistribMulAction.toMulAut A G a).toMonoidHom := by
      simpa [Subgroup.mem_comap] using hg
    have hg'' := hg'
    rw [hfixed] at hg''
    exact hg''

public lemma CFSG.isInvariant_normalizer_of_isInvariant {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H : Subgroup G) [IsInvariant A G H] :
    IsInvariant A G (Subgroup.normalizer H) := by
  have hforward : ∀ a : A, ∀ g : G, g ∈ Subgroup.normalizer H → a • g ∈ Subgroup.normalizer H := by
    intro a g hg
    rw [Subgroup.mem_normalizer_iff] at hg ⊢
    intro x
    calc
      x ∈ H ↔ a⁻¹ • x ∈ H :=
        (IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ x)
      _ ↔ g * (a⁻¹ • x) * g⁻¹ ∈ H := hg (a⁻¹ • x)
      _ ↔ a • (g * (a⁻¹ • x) * g⁻¹) ∈ H :=
        (IsInvariant.invariant (A := A) (G := G) (H := H) a
          (g * (a⁻¹ • x) * g⁻¹))
      _ ↔ (a • g) * x * (a • g)⁻¹ ∈ H := by
        simp [smul_mul', smul_inv_smul, mul_assoc]
  refine ⟨?_⟩
  intro a g
  constructor
  · exact hforward a g
  · intro hg
    have : a⁻¹ • (a • g) ∈ Subgroup.normalizer H := hforward a⁻¹ (a • g) hg
    simpa [inv_smul_smul] using this

public lemma CFSG.isInvariant_map_subtype {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H : Subgroup G) [IsInvariant A G H] (K : Subgroup H)
    [IsInvariant A H K] : IsInvariant A G (K.map H.subtype) := by
  -- Use the restricted action on `H`.
  refine ⟨?_⟩
  intro a g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a • x, (IsInvariant.invariant (A := A) (G := H) (H := K) a x).1 hx, ?_⟩
    rfl
  · rintro ⟨x, hx, hxg⟩
    refine ⟨a⁻¹ • x, (IsInvariant.invariant (A := A) (G := H) (H := K) a⁻¹ x).1 hx, ?_⟩
    -- Show that the chosen element maps back to `g`.
    have : ((a⁻¹ • x : H) : G) = g := by
      calc
        ((a⁻¹ • x : H) : G) = a⁻¹ • (x : G) := by rfl
        _ = a⁻¹ • (a • g) := by simpa using congrArg (fun t : G => a⁻¹ • t) hxg
        _ = g := inv_smul_smul a g
    simp only [Subgroup.subtype_apply, this]


public lemma CFSG.isInvariant_sup {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H K : Subgroup G)
    [IsInvariant A G H] [IsInvariant A G K] :
    IsInvariant A G (H ⊔ K) := by
  refine ⟨?_⟩
  intro a g
  constructor
  · intro hg
    rw [Subgroup.sup_eq_closure] at hg ⊢
    refine Subgroup.closure_induction (p := fun x _ => a • x ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)))
      (x := g) ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases hx with (hx | hx)
      · exact Subgroup.subset_closure (Or.inl ((IsInvariant.invariant (A := A) (G := G) (H := H) a x).1 hx))
      · exact Subgroup.subset_closure (Or.inr ((IsInvariant.invariant (A := A) (G := G) (H := K) a x).1 hx))
    · simp
    · intro x y _ _ hx hy
      simpa [smul_mul'] using Subgroup.mul_mem _ hx hy
    · intro x _ hx
      simpa [smul_inv'] using (Subgroup.inv_mem _ hx)
  · intro hg
    have hg' : a⁻¹ • (a • g) ∈ H ⊔ K := by
      rw [Subgroup.sup_eq_closure] at hg ⊢
      refine Subgroup.closure_induction (p := fun x _ => a⁻¹ • x ∈ Subgroup.closure ((H : Set G) ∪ (K : Set G)))
        (x := a • g) ?_ ?_ ?_ ?_ hg
      · intro x hx
        rcases hx with (hx | hx)
        · exact Subgroup.subset_closure (Or.inl ((IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ x).1 hx))
        · exact Subgroup.subset_closure (Or.inr ((IsInvariant.invariant (A := A) (G := G) (H := K) a⁻¹ x).1 hx))
      · simp
      · intro x y _ _ hx hy
        simpa [smul_mul'] using Subgroup.mul_mem _ hx hy
      · intro x _ hx
        simpa [smul_inv'] using (Subgroup.inv_mem _ hx)
    simpa [inv_smul_smul] using hg'

public lemma CFSG.isInvariant_commutator {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H K : Subgroup G)
    [IsInvariant A G H] [IsInvariant A G K] :
    IsInvariant A G ⁅H, K⁆ := by
  let S : Set G := {x : G | ∃ h ∈ H, ∃ k ∈ K, ⁅h, k⁆ = x}
  have hforward : ∀ a : A, ∀ x : G, x ∈ ⁅H, K⁆ → a • x ∈ ⁅H, K⁆ := by
    intro a x hx
    rw [Subgroup.commutator_def] at hx ⊢
    change x ∈ Subgroup.closure S at hx
    refine Subgroup.closure_induction (k := S) (p := fun y _ => a • y ∈ Subgroup.closure S) (x := x)
      ?mem ?one ?mul ?inv hx
    · rintro y ⟨h, hh, k, hk, rfl⟩
      refine Subgroup.subset_closure ?_
      refine ⟨a • h, (IsInvariant.invariant (A := A) (G := G) (H := H) a h).1 hh,
        a • k, (IsInvariant.invariant (A := A) (G := G) (H := K) a k).1 hk, ?_⟩
      calc
        ⁅a • h, a • k⁆ = (a • h) * (a • k) * (a • h)⁻¹ * (a • k)⁻¹ := rfl
        _ = a • (h * k * h⁻¹ * k⁻¹) := by
          simp [smul_mul', smul_inv', mul_assoc]
    · simp
    · intro y z _ _ hy hz
      simpa [smul_mul'] using (Subgroup.closure S).mul_mem hy hz
    · intro y _ hy
      simpa using (Subgroup.closure S).inv_mem hy
  refine ⟨?_⟩
  intro a x
  constructor
  · exact hforward a x
  · intro hx
    have : a⁻¹ • (a • x) ∈ ⁅H, K⁆ := hforward a⁻¹ (a • x) hx
    simpa [inv_smul_smul] using this

public lemma CFSG.isInvariant_centralizer {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H : Subgroup G) [IsInvariant A G H] :
    IsInvariant A G (Subgroup.centralizer (H : Set G)) := by
  have hforward : ∀ a : A, ∀ g : G,
      g ∈ Subgroup.centralizer (H : Set G) → a • g ∈ Subgroup.centralizer (H : Set G) := by
    intro a g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    intro h hh
    have hh' : a⁻¹ • h ∈ H :=
      (IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ h).1 hh
    have hcomm : (a⁻¹ • h) * g = g * (a⁻¹ • h) := hg (a⁻¹ • h) hh'
    have hcomm' : a • ((a⁻¹ • h) * g) = a • (g * (a⁻¹ • h)) :=
      congrArg (fun x => a • x) hcomm
    simpa [smul_mul', smul_smul, inv_smul_smul, mul_assoc] using hcomm'
  refine ⟨?_⟩
  intro a g
  constructor
  · exact hforward a g
  · intro hg
    have : a⁻¹ • (a • g) ∈ Subgroup.centralizer (H : Set G) := hforward a⁻¹ (a • g) hg
    simpa [inv_smul_smul] using this

public lemma CFSG.isInvariant_inf {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H K : Subgroup G)
    [IsInvariant A G H] [IsInvariant A G K] :
    IsInvariant A G (H ⊓ K) := by
  refine ⟨?_⟩
  intro a g
  constructor
  · rintro ⟨hgH, hgK⟩
    exact ⟨(IsInvariant.invariant (A := A) (G := G) (H := H) a g).1 hgH,
      (IsInvariant.invariant (A := A) (G := G) (H := K) a g).1 hgK⟩
  · intro hg
    rcases hg with ⟨hgH, hgK⟩
    have hg' : a⁻¹ • (a • g) ∈ H ⊓ K := by
      refine ⟨(IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ (a • g)).1 hgH,
        (IsInvariant.invariant (A := A) (G := G) (H := K) a⁻¹ (a • g)).1 hgK⟩
    simpa [inv_smul_smul] using hg'

public lemma CFSG.isInvariant_subgroupOf {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] (H K : Subgroup G)
    [IsInvariant A G H] [IsInvariant A G K] :
    IsInvariant A K (H.subgroupOf K) := by
  refine ⟨?_⟩
  intro a x
  constructor
  · intro hx
    have hx' : (x : G) ∈ H := hx
    have hmem : (a • (x : K) : K) ∈ H.subgroupOf K := by
      have : (a • (x : K) : G) ∈ H := by
        exact (IsInvariant.invariant (A := A) (G := G) (H := H) a (x : G)).1 hx'
      change a • (x : G) ∈ H
      exact this
    exact hmem
  · intro hx
    change (a • (x : G)) ∈ H at hx
    have hx' : (a • (x : K) : G) ∈ H := by
      exact hx
    have hx_inv : (x : G) ∈ H := by
      simpa using (IsInvariant.invariant (A := A) (G := G) (H := H) a (x : G)).2 hx'
    exact hx_inv


/-- If `X` and `Y` are invariant and `Y` normalizes `X`, then `X ⊔ Y` is invariant. -/
public theorem CFSG.isInvariant_sup_of_le_normalizer
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    (X Y : Subgroup G) (hY_le_normX : Y ≤ Subgroup.normalizer (X : Set G))
    [IsInvariant A G X] [IsInvariant A G Y] :
    IsInvariant A G (X ⊔ Y) := by
  have hXY_le_normX : X ⊔ Y ≤ Subgroup.normalizer (X : Set G) := sup_le X.le_normalizer hY_le_normX
  let : (X.subgroupOf (X ⊔ Y)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (H := X ⊔ Y) (N := X) hXY_le_normX
  have hsub_sup : X.subgroupOf (X ⊔ Y) ⊔ Y.subgroupOf (X ⊔ Y) = ⊤ := by
    calc
      X.subgroupOf (X ⊔ Y) ⊔ Y.subgroupOf (X ⊔ Y) = (X ⊔ Y).subgroupOf (X ⊔ Y) := by
        symm
        exact Subgroup.subgroupOf_sup (A := X) (A' := Y) (B := X ⊔ Y) le_sup_left le_sup_right
      _ = ⊤ := by simp
  have hforward : ∀ a : A, ∀ g : G, g ∈ X ⊔ Y → a • g ∈ X ⊔ Y := by
    intro a g hg
    let gXY : ↥(X ⊔ Y) := ⟨g, hg⟩
    have hg_sup : gXY ∈ X.subgroupOf (X ⊔ Y) ⊔ Y.subgroupOf (X ⊔ Y) := by
      simp [hsub_sup]
    rcases (Subgroup.mem_sup_of_normal_left
      (s := X.subgroupOf (X ⊔ Y)) (t := Y.subgroupOf (X ⊔ Y)) (x := gXY)).1 hg_sup with
      ⟨x, hx, y, hy, hxy⟩
    have hxX : a • ((x : ↥(X ⊔ Y)) : G) ∈ X := by
      exact
        (IsInvariant.invariant (A := A) (G := G) (H := X) a (((x : ↥(X ⊔ Y)) : G))).1 <|
          by simpa [Subgroup.mem_subgroupOf] using hx
    have hyY : a • ((y : ↥(X ⊔ Y)) : G) ∈ Y := by
      exact
        (IsInvariant.invariant (A := A) (G := G) (H := Y) a (((y : ↥(X ⊔ Y)) : G))).1 <|
          by simpa [Subgroup.mem_subgroupOf] using hy
    have hxyG : ((x : ↥(X ⊔ Y)) : G) * ((y : ↥(X ⊔ Y)) : G) = g := by
      exact congrArg Subtype.val hxy
    have hsmulG :
        a • g = a • ((x : ↥(X ⊔ Y)) : G) * (a • ((y : ↥(X ⊔ Y)) : G)) := by
      calc
        a • g = a • (((x : ↥(X ⊔ Y)) : G) * ((y : ↥(X ⊔ Y)) : G)) := by rw [← hxyG]
        _ = a • ((x : ↥(X ⊔ Y)) : G) * (a • ((y : ↥(X ⊔ Y)) : G)) := by
            simp [smul_mul']
    have hmem : a • ((x : ↥(X ⊔ Y)) : G) * (a • ((y : ↥(X ⊔ Y)) : G)) ∈ X ⊔ Y :=
      Subgroup.mul_mem_sup hxX hyY
    exact hsmulG ▸ hmem
  refine ⟨?_⟩
  intro a g
  constructor
  · exact hforward a g
  · intro hg
    have : a⁻¹ • (a • g) ∈ X ⊔ Y := hforward a⁻¹ (a • g) hg
    simpa [inv_smul_smul] using this

namespace CFSG.RankThree.PartTwo.Sec4.Sporadic
open Subgroup
variable {G : Type*} {G' : Type*} [Group G] [Group G']

end CFSG.RankThree.PartTwo.Sec4.Sporadic

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.Quasithin.E2.E22N.E111R
open scoped commutatorElement
variable {G : Type} [Group G] {K : Subgroup G}

end CFSG.Quasithin.E2.E22N.E111R

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G]

public theorem comm_of_sq_mul {a t : G} (ha : a ^ 2 = 1) (ht : t ^ 2 = 1) (hat : (a * t) ^ 2 = 1) :
    a * t = t * a := by
  have h1 : a * t * (a * t) = 1 := by simpa [pow_two] using hat
  have haa : a * a = 1 := by simpa [pow_two] using ha
  have htt : t * t = 1 := by simpa [pow_two] using ht
  have h2 : a * t = (a * t)⁻¹ := eq_inv_of_mul_eq_one_left h1
  calc a * t = (a * t)⁻¹ := h2
    _ = t⁻¹ * a⁻¹ := mul_inv_rev a t
    _ = t * a := by rw [inv_eq_of_mul_eq_one_right htt, inv_eq_of_mul_eq_one_right haa]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conj_pow_eq_inv {a y : G} (h : a * y * a⁻¹ = y⁻¹) (n : ℕ) :
    a * y ^ n * a⁻¹ = (y ^ n)⁻¹ := by
  rw [← conj_pow, h, inv_pow]

end CFSG

namespace CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1LayerD6Aux.mem_normalizer_normalizer' {F : Subgroup G} {a : G} (ha : a ∈ normalizer (F : Set G)) :
    a ∈ normalizer ((normalizer (F : Set G) : Subgroup G) : Set G) :=
  Subgroup.le_normalizer ha

end CFSG.ABGLocalTools

namespace CFSG.GH74.GLS.Stage2.Final.ModelBlock

end CFSG.GH74.GLS.Stage2.Final.ModelBlock

namespace CFSG
universe u

public theorem layer_conj_mem {G : Type*} [Group G] (H : Subgroup G) {u s : G}
    (hu : u ∈ H) (hs : s ∈ ⁅H, H⁆) : u * s * u⁻¹ ∈ ⁅H, H⁆ := by
  rw [← Subgroup.map_subtype_commutator] at hs ⊢
  obtain ⟨s', hs', rfl⟩ := hs
  exact ⟨⟨u, hu⟩ * s' * ⟨u, hu⟩⁻¹,
    (inferInstance : (_root_.commutator H).Normal).conj_mem s' hs' ⟨u, hu⟩, by simp⟩

end CFSG

namespace CFSG

public theorem qtwoDB40_ker_conj (G : Type) [Group G] :
    (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h g
    have hg := congrArg (fun φ : MulAut G => φ g) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at hg
    exact (mul_inv_eq_iff_eq_mul.mp hg).symm
  · intro h
    ext g
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h g, mul_inv_cancel_right]

end CFSG

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.k1566l2b_normal_subgroupOf_map {H G : Type*} [Group H] [Group G] (ι : H →* G)
    {U P : Subgroup H} (hUP : U ≤ P) (hN : (U.subgroupOf P).Normal) :
    ((U.map ι).subgroupOf (P.map ι)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (Subgroup.map_mono hUP)]
  intro f p hf hp
  obtain ⟨f₀, hf₀, rfl⟩ := Subgroup.mem_map.mp hf
  obtain ⟨p₀, hp₀, rfl⟩ := Subgroup.mem_map.mp hp
  refine ⟨p₀ * f₀ * p₀⁻¹,
    (Subgroup.normal_subgroupOf_iff hUP).mp hN f₀ p₀ hf₀ hp₀, ?_⟩
  simp only [map_mul, map_inv]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.A312S
variable {Γ : Type} [Group Γ]

end CFSG.Quasithin.A312S

namespace CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.Sp4
variable {G : Type} [Group G]

end CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.Sp4

namespace CFSG.RankThree.PartTwo.J2Residue
variable {G : Type} [Group G]

end CFSG.RankThree.PartTwo.J2Residue

namespace CFSG.CGT.PushingUpLit.SolK.S5Mod

public theorem xor_lt_aux : ∀ a < 16, ∀ b < 16, a ^^^ b < 16 := by decide

end CFSG.CGT.PushingUpLit.SolK.S5Mod

namespace CFSG
open scoped commutatorElement
universe u
variable {T : Type*} [Group T]

public theorem commute_of_comm {U V : Subgroup T} (hcomm : ⁅U, V⁆ = ⊥) {u v : T}
    (hu : u ∈ U) (hv : v ∈ V) : Commute u v :=
  (Subgroup.mem_centralizer_iff.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm hu) v hv).symm

end CFSG

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.mem_normalizer_centralizer_singleton_of_mem_centralizer {b z : G} (hz : z ∈ Subgroup.centralizer {b}) :
    z ∈ Subgroup.normalizer (Subgroup.centralizer {b} : Set G) := by
  have hzc : Commute z b := Subgroup.mem_centralizer_singleton_iff.mp hz
  have key : ∀ z : G, Commute z b → ∀ x ∈ Subgroup.centralizer {b},
      z * x * z⁻¹ ∈ Subgroup.centralizer {b} := by
    intro z hz x hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((hz.mul_left (Subgroup.mem_centralizer_singleton_iff.mp hx)).mul_left hz.inv_left)
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨fun hx => key z hzc x hx, fun hx => by simpa [mul_assoc] using key z⁻¹ hzc.inv_left _ hx⟩

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv

namespace CFSG.Quasithin.SmithD37
variable {U : Type} [CommGroup U]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c11_case2gen_map_conj_mul (a t : MulAut U) :
    (MulAut.conj (a * t)).toMonoidHom =
      (MulAut.conj a).toMonoidHom.comp (MulAut.conj t).toMonoidHom := by
  ext x : 1
  simp [mul_assoc]

end CFSG.Quasithin.SmithD37

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.comp618_conj_mem_map_of_characteristic {X : Subgroup G} {D : Subgroup X}
    [hD : D.Characteristic] {g : G} (hg : g ∈ normalizer (X : Set G)) {x : G}
    (hx : x ∈ D.map X.subtype) : g * x * g⁻¹ ∈ D.map X.subtype := by
  obtain ⟨y, hy, rfl⟩ := hx
  let φ := Subgroup.normalizerMonoidHom X ⟨g, hg⟩
  have hfix : D.map φ.toMonoidHom = D := (Subgroup.characteristic_iff_map_eq.mp hD) φ
  refine ⟨φ y, ?_, ?_⟩
  · rw [← hfix]
    exact Subgroup.mem_map_of_mem _ hy
  · rw [Subgroup.coe_subtype, Subgroup.normalizerMonoidHom_apply_apply_coe]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveThirteen

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.b5_FiveFiveAb_conj_mem {X N : Subgroup G} (hNX : N ≤ X)
    (hN : (N.subgroupOf X).Normal) {g n : G} (hg : g ∈ X) (hn : n ∈ N) :
    g * n * g⁻¹ ∈ N := by
  have h := hN.conj_mem ⟨n, hNX hn⟩ (Subgroup.mem_subgroupOf.2 hn) ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf] at h
  simpa using h

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.CGT.Foote82
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.commutator_eq_bot_of_commutator_commutator_eq_bot {X A : Subgroup G} (hA : ⁅A, A⁆ = A)
    (h : ⁅⁅X, A⁆, A⁆ = ⊥) : ⁅X, A⁆ = ⊥ := by
  have h1 : ⁅⁅A, X⁆, A⁆ = ⊥ := by rw [Subgroup.commutator_comm A X]; exact h
  have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h
  rw [hA] at h3
  rw [Subgroup.commutator_comm]
  exact h3

end CFSG.CGT.Foote82

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem covtwoc_three_subgroups_le {N H₁ H₂ H₃ : Subgroup G}
    (h₁ : H₁ ≤ Subgroup.normalizer (N : Set G)) (h₂ : H₂ ≤ Subgroup.normalizer (N : Set G))
    (h₃ : H₃ ≤ Subgroup.normalizer (N : Set G)) (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N)
    (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  set K := Subgroup.normalizer (N : Set G) with hK
  set f : ↥K →* ↥K ⧸ N.subgroupOf K := QuotientGroup.mk' (N.subgroupOf K) with hf
  have hmap : ∀ {H : Subgroup G}, H ≤ K → (H.subgroupOf K).map K.subtype = H := fun hH => by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hH]
  have key : ∀ X : Subgroup ↥K, X.map K.subtype ≤ N ↔ X.map f = ⊥ := by
    intro X
    rw [Subgroup.map_eq_bot_iff, hf, QuotientGroup.ker_mk', Subgroup.map_le_iff_le_comap]
    rfl
  have e : ∀ {H H' H'' : Subgroup G}, H ≤ K → H' ≤ K → H'' ≤ K →
      ⁅⁅H, H'⁆, H''⁆ =
        (⁅⁅H.subgroupOf K, H'.subgroupOf K⁆, H''.subgroupOf K⁆).map K.subtype := by
    intro H H' H'' hH hH' hH''
    rw [Subgroup.map_commutator, Subgroup.map_commutator, hmap hH, hmap hH', hmap hH'']
  rw [e h₂ h₃ h₁, key, Subgroup.map_commutator, Subgroup.map_commutator] at h1
  rw [e h₃ h₁ h₂, key, Subgroup.map_commutator, Subgroup.map_commutator] at h2
  rw [e h₁ h₂ h₃, key, Subgroup.map_commutator, Subgroup.map_commutator]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

end CFSG

namespace CFSG.Quasithin
variable {G : Type*} [Group G] {M : Subgroup G} {A : Subgroup G}

public theorem _root_.CFSG.aor_mem_normalizer_subgroupOf_of_mem {g : M} (h : (g : G) ∈ Subgroup.normalizer (A : Set G)) :
    g ∈ Subgroup.normalizer ((A.subgroupOf M : Subgroup M) : Set M) := by
  rw [Subgroup.mem_normalizer_iff]
  intro m
  exact Subgroup.mem_normalizer_iff.1 h (m : G)

end CFSG.Quasithin

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.eq_of_subgroupOf_eq' {P Q A : Subgroup G} (hP : P ≤ A) (hQ : Q ≤ A)
    (h : P.subgroupOf A = Q.subgroupOf A) : P = Q := by
  have h' := (Subgroup.subgroupOf_inj (K := A)).mp h
  rwa [inf_eq_left.mpr hP, inf_eq_left.mpr hQ] at h'

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.mem_normalizer_subgroupOf' {M Q : Subgroup G} {d : G} (hdM : d ∈ M)
    (h : d ∈ Subgroup.normalizer (Q : Set G)) :
    (⟨d, hdM⟩ : ↥M) ∈ Subgroup.normalizer (Q.subgroupOf M : Set ↥M) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
  constructor
  · intro hx
    exact (Subgroup.mem_normalizer_iff.mp h (x : G)).mp hx
  · intro hx
    exact (Subgroup.mem_normalizer_iff.mp h (x : G)).mpr hx

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.GH72.Sec3Setting
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.burnsideMag568_map_conj_centralizer (S : Subgroup G) (h : G) :
    (Subgroup.centralizer (S : Set G)).map (MulAut.conj h).toMonoidHom =
      Subgroup.centralizer ((S.map (MulAut.conj h).toMonoidHom : Subgroup G) : Set G) := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_centralizer_iff] at hy ⊢
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg _ (hy w hw)
  · intro hx
    refine ⟨(MulAut.conj h).symm x, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    have hcomm := hx ((MulAut.conj h) z) (Subgroup.mem_map_of_mem _ hz)
    have hconj := congrArg ((MulAut.conj h).symm) hcomm
    simpa [MulAut.conj_apply, mul_assoc] using hconj

end CFSG.GH72.Sec3Setting

namespace CFSG.GH74.GLS.Stage2.Local.P34
open Subgroup
variable {X : Type} [Group X]

public theorem _root_.CFSG.commutator_subgroupOf_eq_of_commutator_eq {K : Subgroup X} {P' : Subgroup X} (hPK : P' ≤ K) (hperf : ⁅P', P'⁆ = P') :
    ⁅P'.subgroupOf K, P'.subgroupOf K⁆ = P'.subgroupOf K := by
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hPK, hperf]

end CFSG.GH74.GLS.Stage2.Local.P34

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

public theorem qdd_mem_normalizer_subgroupOf_iff {K G₀ : Subgroup G} (hK : K ≤ G₀) {g : ↥G₀} :
    g ∈ normalizer ((K.subgroupOf G₀ : Subgroup ↥G₀) : Set ↥G₀) ↔
      (g : G) ∈ normalizer (K : Set G) := by
  rw [← subgroupOf_normalizer_eq hK]
  rfl

end CFSG

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

end CFSG.ABGTheoremB

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.Solomon75.mem_normalizer_map_iff_aux (φ : G ≃* G) (K : Subgroup G) (x : G) :
    φ x ∈ normalizer ((K.map φ.toMonoidHom : Subgroup G) : Set G) ↔ x ∈ normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h y
    have h1 := h (φ y)
    rw [show φ x * φ y * (φ x)⁻¹ = φ (x * y * x⁻¹) by simp [map_mul, map_inv]] at h1
    have h2 : φ (x * y * x⁻¹) ∈ K.map φ.toMonoidHom ↔ x * y * x⁻¹ ∈ K :=
      Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
    have h3 : φ y ∈ K.map φ.toMonoidHom ↔ y ∈ K := Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
    rw [h2, h3] at h1
    exact h1
  · intro h w
    obtain ⟨y, rfl⟩ := φ.surjective w
    rw [show φ x * φ y * (φ x)⁻¹ = φ (x * y * x⁻¹) by simp [map_mul, map_inv]]
    have h2 : φ (x * y * x⁻¹) ∈ K.map φ.toMonoidHom ↔ x * y * x⁻¹ ∈ K :=
      Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
    have h3 : φ y ∈ K.map φ.toMonoidHom ↔ y ∈ K := Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective
    rw [h2, h3]
    exact h y

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256
variable {G : Type} [Group G]

public theorem _root_.CFSG.d4_closure_commute {S T : Set G} (h : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure T, x * y = y * x := by
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer T := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro t ht
    exact (h s hs t ht).symm
  intro x hx y hy
  have hxT : ∀ t ∈ T, x * t = t * x := fun t ht =>
    (Subgroup.mem_centralizer_iff.1 (h1 hx) t ht).symm
  have h3 : Subgroup.closure T ≤ Subgroup.centralizer ({x} : Set G) := by
    rw [Subgroup.closure_le]
    intro t ht
    exact Subgroup.mem_centralizer_singleton_iff.2 (hxT t ht).symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h3 hy)).symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256

namespace CFSG.SignalizerFunctorTheorem.McBride.Near
open scoped Pointwise commutatorElement
universe u
variable {Γ : Type u} [Group Γ]

public theorem _root_.CFSG.ffTorus_mem_normalizer_bot (g : Γ) : g ∈ Subgroup.normalizer ((⊥ : Subgroup Γ) : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  simp

end CFSG.SignalizerFunctorTheorem.McBride.Near

namespace CFSG

public theorem B_pow_three_gen {G : Type} [Group G] {x z : G} (hx : x ^ 3 = 1)
    (hz : z ^ 3 = 1) (hxz : x * z = z * x) {c : G} (hc : c ∈ Subgroup.closure ({x, z} : Set G)) :
    c ^ 3 = 1 := by
  set A : Subgroup G := Subgroup.closure ({x, z} : Set G) with hA
  have hcx : A ≤ Subgroup.centralizer ({x} : Set G) := by
    refine (Subgroup.closure_le _).2 ?_
    intro y hy
    rcases hy with rfl | hy
    · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Subgroup.mem_centralizer_singleton_iff.2 hxz.symm
  have hcz : A ≤ Subgroup.centralizer ({z} : Set G) := by
    refine (Subgroup.closure_le _).2 ?_
    intro y hy
    rcases hy with rfl | hy
    · exact Subgroup.mem_centralizer_singleton_iff.2 hxz
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Subgroup.mem_centralizer_singleton_iff.2 rfl
  have key : ∀ c ∈ A, c ^ 3 = 1 ∧ ∀ e ∈ A, c * e = e * c := by
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      · exact ⟨hx, fun e he => (Subgroup.mem_centralizer_singleton_iff.1 (hcx he)).symm⟩
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hz, fun e he => (Subgroup.mem_centralizer_singleton_iff.1 (hcz he)).symm⟩
    | one => exact ⟨one_pow 3, fun e _ => by simp⟩
    | mul c d hc hd ihc ihd =>
      refine ⟨?_, fun e he => ?_⟩
      · have hcd : Commute c d := ihc.2 d hd
        rw [hcd.mul_pow, ihc.1, ihd.1, one_mul]
      · rw [mul_assoc, ihd.2 e he, ← mul_assoc, ihc.2 e he, mul_assoc]
    | inv c hc ihc =>
      refine ⟨by rw [inv_pow, ihc.1, inv_one], fun e he => ?_⟩
      exact (Commute.inv_left (ihc.2 e he : Commute c e))
  exact (key c hc).1

end CFSG

namespace CFSG.RankThree.PartTwo.Sec18.Item187Proof

public theorem _root_.CFSG.ka_map_mem_normalizer {Y Z : Type} [Group Y] [Group Z] (f : Y →* Z)
    {K : Subgroup Y} {g : Y} (hg : g ∈ Subgroup.normalizer (K : Set Y)) :
    f g ∈ Subgroup.normalizer ((K.map f : Subgroup Z) : Set Z) :=
  Subgroup.le_normalizer_map f (Subgroup.mem_map_of_mem f hg)

end CFSG.RankThree.PartTwo.Sec18.Item187Proof

namespace CFSG
variable {W : Type} [CommGroup W]

public theorem conj_comp_conj_inv_bstar (g : MulAut W) :
    (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
      MonoidHom.id (MulAut W) := by
  ext x
  simp [MulAut.conj_apply]

end CFSG

namespace CFSG.ComponentClassification.GrSLit.HeKMU

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.AutGamma.help_ar_pow {X : Type} [Group X] {u w : X} (huu : u * u = 1) (hww : w * w = 1)
    (j : ℕ) : u * (u * w) ^ j = ((u * w) ^ j)⁻¹ * u := by
  have hux : u * (u * w) = (u * w)⁻¹ * u := by
    calc u * (u * w) = w := by rw [← mul_assoc, huu, one_mul]
      _ = (u * w)⁻¹ * u := by rw [mul_inv_rev, inv_mul_cancel_right, inv_eq_of_mul_eq_one_right hww]
  generalize u * w = x at hux ⊢
  induction j with
  | zero => simp
  | succ j ih =>
    calc u * x ^ (j + 1) = (u * x ^ j) * x := by rw [pow_succ, mul_assoc]
      _ = (x ^ j)⁻¹ * (u * x) := by rw [ih, mul_assoc]
      _ = (x ^ j)⁻¹ * (x⁻¹ * u) := by rw [hux]
      _ = (x * x ^ j)⁻¹ * u := by rw [mul_inv_rev, mul_assoc]
      _ = (x ^ (j + 1))⁻¹ * u := by rw [pow_succ']

end CFSG.ComponentClassification.GrSLit.HeKMU

namespace CFSG
universe u

public theorem starHom_isConj_conj {G : Type} [Group G] {u v : G} (h : IsConj u v) (c : G) :
    IsConj u (c⁻¹ * v * c) :=
  h.trans (isConj_iff.mpr ⟨c⁻¹, by simp⟩)

end CFSG

namespace CFSG.CGT.Hall82.TheoremA
open Equiv

public theorem _root_.CFSG.qtwoFarSix_exists_perm_pair {a b c d : Fin 6} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Perm (Fin 6), σ a = c ∧ σ b = d := by
  have hb : swap a c b ≠ c := by
    intro h
    exact hab (((swap a c).injective (h.trans (swap_apply_left a c).symm)).symm)
  refine ⟨swap (swap a c b) d * swap a c, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hb) hcd]
  · rw [Perm.mul_apply]
    exact swap_apply_left _ _

end CFSG.CGT.Hall82.TheoremA

namespace CFSG.OddTranspositions.PartThree.Wong.SplitData
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.dew2_inv_conj_of_commute {a x : G} (h : Commute a x) : a⁻¹ * x * a = x := by
  rw [mul_assoc, ← h.eq, inv_mul_cancel_left]

end CFSG.OddTranspositions.PartThree.Wong.SplitData

namespace CFSG

public theorem rckp6_mul_self_mem_closure {G : Type*} [Group G] {a b : G} (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = b * a) {x : G} (hx : x ∈ Subgroup.closure {a, b}) :
    x * x = 1 := by
  have hgen : ∀ y ∈ Subgroup.closure {a, b}, Commute y a ∧ Commute y b := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨Commute.refl _, hab⟩
      · exact ⟨hab.symm, Commute.refl _⟩
    | one => exact ⟨Commute.one_left _, Commute.one_left _⟩
    | mul y z _ _ hy hz => exact ⟨hy.1.mul_left hz.1, hy.2.mul_left hz.2⟩
    | inv y _ hy => exact ⟨hy.1.inv_left, hy.2.inv_left⟩
  have hcomm : ∀ y ∈ Subgroup.closure {a, b}, ∀ z ∈ Subgroup.closure {a, b}, Commute y z := by
    intro y hy z hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact (hgen y hy).1
      · exact (hgen y hy).2
    | one => exact Commute.one_right _
    | mul z w _ _ hz hw => exact hz.mul_right hw
    | inv z _ hz => exact hz.inv_right
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  | one => simp
  | mul y z hy hz hy2 hz2 =>
    rw [mul_assoc, ← mul_assoc z, ← (hcomm y hy z hz).eq, mul_assoc, hz2, mul_one, hy2]
  | inv y _ hy2 => rw [← _root_.mul_inv_rev, hy2, inv_one]

end CFSG

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L15421
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.commutator_le_of_le_normalizer_right {H K : Subgroup G}
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) : ⁅H, K⁆ ≤ K := by
  rw [Subgroup.commutator_le]
  intro h hh k hk
  rw [commutatorElement_def]
  exact K.mul_mem ((Subgroup.mem_normalizer_iff.mp (hHK hh) k).mp hk) (K.inv_mem hk)

end CFSG.Quasithin.EmptyFaithfulMultiple.L15421

namespace CFSG.RankThree.PartOne.KCUnitary
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.twE6Two_conj_mem_commutator {H : Subgroup G} {g : G} (hg : g ∈ H) {y : G}
    (hy : y ∈ ⁅H, H⁆) : g * y * g⁻¹ ∈ ⁅H, H⁆ := by
  rw [← Subgroup.map_subtype_commutator] at hy ⊢
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨⟨g, hg⟩ * y' * ⟨g, hg⟩⁻¹,
    (inferInstance : (commutator H).Normal).conj_mem y' hy' ⟨g, hg⟩, rfl⟩

end CFSG.RankThree.PartOne.KCUnitary

namespace CFSG.GF2Type.CenterFour
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.sec51_dih_comm_of_conj {z₁ y : G} (hz₁ : z₁ * z₁ = 1) (h : z₁ * y * z₁ = y) :
    y * z₁ = z₁ * y := by
  calc y * z₁ = (z₁ * z₁) * y * z₁ := by rw [hz₁, one_mul]
    _ = z₁ * (z₁ * y * z₁) := by simp only [mul_assoc]
    _ = z₁ * y := by rw [h]

end CFSG.GF2Type.CenterFour

namespace CFSG.HardMathSupport.Dickson.ElementCaseBp

public theorem _root_.CFSG.coe_commutatorElement' {G : Type*} [Group G] {H : Subgroup G}
    (a b : H) : ((⁅a, b⁆ : H) : G) = ⁅(a : G), (b : G)⁆ := by
  simp [commutatorElement_def]

end CFSG.HardMathSupport.Dickson.ElementCaseBp

namespace CFSG.ComponentClassification.Asc76.Sec4
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem eq_bot_of_subgroupOf_eq_bot {H L : Subgroup G} (hHL : H ≤ L) (h : H.subgroupOf L = ⊥) :
    H = ⊥ := by
  rw [← map_subgroupOf_eq_of_le hHL, h, Subgroup.map_bot]

end CFSG.ComponentClassification.Asc76.Sec4

namespace CFSG.GroupTheory.FT63ChII
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.burnsideA315y_le_normalizer_map {R : Subgroup G} (T : Subgroup R) [T.Normal] :
    R ≤ normalizer ((T.map R.subtype : Subgroup G) : Set G) := by
  intro y hy
  have hmem : (⟨y, hy⟩ : R) ∈ normalizer (T : Set R) := by
    rw [normalizer_eq_top]
    exact mem_top _
  exact le_normalizer_map R.subtype ⟨⟨y, hy⟩, hmem, rfl⟩

end CFSG.GroupTheory.FT63ChII

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem subgroupOf_inf {T₁ T₂ L : Subgroup G} :
    (T₁ ⊓ T₂).subgroupOf L = T₁.subgroupOf L ⊓ T₂.subgroupOf L :=
  comap_inf _ _ _

end CFSG.Quasithin.H13.NQRigid

namespace CFSG.GH74.GLS.Stage1.Main
open Subgroup
variable {Gs : Type} [Group Gs]

public theorem _root_.CFSG.ComponentClassification.Sol76.Sig.GSYard02.zpowers_le_centralizer_zpowers' {x y : Gs} (hxy : x * y = y * x) :
    zpowers x ≤ centralizer (zpowers y : Set Gs) := by
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  exact ((Commute.zpow_left (Commute.symm hxy) k)).eq

end CFSG.GH74.GLS.Stage1.Main

namespace CFSG.ComponentClassification.GrSLit.HeKN
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem _root_.CFSG.conj_le_s4c2 {D K : Subgroup X} (hKD : K ≤ D) {g : X} (hg : g ∈ D) :
    K.map (MulAut.conj g).toMonoidHom ≤ D := by
  rintro _ ⟨k, hk, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact mul_mem (mul_mem hg (hKD hk)) (inv_mem hg)

end CFSG.ComponentClassification.GrSLit.HeKN

namespace CFSG.ComponentClassification.UnbalancedLayer
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem mem_normalizer_subgroupOf_of_mem {M C : Subgroup G} {g : C}
    (hg : (g : G) ∈ normalizer (M : Set G)) : g ∈ normalizer (M.subgroupOf C : Set C) := by
  rw [mem_normalizer_iff]
  intro y
  exact mem_normalizer_iff.mp hg y

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG

end CFSG

namespace CFSG.Goldschmidt.PropHSetup
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.Goldschmidt.PropHSetup

namespace CFSG.AGLEmbeddingD2.AltSurvivor
open Equiv
variable {Ω : Type*} [DecidableEq Ω]

public theorem swap_mul_swap_apply_left {a b c : Ω} (hab : a ≠ b) (hac : a ≠ c) :
    (swap a b * swap b c) a = b := by
  simp [swap_apply_of_ne_of_ne hab hac]

end CFSG.AGLEmbeddingD2.AltSurvivor

namespace CFSG.GH74.QTGen4.Recog.G23.P7.Cor37
variable {G : Type*} [Group G]

public theorem mem_zpowers_commute {a b : G} (h : a * b = b * a) {p : G} (hp : p ∈ Subgroup.zpowers b) :
    a * p = p * a := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
  have hc : Commute a b := h
  exact (hc.zpow_right k).eq

end CFSG.GH74.QTGen4.Recog.G23.P7.Cor37

namespace CFSG

public lemma fk3_fin2_ne {m m' : Fin 2} (h : m ≠ m') :
    (m = 0 ∧ m' = 1) ∨ (m = 1 ∧ m' = 0) := by
  revert m m'; decide

end CFSG

namespace CFSG

open Subgroup in
public theorem map_center_local {R : Type*} [Group R] (α : R ≃* R) :
    (center R).map α.toMonoidHom = center R := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_center_iff] at hz
    rw [mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := α.surjective y
    show α x * α z = α z * α x
    rw [← map_mul, ← map_mul, hz x]
  · refine ⟨α.symm z, ?_, by simp⟩
    rw [mem_center_iff] at hz
    rw [SetLike.mem_coe, mem_center_iff]
    intro y
    apply α.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hz (α y)

end CFSG

namespace CFSG.GH74.GLS.Stage4.Rest.F1Loc
open Subgroup

public theorem _root_.CFSG.k1471r3_main_ctr_iff {G : Type} [Group G] (T : Subgroup G) (x : G) :
    x ∈ (center ↥T).map T.subtype ↔ x ∈ T ∧ ∀ s ∈ T, s * x = x * s := by
  constructor
  · rintro ⟨⟨y, hy⟩, hyc, rfl⟩
    refine ⟨hy, fun s hs => ?_⟩
    have := Subgroup.mem_center_iff.mp hyc ⟨s, hs⟩
    simpa using congrArg Subtype.val this
  · rintro ⟨hx, hc⟩
    exact ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr fun g => Subtype.ext (hc g g.2), rfl⟩

end CFSG.GH74.GLS.Stage4.Rest.F1Loc

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem fzl59b_isConj_conj {a w : G} (k : G) : IsConj a (k * w * k⁻¹) ↔ IsConj a w :=
  ⟨fun h => h.trans (isConj_iff.mpr ⟨k, rfl⟩).symm, fun h => h.trans (isConj_iff.mpr ⟨k, rfl⟩)⟩

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.TwoHSData

public theorem isConj_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    {x y : G} (h : IsConj x y) : IsConj (e x) (e y) := by
  rw [isConj_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨e c, by rw [← map_mul, ← map_inv, ← map_mul, hc]⟩

end CFSG.EvenSporadicStandard.HNRecog.TwoHSData

namespace CFSG

public theorem burnsideF4gF4Inv_isConj_map {A B : Type} [Group A] [Group B] (e : A ≃* B) {a b : A} :
    IsConj (e a) (e b) ↔ IsConj a b :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h,
    fun h => e.toMonoidHom.map_isConj h⟩

end CFSG

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isConj_self_conj (g y : G) : IsConj y (g * y * g⁻¹) := isConj_iff.2 ⟨g, rfl⟩

end CFSG

namespace CFSG
variable {G : Type} [Group G]

public theorem isConj_conj_right (g b x : G) : IsConj b (g * x * g⁻¹) ↔ IsConj b x :=
  ⟨fun h => h.trans (isConj_iff.2 ⟨g, rfl⟩).symm, fun h => h.trans (isConj_iff.2 ⟨g, rfl⟩)⟩

end CFSG

namespace CFSG

public theorem gamma_isConj_iff {G : Type} [Group G] {a x : G} (hx : IsConj a x)
    (b : G) : IsConj x b ↔ IsConj a b :=
  ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.Section4
variable {G : Type} [Group G]

public theorem _root_.CFSG.isConj_conj_of {c x : G} (hx : IsConj c x) (g : G) :
    IsConj c (g * x * g⁻¹) :=
  hx.trans (isConj_iff.2 ⟨g, rfl⟩)

end CFSG.EvenSporadicStandard.HNRecog.Section4

namespace CFSG.EvenSporadicStandard.HNRecog
open Subgroup
variable {H : Type} {G : Type} [Group H] [Group G]

public lemma _root_.CFSG.sec8t84h_mem_normalizer_of_map (f : H →* G) (hf : Function.Injective f)
    {A : Subgroup H} {n : H} (hn : f n ∈ normalizer (A.map f : Set G)) :
    n ∈ normalizer (A : Set H) := by
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro y
  rw [← Subgroup.mem_map_iff_mem hf (K := A) (x := y),
    ← Subgroup.mem_map_iff_mem hf (K := A) (x := n * y * n⁻¹),
    show f (n * y * n⁻¹) = f n * f y * (f n)⁻¹ by rw [map_mul, map_mul, map_inv]]
  exact hn (f y)

end CFSG.EvenSporadicStandard.HNRecog

namespace CFSG.Quasithin.H13.U4V
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ABGTheoremB.cr23_normal_of_commutator_le {H : Subgroup G} (hH : commutator G ≤ H) : H.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have h1 : g * x * g⁻¹ * x⁻¹ ∈ H :=
    hH (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))
  have h2 := H.mul_mem h1 hx
  simpa using h2

end CFSG.Quasithin.H13.U4V

namespace CFSG.GF2Type.SmithTypeE.LMod

end CFSG.GF2Type.SmithTypeE.LMod

namespace CFSG.ClassicalInvolution.Q3.Sec13.L94
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.conj_eq_of_comm' {x y : G} (h : x * y = y * x) : y * x * y⁻¹ = x := by
  rw [← h, mul_inv_cancel_right]

end CFSG.ClassicalInvolution.Q3.Sec13.L94

namespace CFSG.Quasithin.F112Crit
variable {K : Type*} [Group K]

end CFSG.Quasithin.F112Crit

namespace CFSG.GH74.GLS.Stage1.Thm6.Sec14.IVK91Proof
open Subgroup
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.Quasithin.E2.mem_centralizer_subgroupOf_iff₄ {H S : Subgroup Y} (hSH : S ≤ H) (n : ↥H) :
    n ∈ centralizer ((S.subgroupOf H : Subgroup ↥H) : Set ↥H) ↔
      (n : Y) ∈ centralizer (S : Set Y) := by
  constructor
  · intro hn
    rw [mem_centralizer_iff] at hn ⊢
    intro y hy
    have := hn ⟨y, hSH hy⟩ hy
    exact congrArg Subtype.val this
  · intro hn
    rw [mem_centralizer_iff] at hn ⊢
    intro h hh
    exact Subtype.ext (hn (h : Y) hh)

end CFSG.GH74.GLS.Stage1.Thm6.Sec14.IVK91Proof

namespace CFSG.Quasithin.C58
open Subgroup
universe u v
variable {X : Type u} [Group X] {G : Type v} [Group G] {f : X →* G}

public theorem _root_.CFSG.SignalizerFunctorTheorem.Quadratic.lift_map_inf_centralizer (hf : Function.Injective f) (A B : Subgroup X) :
    (A ⊓ centralizer (B : Set X)).map f = A.map f ⊓ centralizer (B.map f : Set G) := by
  ext y
  constructor
  · rintro ⟨a, ⟨haA, haC⟩, rfl⟩
    refine ⟨⟨a, haA, rfl⟩, mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, (mem_centralizer_iff.mp haC) b hb]
  · rintro ⟨⟨a, haA, rfl⟩, hC⟩
    refine ⟨a, ⟨haA, mem_centralizer_iff.mpr fun b hb => hf ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact (mem_centralizer_iff.mp hC) (f b) ⟨b, hb, rfl⟩

end CFSG.Quasithin.C58

namespace CFSG
universe u
variable {G : Type u} [Group G] [Finite G] {X : Subgroup G}

omit [Finite G] in
public theorem lift_map_centralizer_A {K L : Subgroup G} (hK : K ≤ X) (hL : L ≤ X) :
    (K.subgroupOf X ⊓ Subgroup.centralizer ((L.subgroupOf X : Subgroup X) : Set X)).map
        X.subtype = K ⊓ Subgroup.centralizer (L : Set G) := by
  ext g
  constructor
  · rintro ⟨y, ⟨hyK, hyC⟩, rfl⟩
    refine ⟨hyK, Subgroup.mem_centralizer_iff.mpr fun l hl => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hyC ⟨l, hL hl⟩ hl)
  · rintro ⟨hgK, hgC⟩
    refine ⟨⟨g, hK hgK⟩, ⟨hgK, Subgroup.mem_centralizer_iff.mpr fun l hl => ?_⟩, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hgC l hl)

end CFSG

namespace CFSG

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.centralizer_inv_eq (y : G) :
    centralizer ({y⁻¹} : Set G) = centralizer ({y} : Set G) := by
  ext z
  simp only [Subgroup.mem_centralizer_singleton_iff]
  exact (Commute.inv_right_iff (a := z) (b := y))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG

public theorem s16h_e3_normalizerMonoidHom_conj {G : Type} [Group G] (Ω : Subgroup G)
    (y : ↥Ω) :
    Ω.normalizerMonoidHom ⟨y.1, Subgroup.le_normalizer y.2⟩ = MulAut.conj y := by
  ext z
  rw [Subgroup.normalizerMonoidHom_apply_apply_coe, MulAut.conj_apply]
  rfl

end CFSG

namespace CFSG.Wreathed.TorusSplitting
variable {G : Type*} [Group G]

public theorem _root_.CFSG.wcgapk_mem_centralizer_subgroupOf (V : Subgroup G) (x : Subgroup.normalizer (V : Set G)) :
    x ∈ Subgroup.centralizer ((V.subgroupOf (Subgroup.normalizer (V : Set G)) :
        Subgroup (Subgroup.normalizer (V : Set G))) : Set (Subgroup.normalizer (V : Set G))) ↔
      (x : G) ∈ Subgroup.centralizer (V : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h v hv
    exact congrArg Subtype.val (h ⟨v, Subgroup.le_normalizer hv⟩ (Subgroup.mem_subgroupOf.mpr hv))
  · intro h v hv
    exact Subtype.ext (h v (Subgroup.mem_subgroupOf.mp hv))

end CFSG.Wreathed.TorusSplitting

namespace CFSG.ClassicalInvolution
variable {G : Type} [Group G]

public theorem mem_normalizer_of_mem_centralizer_of_normal {K : Subgroup G} {z : G}
    (hKC : K ≤ Subgroup.centralizer ({z} : Set G))
    (hKn : (K.subgroupOf (Subgroup.centralizer ({z} : Set G))).Normal) {s : G}
    (hs : s ∈ Subgroup.centralizer ({z} : Set G)) : s ∈ Subgroup.normalizer (K : Set G) := by
  have key : ∀ t ∈ Subgroup.centralizer ({z} : Set G), ∀ k ∈ K, t * k * t⁻¹ ∈ K := by
    intro t ht k hk
    have h := hKn.conj_mem ⟨k, hKC hk⟩ (Subgroup.mem_subgroupOf.mpr hk) ⟨t, ht⟩
    exact Subgroup.mem_subgroupOf.mp h
  rw [Subgroup.mem_normalizer_iff]
  intro k
  constructor
  · exact key s hs k
  · intro hk
    have := key s⁻¹ (inv_mem hs) _ hk
    simpa [mul_assoc] using this

end CFSG.ClassicalInvolution

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.map_centralizer_eq_of_mulAut {G : Type*} [Group G] (φ : MulAut G) (H : Subgroup G) :
    (centralizer (H : Set G)).map φ.toMonoidHom =
      centralizer ((H.map φ.toMonoidHom : Subgroup G) : Set G) := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨h, hh, rfl⟩
    change φ h * φ y = φ y * φ h
    rw [← map_mul, ← map_mul, hy h hh]
  · refine ⟨φ.symm x, fun h hh => φ.injective ?_, φ.apply_symm_apply x⟩
    rw [map_mul, map_mul, φ.apply_symm_apply]
    exact hx (φ h) ⟨h, hh, rfl⟩

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
variable {Q : Type} [Group Q] {J : Subgroup Q}

public theorem normalizerMonoidHom_fix_iff {x : Q} (hx : x ∈ Subgroup.normalizer (J : Set Q))
    (y : ↥J) : J.normalizerMonoidHom ⟨x, hx⟩ y = y ↔ x * (y : Q) = (y : Q) * x := by
  rw [Subtype.ext_iff, Subgroup.normalizerMonoidHom_apply_apply_coe, mul_inv_eq_iff_eq_mul]

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG
open scoped IsMulCommutative commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cen_le_of_mem_zpowers {b y : G} (hy : y ∈ zpowers b) :
    centralizer ({b} : Set G) ≤ centralizer ({y} : Set G) := by
  intro c hc
  rw [mem_centralizer_singleton_iff] at hc ⊢
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
  exact (Commute.zpow_right (show Commute c b from hc) k).eq

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem cent_symm {x a : G} :
    x ∈ centralizer ({a} : Set G) ↔ a ∈ centralizer ({x} : Set G) := by
  rw [mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, Commute.symm_iff]

end CFSG

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.r65l_commutator_mem_right {A : Subgroup G} {t a : G}
    (ht : t ∈ normalizer (A : Set G)) (ha : a ∈ A) : ⁅t, a⁆ ∈ A := by
  have h1 : t * a * t⁻¹ ∈ A := (mem_normalizer_iff.mp ht a).mp ha
  have h2 : t * a * t⁻¹ * a⁻¹ ∈ A := A.mul_mem h1 (A.inv_mem ha)
  simpa [commutatorElement_def] using h2

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.Quasithin.Kleidman.F53Hss36
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.Quasithin.Kleidman.F53Hss36

namespace CFSG
variable {G : Type} [Group G] {z : G} {j : G}

public theorem mem_centralizer_Z {g : G} (hgz : g ∈ Subgroup.centralizer ({z} : Set G))
    (hgj : g ∈ Subgroup.centralizer ({j} : Set G)) :
    g ∈ Subgroup.centralizer ((Subgroup.closure ({z, j} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.centralizer_closure]
  intro w hw
  rcases hw with rfl | rfl
  · exact (Subgroup.mem_centralizer_singleton_iff.mp hgz).symm
  · exact (Subgroup.mem_centralizer_singleton_iff.mp hgj).symm

end CFSG

namespace CFSG
open scoped Pointwise
universe u
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem centralizer_zpowers_iff {u x : G} :
    x ∈ Subgroup.centralizer (Subgroup.zpowers u : Set G) ↔ x * u = u * x := by
  constructor
  · intro hx
    exact (Subgroup.mem_centralizer_iff.mp hx u (Subgroup.mem_zpowers u)).symm
  · intro hx
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    exact ((Commute.zpow_right hx k).eq).symm

end CFSG

namespace CFSG.RankThree.Chevalley.EvenF4QPlus
open scoped Pointwise commutatorElement
variable {G : Type*} {G' : Type*} [Group G] [Group G'] {φ : G →* G'}

public theorem _root_.CFSG.tbkls5b_map_inf_centralizer (hφ : Function.Injective φ) (A : Subgroup G)
    (S : Set G) :
    (A ⊓ Subgroup.centralizer S).map φ = A.map φ ⊓ Subgroup.centralizer (φ '' S) := by
  ext y
  constructor
  · rintro ⟨y₀, ⟨hA, hC⟩, rfl⟩
    refine ⟨⟨y₀, hA, rfl⟩, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hC s hs]
  · rintro ⟨⟨y₀, hA, rfl⟩, hC⟩
    refine ⟨y₀, ⟨hA, Subgroup.mem_centralizer_iff.2 fun s hs => hφ ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.1 hC _ ⟨s, hs, rfl⟩

end CFSG.RankThree.Chevalley.EvenF4QPlus

namespace CFSG.RankThree.S4Free.Stell
open Subgroup
open scoped Pointwise
universe u
variable {H : Type u} [Group H] [Finite H]

omit [Finite H] in
public theorem _root_.CFSG.mem_normalCore' {K : Subgroup H} {a : H} :
    a ∈ K.normalCore ↔ ∀ b : H, b * a * b⁻¹ ∈ K :=
  Iff.rfl

end CFSG.RankThree.S4Free.Stell

namespace CFSG.RankThree.PartTwo.Sec17
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_normalizer_of_le_of_isMulCommutative {X H K : Subgroup G} (hX : IsMulCommutative X)
    (hH : H ≤ X) (hK : K ≤ X) : K ≤ Subgroup.normalizer (H : Set G) := by
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have hc : k * y = y * k := congrArg Subtype.val (hX.is_comm.comm ⟨k, hK hk⟩ ⟨y, hH hy⟩)
    rw [hc, mul_inv_cancel_right]
    exact hy
  · intro hy
    have hyX : y ∈ X := by
      have := X.mul_mem (X.mul_mem (X.inv_mem (hK hk)) (hH hy)) (hK hk)
      simpa [mul_assoc] using this
    have hc : k * y = y * k := congrArg Subtype.val (hX.is_comm.comm ⟨k, hK hk⟩ ⟨y, hyX⟩)
    rw [hc, mul_inv_cancel_right] at hy
    exact hy

end CFSG.RankThree.PartTwo.Sec17

namespace CFSG.LocalAnalysis.GorensteinLyons.SteinbergCG
open Subgroup
open scoped commutatorElement IsMulCommutative
variable {H : Type*} {G : Type*} [Group H] [Group G] {f : H →* G} {B : Subgroup H}

public theorem map_comap_inf_of_le_map {S : Subgroup G} (hS : S ≤ B.map f) :
    (S.comap f ⊓ B).map f = S := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_inf.mp hx).1
  · intro s hs
    obtain ⟨b, hb, rfl⟩ := hS hs
    exact ⟨b, mem_inf.mpr ⟨hs, hb⟩, rfl⟩

end CFSG.LocalAnalysis.GorensteinLyons.SteinbergCG

namespace CFSG

public theorem closure_pair_mul_comm {M : Type} [Group M] {a b : M} (hab : a * b = b * a) {u v : M}
    (hu : u ∈ Subgroup.closure {a, b}) (hv : v ∈ Subgroup.closure {a, b}) : u * v = v * u := by
  have hs : ({a, b} : Set M).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have h := Subgroup.closure_le_centralizer_centralizer ({a, b} : Set M)
  exact Set.centralizer_centralizer_comm_of_comm hs _ (h hu) _ (h hv)

end CFSG

namespace CFSG.TBSBaer
universe u

public theorem commutator_eq_one_of_left_mem_center
    {G : Type u} [Group G] {z x : G} (hz : z ∈ Subgroup.center G) :
    ⁅z, x⁆ = 1 := by
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    ((Subgroup.mem_center_iff.mp hz x).symm)

end CFSG.TBSBaer

namespace CFSG.OddStandard.AltStdSec.SwapPattern
variable {X : Type} [Group X] [Finite X] {t : X}

omit [Finite X] in
public theorem _root_.CFSG.fiveCyc_comm_conj {s t k : X} (hst : s * t = t * s) :
    s * (t * k * t⁻¹) * s⁻¹ = t * (s * k * s⁻¹) * t⁻¹ := by
  have hsinv : t⁻¹ * s⁻¹ = s⁻¹ * t⁻¹ := by
    simpa [mul_inv_rev] using congrArg (fun x : X => x⁻¹) hst
  calc s * (t * k * t⁻¹) * s⁻¹
      = s * t * k * (t⁻¹ * s⁻¹) := by simp only [mul_assoc]
    _ = t * s * k * (t⁻¹ * s⁻¹) := by rw [hst]
    _ = t * s * k * (s⁻¹ * t⁻¹) := by rw [hsinv]
    _ = t * (s * k * s⁻¹) * t⁻¹ := by simp only [mul_assoc]

end CFSG.OddStandard.AltStdSec.SwapPattern

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.OddStandard.SmallF3.HarrisU33.Ctx4Q
open Subgroup
variable {G : Type} [Group G] [Finite G] {rho : G}

omit [Finite G] in
public theorem mem_cent_rho {a : G} (h : rho * a = a * rho) : a ∈ centralizer ({rho} : Set G) :=
  mem_centralizer_iff.mpr fun h' hh => by rw [Set.mem_singleton_iff.mp hh]; exact h

end CFSG.OddStandard.SmallF3.HarrisU33.Ctx4Q

namespace CFSG.ComponentClassification.FooteLit
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S11.cfC_mem_normalizer_centralizer {t g : G} (hg : g * t = t * g) :
    g ∈ normalizer ((centralizer ({t} : Set G) : Subgroup G) : Set G) :=
  le_normalizer (mem_centralizer_singleton_iff.mpr hg)

end CFSG.ComponentClassification.FooteLit

namespace CFSG

public theorem map_center_eq_self {L' : Type} [Group L'] (a : MulAut L') :
    (Subgroup.center L').map (a : L' →* L') = Subgroup.center L' := by
  simp

end CFSG

namespace CFSG.TBSBaer
universe u

public theorem _root_.CFSG.Section11.theorem_11_7_smul_commutatorElement
    {A G : Type u} [Group A] [Group G] [MulDistribMulAction A G]
    (a : A) (x y : G) :
    a • ⁅x, y⁆ = ⁅a • x, a • y⁆ := by
  simp [commutatorElement_def]

end CFSG.TBSBaer

namespace CFSG.StandardType.FrameRoute.FS81
variable {G : Type} [Group G]

public theorem quot_eq_one_iff {N A : Subgroup G} [(A.subgroupOf N).Normal] (u : ↥N) :
    (QuotientGroup.mk u : ↥N ⧸ A.subgroupOf N) = 1 ↔ (u : G) ∈ A := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end CFSG.StandardType.FrameRoute.FS81

namespace CFSG

open Subgroup in
public theorem map_conj_le_of_le_normalizer {G : Type*} [Group G] {U H : Subgroup G} {g : G}
    (hg : g ∈ normalizer (U : Set G)) (hH : H ≤ U) :
    H.map (MulAut.conj g).toMonoidHom ≤ U := by
  rw [← Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]
  exact Subgroup.map_mono hH

end CFSG

namespace CFSG.StandardType

public theorem gg2ldml_zpowers_subtype_iff {G : Type} [Group G] {Bs : Subgroup G} {y : G}
    (hy : y ∈ Bs) (b : ↥Bs) :
    (b : G) ∈ Subgroup.zpowers y ↔ b ∈ Subgroup.zpowers (⟨y, hy⟩ : ↥Bs) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  · intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.StandardType

namespace CFSG

open Subgroup in
public theorem zjc_map_normalizer {G : Type*} [Group G] {H : Subgroup G} (F : Subgroup H) :
    (normalizer (F : Set H)).map H.subtype =
      H ⊓ normalizer ((F.map H.subtype : Subgroup G) : Set G) := by
  have h1 : F = (F.map H.subtype).comap H.subtype :=
    (comap_map_eq_self_of_injective H.subtype_injective F).symm
  have h2 : F.map H.subtype ≤ H.subtype.range := by
    rw [range_subtype]
    exact map_subtype_le F
  conv_lhs => rw [h1, ← comap_normalizer_eq_of_le_range h2]
  rw [map_comap_eq, range_subtype]

end CFSG

namespace CFSG.StandardType.SporadicShape

end CFSG.StandardType.SporadicShape

namespace CFSG.QuasiDihedralFusion

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.fourFive_isMulCommutative_of_mulEquiv {A : Type*} {B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsMulCommutative A) : IsMulCommutative B := by
  rw [isMulCommutative_iff] at h ⊢
  intro a b
  apply e.symm.injective
  rw [map_mul, map_mul, h]

end CFSG.QuasiDihedralFusion

namespace CFSG.RankThree.PartTwo.Sec21.FF84
variable {X : Type} [Group X]

public theorem _root_.CFSG.zpow_eq_one_of_cube {u : X} (hu : u ^ 3 = 1) {k : ℤ} (hk : (3 : ℤ) ∣ k) :
    u ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have h3 : u ^ (3 : ℤ) = 1 := by simpa using hu
  rw [zpow_mul, h3, one_zpow]

end CFSG.RankThree.PartTwo.Sec21.FF84

namespace CFSG

public theorem congr_apply_mk {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (y : MulAut X) (v : X) :
    MulAut.congr e y (e v) = e (y v) := by
  simp [MulAut.congr_apply]

end CFSG

namespace CFSG.Semidihedral.LocalPrimeFailure
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.transfer_centralizer_aux1 (H : Subgroup G) (A : Subgroup H) :
    (Subgroup.centralizer (A : Set H)).map H.subtype =
      H ⊓ Subgroup.centralizer ((A.map H.subtype : Subgroup G) : Set G) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx a ha)
  · rintro x ⟨hxH, hx⟩
    refine ⟨⟨x, hxH⟩, Subgroup.mem_centralizer_iff.mpr fun a ha => ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx a ⟨a, ha, rfl⟩)

end CFSG.Semidihedral.LocalPrimeFailure

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148S
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.main_subgroupOf_zpowers {L : Subgroup G} {c : G} (hcL : c ∈ L) :
    (Subgroup.zpowers c).subgroupOf L = Subgroup.zpowers (⟨c, hcL⟩ : L) := by
  have hmap : (Subgroup.zpowers (⟨c, hcL⟩ : L)).map L.subtype = Subgroup.zpowers c :=
    MonoidHom.map_zpowers _ _
  rw [← hmap]
  exact Subgroup.comap_map_eq_self_of_injective L.subtype_injective _

end CFSG.RankThree.PartTwo.Sec4.Ronan148S

namespace CFSG.Monster.B.TwoA.Census

public theorem _root_.CFSG.getElem!_range_map {α : Type*} [Inhabited α] (f : ℕ → α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).toArray[k]! = f k := by
  simp [hk]

end CFSG.Monster.B.TwoA.Census

namespace CFSG.Monster.Existence.StdOdd
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {F : Subgroup G}

omit [Finite G] in
public theorem mem_normalizer_map_characteristic {g : G} (hg : g ∈ normalizer (F : Set G))
    (K : Subgroup F) [K.Characteristic] :
    g ∈ normalizer ((K.map F.subtype : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hF := Subgroup.mem_normalizer_iff.1 hg x
  let φ : MulAut F := F.normalizerMonoidHom ⟨g, hg⟩
  have hφ : ∀ y : F, ((φ y : F) : G) = g * y * g⁻¹ := fun y => rfl
  have hK : ∀ y : F, φ y ∈ K ↔ y ∈ K := by
    intro y
    have h1 := Subgroup.Characteristic.fixed ‹K.Characteristic› φ
    have h2 : y ∈ K.comap φ.toMonoidHom ↔ y ∈ K := by rw [h1]
    rw [Subgroup.mem_comap] at h2
    exact h2
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨φ k, (hK k).2 hk, hφ k⟩
  · rintro ⟨k', hk', hx⟩
    have hxF : x ∈ F := hF.2 (hx ▸ k'.2)
    refine ⟨⟨x, hxF⟩, ?_, rfl⟩
    have : φ ⟨x, hxF⟩ = k' := Subtype.ext (by rw [hφ]; exact hx.symm)
    have h3 : φ ⟨x, hxF⟩ ∈ K := by
      rw [this]
      exact hk'
    exact (hK _).1 h3

end CFSG.Monster.Existence.StdOdd

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem prime614_characteristic_map {S N : Subgroup G} (hSN : S ≤ N)
    {C : Subgroup ↥N} (hCS : C ≤ S.subgroupOf N)
    (hC : (C.subgroupOf (S.subgroupOf N)).Characteristic) :
    ((C.map N.subtype).subgroupOf S).Characteristic := by
  set e := Subgroup.subgroupOfEquivOfLe hSN
  have heq : (C.map N.subtype).subgroupOf S =
      (C.subgroupOf (S.subgroupOf N)).map e.toMonoidHom := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, hCS hy⟩, Subgroup.mem_subgroupOf.mpr hy, ?_⟩
      apply Subtype.ext
      rw [MulEquiv.coe_toMonoidHom, Subgroup.subgroupOfEquivOfLe_apply_coe]
      exact hyx
    · rintro ⟨z, hz, hzx⟩
      refine ⟨z, Subgroup.mem_subgroupOf.mp hz, ?_⟩
      have := congrArg Subtype.val hzx
      rw [MulEquiv.coe_toMonoidHom, Subgroup.subgroupOfEquivOfLe_apply_coe] at this
      exact this
  rw [heq, Subgroup.characteristic_iff_map_eq]
  intro ψ
  have h1 := Subgroup.characteristic_iff_map_eq.mp hC ((e.trans ψ).trans e.symm)
  calc ((C.subgroupOf (S.subgroupOf N)).map e.toMonoidHom).map ψ.toMonoidHom
      = ((C.subgroupOf (S.subgroupOf N)).map ((e.trans ψ).trans e.symm).toMonoidHom).map
          e.toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        congr 1
    _ = (C.subgroupOf (S.subgroupOf N)).map e.toMonoidHom := by rw [h1]

end CFSG

namespace CFSG.Walter
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.wj_map_conj_map_conj_inv (g : G) (A : Subgroup G) :
    (A.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = A := by
  rw [Subgroup.map_map]
  convert Subgroup.map_id A
  ext x
  simp [mul_assoc]

end CFSG.Walter

namespace CFSG.LocalAnalysis.GorensteinLyons
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.conj_mem_map_center {Q : Subgroup G} {g : G} (hg : g ∈ normalizer (Q : Set G)) {y : G}
    (hy : y ∈ (center Q).map Q.subtype) : g * y * g⁻¹ ∈ (center Q).map Q.subtype := by
  obtain ⟨c, hc, rfl⟩ := hy
  refine ⟨Q.normalizerMonoidHom ⟨g, hg⟩ c, ?_, rfl⟩
  have h := characteristic_iff_map_eq.mp (inferInstance : (center Q).Characteristic)
    (Q.normalizerMonoidHom ⟨g, hg⟩)
  rw [← h]
  exact mem_map_of_mem _ hc

end CFSG.LocalAnalysis.GorensteinLyons

namespace CFSG.QuasithinUnique.Setup.Layer
variable {X : Type*} [Group X]

public theorem _root_.CFSG.LieType.Chevalley.RootWeightDatum.top_map_subtype_eq (A : Subgroup X) : (⊤ : Subgroup ↥A).map A.subtype = A := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.QuasithinUnique.Setup.Layer

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily.IsLeviFamily
open scoped commutatorElement
open Subgroup
variable {Q : Type} [Group Q] [Finite Q] {P : Subgroup Q}

omit [Finite Q] in
public theorem badSet_M_normal
    {P N T : Subgroup Q}
    (hNle : N ≤ P) (hNnormal : (N.subgroupOf P).Normal)
    (hTleP : T ≤ P) (hTnormalP : (T.subgroupOf P).Normal) :
    ((N ⊓ T).subgroupOf P).Normal := by
  have hMleP : N ⊓ T ≤ P := inf_le_left.trans hNle
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hMleP]
  refine (le_inf ?_ ?_).trans (Subgroup.inf_normalizer_le_normalizer_inf)
  · exact (Subgroup.normal_subgroupOf_iff_le_normalizer hNle).mp hNnormal
  · exact (Subgroup.normal_subgroupOf_iff_le_normalizer hTleP).mp hTnormalP

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily.IsLeviFamily

namespace CFSG.LieType.SeitzGeneration

public theorem _root_.CFSG.LieType.Chevalley.mulAut_conj_injective_of_center_eq_bot {K : Type*} [Group K] (h : Subgroup.center K = ⊥) :
    Function.Injective (MulAut.conj : K →* MulAut K) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  have hmem : c ∈ Subgroup.center K := by
    rw [Subgroup.mem_center_iff]
    intro n
    have h1 := DFunLike.congr_fun hc n
    rw [MulAut.conj_apply, MulAut.one_apply] at h1
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  rwa [h, Subgroup.mem_bot] at hmem

end CFSG.LieType.SeitzGeneration

namespace CFSG

public theorem _root_.CFSG.SectionRank.center_eq_ker_of_mulEquiv {X S : Type} [Group X] [Group S]
    (θ : X ⧸ Subgroup.center X ≃* S) :
    (θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))).ker = Subgroup.center X := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

end CFSG

namespace CFSG.ComponentClassification.AschbacherToolkit.Bender.AutTransport
variable {G : Type*} [Group G] {G' : Type*} [Group G']

public theorem _root_.CFSG.congr_mulAutConj (e : G ≃* G') (s : G) : MulAut.congr e (MulAut.conj s) = MulAut.conj (e s) := by
  ext g'
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulAut.conj_apply, map_mul, map_inv,
    MulEquiv.apply_symm_apply]

end CFSG.ComponentClassification.AschbacherToolkit.Bender.AutTransport

namespace CFSG.ABGLocalTools
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.le_normalizer_map_subtype' (K : Subgroup G) (N : Subgroup K) [N.Normal] :
    K ≤ normalizer ((N.map K.subtype : Subgroup G) : Set G) := by
  have h := Subgroup.le_normalizer_map (H := N) K.subtype
  rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

end CFSG.ABGLocalTools

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.Semidihedral.FixedCoreNontrivial

public theorem _root_.CFSG.Walter.map_centralizer_singleton_mulEquiv {X Y : Type*} [Group X] [Group Y] (φ : X ≃* Y) (y : X) :
    (Subgroup.centralizer ({y} : Set X)).map φ.toMonoidHom =
      Subgroup.centralizer ({φ y} : Set Y) := by
  ext z
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg φ h
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at h'
    exact h'
  · intro h
    apply φ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact h

end CFSG.Semidihedral.FixedCoreNontrivial

namespace CFSG
open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {A : Subgroup G}

public theorem map_subgroupOf_eq (hA : A ≤ H) : (A.subgroupOf H).map H.subtype = A := by
  rw [subgroupOf_map_subtype, inf_eq_left.2 hA]

end CFSG

namespace CFSG.Quasithin.F6
variable {D : Type*} [Group D] [Finite D]

end CFSG.Quasithin.F6

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.mem_normalizer_inf_of {x : G} {H K : Subgroup G} (hH : x ∈ normalizer (H : Set G))
    (hK : x ∈ normalizer (K : Set G)) : x ∈ normalizer ((H ⊓ K : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hH hK ⊢
  rw [Subgroup.map_inf _ _ _ (MulAut.conj x).injective, hH, hK]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem subgroupOf_commutator_eq {A B M : Subgroup G} (hA : A ≤ M) (hB : B ≤ M) :
    ⁅A.subgroupOf M, B.subgroupOf M⁆ = (⁅A, B⁆ : Subgroup G).subgroupOf M := by
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
    Subgroup.map_subgroupOf_eq_of_le hB,
    Subgroup.map_subgroupOf_eq_of_le (Subgroup.commutator_le_of_le hA hB)]

end CFSG

namespace CFSG
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem le_normalizer_of_comm_GA1 {A B : Subgroup (MulAut V)}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : B ≤ Subgroup.normalizer (A : Set (MulAut V)) :=
  fun b hb => Subgroup.centralizer_le_normalizer _
    (Subgroup.mem_centralizer_iff.mpr fun a ha => hcomm a ha b hb)

end CFSG

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem subgroupOf_normal_of_comm {VU Z : Subgroup G} (hVUab : ∀ a ∈ VU, ∀ b ∈ VU, a * b = b * a) :
    (Z.subgroupOf VU).Normal := ⟨fun n hn g' => by
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have e : ((g' * n * g'⁻¹ : ↥VU) : G) = n := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hVUab _ g'.2 _ n.2, mul_inv_cancel_right]
  rw [e]
  exact hn⟩

end CFSG

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81.Reifart
open Subgroup
variable {G : Type} [Group G] {H : Subgroup G}

public theorem _root_.CFSG.EvenSporadicStandard.TwoFi22.DS81.Fi24Branch.mem_map_E_subtype_iff {S : Subgroup ↥H} {x : G} :
    x ∈ S.map H.subtype ↔ ∃ hx : x ∈ H, (⟨x, hx⟩ : ↥H) ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hS⟩
    exact ⟨⟨x, hx⟩, hS, rfl⟩

end CFSG.EvenSporadicStandard.TwoFi22.DS81.Reifart

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.i227um_le_normalizer {M L : Subgroup G} (hLM : L ≤ M)
    (hN : (L.subgroupOf M).Normal) : M ≤ Subgroup.normalizer (L : Set G) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hLM).mp hN

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG

open Subgroup in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.W183K3.w183K3Dyn_le_normalizer_of_comm {Y : Type} [Group Y] {A B : Subgroup Y}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : B ≤ normalizer (A : Set Y) := fun b hb =>
  (Subgroup.centralizer_le_normalizer (A : Set Y))
    (Subgroup.mem_centralizer_iff.mpr fun a ha => h a ha b hb)

end CFSG

namespace CFSG

public theorem psimple_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    Nonempty (A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B) :=
  ⟨QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)⟩

end CFSG

namespace CFSG.LocalAnalysis.RankThreeUC.S15
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_of_card_three_aux1 (M : Subgroup G) (D : Subgroup ↥M) :
    (Subgroup.normalizer (D : Set ↥M)).map M.subtype =
      M ⊓ Subgroup.normalizer ((D.map M.subtype : Subgroup G) : Set G) := by
  have hsub : (D.map M.subtype).subgroupOf M = D :=
    Subgroup.comap_map_eq_self_of_injective M.subtype_injective D
  have h := Subgroup.subgroupOf_normalizer_eq (H := D.map M.subtype) (N := M)
    (Subgroup.map_subtype_le D)
  rw [hsub] at h
  rw [← h, Subgroup.subgroupOf_map_subtype, inf_comm]

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.ComponentClassification.GrSLit.L34Sec5S
open CFSG
open Subgroup
open scoped commutatorElement

end CFSG.ComponentClassification.GrSLit.L34Sec5S

namespace CFSG.Quasithin.MS93
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.Quasithin.MS93

namespace CFSG

public theorem normalized_commutator {G : Type*} [Group G] {M P : Subgroup G}
    (h : ∀ m ∈ M, ∀ g ∈ P, m * g * m⁻¹ ∈ P) : ∀ m ∈ M, ∀ g ∈ ⁅P, P⁆, m * g * m⁻¹ ∈ ⁅P, P⁆ := by
  intro m hm g hg
  have hle : P.map (MulAut.conj m).toMonoidHom ≤ P := by
    rintro _ ⟨y, hy, rfl⟩
    exact h m hm y hy
  have h1 : (MulAut.conj m) g ∈ (⁅P, P⁆).map (MulAut.conj m).toMonoidHom := ⟨g, hg, rfl⟩
  rw [Subgroup.map_commutator] at h1
  exact Subgroup.commutator_mono hle hle h1

end CFSG

namespace CFSG

public theorem _root_.CFSG.Semidihedral.Local.mul_comm_of_mul_mul_inv_mul_inv_eq_one {X : Type*} [Group X] {a b : X} (h : a * b * a⁻¹ * b⁻¹ = 1) :
    a * b = b * a :=
  commutatorElement_eq_one_iff_mul_comm.mp (by rw [commutatorElement_def]; exact h)

end CFSG

namespace CFSG
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem dcm_map_conj_eq_iff {J : Subgroup X} {y : X} :
    J.map (MulAut.conj y).toMonoidHom = J ↔ y ∈ Subgroup.normalizer (J : Set X) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {J : Type} [Group J]

public theorem smul_mem_center {D : Type*} [Group D] [MulDistribMulAction J D] (g : J) {z : D}
    (hz : z ∈ Subgroup.center D) : g • z ∈ Subgroup.center D := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro d
  have h : d = g • (g⁻¹ • d) := (smul_inv_smul g d).symm
  rw [h, ← smul_mul', ← smul_mul', hz]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG

public lemma conj_inv_comp_conj_bstar {W : Type} [CommGroup W] (x : MulAut W) :
    ((MulAut.conj x⁻¹).toMonoidHom).comp ((MulAut.conj x).toMonoidHom) =
      MonoidHom.id (MulAut W) := by
  have h1 : (MulAut.conj x⁻¹ * MulAut.conj x).toMonoidHom =
      ((MulAut.conj x⁻¹).toMonoidHom).comp ((MulAut.conj x).toMonoidHom) := rfl
  rw [← h1, ← map_mul, inv_mul_cancel, map_one]
  exact MulEquiv.toMonoidHom_refl

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA.P55.I336
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.commute_of_mem_zpowers189 {y g a : G} (h : y * g = g * y) (ha : a ∈ Subgroup.zpowers y) :
    a * g = g * a := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  exact (Commute.zpow_left (show Commute y g from h) k).eq

end CFSG.LocalAnalysis.GLTheoremA.P55.I336

namespace CFSG.QuasithinUnique.A5.Kc3Cert
variable {G : Type*} [Group G] [Finite G]

end CFSG.QuasithinUnique.A5.Kc3Cert

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem comm_of_commutator_eq_bot {H N : Subgroup G} (h : ⁅H, N⁆ = ⊥) {x y : G} (hx : x ∈ H)
    (hy : y ∈ N) : x * y = y * x :=
  (Subgroup.mem_centralizer_iff.1 (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h hx) y hy).symm

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem normalizer_le_normalizer_map_subtype_of_char {Q : Subgroup G} {Z₀ : Subgroup Q}
    (hZ₀ : Z₀.Characteristic) :
    normalizer (Q : Set G) ≤ normalizer ((Z₀.map Q.subtype : Subgroup G) : Set G) := by
  intro g hg
  let σ : MulAut Q := Q.normalizerMonoidHom ⟨g, hg⟩
  have hσ : ∀ x : Q, ((σ x : Q) : G) = g * x * g⁻¹ := fun x =>
    normalizerMonoidHom_apply_apply_coe _ _ _
  have hfix : ∀ x : Q, σ x ∈ Z₀ ↔ x ∈ Z₀ := fun x => by
    conv_rhs => rw [← hZ₀.fixed σ]
    rfl
  rw [mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨x₀, hx₀, rfl⟩
    exact ⟨σ x₀, (hfix x₀).mpr hx₀, hσ x₀⟩
  · rintro ⟨y₀, hy₀, hy⟩
    have hxQ : x ∈ Q := by
      have h1 : g * x * g⁻¹ ∈ Q := by rw [← hy]; exact y₀.2
      exact ((mem_normalizer_iff.mp hg) x).mpr h1
    refine ⟨⟨x, hxQ⟩, (hfix _).mp ?_, rfl⟩
    have h2 : σ ⟨x, hxQ⟩ = y₀ := Subtype.ext (by rw [hσ]; exact hy.symm)
    rw [h2]
    exact hy₀

end CFSG

namespace CFSG
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem le_normalizer_map_of_characteristic {K L : Subgroup Q}
    (hLK : L ≤ Subgroup.normalizer (K : Set Q)) (P : Subgroup ↥K) [P.Characteristic] :
    L ≤ Subgroup.normalizer ((P.map K.subtype : Subgroup Q) : Set Q) := by
  have key : ∀ g ∈ Subgroup.normalizer (K : Set Q), ∀ x ∈ P.map K.subtype,
      g * x * g⁻¹ ∈ P.map K.subtype := by
    intro g hg x hx
    obtain ⟨x', hx', rfl⟩ := hx
    set α : MulAut ↥K := Subgroup.normalizerMonoidHom K ⟨g, hg⟩ with hα
    have h1 : α x' ∈ P := by
      have := (inferInstance : P.Characteristic)
      rw [Subgroup.characteristic_iff_map_le] at this
      exact this α ⟨x', hx', rfl⟩
    exact ⟨α x', h1, rfl⟩
  intro l hl
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key l (hLK hl) x, fun hx => ?_⟩
  have := key l⁻¹ (Subgroup.inv_mem _ (hLK hl)) _ hx
  simpa [mul_assoc] using this

end CFSG

namespace CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X] {t : X}

omit [Finite X] in
public theorem t_conj_of_mem_C {g : X} (hg : g ∈ centralizer ({t} : Set X)) : g * t * g⁻¹ = t := by
  rw [mem_centralizer_singleton_iff.mp hg, mul_inv_cancel_right]

end CFSG

namespace CFSG.Quasithin.H13.L32A.C.SkPf
open scoped Pointwise
variable {M : Type} [Group M]

public theorem _root_.CFSG.map_mem_normalizer_of_map_eq {U : Subgroup M} {φ : MulAut M} (hφ : U.map φ.toMonoidHom = U)
    {b : M} (hb : b ∈ Subgroup.normalizer (U : Set M)) :
    φ b ∈ Subgroup.normalizer (U : Set M) := by
  have h := Subgroup.map_equiv_normalizer_eq U φ
  rw [hφ] at h
  rw [← h]
  exact ⟨b, hb, rfl⟩

end CFSG.Quasithin.H13.L32A.C.SkPf

namespace CFSG

public theorem _root_.CFSG.SeitzReduction.E7Pilot.center_le_ker_of_surjective_of_center_eq_bot {K C : Type*} [Group K] [Group C] {π : K →* C}
    (hπ : Function.Surjective π) (hZC : Subgroup.center C = ⊥) :
    Subgroup.center K ≤ π.ker := fun z hz => by
  have hc : π z ∈ Subgroup.center C := by
    rw [Subgroup.mem_center_iff]
    intro c
    obtain ⟨y, rfl⟩ := hπ c
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz y]
  rw [hZC, Subgroup.mem_bot] at hc
  exact hc

end CFSG

namespace CFSG

public theorem conj_ker {X : Type} [Group X] :
    (MulAut.conj : X →* MulAut X).ker = Subgroup.center X := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro hx g
    have h1 := DFunLike.congr_fun hx g
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h1
    exact h1.symm
  · intro hx
    ext g
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, hx g]

end CFSG

namespace CFSG.OddStandard.SmallF3.FritzII
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem fzFus_conj_of_eq {a b g : G} (hab : g * a * g⁻¹ = b) : IsConj a b :=
  isConj_iff.mpr ⟨g, hab⟩

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG
open scoped commutatorElement
variable {T : Type} [Group T] [Finite T]

set_option linter.unusedSectionVars false in
public theorem mem_normalizer_inf_C {H K : Subgroup T} {g : T}
    (hH : g ∈ Subgroup.normalizer (H : Set T)) (hK : g ∈ Subgroup.normalizer (K : Set T)) :
    g ∈ Subgroup.normalizer ((H ⊓ K : Subgroup T) : Set T) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  rw [Subgroup.mem_inf, Subgroup.mem_inf]
  exact and_congr (Subgroup.mem_normalizer_iff.mp hH h) (Subgroup.mem_normalizer_iff.mp hK h)

end CFSG

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem _root_.CFSG.sz32b_mem_normalizer_iff_map {H : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq

end CFSG.StandardType

namespace CFSG.Quasithin.Rk2
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.St84.Setup.s46sp4q_le_normalizer_inf {A X Y : Subgroup G} (hX : A ≤ Subgroup.normalizer (X : Set G))
    (hY : A ≤ Subgroup.normalizer (Y : Set G)) :
    A ≤ Subgroup.normalizer ((X ⊓ Y : Subgroup G) : Set G) := by
  intro a ha
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_inf_eq _ _ _ (MulAut.conj a).injective,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hX ha),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hY ha)]

end CFSG.Quasithin.Rk2

namespace CFSG
open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_N_CLE {V Q : Subgroup G} {w : G}
    (hwV : w ∈ normalizer (V : Set G)) (hwQ : w ∈ normalizer (Q : Set G)) :
    w ∈ normalizer ((V ⊓ centralizer (Q : Set G) : Subgroup G) : Set G) := by
  have hQ : normalizer (Q : Set G) ≤ normalizer (centralizer (Q : Set G) : Set G) :=
    (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer _)).1 inferInstance
  exact inf_normalizer_le_normalizer_inf ⟨hwV, hQ hwQ⟩

end CFSG

namespace CFSG

open scoped commutatorElement in
open Subgroup in
public theorem subgroupOf_centralizer_singleton {G : Type*} [Group G] {X : Subgroup G} {g : G} (hg : g ∈ X) :
    (centralizer ({g} : Set G)).subgroupOf X = centralizer ({(⟨g, hg⟩ : X)} : Set X) := by
  ext x
  rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  exact ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩

end CFSG

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.ggMap_conj_centralizer (x : G) (S : Subgroup G) :
    (Subgroup.centralizer S).map (MulAut.conj x).toMonoidHom =
      Subgroup.centralizer (S.map (MulAut.conj x).toMonoidHom) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    rw [Subgroup.coe_map, Set.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have h := Subgroup.mem_centralizer_iff.mp hc t ht
    have h' := congrArg (MulAut.conj x) h
    simpa using h'
  · intro y hy
    rw [Subgroup.mem_map]
    refine ⟨(MulAut.conj x).symm y, ?_, (MulAut.conj x).apply_symm_apply y⟩
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have hy' : MulAut.conj x s ∈ S.map (MulAut.conj x).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hs
    have h := Subgroup.mem_centralizer_iff.mp hy _ hy'
    have h' := congrArg (MulAut.conj x).symm h
    simpa [MulAut.conj_symm_apply, mul_assoc] using h'

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sec32d_mem_normalizer_of_centralizer {T : Subgroup G} {x : G}
    (h : x ∈ centralizer (T : Set G)) : x ∈ normalizer (T : Set G) :=
  Subgroup.centralizer_le_normalizer _ h

end CFSG

namespace CFSG

end CFSG

namespace CFSG.Quasithin.E2.E22N.E111R
open scoped commutatorElement
variable {G : Type} [Group G] {K : Subgroup G}

public theorem _root_.CFSG.Quasithin.C58.mem_centralizer_subgroupOf_iff' {D : Subgroup G} (hD : D ≤ K) {k : ↥K} :
    k ∈ Subgroup.centralizer (D.subgroupOf K : Set ↥K) ↔
      (k : G) ∈ Subgroup.centralizer (D : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h d hd
    have := h ⟨d, hD hd⟩ (Subgroup.mem_subgroupOf.mpr hd)
    exact congrArg Subtype.val this
  · intro h d hd
    exact Subtype.ext (h d (Subgroup.mem_subgroupOf.mp hd))

end CFSG.Quasithin.E2.E22N.E111R

namespace CFSG
open Subgroup
variable {G : Type} [Group G] (Y : Subgroup G)

public theorem map_centralizer_subtype' (y : ↥Y) :
    (centralizer ({y} : Set ↥Y)).map Y.subtype = centralizer ({(y : G)} : Set G) ⊓ Y := by
  ext x
  rw [Subgroup.mem_map, Subgroup.mem_inf]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, z.2⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    exact congrArg Subtype.val hz
  · rintro ⟨hx, hxY⟩
    refine ⟨⟨x, hxY⟩, ?_, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    exact Subtype.ext hx

end CFSG

namespace CFSG
variable {G : Type*} [Group G]

public theorem subgroupOf_le_subgroupOf_iff_of_le {X Y H : Subgroup G} (hX : X ≤ H) (hY : Y ≤ H) :
    X.subgroupOf H ≤ Y.subgroupOf H ↔ X ≤ Y := by
  rw [← Subgroup.map_le_map_iff_of_injective H.subtype_injective,
    Subgroup.map_subgroupOf_eq_of_le hX, Subgroup.map_subgroupOf_eq_of_le hY]

end CFSG

namespace CFSG
open scoped IsMulCommutative
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.L1233.mem_normalizer_inv_mul_of_map_eq {H : Subgroup G} {a a' : G}
    (h : H.map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj a').toMonoidHom) :
    a'⁻¹ * a ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq]
  have h1 := congrArg (fun K : Subgroup G => K.map (MulAut.conj a'⁻¹).toMonoidHom) h
  simp only [Subgroup.map_map] at h1
  have e1 : ((MulAut.conj a'⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom) =
      (MulAut.conj (a'⁻¹ * a)).toMonoidHom := by
    ext x
    simp [mul_assoc]
  have e2 : ((MulAut.conj a'⁻¹).toMonoidHom.comp (MulAut.conj a').toMonoidHom) =
      MonoidHom.id G := by
    ext x
    simp [mul_assoc]
  rw [e1, e2, Subgroup.map_id] at h1
  exact h1

end CFSG

namespace CFSG

public theorem exists_mulAut_conj_of_mem_normalizer_range {Γ H : Type*} [Group Γ] [Group H] {ρ : Γ →* H}
    (hρ : Function.Injective ρ) {x : H} (hx : x ∈ Subgroup.normalizer (ρ.range : Set H)) :
    ∃ α : MulAut Γ, ∀ γ, ρ (α γ) = x * ρ γ * x⁻¹ := by
  let e : Γ ≃* ρ.range := MonoidHom.ofInjective hρ
  let c : MulAut ρ.range := ρ.range.normalizerMonoidHom ⟨x, hx⟩
  refine ⟨e.trans (c.trans e.symm), fun γ => ?_⟩
  have h1 : ρ ((e.trans (c.trans e.symm)) γ) = ((e (e.symm (c (e γ))) : ρ.range) : H) := rfl
  rw [h1, MulEquiv.apply_symm_apply]
  exact Subgroup.normalizerMonoidHom_apply_apply_coe ρ.range ⟨x, hx⟩ (e γ)

end CFSG

namespace CFSG

public theorem fc_conj_injective {G : Type} [Group G] (g : G) :
    Function.Injective (MulAut.conj g).toMonoidHom := by
  rw [MulEquiv.coe_toMonoidHom]
  exact (MulAut.conj g).injective

end CFSG

namespace CFSG.Quasithin.C41Pf.AltN
open Equiv
open Equiv.Perm
open scoped commutatorElement
variable {n : ℕ} {a : Fin n} {b : Fin n} (hab : a ≠ b)

omit hab in
public theorem _root_.CFSG.comm_swap_apply (hab : a ≠ b) {g : Perm (Fin n)} (hg : g * swap a b = swap a b * g) :
    (g a = a ∧ g b = b) ∨ (g a = b ∧ g b = a) := by
  have h1 : g b = swap a b (g a) := by
    have := congrArg (fun f : Perm (Fin n) => f a) hg
    simpa [Perm.mul_apply] using this
  by_cases ha : g a = a
  · left
    rw [ha, swap_apply_left] at h1
    exact ⟨ha, h1⟩
  by_cases hb : g a = b
  · right
    rw [hb, swap_apply_right] at h1
    exact ⟨hb, h1⟩
  exfalso
  rw [swap_apply_of_ne_of_ne ha hb] at h1
  exact hab (g.injective h1).symm

end CFSG.Quasithin.C41Pf.AltN

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem conj_mem_conj_map {E : Subgroup G} {g x : G} (hx : x ∈ E) :
    g * x * g⁻¹ ∈ E.map (MulAut.conj g).toMonoidHom :=
  ⟨x, hx, rfl⟩

end CFSG

namespace CFSG
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

public theorem le_normalizer_of_le_of_abelian {X A B : Subgroup G} (hX : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a)
    (hA : A ≤ X) (hB : B ≤ X) : B ≤ Subgroup.normalizer (A : Set G) := by
  refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
  intro b hb
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  exact hX a (hA ha) b (hB hb)

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem fzl_nrm_of_mem {N C : Subgroup G} (hNC : ∀ c ∈ C, ∀ n ∈ N, c * n * c⁻¹ ∈ N) {k : G}
    (hk : k ∈ C) : k ∈ normalizer (N : Set G) := by
  rw [mem_normalizer_iff]
  intro h
  refine ⟨fun hh => hNC k hk h hh, fun hh => ?_⟩
  have := hNC k⁻¹ (C.inv_mem hk) _ hh
  simpa [mul_assoc] using this

end CFSG

namespace CFSG.CGT.Stroth77.Sec226ZIdx
variable {G : Type} [Group G]

public theorem conj_pow_eq (g y : G) (n : ℕ) : (g⁻¹ * y * g) ^ n = g⁻¹ * y ^ n * g := by
  have h := conj_pow (a := g⁻¹) (b := y) (i := n)
  rwa [inv_inv] at h

end CFSG.CGT.Stroth77.Sec226ZIdx

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.A5Ind
open scoped commutatorElement
variable {X : Type} [Group X] {W : Subgroup X} [W.Normal]

public theorem comm_mem_iff (b k : X) :
    ⁅b, k⁆ ∈ W ↔ (QuotientGroup.mk b : X ⧸ W) * QuotientGroup.mk k =
      QuotientGroup.mk k * QuotientGroup.mk b := by
  rw [← QuotientGroup.eq_one_iff, ← commutatorElement_eq_one_iff_mul_comm]
  exact Iff.rfl

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.A5Ind

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma135b

public theorem mem_normalizer_of_map_le {X : Type} [Group X] {J : Subgroup X} {g : X}
    (h1 : J.map (MulAut.conj g).toMonoidHom ≤ J) (h2 : J.map (MulAut.conj g⁻¹).toMonoidHom ≤ J) :
    g ∈ Subgroup.normalizer (J : Set X) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    exact h1 ⟨y, hy, rfl⟩
  · intro hy
    have : g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ ∈ J := h2 ⟨g * y * g⁻¹, hy, rfl⟩
    simpa [mul_assoc] using this

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma135b

namespace CFSG.LocalAnalysis.RankThreeTheoremC.P34YData
open Subgroup
open scoped commutatorElement
variable {Y : Type} [Group Y] [Finite Y] {L : Subgroup Y}

omit [Finite Y] in
public theorem _root_.CFSG.Timmesfeld.Bridge.Asc72.center_le_centralizer (L : Subgroup Y) : center Y ≤ centralizer (L : Set Y) := fun _ hz =>
  mem_centralizer_iff.mpr fun l _ => (mem_center_iff.mp hz l)

end CFSG.LocalAnalysis.RankThreeTheoremC.P34YData

namespace CFSG

public theorem _root_.CFSG.OddTranspositions.PartThree.Nine.NineSixSetting.zpowers_le_normalizer_of_commute {M : Type} [Group M] {a b : M} (h : a * b = b * a) :
    Subgroup.zpowers a ≤ Subgroup.normalizer (Subgroup.zpowers b : Set M) := by
  refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  exact Commute.zpow_left (Commute.symm h) k

end CFSG

namespace CFSG.Quasithin.Stroth.Rq
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_map_conj_iff {H : Subgroup G} {g y : G} :
    y ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * y * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

end CFSG.Quasithin.Stroth.Rq

namespace CFSG.Quasithin.J4L4
variable {Y : Type*} {X : Type*} [Group Y] [Group X]

public theorem map_le_normalizer_map {H P B : Subgroup Y} (π : ↥H →* X)
    (hPB : P ≤ Subgroup.normalizer (B : Set Y)) :
    (P.subgroupOf H).map π ≤
      Subgroup.normalizer (((B.subgroupOf H).map π : Subgroup X) : Set X) := by
  have key : ∀ p ∈ P.subgroupOf H, ∀ x ∈ (B.subgroupOf H).map π,
      π p * x * (π p)⁻¹ ∈ (B.subgroupOf H).map π := by
    intro p hp x hx
    obtain ⟨b, hb, rfl⟩ := hx
    refine ⟨p * b * p⁻¹, ?_, by simp only [map_mul, map_inv]⟩
    have hp' : (p : Y) ∈ P := Subgroup.mem_subgroupOf.1 hp
    have hb' : (b : Y) ∈ B := Subgroup.mem_subgroupOf.1 hb
    exact Subgroup.mem_subgroupOf.2 ((Subgroup.mem_normalizer_iff.1 (hPB hp') b).1 hb')
  rintro _ ⟨p, hp, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact key p hp x
  · intro hx
    have := key p⁻¹ ((P.subgroupOf H).inv_mem hp) _ hx
    simpa [mul_assoc] using this

end CFSG.Quasithin.J4L4

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU.U6LocalAux

public theorem commutator_quotient_eq_top {Y : Type*} [Group Y] (hperf : commutator Y = ⊤)
    (N : Subgroup Y) [N.Normal] : commutator (Y ⧸ N) = ⊤ := by
  have := congrArg (Subgroup.map (QuotientGroup.mk' N)) hperf
  rw [commutator, Subgroup.map_commutator, Subgroup.map_top_of_surjective _
    (QuotientGroup.mk'_surjective N)] at this
  rw [commutator]
  exact this

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU.U6LocalAux

namespace CFSG.LargeExtraspecial.S10
universe u
open Subgroup

public theorem zpowers_le_normalizer_of_inv {X : Type*} [Group X] {y d : X}
    (hyd : y * d * y⁻¹ = d⁻¹) : zpowers y ≤ normalizer (zpowers d : Set X) := by
  have hmap : (zpowers d).map (MulAut.conj y).toMonoidHom = zpowers d := by
    rw [MonoidHom.map_zpowers]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hyd, zpowers_inv]
  rw [zpowers_le, mem_normalizer_iff]
  intro z
  constructor
  · intro hz
    rw [← hmap]
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [← hmap] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hwz
    have : w = z := by
      have := congrArg (fun u => y⁻¹ * u * y) hwz
      simpa [mul_assoc] using this
    rw [← this]
    exact hw

end CFSG.LargeExtraspecial.S10

namespace CFSG.SeitzReduction.LinearPilot

public theorem commutatorElement_mul_central {G : Type*} [Group G] {p q z z' : G}
    (hz : z ∈ Subgroup.center G) (hz' : z' ∈ Subgroup.center G) : ⁅p * z, q * z'⁆ = ⁅p, q⁆ := by
  rw [Subgroup.mem_center_iff] at hz hz'
  have c1 : ∀ a b : G, z * (a * b) = a * (z * b) := fun a b => by
    rw [← mul_assoc, ← hz a, mul_assoc]
  have c2 : ∀ a b : G, z' * (a * b) = a * (z' * b) := fun a b => by
    rw [← mul_assoc, ← hz' a, mul_assoc]
  simp only [commutatorElement_def, _root_.mul_inv_rev, mul_assoc]
  rw [c1 q, c1 z', mul_inv_cancel_left, c2 p⁻¹, mul_inv_cancel_left]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.ComponentClassification.UnbalancedLayer
open Subgroup
variable {H : Type*} [Group H]

public theorem conj_mem_of_normal_subgroupOf {D C : Subgroup H} (hDC : D ≤ C)
    (hDn : (D.subgroupOf C).Normal) {c x : H} (hc : c ∈ C) (hx : x ∈ D) : c * x * c⁻¹ ∈ D :=
  mem_subgroupOf.mp (hDn.conj_mem ⟨x, hDC hx⟩ (mem_subgroupOf.mpr hx) ⟨c, hc⟩)

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.GroupTheory

public theorem mem_normalizer_zpowers_of_inv {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ = y⁻¹) : x ∈ Subgroup.normalizer (Subgroup.zpowers y : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers (x * y * x⁻¹) = Subgroup.zpowers y
  rw [h, Subgroup.zpowers_inv]

end CFSG.GroupTheory

namespace CFSG.RankThree.PartTwo.Sec21.Item222Proof
variable {P : Type*} [Group P]

public theorem eq_one_of_eq_inv (hP3 : ∀ a : P, a ^ 3 = 1) {w : P} (h : w = w⁻¹) : w = 1 := by
  have h2 : w * w = 1 := by
    calc w * w = w * w⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel w
  have h3 : w * w * w = 1 := by rw [← pow_three', hP3]
  rwa [h2, one_mul] at h3

end CFSG.RankThree.PartTwo.Sec21.Item222Proof

namespace CFSG.Quasithin.H13.Ch4
variable {G : Type} [Group G]

public theorem map_conj_le_of_mem_normalizer {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) : K.map (MulAut.conj g).toMonoidHom ≤ K := by
  rintro _ ⟨k, hk, rfl⟩
  exact (Subgroup.mem_normalizer_iff.mp hg k).mp hk

end CFSG.Quasithin.H13.Ch4

namespace CFSG.ASVolI.H16

public theorem klein_mul_mem {X : Type*} [Group X] {z d : X} (hz : z * z = 1) (hd : d * d = 1)
    (hzd : z * d = d * z) {a b : X} (ha : a = 1 ∨ a = z ∨ a = d ∨ a = z * d)
    (hb : b = 1 ∨ b = z ∨ b = d ∨ b = z * d) :
    a * b = 1 ∨ a * b = z ∨ a * b = d ∨ a * b = z * d := by
  have hzd' : d * z = z * d := hzd.symm
  have hzzd : z * (z * d) = d := by rw [← mul_assoc, hz, one_mul]
  have hdzd : d * (z * d) = z := by rw [← mul_assoc, ← hzd, mul_assoc, hd, mul_one]
  have hzdz : (z * d) * z = d := by rw [hzd, mul_assoc, hz, mul_one]
  have hzdd : (z * d) * d = z := by rw [mul_assoc, hd, mul_one]
  have hzdzd : (z * d) * (z * d) = 1 := by rw [← mul_assoc, hzdz, hd]
  rcases ha with ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb <;>
    rw [ha, hb] <;>
    simp [hz, hd, hzd', hzzd, hdzd, hzdz, hzdd, hzdzd]

end CFSG.ASVolI.H16

namespace CFSG.StandardType.GGFF
open scoped Pointwise
variable {G : Type} [Group G]

public lemma conj_inj (g : G) {t u : G} (h : g * t * g⁻¹ = g * u * g⁻¹) : t = u := by
  have h' := congrArg (fun z => g⁻¹ * z * g) h
  simpa [mul_assoc] using h'

end CFSG.StandardType.GGFF

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.inv_mul_inv_comm {a b : G} (h : a * b = b * a) : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := by
  rw [← mul_inv_rev, ← mul_inv_rev, h]

end CFSG

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem conj_eq_of_comm {c x : Y} (h : c * x = x * c) : c * x * c⁻¹ = x := by
  rw [h, mul_inv_cancel_right]

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.Quasithin.H13.Ch4.E443
variable {G : Type} [Group G]

public theorem subgroupOf_ne_bot {A K : Subgroup G} (hAK : A ≤ K) (hA : A ≠ ⊥) : A.subgroupOf K ≠ ⊥ :=
  fun h => hA (by rw [← Subgroup.map_subgroupOf_eq_of_le hAK, h, Subgroup.map_bot])

end CFSG.Quasithin.H13.Ch4.E443

namespace CFSG.ClassicalInvolution.Q3.TC.Thin
variable {n : ℕ}

public theorem map_eq_of_fix {σ : Equiv.Perm (Fin n)} {γ : Finset (Fin n)} (hσ : ∀ x ∈ γ, σ x = x) :
    γ.map σ.toEmbedding = γ := by
  ext y
  rw [Finset.mem_map_equiv]
  constructor
  · intro h
    have e := hσ _ h
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    exact h
  · intro h
    rwa [show σ.symm y = y by rw [Equiv.symm_apply_eq, hσ y h]]

end CFSG.ClassicalInvolution.Q3.TC.Thin

namespace CFSG.CGT.PushingUpLit.Nine
variable {G : Type} [Group G]

public theorem centralizer_map_equiv (c : G ≃* G) (A : Subgroup G) :
    Subgroup.centralizer ((A.map c.toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.centralizer (A : Set G)).map c.toMonoidHom := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff]
  constructor
  · intro h a ha
    apply c.injective
    simpa using h (c a) (Subgroup.mem_map_of_mem c.toMonoidHom ha)
  · rintro h _ ⟨a, ha, rfl⟩
    simpa using congrArg c (h a ha)

end CFSG.CGT.PushingUpLit.Nine

namespace CFSG.Quasithin
universe u v
variable {Mb : Type u} [Group Mb] {Mb' : Type v} [Group Mb'] (θ : Mb ≃* Mb')

public theorem _root_.CFSG.StandardType.RootCentExc.centralizer_map_mulEquiv (a : Mb) :
    Subgroup.centralizer ({θ a} : Set Mb') =
      (Subgroup.centralizer ({a} : Set Mb)).map θ.toMonoidHom := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨θ.symm x, ?_, by simp⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] at hx ⊢
    apply θ.injective
    simpa using hx
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] at hy ⊢
    simpa using congrArg θ hy

end CFSG.Quasithin

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.TheoremO.mem_normalizer_zpowers_of_conj_eq {x t : G} (h : x * t * x⁻¹ = t) :
    x ∈ normalizer ((zpowers t : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hxt : (MulAut.conj x : G →* G) t = t := by
    change (MulAut.conj x) t = t
    rw [MulAut.conj_apply]
    exact h
  rw [MonoidHom.map_zpowers, hxt]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG
open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.A5.le_normalizer_commutator {A B N : Subgroup G} (hA : N ≤ Subgroup.normalizer (A : Set G))
    (hB : N ≤ Subgroup.normalizer (B : Set G)) :
    N ≤ Subgroup.normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hA hh),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hB hh)]

end CFSG

namespace CFSG.StandardType.GGRootNorm
open scoped commutatorElement
variable {G : Type*} [Group G] {K : Subgroup G}

public theorem coe_normalizerMonoidHom {g : G} (hg : g ∈ Subgroup.normalizer (K : Set G)) (k : K) :
    ((K.normalizerMonoidHom ⟨g, hg⟩ k : K) : G) = g * k * g⁻¹ := rfl

end CFSG.StandardType.GGRootNorm

namespace CFSG.Quasithin.H13.M338
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem mem_zpowers_of_sq {w x : V} (hw : w ^ 2 = 1) (hx : x ∈ Subgroup.zpowers w) :
    x = 1 ∨ x = w := by
  rw [Subgroup.zpowers_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact Or.inr hx
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by rw [← sq]; exact hw)
  | inv x _ hx =>
    rcases hx with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hw))

end CFSG.Quasithin.H13.M338

namespace CFSG.KC.G24Lin

public theorem getD_toList {β : Type*} (A : Array β) (i : ℕ) (d : β) : A.getD i d = A.toList.getD i d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

end CFSG.KC.G24Lin

namespace CFSG.Wreathed.TwoCommutingComponentCover
open scoped Classical
universe u v
variable {G : Type u} [Group G]

public theorem centralizer_map_equiv {H : Type v} [Group H] (phi : G ≃* H) (x : G) :
    (Subgroup.centralizer ({x} : Set G)).map phi.toMonoidHom =
      Subgroup.centralizer ({phi x} : Set H) := by
  ext h
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change phi a * phi x = phi x * phi a
    simpa only [map_mul] using congrArg phi (Subgroup.mem_centralizer_singleton_iff.mp ha)
  · intro hh
    refine Subgroup.mem_map.mpr ⟨phi.symm h, ?_, phi.apply_symm_apply h⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply phi.injective
    simpa only [map_mul, phi.apply_symm_apply] using
      (Subgroup.mem_centralizer_singleton_iff.mp hh).eq

end CFSG.Wreathed.TwoCommutingComponentCover

namespace CFSG.ClassicalInvolution.RouteD.TWT4
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem le_centralizer_mul {N : Subgroup G} {a b : G}
    (ha : N ≤ Subgroup.centralizer ({a} : Set G)) (hb : N ≤ Subgroup.centralizer ({b} : Set G)) :
    N ≤ Subgroup.centralizer ({a * b} : Set G) := by
  intro y hy
  have h1 := Subgroup.mem_centralizer_singleton_iff.mp (ha hy)
  have h2 := Subgroup.mem_centralizer_singleton_iff.mp (hb hy)
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h1.mul_right h2

end CFSG.ClassicalInvolution.RouteD.TWT4

namespace CFSG.QuasithinUnique.Setup.Lift
variable {G : Type*} [Group G]

public theorem mem_normalizer_subgroupOf_iff {D H : Subgroup G} (hD : D ≤ H) (x : ↥H) :
    x ∈ Subgroup.normalizer ((D.subgroupOf H : Subgroup ↥H) : Set ↥H) ↔
      (x : G) ∈ Subgroup.normalizer (D : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h g
    constructor
    · intro hg
      exact (h ⟨g, hD hg⟩).1 hg
    · intro hg
      have hgH : g ∈ H := by
        have := H.mul_mem (H.mul_mem (H.inv_mem x.2) (hD hg)) x.2
        simpa [mul_assoc] using this
      exact (h ⟨g, hgH⟩).2 hg
  · intro h g
    exact h g

end CFSG.QuasithinUnique.Setup.Lift

namespace CFSG.Quasithin.F6
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commute_of_mem_closure_pair {u w z₁ z₂ : G} (huw : Commute u w)
    (h₁ : z₁ ∈ Subgroup.closure ({u, w} : Set G)) (h₂ : z₂ ∈ Subgroup.closure ({u, w} : Set G)) :
    Commute z₁ z₂ := by
  have hk : ({u, w} : Set G).Pairwise Commute := by
    rintro a (rfl | rfl) b (rfl | rfl) _
    · exact Commute.refl _
    · exact huw
    · exact huw.symm
    · exact Commute.refl _
  have hc := Subgroup.closure_le_centralizer_centralizer ({u, w} : Set G)
  exact Set.centralizer_centralizer_comm_of_comm hk _ (hc h₁) _ (hc h₂)

end CFSG.Quasithin.F6

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem mem_zpowers_two {t x : G} (ht2 : t * t = 1) (hx : x ∈ zpowers t) :
    x = 1 ∨ x = t := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h2 : t ^ (2 : ℕ) = 1 := by simpa [pow_two] using ht2
  have hmod : t ^ k = t ^ (k % (2 : ℤ)) := zpow_eq_zpow_emod' k h2
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left; rw [hmod, hk]; simp
  · right; rw [hmod, hk]; simp

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159

public theorem zpowers_le_normalizer_zpowers {Γ : Type*} [Group Γ] {a b : Γ}
    (h : Commute a b) :
    Subgroup.zpowers a ≤ Subgroup.normalizer (Subgroup.zpowers b : Set Γ) := by
  refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
  intro g hg
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact (h.symm.zpow_left m).eq

end CFSG.RankThree.PartTwo.Sec15.Liebeck159

namespace CFSG.Quasithin.SmithD37
variable {U : Type} [CommGroup U]

public theorem map_conj_mul (L : Subgroup (MulAut U)) (a t : MulAut U) :
    L.map (MulAut.conj (a * t)).toMonoidHom =
      (L.map (MulAut.conj t).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map, LocalAnalysis.UniquenessCase.PartTwo.s16c11_case2gen_map_conj_mul]

end CFSG.Quasithin.SmithD37

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

public theorem normal_range_conj {K : Type*} [Group K] :
    ((MulAut.conj : K →* MulAut K).range).Normal := by
  refine ⟨fun n hn f => ?_⟩
  obtain ⟨x, rfl⟩ := hn
  refine ⟨f x, ?_⟩
  ext y
  simp [MulAut.conj_apply]

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG
open Subgroup
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] {f : Γ₁ →* Γ₂}

public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.nonempty_equiv_map (hf : Function.Injective f) (Y : Subgroup Γ₁)
    (M : Type) [Group M] : Nonempty (↥(Y.map f) ≃* M) ↔ Nonempty (↥Y ≃* M) :=
  ⟨fun h => h.map fun φ => (Subgroup.equivMapOfInjective Y f hf).trans φ,
    fun h => h.map fun φ => (Subgroup.equivMapOfInjective Y f hf).symm.trans φ⟩

end CFSG

namespace CFSG.RankThree.PartTwo.Sec6
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_of_mem_normalizer_map {H : Subgroup G} {K : Subgroup H} {g : H}
    (hg : (g : G) ∈ Subgroup.normalizer ((K.map H.subtype : Subgroup G) : Set G)) :
    g ∈ Subgroup.normalizer (K : Set H) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro h
  have h1 := hg (h : G)
  constructor
  · intro hh
    obtain ⟨y, hy, hyeq⟩ := h1.mp ⟨h, hh, rfl⟩
    have : y = g * h * g⁻¹ := Subtype.ext hyeq
    rwa [← this]
  · intro hh
    obtain ⟨y, hy, hyeq⟩ := h1.mpr ⟨g * h * g⁻¹, hh, by simp⟩
    have : y = h := Subtype.ext hyeq
    rwa [← this]

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG.EvenSporadicStandard.Induction

public theorem commutator_mul_of_commute {H : Type} [Group H] {ℓ ℓ' d d' : H} (h1 : Commute ℓ d)
    (h2 : Commute ℓ d') (h3 : Commute ℓ' d) (h4 : Commute ℓ' d') :
    ⁅ℓ * d, ℓ' * d'⁆ = ⁅ℓ, ℓ'⁆ * ⁅d, d'⁆ := by
  set X : H := d * d' * d⁻¹ with hX
  have hXℓ : Commute ℓ⁻¹ X := ((h1.inv_left.mul_right h2.inv_left).mul_right h1.inv_left.inv_right)
  have hY : Commute ℓ'⁻¹ (X * d'⁻¹) :=
    ((h3.inv_left.mul_right h4.inv_left).mul_right h3.inv_left.inv_right).mul_right
      h4.inv_left.inv_right
  have e1 : ℓ * d * (ℓ' * d') * (ℓ * d)⁻¹ * (ℓ' * d')⁻¹ =
      ℓ * ℓ' * X * ℓ⁻¹ * (d'⁻¹ * ℓ'⁻¹) := by
    rw [hX, mul_inv_rev, mul_inv_rev]
    have : d * ℓ' = ℓ' * d := h3.eq.symm
    calc ℓ * d * (ℓ' * d') * (d⁻¹ * ℓ⁻¹) * (d'⁻¹ * ℓ'⁻¹)
        = ℓ * (d * ℓ') * d' * d⁻¹ * ℓ⁻¹ * (d'⁻¹ * ℓ'⁻¹) := by simp only [mul_assoc]
      _ = ℓ * ℓ' * (d * d' * d⁻¹) * ℓ⁻¹ * (d'⁻¹ * ℓ'⁻¹) := by rw [this]; simp only [mul_assoc]
  have e2 : ℓ * ℓ' * X * ℓ⁻¹ * (d'⁻¹ * ℓ'⁻¹) = ℓ * ℓ' * ℓ⁻¹ * (X * d'⁻¹) * ℓ'⁻¹ := by
    calc ℓ * ℓ' * X * ℓ⁻¹ * (d'⁻¹ * ℓ'⁻¹) = ℓ * ℓ' * (X * ℓ⁻¹) * d'⁻¹ * ℓ'⁻¹ := by
          simp only [mul_assoc]
      _ = ℓ * ℓ' * (ℓ⁻¹ * X) * d'⁻¹ * ℓ'⁻¹ := by rw [hXℓ.eq]
      _ = ℓ * ℓ' * ℓ⁻¹ * (X * d'⁻¹) * ℓ'⁻¹ := by simp only [mul_assoc]
  have e3 : ℓ * ℓ' * ℓ⁻¹ * (X * d'⁻¹) * ℓ'⁻¹ = ℓ * ℓ' * ℓ⁻¹ * ℓ'⁻¹ * (X * d'⁻¹) := by
    calc ℓ * ℓ' * ℓ⁻¹ * (X * d'⁻¹) * ℓ'⁻¹ = ℓ * ℓ' * ℓ⁻¹ * ((X * d'⁻¹) * ℓ'⁻¹) := by
          simp only [mul_assoc]
      _ = ℓ * ℓ' * ℓ⁻¹ * (ℓ'⁻¹ * (X * d'⁻¹)) := by rw [hY.eq]
      _ = ℓ * ℓ' * ℓ⁻¹ * ℓ'⁻¹ * (X * d'⁻¹) := by simp only [mul_assoc]
  simp only [commutatorElement_def]
  rw [e1, e2, e3, hX]

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.LieType.Chevalley

public theorem closure_commute {G : Type*} [Group G] {S T : Set G}
    (h : ∀ x ∈ S, ∀ y ∈ T, x * y = y * x) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure T, x * y = y * x := by
  have hle : Subgroup.closure S ≤ Subgroup.centralizer (Subgroup.closure T : Set G) := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    have hT : Subgroup.closure T ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      intro z hz
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (h x hx z hz).symm
    exact Subgroup.mem_centralizer_singleton_iff.1 (hT hy)
  intro x hx y hy
  exact (Subgroup.mem_centralizer_iff.1 (hle hx) y hy).symm

end CFSG.LieType.Chevalley

namespace CFSG.RankThree.PartTwo.Sec14.Item148Res6
open CFSG
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem map_conj_inf_centralizer_eq_bot {J : Subgroup X}
    (hZJ : J ⊓ Subgroup.centralizer (J : Set X) = ⊥) (x : X) :
    J.map (MulAut.conj x).toMonoidHom ⊓
      Subgroup.centralizer ((J.map (MulAut.conj x).toMonoidHom : Subgroup X) : Set X) = ⊥ := by
  rw [← burnsideMag568_map_conj_centralizer, ← Subgroup.map_inf_eq _ _ _ (MulAut.conj x).injective, hZJ,
    Subgroup.map_bot]

end CFSG.RankThree.PartTwo.Sec14.Item148Res6

namespace CFSG.ComponentClassification.Asc76.Sec5
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem commute_of_mem_centralizer {A : Subgroup G} {a k : G} (ha : a ∈ A)
    (hk : k ∈ centralizer (A : Set G)) : Commute a k :=
  mem_centralizer_iff.mp hk a ha

end CFSG.ComponentClassification.Asc76.Sec5

namespace CFSG.Quasithin.F53Mod

public theorem mem_map_conj {G : Type*} [Group G] (B : Subgroup G) (g σ : G) :
    σ ∈ B.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * σ * g ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hb
  · intro h
    exact ⟨g⁻¹ * σ * g, h, by simp [MulAut.conj_apply, mul_assoc]⟩

end CFSG.Quasithin.F53Mod

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.T614
variable {Γ : Type*} [Group Γ]

public theorem conj_mem_iff {X : Subgroup Γ} {g : Γ} (hg : g ∈ Subgroup.normalizer (X : Set Γ)) (y : Γ) :
    g⁻¹ * y * g ∈ X ↔ y ∈ X := by
  have := Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * y * g)
  simpa [mul_assoc] using this

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.T614

namespace CFSG.GH74.GLS.Stage2.Signalizer.L48

public theorem mem_map_conj_inv {K : Type} [Group K] (Y : Subgroup K) (c x : K) :
    x ∈ Y.map (MulAut.conj c⁻¹).toMonoidHom ↔ c * x * c⁻¹ ∈ Y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    exact ⟨c * x * c⁻¹, hx, by simp [mul_assoc]⟩

end CFSG.GH74.GLS.Stage2.Signalizer.L48

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour
open Subgroup

public theorem mem_normalizer_zpowers_of_conj {G : Type*} [Group G] {u m : G}
    (h : m * u * m⁻¹ = u ∨ m * u * m⁻¹ = u⁻¹) :
    m ∈ Subgroup.normalizer (Subgroup.zpowers u : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers (m * u * m⁻¹) = Subgroup.zpowers u
  rcases h with h | h
  · rw [h]
  · rw [h, Subgroup.zpowers_inv]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.SevenFour

namespace CFSG.RankThree.PartTwo.Sec14.Item148PtRes
open scoped commutatorElement Pointwise
variable {Γ : Type*} [Group Γ] [Finite Γ] {U : Subgroup Γ} {V : Subgroup Γ}

omit [Finite Γ] in
public theorem commute_of_commutator_eq_bot (hUV : ⁅U, V⁆ = ⊥) {y v : Γ} (hy : y ∈ U) (hv : v ∈ V) :
    y * v = v * y := by
  have h1 : ⁅y, v⁆ ∈ ⁅U, V⁆ := Subgroup.commutator_mem_commutator hy hv
  rw [hUV, Subgroup.mem_bot] at h1
  exact commutatorElement_eq_one_iff_mul_comm.mp h1

end CFSG.RankThree.PartTwo.Sec14.Item148PtRes

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.Transport
open Subgroup
open scoped commutatorElement
variable {A : Type*} {A' : Type*} [Group A] [Group A'] (f : A ≃* A')

public theorem map_commutator (H K : Subgroup A) :
    ⁅H, K⁆.map f.toMonoidHom = ⁅H.map f.toMonoidHom, K.map f.toMonoidHom⁆ :=
  Subgroup.map_commutator H K _

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.Transport

namespace CFSG.LocalAnalysis.GLTheoremA.S3
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem centralizer_zpowers (x : G) :
    Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G) =
      Subgroup.centralizer ({x} : Set G) := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

end CFSG.LocalAnalysis.GLTheoremA.S3

namespace CFSG.ClassicalInvolution.Phan
variable {G : Type*} {X : Type*} [Group G] [Group X]

public theorem range_comp_mulEquiv (θ : G →* X) (e : G ≃* G) :
    (θ.comp e.toMonoidHom).range = θ.range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, by simp⟩

end CFSG.ClassicalInvolution.Phan

namespace CFSG.ClassicalInvolution.Phan
variable {G : Type*} {X : Type*} [Group G] [Group X]

public theorem ker_comp_mulEquiv_le_center {θ : G →* X} (hθ : θ.ker ≤ Subgroup.center G) (e : G ≃* G) :
    (θ.comp e.toMonoidHom).ker ≤ Subgroup.center G := fun _ hx =>
  (MulEquivClass.apply_mem_center_iff e).1 (hθ hx)

end CFSG.ClassicalInvolution.Phan

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.PPartAnnihilation
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem comm_central {P : Subgroup G}
    (hcl : ⁅⁅P, P⁆, P⁆ = ⊥) (x y : P) : ⁅x, y⁆ ∈ Subgroup.center P := by
  rw [Subgroup.mem_center_iff]
  intro g
  have h1 : ((⁅x, y⁆ : P) : G) ∈ ⁅P, P⁆ := by
    have := Subgroup.commutator_mem_commutator x.2 y.2
    exact this
  have h2 : ⁅((⁅x, y⁆ : P) : G), (g : G)⁆ ∈ (⊥ : Subgroup G) := by
    rw [← hcl]; exact Subgroup.commutator_mem_commutator h1 g.2
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
  exact Subtype.ext h2.symm

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.PPartAnnihilation

namespace CFSG.Quasithin.Asc81c.Pf
variable {W : Type*} [CommGroup W] {X : Subgroup (MulAut W)}

public theorem map_conj_map_conj (X : Subgroup (MulAut W)) (y z : MulAut W) :
    (X.map (MulAut.conj z).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      X.map (MulAut.conj (y * z)).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

end CFSG.Quasithin.Asc81c.Pf

namespace CFSG.Quasithin.H13.L14411

public theorem map_conj_of_mem {Γ : Type*} [Group Γ] {S : Subgroup Γ} {c : Γ} (hc : c ∈ S) :
    S.map (MulAut.conj c).toMonoidHom = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact S.mul_mem (S.mul_mem hc hx) (S.inv_mem hc)
  · intro hy
    exact ⟨c⁻¹ * y * c, S.mul_mem (S.mul_mem (S.inv_mem hc) hy) hc, by simp [mul_assoc]⟩

end CFSG.Quasithin.H13.L14411

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.StarAux
open Subgroup
open scoped commutatorElement
variable {B : Type*} {C : Type*} [Group B] [Group C]

public theorem commutator_eq_top_of_surjective (h : B →* C) (hs : Function.Surjective h)
    (hB : commutator B = ⊤) : commutator C = ⊤ := by
  rw [commutator_def] at hB ⊢
  have := congrArg (Subgroup.map h) hB
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective h hs] at this
  exact this

end CFSG.HardMathSupport.Cooperstein.Coordinator.StarAux

namespace CFSG.CGT.PushingUpLit.SolK
open scoped commutatorElement
variable {G : Type} [Group G] {X : Subgroup G}

public theorem mem_map_subtype_iff {K : Subgroup ↥X} {x : ↥X} : (x : G) ∈ K.map X.subtype ↔ x ∈ K :=
  Subgroup.mem_map_iff_mem X.subtype_injective

end CFSG.CGT.PushingUpLit.SolK

namespace CFSG.GH74.QTGen4.DSGen4.DSBUQ1

public theorem commutator_le_of_le {G : Type} [Group G] {X E T : Subgroup G} (hX : X ≤ E)
    (hT : T ≤ Subgroup.normalizer (E : Set G)) : ⁅X, T⁆ ≤ E := by
  rw [Subgroup.commutator_le]
  intro x hx t ht
  have h1 : t * x⁻¹ * t⁻¹ ∈ E :=
    (Subgroup.mem_normalizer_iff.mp (hT ht) x⁻¹).mp (E.inv_mem (hX hx))
  have e : ⁅x, t⁆ = x * (t * x⁻¹ * t⁻¹) := by
    simp only [commutatorElement_def, mul_assoc]
  rw [e]
  exact E.mul_mem (hX hx) h1

end CFSG.GH74.QTGen4.DSGen4.DSBUQ1

namespace CFSG.OddStandard.SmallF3.Omega

public theorem map_inf_centralizer_eq {H G : Type*} [Group H] [Group G] (ι : H →* G)
    (hι : Function.Injective ι) (P V : Subgroup H) :
    (P ⊓ Subgroup.centralizer (V : Set H)).map ι =
      (P.map ι) ⊓ Subgroup.centralizer ((V.map ι : Subgroup G) : Set G) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨hyP, hyC⟩ := hy
    have hyC' := Subgroup.mem_centralizer_iff.mp hyC
    refine ⟨Subgroup.mem_map_of_mem ι hyP, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro z hz
    rw [Subgroup.coe_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [← map_mul, ← map_mul, hyC' v hv]
  · intro x hx
    obtain ⟨hxP, hxC⟩ := hx
    obtain ⟨y, hyP, rfl⟩ := Subgroup.mem_map.mp hxP
    have hxC' := Subgroup.mem_centralizer_iff.mp hxC
    refine Subgroup.mem_map_of_mem ι ⟨hyP, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro v hv
    apply hι
    rw [map_mul, map_mul]
    exact hxC' (ι v) (by rw [Subgroup.coe_map]; exact ⟨v, hv, rfl⟩)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
variable {X : Type} [Group X]

public theorem map_mul_aut (K : Subgroup X) (e₁ e₂ : MulAut X) :
    K.map (e₁ * e₂).toMonoidHom = (K.map e₂.toMonoidHom).map e₁.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123

public theorem conj_eq_one_of_mem_center {Y : Type*} [Group Y] {z : Y} (hz : z ∈ Subgroup.center Y) :
    (MulAut.conj z : MulAut Y) = 1 := by
  ext w
  simp only [MulAut.conj_apply, MulAut.one_apply]
  rw [← Subgroup.mem_center_iff.1 hz w]
  simp

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123

namespace CFSG.GH74.Uniqueness.SU.K.R6.Strong
open Subgroup

public theorem mem_normalizer_zpowers_of_conj {K : Type} [Group K] {s y : K}
    (h : y * s * y⁻¹ = s ∨ y * s * y⁻¹ = s⁻¹) : y ∈ normalizer (zpowers s : Set K) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have key : (zpowers s).map (MulAut.conj y).toMonoidHom = zpowers (y * s * y⁻¹) := by
    rw [MonoidHom.map_zpowers]
    rfl
  have key' : (zpowers s).map (MulAut.conj y : K →* K) = zpowers (y * s * y⁻¹) := key
  rw [key']
  rcases h with h | h
  · rw [h]
  · rw [h, zpowers_inv]

end CFSG.GH74.Uniqueness.SU.K.R6.Strong

namespace CFSG.CGT.Stroth77.StrothFrame.IsD
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.AS81.inv_mul_mul_eq_of_comm {x g : G} (h : g * x = x * g) : x⁻¹ * g * x = g := by
  rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]

end CFSG.CGT.Stroth77.StrothFrame.IsD

namespace CFSG.CGT.PushingUpLit.BHS6
open scoped commutatorElement
variable {Γ : Type} [Group Γ]

public theorem commutator_le_of_le_normalizer {V X : Subgroup Γ}
    (hX : X ≤ Subgroup.normalizer (V : Set Γ)) : ⁅X, V⁆ ≤ V :=
  Subgroup.le_normalizer_iff_commutator_le_right.mp hX

end CFSG.CGT.PushingUpLit.BHS6

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_mul_right_of_commute {p a b : G}
    (hpa : Commute p a) (hpb : Commute p b) : ⁅a, p * b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, hpa.symm.commutator_eq, one_mul]
  have hpc : Commute p ⁅a, b⁆ := by
    rw [commutatorElement_def]
    exact ((hpa.mul_right hpb).mul_right hpa.inv_right).mul_right hpb.inv_right
  rw [hpc.eq, mul_inv_cancel_right]

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.ComponentClassification.BMCase

public theorem inner_of_equiv {T S : Type*} [Group T] [Group S] (e : T ≃* S)
    (h : ∀ α : MulAut S, ∃ g : S, α = MulAut.conj g) :
    ∀ α : MulAut T, ∃ g : T, α = MulAut.conj g := by
  intro α
  obtain ⟨s, hs⟩ := h ((e.symm.trans α).trans e)
  refine ⟨e.symm s, MulEquiv.ext fun t => ?_⟩
  have h1 := congrArg (fun β : MulAut S => e.symm (β (e t))) hs
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply] at h1
  rw [MulAut.conj_apply, h1, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]

end CFSG.ComponentClassification.BMCase

namespace CFSG.EvenSporadicStandard.RuStd.S2
open Subgroup
variable {G : Type} [Group G]

public theorem map_centralizer_subtype (Y : Subgroup G) {f : G} (hf : f ∈ Y) :
    (centralizer ({(⟨f, hf⟩ : Y)} : Set Y)).map Y.subtype = Y ⊓ centralizer ({f} : Set G) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, mem_centralizer_singleton_iff.2
      (congrArg Subtype.val (mem_centralizer_singleton_iff.1 hx))⟩
  · rintro ⟨hyY, hyf⟩
    exact ⟨⟨y, hyY⟩, mem_centralizer_singleton_iff.2
      (Subtype.ext (mem_centralizer_singleton_iff.1 hyf)), rfl⟩

end CFSG.EvenSporadicStandard.RuStd.S2

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613
open Subgroup

public theorem _root_.CFSG.RankThree.PartOne.KFU.map_centralizer_subtype {G : Type} [Group G] {M : Subgroup G} {y : G} (hyM : y ∈ M) :
    (centralizer ({(⟨y, hyM⟩ : ↥M)} : Set ↥M)).map M.subtype = M ⊓ centralizer ({y} : Set G) := by
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨w'.2, mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hw'))⟩
  · rintro ⟨hwM, hwC⟩
    exact ⟨⟨w, hwM⟩, mem_centralizer_singleton_iff.mpr
      (Subtype.ext (mem_centralizer_singleton_iff.mp hwC)), rfl⟩

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613

namespace CFSG.ClassicalInvolution.Q3.Q3Z

public theorem map_conj_eq_self_of_mem {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (h₁ : ∀ x ∈ H, g * x * g⁻¹ ∈ H) (h₂ : ∀ x ∈ H, g⁻¹ * x * g ∈ H) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  exact ⟨fun hx => by simpa [mul_assoc] using h₁ _ hx, h₂ x⟩

end CFSG.ClassicalInvolution.Q3.Q3Z

namespace CFSG.ComponentClassification.GSThmB.HConfig
open Subgroup
variable {G : Type} [Group G]

public theorem commute_of_commutator_eq_bot {A A' : Subgroup G} (h : ⁅A, A'⁆ = ⊥) {a a' : G}
    (ha : a ∈ A) (ha' : a' ∈ A') : Commute a a' :=
  (mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp h ha) a' ha').symm

end CFSG.ComponentClassification.GSThmB.HConfig

namespace CFSG.ComponentClassification.UnbalancedLayer
open Subgroup
variable {H : Type*} [Group H]

public theorem centralizer_zpowers_eq (g : H) :
    centralizer ((zpowers g : Subgroup H) : Set H) = centralizer ({g} : Set H) := by
  refine le_antisymm (centralizer_le (Set.singleton_subset_iff.mpr (mem_zpowers g))) ?_
  intro x hx
  rw [mem_centralizer_iff]
  intro h hh
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hh
  have hc : Commute g x := (mem_centralizer_singleton_iff.mp hx).symm
  exact (hc.zpow_left k).eq

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public lemma conj_mem_of_normal {B V : Subgroup G} (hBleV : B ≤ V)
    (hBnorm : (B.subgroupOf V).Normal) {g b : G} (hg : g ∈ V) (hb : b ∈ B) :
    g * b * g⁻¹ ∈ B :=
  (normal_subgroupOf_iff hBleV).mp hBnorm b g hb hg

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.HSFLit
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem map_centralizer_singleton {Y : Type} [Group Y] (e : X ≃* Y) (x : X) :
    (centralizer ({x} : Set X)).map e.toMonoidHom = centralizer ({e x} : Set Y) := by
  ext y
  rw [mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  constructor
  · intro hc
    have := congrArg e hc
    rw [commute_iff_eq]
    simpa using this
  · intro hc
    have := congrArg e.symm hc
    rw [commute_iff_eq]
    simpa using this

end CFSG.ComponentClassification.HSFLit

namespace CFSG.ComponentClassification.RankTwoL3Four
open Subgroup
variable {Q : Type} {S : Type} [Group Q] [Group S]

public theorem ker_eq_center {f : Q →* S} (hf : Function.Surjective f) (hker : f.ker ≤ center Q)
    (hS : center S = ⊥) : f.ker = center Q := by
  refine le_antisymm hker fun z hz => ?_
  rw [MonoidHom.mem_ker, ← mem_bot, ← hS, mem_center_iff]
  intro s
  obtain ⟨q, rfl⟩ := hf s
  rw [← map_mul, ← map_mul, (mem_center_iff.mp hz q)]

end CFSG.ComponentClassification.RankTwoL3Four

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF81.conj_commute {g x y : G} (h : x * y = y * x) :
    (g * x * g⁻¹) * (g * y * g⁻¹) = (g * y * g⁻¹) * (g * x * g⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc x, h, mul_assoc]

end CFSG

namespace CertificateChecks.KernelSchur
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem zpowers_normal {z : E} (hz : ∀ g, z * g = g * z) : (Subgroup.zpowers z).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have hc : Commute g (z ^ k) := (Commute.zpow_left (hz g) k).symm
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.zpow_mem_zpowers z k

end CertificateChecks.KernelSchur

namespace CFSG.Quasithin.Vol2.Ch10.A312A

public theorem center_map_normal {Y : Type*} [Group Y] {W : Subgroup Y} [W.Normal] :
    ((Subgroup.center ↥W).map W.subtype).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hx
  have hmap := Subgroup.characteristic_iff_map_eq.mp (inferInstance :
    (Subgroup.center ↥W).Characteristic) (MulAut.conjNormal g : MulAut ↥W)
  have hc' : (MulAut.conjNormal g : MulAut ↥W) c ∈ Subgroup.center ↥W := by
    rw [← hmap]
    exact ⟨c, hc, rfl⟩
  refine ⟨_, hc', ?_⟩
  rw [Subgroup.coe_subtype, MulAut.conjNormal_apply]

end CFSG.Quasithin.Vol2.Ch10.A312A

namespace CFSG.LyonsUnitaryFour
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_map_center_iff {S : Subgroup G} {x : G} :
    x ∈ (Subgroup.center S).map S.subtype ↔ x ∈ S ∧ ∀ s ∈ S, s * x = x * s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun s hs => ?_⟩
    have := Subgroup.mem_center_iff.mp hy ⟨s, hs⟩
    exact congrArg Subtype.val this
  · rintro ⟨hxS, hx⟩
    refine ⟨⟨x, hxS⟩, Subgroup.mem_center_iff.mpr fun s => Subtype.ext (hx s s.2), rfl⟩

end CFSG.LyonsUnitaryFour

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open Subgroup

public theorem mem_centralizer_map_iff {H H' : Type} [Group H] [Group H'] (f : H ≃* H') (E : Subgroup H)
    (y : H) :
    f y ∈ centralizer ((E.map (f : H →* H') : Subgroup H') : Set H') ↔
      y ∈ centralizer (E : Set H) := by
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h e he
    exact f.injective (by
      rw [map_mul, map_mul]
      exact h (f e) (Subgroup.mem_map_of_mem (f : H →* H') he))
  · intro h x hx
    obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.1 hx
    change f e * f y = f y * f e
    rw [← map_mul, ← map_mul, h e he]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.LieType.Chevalley.G2FieldFour

public theorem commute_commutatorElement {G : Type*} [Group G] {g h k : G} (hh : Commute g h)
    (hk : Commute g k) : Commute g ⁅h, k⁆ := by
  rw [commutatorElement_def]
  exact ((hh.mul_right hk).mul_right hh.inv_right).mul_right hk.inv_right

end CFSG.LieType.Chevalley.G2FieldFour

namespace CFSG.Quasithin.C134Res
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem le_normalizer_commutator_of {A B X : Subgroup G} (hA : X ≤ normalizer (A : Set G))
    (hB : X ≤ normalizer (B : Set G)) : X ≤ normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hA' := Subgroup.mem_normalizer_iff_map_conj_eq.mp (hA hx)
  have hB' := Subgroup.mem_normalizer_iff_map_conj_eq.mp (hB hx)
  rw [Subgroup.map_commutator, hA', hB']

end CFSG.Quasithin.C134Res

namespace CFSG.ComponentClassification.HarrisLit.Q81
open Subgroup
variable {G : Type} {G' : Type} [Group G] [Group G'] (φ : G ≃* G')

public theorem map_centralizer_equiv (s : Set G) :
    (centralizer s).map φ.toMonoidHom = centralizer (φ.toMonoidHom '' s) := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  constructor
  · rintro ⟨x', hx', hx'e⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [← hx'e]
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hx' a ha]
  · intro hy
    refine ⟨x, mem_centralizer_iff.mpr fun a ha => φ.injective ?_, rfl⟩
    rw [map_mul, map_mul]
    exact mem_centralizer_iff.mp hy (φ a) ⟨a, ha, rfl⟩

end CFSG.ComponentClassification.HarrisLit.Q81

namespace CFSG.StandardType.SmallExc.E6Node
variable {G : Type} [Group G]

public theorem commute_of_commutator_eq_bot {B N : Subgroup G} (h : ⁅B, N⁆ = ⊥) {s : G} (hs : s ∈ N) :
    ∀ j ∈ B, s * j = j * s := fun _ hj =>
  Subgroup.mem_centralizer_iff.mp (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h hj) s hs

end CFSG.StandardType.SmallExc.E6Node

namespace CFSG.Quasithin.H13.NQCat.G2Rad
variable {Y : Type*} {X : Type*} [Group Y] [Group X] {ι : Y →* X}

public theorem map_le_normalizer_map {A W : Subgroup Y}
    (h : A ≤ Subgroup.normalizer (W : Set Y)) :
    A.map ι ≤ Subgroup.normalizer (W.map ι : Set X) :=
  (Subgroup.map_mono h).trans (Subgroup.le_normalizer_map ι)

end CFSG.Quasithin.H13.NQCat.G2Rad

namespace CFSG.StandardSubgroupAPI
open Subgroup
variable {G : Type*} [Group G]

public theorem centralizer_subgroupOf {L H : Subgroup G} (hLH : L ≤ H) :
    centralizer ((L.subgroupOf H : Subgroup H) : Set H) =
      (centralizer (L : Set G)).subgroupOf H := by
  ext c
  rw [mem_subgroupOf, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h l hl
    have hl' : (⟨l, hLH hl⟩ : H) ∈ (L.subgroupOf H : Set H) := hl
    simpa using congrArg Subtype.val (h _ hl')
  · intro h l hl
    apply Subtype.ext
    simpa using h l hl

end CFSG.StandardSubgroupAPI

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
variable {Q : Type} [Group Q] {J : Subgroup Q}

public theorem normalizerMonoidHom_eq_one_iff {x : Q}
    (hx : x ∈ Subgroup.normalizer (J : Set Q)) :
    J.normalizerMonoidHom ⟨x, hx⟩ = 1 ↔ x ∈ Subgroup.centralizer (J : Set Q) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf]

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG.LocalAnalysis.SteinbergBV
open Subgroup
open scoped Pointwise
variable {D : Type*} [Group D]

public theorem rho_eq_one_iff {V : Subgroup D} (l : normalizer (V : Set D)) :
    V.normalizerMonoidHom l = 1 ↔ (l : D) ∈ centralizer (V : Set D) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker, mem_subgroupOf]

end CFSG.LocalAnalysis.SteinbergBV

namespace CFSG.LocalAnalysis.GLTheoremA.H81
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_subtype_centralizer {L : Subgroup G} (yK : ↥L) :
    (Subgroup.centralizer ({yK} : Set ↥L)).map L.subtype =
      L ⊓ Subgroup.centralizer ({(yK : G)} : Set G) := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : yK * k = k * yK := by
      have := Subgroup.mem_centralizer_iff.1 hk yK (Set.mem_singleton _)
      exact this
    refine ⟨k.2, Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have := congrArg Subtype.val hk'
    simpa using this
  · rintro ⟨hgL, hg⟩
    refine ⟨⟨g, hgL⟩, Subgroup.mem_centralizer_iff.2 fun h hh => ?_, rfl⟩
    rw [Set.mem_singleton_iff] at hh
    subst hh
    apply Subtype.ext
    have := Subgroup.mem_centralizer_iff.1 hg (h : G) (Set.mem_singleton _)
    simpa using this

end CFSG.LocalAnalysis.GLTheoremA.H81

namespace CFSG.Quasithin.MS93.S59

public theorem map_conj_le_of_mem {G : Type*} [Group G] {H K : Subgroup G} {g : G} (hHK : H ≤ K)
    (hg : g ∈ K) : H.map (MulAut.conj g).toMonoidHom ≤ K := by
  rintro _ ⟨y, hy, rfl⟩
  exact K.mul_mem (K.mul_mem hg (hHK hy)) (K.inv_mem hg)

end CFSG.Quasithin.MS93.S59

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118T
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_pow_eq (a g : G) (k : ℕ) : (g⁻¹ * a * g) ^ k = g⁻¹ * a ^ k * g := by
  have := (map_pow (MulAut.conj g⁻¹) a k).symm
  simpa only [MulAut.conj_apply, inv_inv] using this

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma118T

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] [Finite Γ₁] [Finite Γ₂] {f : Γ₁ →* Γ₂}

omit [Finite Γ₁] [Finite Γ₂] in
public lemma map_closure_pair (x y : Γ₁) :
    closure ({f x, f y} : Set Γ₂) = (closure ({x, y} : Set Γ₁)).map f := by
  rw [MonoidHom.map_closure]
  simp

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.Quasithin.H13.QRC
open Subgroup
variable {A : Type*} [Group A]

public theorem le_normalizer_inf {X Y Z : Subgroup A} (hX : Z ≤ normalizer (X : Set A))
    (hY : Z ≤ normalizer (Y : Set A)) : Z ≤ normalizer ((X ⊓ Y : Subgroup A) : Set A) :=
  fun _ hz => mem_normalizer_iff.2 fun y =>
    ⟨fun h => ⟨(mem_normalizer_iff.1 (hX hz) y).1 h.1, (mem_normalizer_iff.1 (hY hz) y).1 h.2⟩,
      fun h => ⟨(mem_normalizer_iff.1 (hX hz) y).2 h.1, (mem_normalizer_iff.1 (hY hz) y).2 h.2⟩⟩

end CFSG.Quasithin.H13.QRC

namespace CFSG.Timmesfeld.Bridge
open CFSG.Timmesfeld
variable {G : Type*} [Group G]

public theorem map_conj_subgroupOf_eq {C X : Subgroup G} (hXC : X ≤ C) (c : C) :
    (X.subgroupOf C).map (MulAut.conj c).toMonoidHom =
      (X.map (MulAut.conj (c : G)).toMonoidHom).subgroupOf C := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hXC hx⟩, hx, Subtype.ext (by simpa using hxy)⟩

end CFSG.Timmesfeld.Bridge

namespace CFSG
variable {H : Type} [Group H]

public theorem _root_.CFSG.OddStandard.Solomon75.map_symm_map_mulEquiv (φ : H ≃* H) (K : Subgroup H) :
    (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K := by
  ext x
  simp

end CFSG

namespace CFSG.GH74.GLS.EvenCore
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {N : Subgroup G}

omit [Finite G] in
public theorem map_subtype_map_conj {n : G} (hn : n ∈ N) (A : Subgroup ↥N) :
    (A.map (MulAut.conj (⟨n, hn⟩ : ↥N)).toMonoidHom).map N.subtype =
      (A.map N.subtype).map (MulAut.conj n).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.GH74.GLS.EvenCore

namespace CFSG.ProperTwoGeneratedCore.RankOnePair
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_map_conj_inv_iff (L : Subgroup G) (g x : G) :
    x ∈ L.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * x * g⁻¹ ∈ L := by
  rw [Subgroup.mem_map_equiv]
  simp

end CFSG.ProperTwoGeneratedCore.RankOnePair

namespace CFSG.LargeExtraspecial.DW.Sm77
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.F134.LieOdd.mem_normalizer_of_conj {H : Subgroup G} {m : G} (h : ∀ x ∈ H, m * x * m⁻¹ ∈ H)
    (h' : ∀ x ∈ H, m⁻¹ * x * m⁻¹⁻¹ ∈ H) : m ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have := h' _ hx
  simpa [mul_assoc] using this

end CFSG.LargeExtraspecial.DW.Sm77

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23

public theorem conj_eq_iff {G : Type*} [Group G] (h a b : G) : h * a * h⁻¹ = h * b * h⁻¹ ↔ a = b := by
  constructor
  · intro H
    exact mul_left_cancel (mul_right_cancel H)
  · intro H
    rw [H]

end CFSG.HardMathSupport.Dickson.I271.TabFi23

namespace CFSG.QuasithinUnique.Fin257.L3

public theorem mem_normalizer_of_conj {G : Type*} [Group G] (H : Subgroup G) {g : G}
    (h : ∀ v ∈ H, g * v * g⁻¹ ∈ H) (h' : ∀ v ∈ H, g⁻¹ * v * g ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro v
  refine ⟨h v, fun hv => ?_⟩
  have := h' _ hv
  simpa [mul_assoc] using this

end CFSG.QuasithinUnique.Fin257.L3

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem mul_comm_of_le_normalizer {C X : Subgroup G}
    (h : C ≤ Subgroup.normalizer (X : Set G)) : (X : Set G) * C = C * X := by
  rw [← Subgroup.coe_mul_of_right_le_normalizer_left X C h,
    ← Subgroup.coe_mul_of_left_le_normalizer_right C X h, sup_comm]

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.LocalAnalysis.RankThreeTheoremC.L32Insp

public theorem le_or_le_of_forall_mem {G : Type*} [Group G] {S A B : Subgroup G}
    (h : ∀ s ∈ S, s ∈ A ∨ s ∈ B) : S ≤ A ∨ S ≤ B := by
  by_contra hc
  rw [not_or, not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hc
  obtain ⟨⟨a, haS, haA⟩, ⟨b, hbS, hbB⟩⟩ := hc
  have haB := (h a haS).resolve_left haA
  have hbA := (h b hbS).resolve_right hbB
  rcases h (a * b) (mul_mem haS hbS) with hab | hab
  · exact haA (by simpa using mul_mem hab (inv_mem hbA))
  · exact hbB (by simpa using mul_mem (inv_mem haB) hab)

end CFSG.LocalAnalysis.RankThreeTheoremC.L32Insp

namespace CFSG.LocalAnalysis.RankThreeUC.ProofSupport.Y2ConjugationInvariance
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_map_conj (a b : G) (X : Subgroup G) :
    (X.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      X.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.LocalAnalysis.RankThreeUC.ProofSupport.Y2ConjugationInvariance

namespace CFSG.Quasithin.Vol2.Ch10.SecB.SL2Inv
open scoped commutatorElement
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.RankThree.PartOne.Sec1510.normal_map_of_characteristic {O : Subgroup Y} [O.Normal] {P : Subgroup ↥O} [hP : P.Characteristic] :
    (P.map O.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  have h := (Subgroup.characteristic_iff_map_eq.mp hP) (MulAut.conjNormal y)
  have hx' : MulAut.conjNormal y x ∈ P := by
    rw [← h]
    exact ⟨x, hx, rfl⟩
  exact ⟨_, hx', by simp [MulAut.conjNormal_apply]⟩

end CFSG.Quasithin.Vol2.Ch10.SecB.SL2Inv

namespace CFSG.RankThree.PartOne.AUTSL.Four
variable {M : Type*} [CommGroup M]

public theorem map_mul_eq (H : Subgroup M) (x y : MulAut M) :
    H.map (x * y).toMonoidHom = (H.map y.toMonoidHom).map x.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end CFSG.RankThree.PartOne.AUTSL.Four

namespace CFSG.GH72
open Subgroup
variable {G : Type*} [Group G] {A : Subgroup G}

public theorem _root_.CFSG.StandardType.normalizerMonoidHom_eq_one_iff {f : G} (hfN : f ∈ normalizer (A : Set G)) :
    A.normalizerMonoidHom ⟨f, hfN⟩ = 1 ↔ f ∈ centralizer (A : Set G) := by
  rw [← MonoidHom.mem_ker, normalizerMonoidHom_ker, mem_subgroupOf]

end CFSG.GH72

namespace CFSG.Quasithin.NoE9Z4GenGrp
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_centralizer_of_commute {Hs V : Subgroup G} {z v r : G}
    (hz : ∀ h ∈ Hs, h * z = z * h) (hr : r ∈ Hs)
    (hV : ∀ x ∈ V, x = 1 ∨ x = z ∨ x = v ∨ x = v * z) (hrv : v * r = r * v) :
    r ∈ Subgroup.centralizer (V : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hzr : z * r = r * z := (hz r hr).symm
  rcases hV x hx with rfl | rfl | rfl | rfl
  · rw [one_mul, mul_one]
  · exact hzr
  · exact hrv
  · rw [mul_assoc, hzr, ← mul_assoc, hrv, mul_assoc]

end CFSG.Quasithin.NoE9Z4GenGrp

namespace CFSG.Quasithin.Vol2.Ch10.SecA
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

public theorem isMulCommutative_of_le {A B : Subgroup G} (h : A ≤ B) [hB : IsMulCommutative ↥B] :
    IsMulCommutative ↥A :=
  ⟨⟨fun a b => Subtype.ext (by
    have := congrArg Subtype.val (hB.is_comm.comm ⟨a, h a.2⟩ ⟨b, h b.2⟩)
    exact this)⟩⟩

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.Wreathed.ComponentCoverConfinement
open scoped Classical Pointwise
variable {G : Type} [Group G]

public theorem mem_normalizer_zpowers_of_conj {g u : G} (h : g * u * g⁻¹ = u ∨ g * u * g⁻¹ = u⁻¹) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers u : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [MonoidHom.map_zpowers]
  change Subgroup.zpowers (g * u * g⁻¹) = _
  rcases h with h | h
  · rw [h]
  · rw [h, Subgroup.zpowers_inv]

end CFSG.Wreathed.ComponentCoverConfinement

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Img
open Subgroup
variable {G : Type} [Group G] {M : Subgroup G} {O : Subgroup G} [(O.subgroupOf M).Normal]

omit [(O.subgroupOf M).Normal] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155B3.mk_eq_mk_iff {g h : G} (hg : g ∈ M) (hh : h ∈ M) :
    (QuotientGroup.mk ⟨g, hg⟩ : M ⧸ O.subgroupOf M) = QuotientGroup.mk ⟨h, hh⟩ ↔
      g⁻¹ * h ∈ O := by
  rw [QuotientGroup.eq, mem_subgroupOf]
  rfl

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3A6Img

namespace CFSG.CGT.HaradaParrott80
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centralizer_of_conj_eq {a x : G} (h : x * a * x⁻¹ = a) :
    x ∈ Subgroup.centralizer ({a} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)

end CFSG.CGT.HaradaParrott80

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L1547

public theorem le_centralizer_of_comm {H : Type*} [Group H] {A B : Subgroup H}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : B ≤ Subgroup.centralizer (A : Set H) :=
  fun b hb => Subgroup.mem_centralizer_iff.mpr fun a ha => h a ha b hb

end CFSG.Quasithin.EmptyFaithfulMultiple.L1547

namespace CFSG.ComponentClassification.AS81
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.Y10F.map_centralizer_subtype (T : Subgroup ↥A) :
    (centralizer (T : Set ↥A)).map A.subtype = A ⊓ centralizer ((T.map A.subtype : Subgroup G) : Set G) := by
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact congrArg Subtype.val (mem_centralizer_iff.mp hy t ht)
  · rintro ⟨hy, hyc⟩
    refine ⟨⟨y, hy⟩, mem_centralizer_iff.mpr fun t ht => Subtype.ext ?_, rfl⟩
    exact mem_centralizer_iff.mp hyc _ ⟨t, ht, rfl⟩

end CFSG.ComponentClassification.AS81

namespace CFSG.Quasithin.F53Push
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centralizer_subgroupOf_iff {B X : Subgroup G} (hBX : B ≤ X) (x : ↥X) :
    x ∈ Subgroup.centralizer ((B.subgroupOf X : Subgroup X) : Set X) ↔
      (x : G) ∈ Subgroup.centralizer (B : Set G) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h b hb
    exact congrArg Subtype.val (h ⟨b, hBX hb⟩ hb)
  · intro h b hb
    exact Subtype.ext (h b hb)

end CFSG.Quasithin.F53Push

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292
open Subgroup
variable {Y : Type} [Group Y]

public theorem le_normalizer_map_subtype {N : Subgroup Y} (O : Subgroup ↥N) [O.Normal] :
    N ≤ normalizer ((O.map N.subtype : Subgroup Y) : Set Y) := by
  have key : ∀ n : ↥N, ∀ y ∈ O.map N.subtype, (n : Y) * y * (n : Y)⁻¹ ∈ O.map N.subtype := by
    rintro n _ ⟨o, ho, rfl⟩
    exact ⟨n * o * n⁻¹, ‹O.Normal›.conj_mem o ho n, by simp⟩
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key ⟨n, hn⟩ y, fun hy => ?_⟩
  have := key ⟨n, hn⟩⁻¹ _ hy
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292

namespace CFSG.Monster.B.CTIB
variable {G : Type*} [Group G]

public theorem conj_mem_centralizer_iff {d g : G} : g ∈ Subgroup.centralizer {d} ↔ g * d * g⁻¹ = d := by
  rw [Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul, commute_iff_eq]

end CFSG.Monster.B.CTIB

namespace CFSG.GH74.Generic.BProg.B2.GenLocBasic
open Subgroup
variable {J : Type} [Group J]

public theorem comm_central_mul (h₁ h₂ z₁ z₂ : J) (hz₁ : z₁ ∈ center J) (hz₂ : z₂ ∈ center J) :
    (h₁ * z₁) * (h₂ * z₂) * (h₁ * z₁)⁻¹ * (h₂ * z₂)⁻¹ = h₁ * h₂ * h₁⁻¹ * h₂⁻¹ := by
  have cm : ∀ z : J, z ∈ center J → ∀ g X : J, z * (g * X) = g * (z * X) := by
    intro z hz g X
    rw [← mul_assoc, ← mem_center_iff.1 hz g, mul_assoc]
  simp only [mul_inv_rev, mul_assoc]
  rw [cm z₁ hz₁ h₂, cm z₁ hz₁ z₂, mul_inv_cancel_left, cm z₂ hz₂ h₁⁻¹, mul_inv_cancel_left]

end CFSG.GH74.Generic.BProg.B2.GenLocBasic

namespace CFSG.Quasithin.H13.S3320
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mk_eq_one_iff {B N : Subgroup G} [(N.subgroupOf B).Normal] {g : G} (hg : g ∈ B) :
    QuotientGroup.mk' (N.subgroupOf B) ⟨g, hg⟩ = 1 ↔ g ∈ N := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end CFSG.Quasithin.H13.S3320

namespace CFSG.Walter.J1Recog
variable {G : Type*} [Group G]

public theorem conj_commute {g x z : G} (h : z * x = x * z) :
    (g * z * g⁻¹) * (g * x * g⁻¹) = (g * x * g⁻¹) * (g * z * g⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc z, h, mul_assoc]

end CFSG.Walter.J1Recog

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.FinGlue
open Subgroup
variable {G : Type} {H : Type} [Group G] [Group H]

public theorem map_le_normalizer (e : G ≃* H) {I X : Subgroup G} (h : I ≤ normalizer (X : Set G)) :
    I.map e.toMonoidHom ≤ normalizer ((X.map e.toMonoidHom : Subgroup H) : Set H) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_normalizer_iff]
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx := (mem_normalizer_iff.mp (h hg)) x
  constructor
  · rintro ⟨x', hx', hxe⟩
    have : x' = x := e.injective hxe
    subst this
    exact ⟨_, hx.mp hx', by simp⟩
  · rintro ⟨x', hx', hxe⟩
    have : x' = g * x * g⁻¹ := e.injective (by simpa using hxe)
    subst this
    have := hx.mpr hx'
    exact ⟨x, this, rfl⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.FinGlue

namespace CFSG.RankThree.PartTwo.Sec13.CritProof
open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem mem_normalizer_map_of_characteristic {D : Subgroup L} [hD : D.Characteristic] {g : G}
    (hg : g ∈ normalizer (L : Set G)) :
    g ∈ normalizer ((D.map L.subtype : Subgroup G) : Set G) := by
  set σ : MulAut L := L.normalizerMonoidHom ⟨g, hg⟩ with hσ
  have hσD : D.map σ.toMonoidHom = D := (characteristic_iff_map_eq.mp hD) σ
  have hσapp : ∀ y : L, ((σ y : L) : G) = g * y * g⁻¹ := fun y => rfl
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨d, hd, rfl⟩
    have h1 : σ d ∈ D := by
      rw [← hσD]
      exact ⟨d, hd, rfl⟩
    exact ⟨σ d, h1, by rw [Subgroup.subtype_apply, hσapp]; rfl⟩
  · rintro ⟨d, hd, hdh⟩
    have h1 : σ.symm d ∈ D := by
      have := (characteristic_iff_map_eq.mp hD) σ.symm
      rw [← this]
      exact ⟨d, hd, rfl⟩
    refine ⟨σ.symm d, h1, ?_⟩
    have h2 : ((σ (σ.symm d) : L) : G) = g * ((σ.symm d : L) : G) * g⁻¹ := hσapp _
    rw [MulEquiv.apply_symm_apply] at h2
    rw [Subgroup.subtype_apply] at hdh ⊢
    have h3 : g * ((σ.symm d : L) : G) * g⁻¹ = g * h * g⁻¹ := by rw [← h2, hdh]
    have h4 := congrArg (fun y => g⁻¹ * y * g) h3
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h4

end CFSG.RankThree.PartTwo.Sec13.CritProof
