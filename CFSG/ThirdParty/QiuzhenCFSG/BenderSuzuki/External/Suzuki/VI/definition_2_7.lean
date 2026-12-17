module

public import Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG
end CFSG
open CFSG

/-!
# Suzuki VI, Definition 2.7

The source definition of a trivial-intersection subset relative to an ambient
group and a subgroup.
-/

namespace CFSG.BenderSuzuki
namespace External
namespace Suzuki
namespace VI

universe u

/-- Suzuki, *Group Theory II*, Chapter 6, Definition 2.7. -/
@[expose] public def IsTISubsetRelative
    {G : Type u} [Group G] (H : Subgroup G) (K : Set G) : Prop :=
  K ⊆ H ∧
    Subgroup.normalizer K = H ∧
    (∀ {x y : G}, x ∈ K → y ∈ K →
      (∃ g : G, g * x * g⁻¹ = y) →
        ∃ h : H, (h : G) * x * (h : G)⁻¹ = y) ∧
    ∀ x : G, x ∈ K → x ≠ 1 → Subgroup.centralizer ({x} : Set G) ≤ H

end VI
end Suzuki
end External
end CFSG.BenderSuzuki

namespace CFSG.OddStandard.Solomon75
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem _root_.CFSG.OddStandard.Solomon75.mem_map_mulEquiv_iff_aux (φ : X ≃* X) (K : Subgroup X) (x : X) :
    φ x ∈ K.map φ.toMonoidHom ↔ x ∈ K := by
  rw [Subgroup.mem_map_equiv]
  simp

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem map_inf_mulEquiv (φ : X ≃* X) (H K : Subgroup X) :
    (H ⊓ K).map φ.toMonoidHom = H.map φ.toMonoidHom ⊓ K.map φ.toMonoidHom :=
  Subgroup.map_inf_eq _ _ _ φ.injective

end CFSG.OddStandard.Solomon75

namespace CFSG.Holt.H78

end CFSG.Holt.H78

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec4F_conj_zpowers_eq_inv {a c z : G} (hac : a * c * a⁻¹ = c⁻¹)
    (hz : z ∈ Subgroup.zpowers c) : a * z * a⁻¹ = z⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [← hk, ← conj_zpow, hac, inv_zpow]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG

open Subgroup in
public theorem uc22s2112r34_g2fun_centralizer_map {A X : Type} [Group A] [Group X]
    (ψ : A ≃* X) (s : Set A) :
    centralizer (ψ '' s) = (centralizer s).map ψ.toMonoidHom := by
  refine le_antisymm ?_ (Subgroup.map_centralizer_le_centralizer_image s ψ.toMonoidHom)
  intro x hx
  rw [Subgroup.mem_map]
  refine ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro a ha
  exact ψ.injective (by
    simpa only [map_mul, ψ.apply_symm_apply] using hx (ψ a) (Set.mem_image_of_mem ψ ha))

end CFSG

namespace CFSG.Timmesfeld.Bridge.OddTransp
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.commute_coe_iff_of_subgroup {H : Subgroup G} {u v : H} : Commute (u : G) (v : G) ↔ Commute u v :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end CFSG.Timmesfeld.Bridge.OddTransp

namespace CFSG

public theorem central_kernel_comp {X Y T : Type*} [Group X] [Group Y] [Group T] (e : X ≃* Y)
    (g : Y →* T) (h : g.ker ≤ Subgroup.center Y) :
    (g.comp e.toMonoidHom).ker ≤ Subgroup.center X := by
  intro x hx
  have h1 : e x ∈ Subgroup.center Y := h hx
  rw [Subgroup.mem_center_iff] at h1 ⊢
  intro y
  apply e.injective
  rw [map_mul, map_mul]
  exact h1 (e y)

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

public theorem center_map_conj (K : Subgroup G) (c : G) :
    (center ↥(K.map (MulAut.conj c).toMonoidHom)).map
        (K.map (MulAut.conj c).toMonoidHom).subtype =
      ((center ↥K).map K.subtype).map (MulAut.conj c).toMonoidHom := by
  let e : ↥K ≃* ↥(K.map (MulAut.conj c).toMonoidHom) := (MulAut.conj c).subgroupMap K
  have h1 : (center ↥K).map (e : ↥K →* ↥(K.map (MulAut.conj c).toMonoidHom)) =
      center ↥(K.map (MulAut.conj c).toMonoidHom) := Subgroup.map_center_eq e
  rw [← h1, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG

namespace CFSG

public theorem centralizer_mk_eq_inf {G : Type} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    Subgroup.centralizer ({(⟨x, hx⟩ : H)} : Set H) =
      (H ⊓ Subgroup.centralizer ({x} : Set G)).subgroupOf H := by
  ext y
  constructor
  · intro hy
    refine Subgroup.mem_subgroupOf.mpr ⟨y.2, ?_⟩
    exact Subgroup.mem_centralizer_iff.mpr fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy ⟨x, hx⟩ rfl)
  · intro hy
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hy
    exact Subgroup.mem_centralizer_iff.mpr fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hy.2 x rfl)

end CFSG

namespace CFSG.ComponentClassification.SolMax.SwapP2
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem map_conj_eq_of_le_centralizer {P : Subgroup X} {g : X}
    (hP : P ≤ centralizer ({g} : Set X)) : P.map (MulAut.conj g).toMonoidHom = P := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g * y * g⁻¹ ∈ P
    rw [show g * y = y * g from (mem_centralizer_singleton_iff.mp (hP hy)).symm,
      mul_inv_cancel_right]
    exact hy
  · intro hx
    refine ⟨x, hx, ?_⟩
    change g * x * g⁻¹ = x
    rw [show g * x = x * g from (mem_centralizer_singleton_iff.mp (hP hx)).symm,
      mul_inv_cancel_right]

end CFSG.ComponentClassification.SolMax.SwapP2

namespace CFSG.ClassicalInvolution.RouteD
variable {G : Type} [Group G]

public theorem mem_centralizer_mul {z w k : G} (hz : k ∈ Subgroup.centralizer ({z} : Set G))
    (hw : k ∈ Subgroup.centralizer ({w} : Set G)) :
    k ∈ Subgroup.centralizer ({z * w} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hz hw ⊢
  calc k * (z * w) = (k * z) * w := by rw [mul_assoc]
    _ = (z * k) * w := by rw [hz]
    _ = z * (k * w) := by rw [mul_assoc]
    _ = z * (w * k) := by rw [hw]
    _ = z * w * k := by rw [mul_assoc]

end CFSG.ClassicalInvolution.RouteD

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Gen2318E68Aux

public theorem mem_center_of_mem_centralizer {X : Type*} [Group X] {K : Subgroup X} {x : X}
    (hxK : x ∈ K) (hx : x ∈ Subgroup.centralizer (K : Set X)) :
    (⟨x, hxK⟩ : ↥K) ∈ Subgroup.center ↥K := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact Subgroup.mem_centralizer_iff.1 hx (g : X) g.2

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Gen2318E68Aux

namespace CFSG.HardMathSupport.Solomon.Coordinator.YS08.Fi22Copy

public theorem zpowers_conj {G : Type*} [Group G] (h u : G) :
    Subgroup.zpowers (h * u * h⁻¹) = (Subgroup.zpowers u).map (MulAut.conj h).toMonoidHom := by
  rw [MonoidHom.map_zpowers]
  rfl

end CFSG.HardMathSupport.Solomon.Coordinator.YS08.Fi22Copy

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.TwE6InnerAbs

public theorem ker_subgroupMap_le_center {K Q : Type*} [Group K] [Group Q] (π : K →* Q)
    (hker : π.ker ≤ Subgroup.center K) (J : Subgroup K) :
    (π.subgroupMap J).ker ≤ Subgroup.center ↥J := fun b hb => by
  rw [Subgroup.mem_center_iff]
  intro g
  have hbk : (b : K) ∈ π.ker := by
    have := congrArg Subtype.val hb
    exact this
  exact Subtype.ext (Subgroup.mem_center_iff.1 (hker hbk) (g : K))

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.TwE6InnerAbs

namespace CFSG.StandardType.ExcNonsplit
variable {C : Type} [Group C]

public theorem centralizer_one_eq_top : Subgroup.centralizer ({1} : Set C) = ⊤ :=
  Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (one_mem _))

end CFSG.StandardType.ExcNonsplit

namespace CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoEleven
open Subgroup
variable {G : Type} [Group G]

public theorem mem_centralizer_singleton_iff_conj {u x : G} :
    x ∈ centralizer ({u} : Set G) ↔ u * x * u⁻¹ = x := by
  exact mem_centralizer_singleton_iff.trans <|
    (commute_iff_eq x u).trans <|
      eq_comm.trans mul_inv_eq_iff_eq_mul.symm

end CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoEleven

namespace CFSG.ClassicalInvolution.Q3.TA3.TwinFr
open CFSG
open CFSG.ClassicalInvolution
variable {Y : Type} [Group Y] {t : Y}

public theorem _root_.CFSG.LocalAnalysis.EvenBN.Tits.Thm49E.memC_iff {g : Y} : g ∈ Subgroup.centralizer ({t} : Set Y) ↔ g * t = t * g :=
  Subgroup.mem_centralizer_singleton_iff

end CFSG.ClassicalInvolution.Q3.TA3.TwinFr

namespace CFSG.Wreathed.AdaptedBaseFusion
universe u
variable {G : Type u} [Group G]

public theorem coe_mem_zpowers {K : Subgroup G} {x y : K} (hx : x ∈ Subgroup.zpowers y) :
    (x : G) ∈ Subgroup.zpowers (y : G) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, (Subgroup.coe_zpow _ y k).symm⟩

end CFSG.Wreathed.AdaptedBaseFusion

namespace CFSG.GH74.GLS.Th2SigHalf
open Subgroup
variable {G : Type} [Group G]

public theorem mem_normalizer_of_le_centralizer {A Y : Subgroup G} (hY : Y ≤ centralizer (A : Set G)) {q : G}
    (hq : q ∈ A) : q ∈ normalizer (Y : Set G) :=
  Subgroup.centralizer_le_normalizer _ (Subgroup.le_centralizer_iff.mpr hY hq)

end CFSG.GH74.GLS.Th2SigHalf

namespace CFSG.OddStandard.HigherRank.F3.Ident
open Subgroup
variable {G : Type} [Group G]

public theorem centralizer_mk_eq {w v : G} (hv : v ∈ centralizer ({w} : Set G)) :
    centralizer ({(⟨v, hv⟩ : ↥(centralizer ({w} : Set G)))} :
        Set ↥(centralizer ({w} : Set G))) =
      (centralizer ({w} : Set G) ⊓ centralizer ({v} : Set G)).subgroupOf
        (centralizer ({w} : Set G)) := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · intro h
    refine ⟨x.2, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    simpa using congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    simpa using (Subgroup.mem_centralizer_singleton_iff.mp h.2).eq

end CFSG.OddStandard.HigherRank.F3.Ident
