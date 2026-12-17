module

public import CFSG.Open.ClassicalInvolutionTheoremMilestoneDefs
public import CFSG.LocalAnalysis.ComponentClassification.NormalizedProduct
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.ComponentClassification.AschbacherTightEmbedding

@[expose] def rightConjugate {G : Type*} [Group G] (Q : Subgroup G) (g : G) : Subgroup G :=
  Q.map (MulAut.conj g⁻¹).toMonoidHom

@[expose] def TightlyEmbedded {G : Type*} [Group G] (Q : Subgroup G) : Prop :=
  Even (Nat.card Q) ∧ ∀ g : G, g ∉ Subgroup.normalizer (Q : Set G) →
    Odd (Nat.card (Q ⊓ rightConjugate Q g : Subgroup G))

@[expose] def sylowImage {G : Type*} [Group G] (M : Subgroup G) (T : Sylow 2 M) : Subgroup G :=
  (T : Subgroup M).map M.subtype

theorem mem_rightConjugate_iff {G : Type*} [Group G] (Q : Subgroup G) (g x : G) :
    x ∈ rightConjugate Q g ↔ g * x * g⁻¹ ∈ Q := by
  simpa [rightConjugate, MulAut.conj_apply] using
    (Subgroup.mem_map_equiv (f := MulAut.conj g⁻¹) (K := Q) (x := x))

theorem rightConjugate_one {G : Type*} [Group G] (Q : Subgroup G) :
    rightConjugate Q 1 = Q := by
  ext x
  simp [mem_rightConjugate_iff]

theorem rightConjugate_mul {G : Type*} [Group G] (Q : Subgroup G) (g h : G) :
    rightConjugate (rightConjugate Q g) h = rightConjugate Q (g * h) := by
  ext x
  simp only [mem_rightConjugate_iff, mul_inv_rev]
  group

theorem rightConjugate_card {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    Nat.card (rightConjugate Q g) = Nat.card Q :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

theorem rightConjugate_eq_self_iff {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    rightConjugate Q g = Q ↔ g ∈ Subgroup.normalizer (Q : Set G) := by
  change Q.map (MulAut.conj g⁻¹) = Q ↔ g ∈ Subgroup.normalizer (Q : Set G)
  rw [← Subgroup.mem_normalizer_iff_map_conj_eq]
  exact (Subgroup.normalizer (Q : Set G)).inv_mem_iff

theorem tightlyEmbedded_iff_classical {G : Type*} [Group G] (Q : Subgroup G) :
    TightlyEmbedded Q ↔
      Even (Nat.card Q) ∧ CFSG.Open.classicalInvolutionTightlyEmbedded Q := by
  constructor
  · rintro ⟨heven, htight⟩
    refine ⟨heven, fun g hg => ?_⟩
    have h := htight g⁻¹ (fun hinv => hg ((Subgroup.normalizer _).inv_mem_iff.mp hinv))
    simpa [rightConjugate] using h
  · rintro ⟨heven, htight⟩
    refine ⟨heven, fun g hg => ?_⟩
    exact htight g⁻¹ (fun hinv => hg ((Subgroup.normalizer _).inv_mem_iff.mp hinv))

theorem two_subgroup_inf_conjugate_eq_bot {G : Type*} [Group G] [Finite G]
    (Q T : Subgroup G) (htight : TightlyEmbedded Q) (htwo : IsPGroup 2 T)
    (g : G) (hg : g ∉ Subgroup.normalizer (Q : Set G)) (hle : T ≤ rightConjugate Q g) :
    T ⊓ Q = ⊥ := by
  exact two_in_odd_eq_bot (T ⊓ Q) (Q ⊓ rightConjugate Q g)
    (htwo.to_le inf_le_left) (htight.2 g hg)
    (le_inf inf_le_right (inf_le_left.trans hle))

theorem normalizer_two_subgroup_le {G : Type*} [Group G] [Finite G]
    (Q T : Subgroup G) (htight : TightlyEmbedded Q) (htwo : IsPGroup 2 T)
    (hT : T ≤ Q) (hne : T ≠ ⊥) :
    Subgroup.normalizer (T : Set G) ≤ Subgroup.normalizer (Q : Set G) := by
  intro g hg
  by_contra houtside
  have hconjugate : T ≤ rightConjugate Q g := by
    have hmap := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hT
    have hfixed : rightConjugate T g = T := (rightConjugate_eq_self_iff T g).mpr hg
    change rightConjugate T g ≤ rightConjugate Q g at hmap
    rwa [hfixed] at hmap
  have hbot := two_subgroup_inf_conjugate_eq_bot Q T htight htwo g houtside hconjugate
  rw [inf_eq_left.mpr hT] at hbot
  exact hne hbot

theorem centralizer_two_subgroup_le {G : Type*} [Group G] [Finite G]
    (Q T : Subgroup G) (htight : TightlyEmbedded Q) (htwo : IsPGroup 2 T)
    (hT : T ≤ Q) (hne : T ≠ ⊥) :
    Subgroup.centralizer (T : Set G) ≤ Subgroup.normalizer (Q : Set G) :=
  (Subgroup.centralizer_le_normalizer _).trans
    (normalizer_two_subgroup_le Q T htight htwo hT hne)

theorem sylowImage_le {G : Type*} [Group G] (M : Subgroup G) (T : Sylow 2 M) :
    sylowImage M T ≤ M := by
  rintro x ⟨t, ht, rfl⟩
  exact t.property

theorem sylowImage_isPGroup {G : Type*} [Group G] (M : Subgroup G) (T : Sylow 2 M) :
    IsPGroup 2 (sylowImage M T) :=
  T.isPGroup.map M.subtype

theorem sylowImage_card {G : Type*} [Group G] (M : Subgroup G) (T : Sylow 2 M) :
    Nat.card (sylowImage M T) = Nat.card (T : Subgroup M) :=
  Subgroup.card_map_of_injective M.subtype_injective

theorem sylowImage_eq_bot_iff {G : Type*} [Group G] (M : Subgroup G) (T : Sylow 2 M) :
    sylowImage M T = ⊥ ↔ (T : Subgroup M) = ⊥ :=
  Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective

theorem overlap_sylow_le_normalizer {G : Type*} [Group G]
    (Q : Subgroup G) (g : G)
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G))) :
    sylowImage _ T ≤ Subgroup.normalizer (Q : Set G) :=
  (sylowImage_le _ T).trans inf_le_right

theorem overlap_sylow_le_conjugate {G : Type*} [Group G]
    (Q : Subgroup G) (g : G)
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G))) :
    sylowImage _ T ≤ rightConjugate Q g :=
  (sylowImage_le _ T).trans inf_le_left

theorem overlap_sylow_inf_eq_bot {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (htight : TightlyEmbedded Q) (g : G)
    (hg : g ∉ Subgroup.normalizer (Q : Set G))
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G))) :
    sylowImage _ T ⊓ Q = ⊥ :=
  two_subgroup_inf_conjugate_eq_bot Q _ htight (sylowImage_isPGroup _ T) g hg
    (overlap_sylow_le_conjugate Q g T)

theorem overlap_product_le_normalizer {G : Type*} [Group G]
    (Q : Subgroup G) (g : G)
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G))) :
    Q ⊔ sylowImage _ T ≤ Subgroup.normalizer (Q : Set G) :=
  sup_le Subgroup.le_normalizer (overlap_sylow_le_normalizer Q g T)

theorem normal_in_overlap_product {G : Type*} [Group G]
    (Q : Subgroup G) (g : G)
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G))) :
    (Q.subgroupOf (Q ⊔ sylowImage _ T)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (overlap_product_le_normalizer Q g T)

theorem overlap_product_coordinates {G : Type*} [Group G]
    (Q : Subgroup G) (g : G)
    (T : Sylow 2 ↥(rightConjugate Q g ⊓ Subgroup.normalizer (Q : Set G)))
    (x : G) (hx : x ∈ Q ⊔ sylowImage _ T) :
    ∃ q ∈ Q, ∃ t ∈ sylowImage _ T, q * t = x :=
  NormalizedProduct.coordinates Q _ (overlap_sylow_le_normalizer Q g T) x hx

end CFSG.ComponentClassification.AschbacherTightEmbedding

end

namespace CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type*} {K : Type*} [Group G] [Finite G] [Group K] [Finite K]

omit [Finite G] [Finite K] in
public theorem right_conjugate_map (f : G →* K) (Q : Subgroup G) (g : G) :
    (rightConjugate Q g).map f = rightConjugate (Q.map f) (f g) := by
  unfold rightConjugate
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  change f (g⁻¹ * x * (g⁻¹)⁻¹) = (f g)⁻¹ * f x * ((f g)⁻¹)⁻¹
  simp only [map_mul, map_inv]

end CFSG.ComponentClassification.AschbacherTightEmbedding

namespace CFSG.ComponentClassification.RankTwoSporadic.J2End
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ComponentClassification.RankTwoOddLie.mem_normalizer_rightConjugate_iff' (Q : Subgroup G) (g x : G) :
    x ∈ normalizer (rightConjugate Q g : Set G) ↔ g * x * g⁻¹ ∈ normalizer (Q : Set G) := by
  rw [← rightConjugate_eq_self_iff, ← rightConjugate_eq_self_iff, rightConjugate_mul]
  constructor
  · intro h
    calc rightConjugate Q (g * x * g⁻¹) = rightConjugate (rightConjugate Q (g * x)) g⁻¹ := by
          rw [rightConjugate_mul]
      _ = Q := by rw [h, rightConjugate_mul, mul_inv_cancel, rightConjugate_one]
  · intro h
    calc rightConjugate Q (g * x) = rightConjugate (rightConjugate Q (g * x * g⁻¹)) g := by
          rw [rightConjugate_mul, inv_mul_cancel_right]
      _ = rightConjugate Q g := by rw [h]

end CFSG.ComponentClassification.RankTwoSporadic.J2End

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {H : Type} [Group H]

public theorem rightConjugate_normalizer (X : Subgroup H) (a : H) :
    rightConjugate (normalizer (X : Set H)) a = normalizer (rightConjugate X a : Set H) :=
  map_equiv_normalizer_eq X (MulAut.conj a⁻¹)

end CFSG.ComponentClassification.AS81

namespace CFSG.ComponentClassification.Asc76.L26
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G]

end CFSG.ComponentClassification.AS81

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem rightConjugate_sup (A B : Subgroup G) (g : G) :
    rightConjugate (A ⊔ B) g = rightConjugate A g ⊔ rightConjugate B g :=
  map_sup A B _

end CFSG.ComponentClassification.AS81

namespace CFSG.ComponentClassification.Asc76.Sec5
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G]

public theorem _root_.CFSG.CGT.PushingUpLit.LIT.Foote.rightConjugate_subgroupOf' (X H : Subgroup G) (h : H) :
    rightConjugate (X.subgroupOf H) h = (rightConjugate X h).subgroupOf H := by
  ext y
  rw [mem_rightConjugate_iff, mem_subgroupOf, mem_subgroupOf, mem_rightConjugate_iff]
  simp

end CFSG.ComponentClassification.Asc76.Sec5

namespace CFSG.ComponentClassification.GMS78.Sec3
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_conj_rightConjugate (Q : Subgroup G) (y c : G) :
    (rightConjugate Q y).map (MulAut.conj c).toMonoidHom = rightConjugate Q (y * c⁻¹) := by
  ext x
  rw [mem_map_equiv, mem_rightConjugate_iff, mem_rightConjugate_iff]
  simp only [MulAut.conj_symm_apply, mul_inv_rev, inv_inv]
  constructor <;> intro hx <;> simpa [mul_assoc] using hx

end CFSG.ComponentClassification.GMS78.Sec3

namespace CFSG.ComponentClassification.AschbacherTightEmbedding

public theorem rightConjugate_inv_cancel {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    rightConjugate (rightConjugate Q g) g⁻¹ = Q := by
  rw [rightConjugate_mul, mul_inv_cancel, rightConjugate_one]

end CFSG.ComponentClassification.AschbacherTightEmbedding

namespace CFSG.ComponentClassification.AS81.HeEnd
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem rightConjugate_injective {X Y : Subgroup G} {n : G}
    (h : rightConjugate X n = rightConjugate Y n) : X = Y := by
  have h' := congrArg (fun U => rightConjugate U n⁻¹) h
  simpa only [rightConjugate_mul, mul_inv_cancel, rightConjugate_one] using h'

end CFSG.ComponentClassification.AS81.HeEnd

namespace CFSG.ComponentClassification.Asc76.Sec4
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem rightConjugate_le_iff {A B : Subgroup G} {g : G} :
    AschbacherTightEmbedding.rightConjugate A g ≤ B ↔
      A ≤ AschbacherTightEmbedding.rightConjugate B g⁻¹ := by
  constructor
  · intro h a ha
    rw [mem_rightConjugate_iff, inv_inv]
    apply h
    rw [mem_rightConjugate_iff]
    simpa [mul_assoc] using ha
  · intro h x hx
    rw [mem_rightConjugate_iff] at hx
    have := h hx
    rw [mem_rightConjugate_iff, inv_inv] at this
    simpa [mul_assoc] using this

end CFSG.ComponentClassification.Asc76.Sec4

namespace CFSG.ComponentClassification.Asc76.L26
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] {Y : Subgroup G}

public theorem rightConjugate_le_of_mem {R : Subgroup G} (hRY : R ≤ Y) {g : G} (hg : g ∈ Y) :
    rightConjugate R g ≤ Y := by
  intro x hx
  rw [mem_rightConjugate_iff] at hx
  have h := Y.mul_mem (Y.mul_mem (Y.inv_mem hg) (hRY hx)) hg
  simpa [mul_assoc] using h

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG.ComponentClassification.GoldschmidtFour
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped Pointwise commutatorElement
variable {Y : Type*} [Group Y]

public theorem conj_mem_rightConjugate {Q : Subgroup Y} {x : Y} (hx : x ∈ Q) (g : Y) :
    g⁻¹ * x * g ∈ rightConjugate Q g := by
  rw [mem_rightConjugate_iff]
  simpa [mul_assoc] using hx

end CFSG.ComponentClassification.GoldschmidtFour

namespace CFSG.ComponentClassification.GoldschmidtFour
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped Pointwise commutatorElement
variable {Y : Type*} [Group Y]

public theorem rightConjugate_inf (Q R : Subgroup Y) (g : Y) :
    rightConjugate (Q ⊓ R) g = rightConjugate Q g ⊓ rightConjugate R g :=
  Subgroup.map_inf_eq _ _ _ (MulAut.conj g⁻¹).injective

end CFSG.ComponentClassification.GoldschmidtFour

namespace CFSG.ComponentClassification.Asc76.Sec5
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mem_normalizer_rightConjugate {Y : Subgroup G} {m x : G} :
    x ∈ normalizer (rightConjugate Y m : Set G) ↔ m * x * m⁻¹ ∈ normalizer (Y : Set G) := by
  rw [← AS81.rightConjugate_normalizer, mem_rightConjugate_iff]

end CFSG.ComponentClassification.Asc76.Sec5

namespace CFSG.ComponentClassification.Asc76X
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem rightConjugate_injective (g : G) :
    Function.Injective (rightConjugate · g : Subgroup G → Subgroup G) := by
  intro J L h
  have h' := congrArg (rightConjugate · g⁻¹) h
  simpa only [rightConjugate_mul, mul_inv_cancel, rightConjugate_one] using h'

end CFSG.ComponentClassification.Asc76X

namespace CFSG.ComponentClassification.AS81
open Subgroup
open CFSG.ComponentClassification.AschbacherTightEmbedding
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

omit [Finite G] in
public theorem rightConjugate_le_iff {A B : Subgroup G} (g : G) :
    rightConjugate A g ≤ rightConjugate B g ↔ A ≤ B :=
  map_le_map_iff_of_injective (MulAut.conj g⁻¹).injective

end CFSG.ComponentClassification.AS81
