module

public import Mathlib.GroupTheory.Commutator.Basic

namespace CFSG

open scoped commutatorElement in
public theorem commutatorElement_mul_central' {G : Type*} [Group G] {z w : G}
    (hz : z ∈ Subgroup.center G) (hw : w ∈ Subgroup.center G) (x y : G) :
    ⁅z * x, w * y⁆ = ⁅x, y⁆ := by
  have hz' := Subgroup.mem_center_iff.1 hz
  have hw' := Subgroup.mem_center_iff.1 hw
  have h1 : ⁅z, w * y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (hz' _).symm
  have h2 : ⁅x, w⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (hw' x)
  rw [commutatorElement_mul_left_eq_conj_mul, h1, mul_one,
    commutatorElement_mul_right_eq_mul_conj, h2, one_mul, ← hw' ⁅x, y⁆, mul_inv_cancel_right,
    ← hz' ⁅x, y⁆, mul_inv_cancel_right]

end CFSG

namespace CFSG
open scoped commutatorElement
universe u
variable {H : Type*} [Group H]

public theorem commutatorElement_central_mul_left {u : H} (hu : u ∈ Subgroup.center H) (s t : H) :
    ⁅u * s, t⁆ = ⁅s, t⁆ := by
  have hu' : ∀ g : H, u * g = g * u := fun g => (Subgroup.mem_center_iff.1 hu g).symm
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.2 (hu' t),
    mul_one, hu', mul_inv_cancel_right]

end CFSG

namespace CFSG
open scoped commutatorElement
variable {H : Type*} [Group H]

public theorem comm_central_mul_right {z : H} (hz : z ∈ Subgroup.center H) (a b : H) :
    ⁅a, z * b⁆ = ⁅a, b⁆ := by
  have hz' := Subgroup.mem_center_iff.1 hz
  have h1 : ⁅a, z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (hz' a)
  rw [commutatorElement_mul_right_eq_mul_conj, h1, one_mul, ← hz' ⁅a, b⁆, mul_assoc,
    mul_inv_cancel, mul_one]

end CFSG

namespace CFSG
open scoped Pointwise
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_commutator' {A B : Subgroup G} {g : G} (hA : g ∈ normalizer (A : Set G))
    (hB : g ∈ normalizer (B : Set G)) : g ∈ normalizer ((⁅A, B⁆ : Subgroup G) : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq] at hA hB ⊢
  rw [map_commutator, hA, hB]

end CFSG

namespace CFSG
open scoped commutatorElement
variable {K : Type*} [Group K]

public theorem commutatorElement_central_mul {a₁ a₂ b₁ b₂ : K} (h1 : Commute a₁ b₁)
    (h2 : Commute a₁ b₂) (h3 : Commute a₁ a₂) (h4 : Commute a₂ b₁) (h5 : Commute a₂ b₂) :
    ⁅a₁ * b₁, a₂ * b₂⁆ = ⁅b₁, b₂⁆ := by
  have e1 : a₁ * b₁ = b₁ * a₁ := h1.eq
  have e2 : a₂ * b₂ = b₂ * a₂ := h5.eq
  have c1 : ⁅a₁, b₂ * a₂⁆ = 1 := (h2.mul_right h3).commutator_eq
  have c2 : ⁅b₁, a₂⁆ = 1 := h4.symm.commutator_eq
  rw [e1, e2, commutatorElement_mul_left_eq_conj_mul, c1, commutatorElement_mul_right_eq_mul_conj,
    c2]
  simp

end CFSG

namespace CFSG.RankThree.PartTwo.Sec17.PropU

public theorem le_normalizer_commutator_self {G : Type*} [Group G] {K C : Subgroup G}
    (hC : K ≤ Subgroup.normalizer (C : Set G)) :
    K ≤ Subgroup.normalizer ((⁅C, C⁆ : Subgroup G) : Set G) := by
  intro h hh
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hC hh)]

end CFSG.RankThree.PartTwo.Sec17.PropU

namespace CFSG

open scoped commutatorElement in
public theorem commutatorElement_mul_center_left {Y' : Type*} [Group Y'] {c : Y'}
    (hc : c ∈ Subgroup.center Y') (y w : Y') : ⁅y * c, w⁆ = ⁅y, w⁆ := by
  have h : ⁅c, w⁆ = 1 := Commute.commutator_eq (Subgroup.mem_center_iff.mp hc w).symm
  rw [commutatorElement_mul_left_eq_conj_mul, h]
  simp

end CFSG

namespace CFSG

open scoped commutatorElement in
public theorem commutator_mul_central_right {Y' : Type*} [Group Y'] {c : Y'}
    (hc : c ∈ Subgroup.center Y') (y w : Y') : ⁅y, w * c⁆ = ⁅y, w⁆ := by
  have h : ⁅y, c⁆ = 1 := Commute.commutator_eq (Subgroup.mem_center_iff.mp hc y)
  rw [commutatorElement_mul_right_eq_mul_conj, h]
  simp

end CFSG

namespace CFSG
universe u v

open scoped commutatorElement in
public theorem commutator_mul_central_gc {X : Type*} [Group X] {c d : X} (hc : c ∈ Subgroup.center X)
    (hd : d ∈ Subgroup.center X) (u v : X) : ⁅u * c, v * d⁆ = ⁅u, v⁆ := by
  have h1 : ∀ w : X, ⁅c, w⁆ = 1 := fun w =>
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hc w).symm
  have h2 : ∀ w : X, ⁅w, d⁆ = 1 := fun w =>
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hd w)
  rw [commutatorElement_mul_left_eq_conj_mul, h1, mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj, h2, mul_one, mul_inv_cancel_right]

end CFSG

namespace CFSG
open scoped IsMulCommutative
open Subgroup
variable {G : Type*} [Group G]

public theorem subgroupOf_commutator_of_le {H K L : Subgroup G} (hK : K ≤ H) (hL : L ≤ H) :
    (⁅K, L⁆ : Subgroup G).subgroupOf H = ⁅K.subgroupOf H, L.subgroupOf H⁆ := by
  apply map_injective H.subtype_injective
  rw [map_commutator, map_subgroupOf_eq_of_le hK, map_subgroupOf_eq_of_le hL,
    map_subgroupOf_eq_of_le (Subgroup.commutator_le_of_le hK hL)]

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.BlocksAux
open scoped commutatorElement Pointwise
variable {X : Type*} [Group X]

public theorem le_normalizer_commutator {G A B : Subgroup X} (hA : G ≤ Subgroup.normalizer (A : Set X))
    (hB : G ≤ Subgroup.normalizer (B : Set X)) :
    G ≤ Subgroup.normalizer (⁅A, B⁆ : Subgroup X) := by
  rw [Subgroup.commutator_def, Subgroup.le_normalizer_closure_iff]
  rintro g hg _ ⟨a, ha, b, hb, rfl⟩
  have h1 : g * a * g⁻¹ ∈ A := Subgroup.le_normalizer_iff.1 hA g hg a ha
  have h2 : g * b * g⁻¹ ∈ B := Subgroup.le_normalizer_iff.1 hB g hg b hb
  have h3 : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := conjugate_commutatorElement a b g
  rw [h3]
  exact Subgroup.subset_closure ⟨_, h1, _, h2, rfl⟩

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.BlocksAux

namespace CFSG
open scoped commutatorElement
variable {Γ : Type*} [Group Γ] {H : Subgroup Γ}

public theorem comm_le_of_le_normalizer {H L : Subgroup Γ} (hLH : L ≤ Subgroup.normalizer (H : Set Γ)) :
    ⁅H, L⁆ ≤ H :=
  Subgroup.le_normalizer_iff_commutator_le_left.1 hLH

end CFSG

namespace CFSG
open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

public theorem commutator_commutator_le_of_le_normalizer {N H₁ H₂ H₃ : Subgroup G}
    (hn₁ : H₁ ≤ normalizer (N : Set G)) (hn₂ : H₂ ≤ normalizer (N : Set G))
    (hn₃ : H₃ ≤ normalizer (N : Set G)) (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  set M := normalizer (N : Set G)
  have hN : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer Subgroup.le_normalizer).mpr le_rfl
  set π := QuotientGroup.mk' (N.subgroupOf M)
  have hmap : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      ⁅⁅A, B⁆, C⁆ = (⁅⁅A.subgroupOf M, B.subgroupOf M⁆, C.subgroupOf M⁆).map M.subtype := by
    intro A B C hA hB hC
    rw [Subgroup.map_commutator, Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
      Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hC]
  have key : ∀ A B C : Subgroup G, A ≤ M → B ≤ M → C ≤ M →
      (⁅⁅A, B⁆, C⁆ ≤ N ↔ ⁅⁅(A.subgroupOf M).map π, (B.subgroupOf M).map π⁆,
        (C.subgroupOf M).map π⁆ = ⊥) := by
    intro A B C hA hB hC
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk', hmap A B C hA hB hC]
    constructor
    · intro h x hx
      exact Subgroup.mem_subgroupOf.mpr (h ⟨x, hx, rfl⟩)
    · rintro h _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.mp (h hx)
  rw [key H₂ H₃ H₁ hn₂ hn₃ hn₁] at h1
  rw [key H₃ H₁ H₂ hn₃ hn₁ hn₂] at h2
  rw [key H₁ H₂ H₃ hn₁ hn₂ hn₃]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

end CFSG

namespace CFSG

public theorem normalizer_commutator_le_normalizer {G : Type*} [Group G] (M : Subgroup G) :
    Subgroup.normalizer (M : Set G) ≤ Subgroup.normalizer (⁅M, M⁆ : Subgroup G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg ⊢
  rw [Subgroup.map_commutator, hg]

end CFSG

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem perfect_double_commutator {P X : Subgroup G} (hP : ⁅P, P⁆ = P)
    (h : ⁅⁅P, X⁆, P⁆ = ⊥) : ⁅P, X⁆ = ⊥ := by
  have h' : ⁅⁅X, P⁆, P⁆ = ⊥ := by rw [commutator_comm X P]; exact h
  have h3 := commutator_commutator_eq_bot_of_rotate h h'
  rwa [hP] at h3

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG
open scoped commutatorElement
open Subgroup
universe u
variable {G : Type u} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
public theorem isMulCommutative_of_commutator_eq_bot {D : Subgroup G} (h : ⁅D, D⁆ = (⊥ : Subgroup G)) :
    IsMulCommutative ↥D :=
  ⟨⟨fun a b => Subtype.ext (Subgroup.mem_centralizer_iff.1
    (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h a.2) b b.2).symm⟩⟩

end CFSG

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem commutator_zpowers_le_self {A : Subgroup G} {b : G}
    (hb : b ∈ Subgroup.normalizer (A : Set G)) : ⁅A, Subgroup.zpowers b⁆ ≤ A :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp (Subgroup.zpowers_le.mpr hb)

end CFSG

namespace CFSG.StandardType
open scoped commutatorElement

public lemma commutatorElement_center_left {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (g : G) : ⁅z, g⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp hz g).symm

end CFSG.StandardType

namespace CFSG
open scoped IsMulCommutative commutatorElement
variable {D : Type*} [Group D]

public lemma cm_left (hcl : ∀ a b : D, ⁅a, b⁆ ∈ Subgroup.center D) (a b c : D) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp (hcl b c) a,
    mul_inv_cancel_right]
  exact Subgroup.mem_center_iff.mp (hcl a c) _

end CFSG

namespace CFSG.StandardType
open scoped commutatorElement

public lemma commutatorElement_center_right {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (g : G) : ⁅g, z⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]
  exact Subgroup.mem_center_iff.mp hz g

end CFSG.StandardType

namespace CFSG

public theorem comm_iff_of_group {Q : Type*} [Group Q] (a b : Q) :
    a * b * a⁻¹ * b⁻¹ = 1 ↔ a * b = b * a :=
  commutatorElement_eq_one_iff_mul_comm

end CFSG

namespace CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_le_of_le_normalizer {L V : Subgroup G}
    (hLV : L ≤ Subgroup.normalizer (V : Set G)) : ⁅V, L⁆ ≤ V := by
  rw [Subgroup.commutator_le]
  intro v hv l hl
  have h1 : l * v⁻¹ * l⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp (hLV hl) v⁻¹).mp (V.inv_mem hv)
  have : ⁅v, l⁆ = v * (l * v⁻¹ * l⁻¹) := by simp [commutatorElement_def, mul_assoc]
  rw [this]
  exact V.mul_mem hv h1

end CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

namespace CFSG

open scoped commutatorElement in
public theorem commutator_mul_zpow_central {G : Type*} [Group G] (a b c d : G)
    (hc : ∀ g : G, Commute c g) (hd : ∀ g : G, Commute d g) :
    ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (hc _).commutator_eq, mul_one,
    commutatorElement_mul_right_eq_mul_conj, (hd a).symm.commutator_eq]
  simp [mul_assoc]

end CFSG

namespace CFSG.FeitThompson.Proofs
open Subgroup
open scoped Pointwise
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G]

public theorem le_centralizer_comm {A B : Subgroup G} (h : A ≤ centralizer (B : Set G)) :
    B ≤ centralizer (A : Set G) := by
  rw [← commutator_eq_bot_iff_le_centralizer] at h ⊢
  rw [commutator_comm]; exact h

end CFSG.FeitThompson.Proofs

namespace CFSG
open Subgroup
universe u
variable {G : Type u} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
public theorem section13_le_normalizer_of_le_centralizer {A B : Subgroup G}
    (h : B ≤ centralizer (A : Set G)) : A ≤ normalizer (B : Set G) := by
  refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
  rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact h

end CFSG

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {Γ : Type} [Group Γ]

public lemma conj_eq_commutator_mul (a b : Γ) : a * b * a⁻¹ = ⁅a, b⁆ * b := by
  simpa using (conj_eq_commutatorElement_mul (g₁ := a) (g₂ := b))

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.AGLEmbedding
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem le_normalizer_commutator_of_le_normalizer {V L : Subgroup X}
    (hLV : L ≤ Subgroup.normalizer (V : Set X)) :
    L ≤ Subgroup.normalizer ((⁅V, L⁆ : Subgroup X) : Set X) := by
  intro l hl
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_commutator,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hLV hl),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hl)]

end CFSG.AGLEmbedding
