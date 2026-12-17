module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Group.Commute.Hom

namespace CFSG.Monster.GMS
variable {G : Type*} [Group G]

public theorem mem_centralizer_of_conj_eq {c x : G} (h : c * x * c⁻¹ = x) :
    c ∈ Subgroup.centralizer ({x} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)

end CFSG.Monster.GMS

namespace CFSG

public theorem sup_le_normalizer_of_commute {G : Type*} [Group G] {L M : Subgroup G}
    (h : ∀ u ∈ L, ∀ v ∈ M, u * v = v * u) : L ⊔ M ≤ Subgroup.normalizer (L : Set G) := by
  have hM : M ≤ Subgroup.centralizer (L : Set G) := fun v hv =>
    Subgroup.mem_centralizer_iff.2 fun u hu => h u hu v hv
  exact sup_le Subgroup.le_normalizer (hM.trans (Subgroup.centralizer_le_normalizer (L : Set G)))

end CFSG

namespace CFSG
variable {X : Type*} [Group X]

public theorem shift_le_normalizer_of_comm {A B : Subgroup X} (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    A ≤ Subgroup.normalizer (B : Set X) := fun a ha =>
  Subgroup.centralizer_le_normalizer _
    (Subgroup.mem_centralizer_iff.mpr fun b hb => (hc a ha b hb).symm)

end CFSG

namespace CFSG.CGT.Foote82.SetupLayerAux
variable {Γ : Type*} [Group Γ]

public theorem centralizer_subgroupOf_eq {G T : Subgroup Γ} (hTG : T ≤ G) :
    Subgroup.centralizer ((T.subgroupOf G : Subgroup ↥G) : Set ↥G) =
      (G ⊓ Subgroup.centralizer (T : Set Γ)).subgroupOf G := by
  ext x
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · intro h
    refine ⟨x.2, fun t ht => ?_⟩
    have := h ⟨t, hTG ht⟩ (Subgroup.mem_subgroupOf.mpr ht)
    exact congrArg Subtype.val this
  · rintro ⟨-, h⟩ t ht
    apply Subtype.ext
    exact h _ (Subgroup.mem_subgroupOf.mp ht)

end CFSG.CGT.Foote82.SetupLayerAux

namespace CFSG.Literature.GL52
variable {G : Type*} [Group G] (φ : G ≃* G)

public theorem map_centralizer_equiv (S : Set G) :
    (Subgroup.centralizer S).map φ.toMonoidHom = Subgroup.centralizer (φ '' S) := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    have := congrArg φ (h s hs)
    simpa using this
  · intro h s hs
    have := congrArg φ.symm (h (φ s) ⟨s, hs, rfl⟩)
    simpa using this

end CFSG.Literature.GL52

namespace CFSG.HardMathSupport.Timmesfeld.Balance.Alt
open Subgroup
variable {M : Type*} [Group M]

public theorem join_comm_aux {A B : Subgroup M} (h : A ≤ centralizer (B : Set M)) :
    ∀ (m : A) (n : B), Commute (A.subtype m) (B.subtype n) := fun m n =>
  (h m.2 n n.2).symm

end CFSG.HardMathSupport.Timmesfeld.Balance.Alt

namespace CFSG

public theorem inf_centralizer_self_eq {X : Type*} [Group X] (H : Subgroup X) :
    H ⊓ Subgroup.centralizer (H : Set X) = (Subgroup.center H).map H.subtype := by
  ext x
  constructor
  · rintro ⟨hxH, hc⟩
    refine ⟨⟨x, hxH⟩, Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hc (g : X) g.2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, Subgroup.mem_centralizer_iff.2 fun g hg => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨g, hg⟩)

end CFSG

namespace CFSG.GroupTheory.TwoWeights
variable {G : Type*} [Group G]

public theorem closure_comm {S : Set G} (hc : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s) :
    ∀ g ∈ Subgroup.closure S, ∀ h ∈ Subgroup.closure S, g * h = h * g := by
  intro g hg h hh
  have h1 : Subgroup.closure S ≤ Subgroup.centralizer S := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro t ht
    exact hc t ht s hs
  have h2 : Subgroup.closure S ≤ Subgroup.centralizer ({h} : Set G) := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact Subgroup.mem_centralizer_iff.1 (h1 hh) s hs
  exact Subgroup.mem_centralizer_singleton_iff.1 (h2 hg)

end CFSG.GroupTheory.TwoWeights

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem normalizer_le_normalizer_map_characteristic (L : Subgroup G) (K : Subgroup L)
    [hK : K.Characteristic] :
    normalizer (L : Set G) ≤ normalizer (K.map L.subtype : Set G) := by
  refine le_normalizer_iff.2 fun g hg x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨normalizerMonoidHom L ⟨g, hg⟩ y, ?_, normalizerMonoidHom_apply_apply_coe L ⟨g, hg⟩ y⟩
  rw [← characteristic_iff_map_eq.mp hK (normalizerMonoidHom L ⟨g, hg⟩)]
  exact mem_map_of_mem _ hy

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_commutes {H : Subgroup G} {b : G} (hb : ∀ h ∈ H, b * h = h * b) :
    b ∈ normalizer (H : Set G) :=
  Subgroup.centralizer_le_normalizer _ (mem_centralizer_iff.2 fun h hh => (hb h hh).symm)

end CFSG

namespace CFSG.EvenSporadicStandard.M12Std.Rbc
open Subgroup

public theorem map_centralizer_singleton_subtype {K : Type*} [Group K] {H : Subgroup K} {g : K}
    (hg : g ∈ H) :
    (centralizer ({(⟨g, hg⟩ : ↥H)} : Set ↥H)).map H.subtype =
      H ⊓ centralizer ({g} : Set K) := by
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact Subgroup.mem_inf.mpr ⟨y.2, by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hy)⟩
  · intro hx
    obtain ⟨hxH, hxg⟩ := Subgroup.mem_inf.mp hx
    rw [Subgroup.mem_map]
    refine ⟨⟨x, hxH⟩, ?_, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hxg)

end CFSG.EvenSporadicStandard.M12Std.Rbc

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem q_normalizes_of_comm {H N : Subgroup G} (h : ∀ g ∈ H, ∀ n ∈ N, g * n = n * g) :
    H ≤ Subgroup.normalizer (N : Set G) := fun g hg =>
  Subgroup.centralizer_le_normalizer _
    (Subgroup.mem_centralizer_iff.mpr fun n hn => (h g hg n hn).symm)

end CFSG

namespace CFSG

public theorem map_centralizer_set {G M : Type*} [Group G] [Group M] (e : G ≃* M) (S : Set G) :
    (Subgroup.centralizer S).map e.toMonoidHom = Subgroup.centralizer (e '' S) := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    have := congrArg e (h s hs)
    simpa using this
  · intro h s hs
    apply e.injective
    have := h (e s) ⟨s, hs, rfl⟩
    simpa using this

end CFSG

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] {ρ : G}

public theorem centralizer_le_normalizer_zpowers :
    centralizer ({ρ} : Set G) ≤ normalizer ((zpowers ρ : Subgroup G) : Set G) := by
  rw [← Subgroup.centralizer_closure ({ρ} : Set G), ← Subgroup.zpowers_eq_closure ρ]
  exact Subgroup.centralizer_le_normalizer _

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.FeitThompson
open Subgroup
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G]

public theorem mem_centralizer_sup {A B : Subgroup G} {z : G} (hA : z ∈ centralizer (A : Set G))
    (hB : z ∈ centralizer (B : Set G)) : z ∈ centralizer ((A ⊔ B : Subgroup G) : Set G) := by
  rw [show A ⊔ B = Subgroup.closure ((A : Set G) ∪ B) by rw [Subgroup.closure_union]; simp,
    Subgroup.centralizer_closure]
  refine Subgroup.mem_centralizer_iff.2 ?_
  rintro y (hy | hy)
  · exact Subgroup.mem_centralizer_iff.1 hA y hy
  · exact Subgroup.mem_centralizer_iff.1 hB y hy

end CFSG.FeitThompson

namespace CFSG

public theorem centralizer_inv_singleton {G : Type*} [Group G] (s : G) :
    Subgroup.centralizer ({s⁻¹} : Set G) = Subgroup.centralizer ({s} : Set G) := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact (Commute.inv_right_iff (a := x) (b := s))

end CFSG

namespace CFSG

public theorem conj_iota_eq {G : Type*} [Group G] {g c : G}
    (hc : c ∈ Subgroup.centralizer {g}) : c * g * c⁻¹ = g := by
  rw [Subgroup.mem_centralizer_singleton_iff.mp hc, mul_inv_cancel_right]

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem map_center (S : Subgroup G) :
    (center ↥S).map S.subtype = S ⊓ centralizer (S : Set G) := by
  ext a
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.2, fun b hb => congrArg Subtype.val ((Subgroup.mem_center_iff.1 hs) ⟨b, hb⟩)⟩
  · rintro ⟨ha, hc⟩
    refine ⟨⟨a, ha⟩, Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.1 hc g g.2

end CFSG

namespace CFSG.LocalAnalysis.ComponentInitial
universe u
open Subgroup

public theorem map_centralizer_singleton_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (u : G) :
    (centralizer ({u} : Set G)).map f = f.range ⊓ centralizer ({f u} : Set H) := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    exact (Subgroup.mem_centralizer_singleton_iff.1 hg).map f
  · rintro ⟨⟨g, rfl⟩, hy⟩
    refine ⟨g, Subgroup.mem_centralizer_singleton_iff.2 (hf ?_), rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_singleton_iff.1 hy

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG

open scoped commutatorElement in
open Subgroup in
public theorem fiCentralizer_map_mulEquiv {J J' : Type} [Group J] [Group J'] (e : J ≃* J')
    (X : Subgroup J) :
    centralizer ((X.map e.toMonoidHom : Subgroup J') : Set J') =
      (centralizer (X : Set J)).map e.toMonoidHom := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    show e.symm y ∈ centralizer (X : Set J)
    rw [mem_centralizer_iff]
    intro x hx
    have := mem_centralizer_iff.mp hy (e x) ⟨x, hx, rfl⟩
    apply e.injective
    simpa using this
  · rintro ⟨x, hx, rfl⟩
    rw [mem_centralizer_iff]
    rintro _ ⟨s, hs, rfl⟩
    have := mem_centralizer_iff.mp hx s hs
    show e s * e x = e x * e s
    rw [← map_mul, ← map_mul, this]

end CFSG

namespace CFSG

open scoped commutatorElement in
open Subgroup in
public theorem le_centralizer_singleton_of_mem {G : Type*} [Group G] {L : Subgroup G} {a : G}
    (ha : a ∈ centralizer (L : Set G)) : L ≤ centralizer ({a} : Set G) := by
  intro l hl
  rw [mem_centralizer_iff]
  rintro _ rfl
  exact ((mem_centralizer_iff.mp ha) l hl).symm

end CFSG

namespace CFSG

public theorem centralizer_characteristic {group : Type*} [Group group]
    (subgroup : Subgroup group) [subgroup.Characteristic] :
    (Subgroup.centralizer (subgroup : Set group)).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro automorphism
  have image_le := Subgroup.map_centralizer_le_centralizer_image (subgroup : Set group)
    automorphism.toMonoidHom
  have image_eq : automorphism.toMonoidHom '' (subgroup : Set group) = subgroup := by
    rw [← Subgroup.coe_map]
    exact congrArg (fun current : Subgroup group => (current : Set group))
      ((Subgroup.characteristic_iff_map_eq.mp (inferInstance : subgroup.Characteristic)) automorphism)
  rwa [image_eq] at image_le

end CFSG

namespace CFSG
open Subgroup
universe u
variable {G : Type u} [Group G]

public theorem center_map_subtype_eq_inf_centralizer (K : Subgroup G) :
    (center K).map K.subtype = K ⊓ centralizer (K : Set G) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp hz ⟨y, hy⟩)⟩
  · rintro ⟨hx, hc⟩
    exact ⟨⟨x, hx⟩, mem_center_iff.mpr fun y => Subtype.ext (mem_centralizer_iff.mp hc y y.2), rfl⟩

end CFSG

namespace CFSG
open Subgroup
variable {Γ : Type*} [Group Γ] {Hs : Subgroup Γ}

public theorem mem_centralizer_subgroupOf_iff_coe_mem {W : Subgroup Γ} (hWHs : W ≤ Hs) (g : ↥Hs) :
    g ∈ centralizer ((W.subgroupOf Hs : Subgroup ↥Hs) : Set ↥Hs) ↔
      (g : Γ) ∈ centralizer (W : Set Γ) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h w hw
    exact congrArg Subtype.val (h ⟨w, hWHs hw⟩ hw)
  · intro h w hw
    exact Subtype.ext (h (w : Γ) hw)

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem ggSix_centralizer_le_normalizer_zpowers (f : G) :
    centralizer ({f} : Set G) ≤ normalizer (zpowers f : Set G) := by
  rw [← centralizer_closure, ← zpowers_eq_closure]
  exact centralizer_le_normalizer _

end CFSG

namespace CFSG

public theorem centralizer_singleton_le_zpowers {Q : Type*} [Group Q] (x : Q) :
    Subgroup.centralizer ({x} : Set Q) ≤
      Subgroup.centralizer ((Subgroup.zpowers x : Subgroup Q) : Set Q) := by
  intro y hy
  rw [Subgroup.mem_centralizer_iff] at hy ⊢
  intro g hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have : x * y = y * x := hy x (Set.mem_singleton x)
  exact ((Commute.zpow_left (show Commute x y from this) k).eq)

end CFSG

namespace CFSG
variable {G : Type*} [Group G]

public theorem isMulCommutative_sup_of_elementwise_commute {A B : Subgroup G}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hA : IsMulCommutative ↥A) (hB : IsMulCommutative ↥B) :
    IsMulCommutative ↥(A ⊔ B) := by
  rw [Subgroup.sup_eq_closure]
  refine Subgroup.isMulCommutative_closure ?_
  intro x hx y hy _
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact congrArg Subtype.val (hA.is_comm.comm ⟨x, hxA⟩ ⟨y, hyA⟩)
  · exact h x hxA y hyB
  · exact (h y hyA x hxB).symm
  · exact congrArg Subtype.val (hB.is_comm.comm ⟨x, hxB⟩ ⟨y, hyB⟩)

end CFSG

namespace CFSG

public theorem zElement_mem_normalizer_zpowers_of_commute {G : Type*} [Group G] {g t : G} (h : Commute g t) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers t : Set G) := by
  refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact (Commute.zpow_left h.symm k).eq

end CFSG

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open scoped commutatorElement
variable {A : Type} [Group A]

public lemma closure_comm {S : Set A} (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, x * y = y * x := by
  have h1 : closure S ≤ centralizer S := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    exact hS y hy x hx
  intro x hx y hy
  have h2 : closure S ≤ centralizer ({x} : Set A) := by
    rw [Subgroup.closure_le]
    intro s hs
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (Subgroup.mem_centralizer_iff.mp (h1 hx) s hs).symm
  exact Subgroup.mem_centralizer_iff.mp (h2 hy) x (Set.mem_singleton x)

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.Quasithin.Fan86
variable {G : Type*} [Group G]

public theorem closure_le_centralizer {S : Set G} {z : G} (h : ∀ s ∈ S, s * z = z * s) :
    Subgroup.closure S ≤ Subgroup.centralizer ({z} : Set G) := by
  rw [Subgroup.closure_le]
  intro s hs
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  rw [hw]
  exact (h s hs).symm

end CFSG.Quasithin.Fan86

namespace CFSG.Goldschmidt75
open Subgroup
variable {G : Type*} [Group G]

public theorem centralizer_le_normalizer_of_le {S S₀ : Subgroup G} (h : S₀ ≤ S) :
    centralizer (S : Set G) ≤ normalizer (S₀ : Set G) :=
  (Subgroup.centralizer_le h).trans (Subgroup.centralizer_le_normalizer (S₀ : Set G))

end CFSG.Goldschmidt75

namespace CFSG

public theorem le_centralizer_comm {M : Type*} [Group M] {Y T' : Subgroup M}
    (h : T' ≤ Subgroup.centralizer (Y : Set M)) : Y ≤ Subgroup.centralizer (T' : Set M) :=
  fun y hy _ ht => (Subgroup.mem_centralizer_iff.mp (h ht) y hy).symm

end CFSG

namespace CFSG.Walter.J1Props
variable {L : Type*} [Group L]

public theorem mem_centralizer_zpowers_iff {y g : L} :
    g ∈ Subgroup.centralizer ((Subgroup.zpowers y : Subgroup L) : Set L) ↔ g * y = y * g := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]

end CFSG.Walter.J1Props
