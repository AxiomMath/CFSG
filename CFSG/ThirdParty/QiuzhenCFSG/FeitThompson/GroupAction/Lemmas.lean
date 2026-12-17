module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Defs

public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Basic

import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Commutator.Core
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace CFSG
end CFSG
open CFSG

open scoped commutatorElement

public theorem CFSG.semidirect_comm_inl_inv_inr {G A : Type*} [Group G] [Group A] (φ : A →* MulAut G)
    (a : A) (g : G) :
    ⁅(((SemidirectProduct.inl (φ := φ) g : G ⋊[φ] A))⁻¹), (SemidirectProduct.inr (φ := φ) a)⁆ =
      SemidirectProduct.inl (φ := φ) (g⁻¹ * ((φ a) g)) := by
  let inl : G →* G ⋊[φ] A := SemidirectProduct.inl (φ := φ)
  let inr : A →* G ⋊[φ] A := SemidirectProduct.inr (φ := φ)
  have hconj : (inr a : G ⋊[φ] A) * (inl g : G ⋊[φ] A) * (inr a : G ⋊[φ] A)⁻¹ = inl ((φ a) g) := by
    simpa [inl, inr] using (SemidirectProduct.inl_aut (φ := φ) a g).symm
  calc
    ⁅(((inl g : G ⋊[φ] A))⁻¹), (inr a)⁆
        =
        ((inl g : G ⋊[φ] A)⁻¹) * (inr a : G ⋊[φ] A) * ((inl g : G ⋊[φ] A)⁻¹)⁻¹ *
            (inr a : G ⋊[φ] A)⁻¹ := by
          rw [commutatorElement_def]
    _ = ((inl g : G ⋊[φ] A)⁻¹) * ((inr a : G ⋊[φ] A) * (inl g : G ⋊[φ] A) * (inr a : G ⋊[φ] A)⁻¹) := by
          simp [mul_assoc]
    _ = ((inl g : G ⋊[φ] A)⁻¹) * inl ((φ a) g) := by
          simp [hconj]
    _ = inl (g⁻¹ * ((φ a) g)) := by
          simp [inl]

/-!
Small semidirect-product bridges used to translate `fixedPointSubgroup`/`commutatorAction`
statements into subgroup commutators in `G ⋊ A`.
-/

namespace CFSG.Semidirect

open scoped Pointwise

variable {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]

local notation "φ₀" => (MulDistribMulAction.toMulAut A G)
local notation "SD" => (G ⋊[φ₀] A)
local notation "inl" => (SemidirectProduct.inl (φ := φ₀) : G →* SD)
local notation "inr" => (SemidirectProduct.inr (φ := φ₀) : A →* SD)


end CFSG.Semidirect

public theorem CFSG.commutatorAction_eq_closure {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G] :
    commutatorAction (A := A) (G := G) =
      Subgroup.closure {x : G | ∃ a : A, ∃ g : G, x = g⁻¹ * (a • g)} := by
  ext x
  simp [commutatorAction, commutatorSubgroup]


public theorem CFSG.commutatorAction₂_le_commutatorAction
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G] :
    commutatorAction₂ (A := A) (G := G) ≤ commutatorAction (A := A) (G := G) := by
  change commutatorSubgroup (A := A) (G := G) (H := commutatorAction (A := A) (G := G)) ≤
      commutatorAction (A := A) (G := G)
  refine (Subgroup.closure_le (K := commutatorAction (A := A) (G := G))).2 ?_
  intro x hx
  rcases hx with ⟨a, g, _hg, rfl⟩
  rw [commutatorAction_eq_closure (G := G) (A := A)]
  exact Subgroup.subset_closure ⟨a, g, rfl⟩


public theorem CFSG.fixedPointSubgroup_map_subtype_eq_inf
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    (H : Subgroup G) [IsInvariant A G H] :
    (fixedPointSubgroup A H).map H.subtype = H ⊓ fixedPointSubgroup A G := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · exact y.property
    · change (y : G) ∈ fixedPointSubgroup A G
      have hy' : ∀ a : A, a • (y : G) = (y : G) := by
        intro a
        exact congrArg Subtype.val (by simpa [fixedPointSubgroup] using (show a • y = y from by simpa [fixedPointSubgroup] using hy a))
      simpa [fixedPointSubgroup] using hy'
  · rintro ⟨hxH, hxFix⟩
    have hxFix' : ∀ a : A, a • x = x := by
      simpa [fixedPointSubgroup] using hxFix
    refine ⟨⟨x, hxH⟩, ?_, rfl⟩
    change ∀ a : A, a • ((⟨x, hxH⟩ : H) : H) = ⟨x, hxH⟩
    intro a
    ext
    exact hxFix' a


set_option backward.isDefEq.respectTransparency false in
public theorem CFSG.commutatorAction_normal_and_invariant {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] :
    (commutatorAction (A := A) (G := G)).Normal ∧
      IsInvariant A G (commutatorAction (A := A) (G := G)) := by
  let N : Subgroup G := commutatorAction (A := A) (G := G)
  let φ : A →* MulAut G := MulDistribMulAction.toMulAut A G
  let SD := G ⋊[φ] A
  let : Group SD := by
    infer_instance
  let inl : G →* SD := SemidirectProduct.inl (φ := φ)
  let inr : A →* SD := SemidirectProduct.inr (φ := φ)
  let HG : Subgroup SD := (⊤ : Subgroup G).map inl
  let HA : Subgroup SD := (⊤ : Subgroup A).map inr
  let C : Subgroup SD := ⁅HG, HA⁆

  have hinl_inj : Function.Injective (inl : G → SD) := by
    simpa [inl] using
      (SemidirectProduct.inl_injective (φ := φ) :
        Function.Injective (SemidirectProduct.inl (φ := φ) : G → SD))

  have comm_inl_inr (a : A) (g : G) :
      ⁅((inl g : SD)⁻¹), (inr a)⁆ = inl (g⁻¹ * (a • g)) := by
    simpa [SD, inl, inr, φ] using
      (semidirect_comm_inl_inv_inr (φ := φ) a g)

  have hN_def :
      N = Subgroup.closure {x : G | ∃ a : A, ∃ g : G, x = g⁻¹ * (a • g)} := by
    simpa [N] using (commutatorAction_eq_closure (G := G) (A := A))

  have hmap : N.map inl = C := by
    let S : Set G := {x : G | ∃ a : A, ∃ g : G, x = g⁻¹ * (a • g)}
    have hN' : N = Subgroup.closure S := by
      simpa [S] using hN_def
    have hmap_closure : N.map inl = Subgroup.closure (inl '' S) := by
      simpa [hN'] using (MonoidHom.map_closure inl S)
    rw [hmap_closure]
    refine le_antisymm ?_ ?_
    · refine (Subgroup.closure_le (K := C) (k := inl '' S)).2 ?_
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases hy with ⟨a, g, rfl⟩
      have hg : (inl g : SD) ∈ HG := Subgroup.mem_map_of_mem inl (by simp)
      have hg' : ((inl g : SD)⁻¹) ∈ HG := HG.inv_mem hg
      have ha : inr a ∈ HA := Subgroup.mem_map_of_mem inr (by simp)
      have hcomm : ⁅((inl g : SD)⁻¹), inr a⁆ ∈ C := Subgroup.commutator_mem_commutator hg' ha
      simpa [comm_inl_inr (a := a) (g := g)] using hcomm
    · refine (Subgroup.commutator_le).2 ?_
      intro x hx y hy
      rcases (Subgroup.mem_map).1 hx with ⟨g, _hg, rfl⟩
      rcases (Subgroup.mem_map).1 hy with ⟨a, _ha, rfl⟩
      have : inl (g * (a • g)⁻¹) ∈ Subgroup.closure (inl '' S) := by
        refine Subgroup.subset_closure ?_
        refine ⟨g * (a • g)⁻¹, ?_, rfl⟩
        refine ⟨a, g⁻¹, ?_⟩
        simp
      have hcomm' : ⁅inl g, inr a⁆ = inl (g * (a • g)⁻¹) := by
        simpa [inv_inv] using (comm_inl_inr (a := a) (g := g⁻¹))
      simpa [hcomm'] using this

  have pullback_mem_N_of_inl_mem_C {y : G} (hy : inl y ∈ C) : y ∈ N := by
    have : inl y ∈ N.map inl := by simpa [hmap] using hy
    rcases (Subgroup.mem_map).1 this with ⟨m, hm, hmEq⟩
    have : m = y := hinl_inj (by simpa [inl] using hmEq)
    simpa [this] using hm

  have hC_normal : ((C).subgroupOf (HG ⊔ HA)).Normal := commutator_normal_in_sup HG HA
  have hC_le : C ≤ HG ⊔ HA := commutator_le_sup HG HA

  have hconj : ∀ c s : SD, c ∈ C → s ∈ HG ⊔ HA → s * c * s⁻¹ ∈ C := by
    exact (Subgroup.normal_subgroupOf_iff (H := C) (K := HG ⊔ HA) hC_le).1 hC_normal

  have conj_mem_N {g n : G} (hn : n ∈ N) : g * n * g⁻¹ ∈ N := by
    have hnC : (inl n : SD) ∈ C := by
      have : (inl n : SD) ∈ N.map inl := Subgroup.mem_map_of_mem inl hn
      simpa [hmap] using this
    have hgSup : (inl g : SD) ∈ HG ⊔ HA := by
      have : (inl g : SD) ∈ HG := Subgroup.mem_map_of_mem inl (by simp)
      exact (le_sup_left : HG ≤ HG ⊔ HA) this
    have h_conj : (inl g : SD) * (inl n : SD) * (inl g : SD)⁻¹ ∈ C :=
      hconj (c := inl n) (s := inl g) hnC hgSup
    have h_in_C : (inl (g * n * g⁻¹) : SD) ∈ C := by
      simpa [inl, mul_assoc] using h_conj
    exact pullback_mem_N_of_inl_mem_C h_in_C

  have smul_mem_N (a : A) {g : G} (hg : g ∈ N) : a • g ∈ N := by
    have hgC : (inl g : SD) ∈ C := by
      have : (inl g : SD) ∈ N.map inl := Subgroup.mem_map_of_mem inl hg
      simpa [hmap] using this
    have haSup : (inr a : SD) ∈ HG ⊔ HA := by
      have : (inr a : SD) ∈ HA := Subgroup.mem_map_of_mem inr (by simp)
      exact (le_sup_right : HA ≤ HG ⊔ HA) this
    have h_conj : (inr a : SD) * (inl g : SD) * (inr a : SD)⁻¹ ∈ C :=
      hconj (c := inl g) (s := inr a) hgC haSup
    have h_in_C : (inl (a • g) : SD) ∈ C := by
      have hconj_eq : (inr a : SD) * (inl g : SD) * (inr a : SD)⁻¹ = inl (a • g) := by
        simpa [inl, inr, φ] using (SemidirectProduct.inl_aut (φ := φ) a g).symm
      simpa [hconj_eq] using h_conj
    exact pullback_mem_N_of_inl_mem_C h_in_C

  refine ⟨?_, ?_⟩
  · refine ⟨?_⟩
    intro n hn g
    simpa [N] using conj_mem_N (g := g) (n := n) hn
  · constructor
    intro a g
    constructor
    · intro hg
      simpa [N] using smul_mem_N (a := a) (g := g) hg
    · intro hg
      have : a⁻¹ • (a • g) ∈ N := smul_mem_N (a := a⁻¹) (g := a • g) hg
      simpa [smul_smul] using this


public theorem CFSG.commutatorAction_normal
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G] :
    (commutatorAction (A := A) (G := G)).Normal :=
  (commutatorAction_normal_and_invariant (G := G) (A := A)).1

public theorem CFSG.commutatorAction_isInvariant
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G] :
    IsInvariant A G (commutatorAction (A := A) (G := G)) :=
  (commutatorAction_normal_and_invariant (G := G) (A := A)).2


public theorem CFSG.commutatorAction_map_subtype_eq_commutatorAction₂
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G] :
    let H : Subgroup G := commutatorAction (A := A) (G := G)
    letI : IsInvariant A G H := (commutatorAction_normal_and_invariant (G := G) (A := A)).2
    (commutatorAction (A := A) (G := H)).map H.subtype = commutatorAction₂ (A := A) (G := G) := by
  classical
  let H : Subgroup G := commutatorAction (A := A) (G := G)
  let : IsInvariant A G H := (commutatorAction_normal_and_invariant (G := G) (A := A)).2
  let SH : Set H := {x : H | ∃ a : A, ∃ h : H, x = h⁻¹ * (a • h)}
  let SG : Set G := {x : G | ∃ a : A, ∃ g : G, g ∈ H ∧ x = g⁻¹ * (a • g)}
  have himage : H.subtype '' SH = SG := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨a, h, rfl⟩
      exact ⟨a, (h : G), h.property, by rfl⟩
    · rintro ⟨a, g, hg, rfl⟩
      refine ⟨((⟨g, hg⟩ : H)⁻¹ * (a • (⟨g, hg⟩ : H))), ?_, ?_⟩
      · exact ⟨a, ⟨g, hg⟩, rfl⟩
      · rfl
  calc
    (commutatorAction (A := A) (G := H)).map H.subtype
        = (Subgroup.closure SH).map H.subtype := by
            simpa [SH] using (congrArg (fun K : Subgroup H => K.map H.subtype)
              (commutatorAction_eq_closure (G := H) (A := A)))
    _ = Subgroup.closure (H.subtype '' SH) := by
          simpa using (MonoidHom.map_closure (f := H.subtype) SH)
    _ = Subgroup.closure SG := by
          simpa using congrArg Subgroup.closure himage
    _ = commutatorAction₂ (A := A) (G := G) := by
          simp [commutatorAction₂, commutatorSubgroup, SG, H]


section subgroupOf

variable {G : Type*} [Group G]

public lemma CFSG.subgroupOf_map_subtype_eq {K : Subgroup G} (H : Subgroup K) :
    (H.map K.subtype).subgroupOf K = H := by
  ext x; simp [Subgroup.mem_subgroupOf]

end subgroupOf

section card

variable {G : Type*} [Group G]

end card

section PGroupAction

variable {A G : Type*} [Group A] [Group G] [Finite G] [MulDistribMulAction A G]

/-- If a `p`-group `A` acts on a cyclic group `G` of order `p`, then the action is trivial. -/
public theorem CFSG.actsTrivially_of_isPGroup_on_cyclic_prime_order
    {p : ℕ} (hp : Nat.Prime p) (hA : IsPGroup p A) (hG_cyclic : IsCyclic G)
    (hG_card : Nat.card G = p) :
    ActsTrivially (A := A) (G := G) := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic G := hG_cyclic
  let φ : A →* MulAut G := MulDistribMulAction.toMulAut A G
  have hA_top : IsPGroup p (⊤ : Subgroup A) := by
    simpa using hA.to_subgroup (⊤ : Subgroup A)
  have hφrange_p : IsPGroup p φ.range := by
    rw [MonoidHom.range_eq_map]
    exact IsPGroup.map (p := p) (H := (⊤ : Subgroup A)) hA_top φ
  have hmulAut_card : Nat.card (MulAut G) = p - 1 := by
    rw [IsCyclic.card_mulAut, hG_card, Nat.totient_prime hp]
  have hp_not_dvd_mulAut : ¬ p ∣ Nat.card (MulAut G) := by
    intro hp_dvd
    have hdiv_one : p ∣ 1 := by
      have hdiv_sub : p ∣ p - (p - 1) := Nat.dvd_sub (dvd_refl p) (hmulAut_card ▸ hp_dvd)
      have hsub : p - (p - 1) = 1 := by
        have hp_eq : p = (p - 1) + 1 := by
          simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hp.pos).symm
        rw [hp_eq]
        exact Nat.add_sub_cancel_left (p - 1) 1
      rw [hsub] at hdiv_sub
      exact hdiv_sub
    exact hp.not_dvd_one hdiv_one
  have hp_not_dvd_range : ¬ p ∣ Nat.card φ.range := by
    intro hp_dvd
    exact hp_not_dvd_mulAut (hp_dvd.trans (Subgroup.card_subgroup_dvd_card φ.range))
  have hφrange_card_one : Nat.card φ.range = 1 :=
    (hφrange_p.card_eq_or_dvd).resolve_right hp_not_dvd_range
  have hφrange_bot : φ.range = ⊥ := (Subgroup.card_eq_one (H := φ.range)).1 hφrange_card_one
  intro a g
  have ha_range : φ a ∈ φ.range := ⟨a, rfl⟩
  have ha_bot : φ a ∈ (⊥ : Subgroup (MulAut G)) := by simpa [hφrange_bot] using ha_range
  have ha_one : φ a = 1 := by simpa using ha_bot
  simpa [φ, MulDistribMulAction.toMulAut_apply] using congrArg (fun f : MulAut G => f g) ha_one

end PGroupAction

namespace CFSG.RankThree.PartOne.FIS.PermFacts
open Equiv
open Equiv.Perm

public theorem _root_.CFSG.isSwap_conj' {α : Type*} [DecidableEq α] {s : Perm α} (hs : s.IsSwap) (g : Perm α) :
    (g * s * g⁻¹).IsSwap := by
  obtain ⟨x, y, hxy, rfl⟩ := hs
  exact ⟨g x, g y, g.injective.ne hxy, (swap_apply_apply g x y).symm⟩

end CFSG.RankThree.PartOne.FIS.PermFacts

namespace CFSG

public theorem exists_mem_center_orderOf_two {K : Type*} [Group K] [Finite K] [Nontrivial K]
    (hK : IsPGroup 2 K) : ∃ z ∈ Subgroup.center K, orderOf z = 2 := by
  have hc : Nontrivial (Subgroup.center K) := hK.center_nontrivial
  have hcp : IsPGroup 2 (Subgroup.center K) := hK.to_subgroup _
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hcp
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hn
    exact not_subsingleton (Subgroup.center K) hn.1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center K) 2
    (by rw [hn]; exact dvd_pow_self 2 hn0)
  exact ⟨(x : K), x.2, by rw [Subgroup.orderOf_coe, hx]⟩

end CFSG

namespace CFSG.Quasithin.H13.L619
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.H13.L619

namespace CFSG.EvenSporadicStandard.ThStd.SylowEnd
open Subgroup
variable {G : Type*} [Group G]

end CFSG.EvenSporadicStandard.ThStd.SylowEnd

namespace CFSG.CGT.Foote82
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.mem_normalizer_centralizer_of_mem_normalizer_set {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    g ∈ Subgroup.normalizer (Subgroup.centralizer (K : Set G) : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (K : Set G), ∀ c ∈ Subgroup.centralizer (K : Set G),
      g * c * g⁻¹ ∈ Subgroup.centralizer (K : Set G) := by
    intro g hg c hc
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro k hk
    have hk' : g⁻¹ * k * g ∈ K := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) k).1 hk
      simpa using this
    have h1 := hc _ hk'
    calc k * (g * c * g⁻¹) = g * ((g⁻¹ * k * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * k * g)) * g⁻¹ := by rw [h1]
      _ = g * c * g⁻¹ * k := by group
  rw [Subgroup.mem_normalizer_iff]
  intro c
  exact ⟨key g hg c, fun h => by simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ h⟩

end CFSG.CGT.Foote82

namespace CFSG

public theorem sq_of_card_two {X : Type} [Group X] {S : Subgroup X} (hS : Nat.card S = 2)
    {a : X} (ha : a ∈ S) : a * a = 1 := by
  have hdvd : orderOf a ∣ 2 := hS ▸ Subgroup.orderOf_dvd_natCard S ha
  rw [← pow_two]; exact orderOf_dvd_iff_pow_eq_one.mp hdvd

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

end CFSG

namespace CFSG.Quasithin.RonanD33
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isPGroup_iff_forall_mem {p : ℕ} {Y : Subgroup G} :
    IsPGroup p ↥Y ↔ ∀ y ∈ Y, ∃ k : ℕ, y ^ p ^ k = 1 := by
  constructor
  · intro h y hy
    obtain ⟨k, hk⟩ := h ⟨y, hy⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  · rintro h ⟨y, hy⟩
    obtain ⟨k, hk⟩ := h y hy
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

end CFSG.Quasithin.RonanD33

namespace CFSG.GH72
open MulAction

public theorem ncard_modEq_ncard_inter_fixedPoints {P X : Type*} [Group P] [MulAction P X] {p : ℕ}
    [Fact p.Prime] (hP : IsPGroup p P) {O : Set X} (hOf : O.Finite)
    (hO : ∀ g : P, ∀ x ∈ O, g • x ∈ O) : O.ncard ≡ (O ∩ fixedPoints P X).ncard [MOD p] := by
  let T : SubMulAction P X := ⟨O, fun {g x} hx => hO g x hx⟩
  have : Finite T := hOf.to_subtype
  have h := hP.card_modEq_card_fixedPoints T
  have e1 : Nat.card T = O.ncard := rfl
  have e2 : Nat.card (fixedPoints P T) = (O ∩ fixedPoints P X).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, fun g => congrArg Subtype.val (x.2 g)⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun g => Subtype.ext (x.2.2 g)⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [e1, e2] at h
  exact h

end CFSG.GH72

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.OddStandard.SmallF3.Omega.sec5b517_centralizer_singleton_conj (u g : G) :
    (centralizer ({u} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom =
      centralizer ({g⁻¹ * u * g} : Set G) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    calc g⁻¹ * y * g * (g⁻¹ * u * g) = g⁻¹ * (y * u) * g := by group
      _ = g⁻¹ * (u * y) * g := by rw [hy]
      _ = g⁻¹ * u * g * (g⁻¹ * y * g) := by group
  · intro hx
    refine ⟨g * x * g⁻¹, ?_, ?_⟩
    · calc g * x * g⁻¹ * u = g * (x * (g⁻¹ * u * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * u * g) * x) * g⁻¹ := by rw [hx]
        _ = u * (g * x * g⁻¹) := by group
    · group

end CFSG.GF2Type.CenterFour

namespace CFSG.BenderSuzuki.PFchapter2

public theorem chapter2_claim17_mem_normalizer_centralizer_of_mem_normalizer
    {G : Type*} [Group G] (A : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.normalizer (A : Set G)) :
    g ∈ Subgroup.normalizer (Subgroup.centralizer (A : Set G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro x
  constructor
  · intro hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro a ha
    have ha_back : g⁻¹ * a * g ∈ A := by
      apply (hg (g⁻¹ * a * g)).mpr
      simpa [mul_assoc] using ha
    calc
      a * (g * x * g⁻¹) = g * ((g⁻¹ * a * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * a * g)) * g⁻¹ := by rw [hx _ ha_back]
      _ = (g * x * g⁻¹) * a := by group
  · intro hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro a ha
    have hga : g * a * g⁻¹ ∈ A := (hg a).mp ha
    have hcomm := hx (g * a * g⁻¹) hga
    have h := congrArg (fun z : G => g⁻¹ * z * g) hcomm
    simpa [mul_assoc] using h

end CFSG.BenderSuzuki.PFchapter2

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {t : G}

omit [Finite G] in
public lemma _root_.CFSG.conj_conj_eq_of_mul_self {t : G} (ht2 : t * t = 1) (x : G) :
    t * (t * x * t⁻¹) * t⁻¹ = x := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht2
  rw [htinv]
  calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
    _ = x := by rw [ht2]; group

end CFSG.OddStandard.HigherRank.YamadaG23

section

public theorem CFSG.inf_eq_bot_of_isPGroup_and_coprime_card
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H K : Subgroup G} (hHp : IsPGroup p H) (hKcop : Nat.Coprime p (Nat.card K)) :
    H ⊓ K = ⊥ := by
  have hHKsub_p : IsPGroup p ↥((H ⊓ K).subgroupOf H) :=
    IsPGroup.to_subgroup (H := (H ⊓ K).subgroupOf H) hHp
  have hHKp : IsPGroup p ↥(H ⊓ K) := by
    exact hHKsub_p.of_equiv
      (Subgroup.subgroupOfEquivOfLe (H := H ⊓ K) (K := H) inf_le_left)
  have hHKcard_dvd : Nat.card ↥(H ⊓ K) ∣ Nat.card K := by
    have hsub_dvd : Nat.card ↥((H ⊓ K).subgroupOf K) ∣ Nat.card K :=
      Subgroup.card_subgroup_dvd_card ((H ⊓ K).subgroupOf K)
    have hcard_eq : Nat.card ↥((H ⊓ K).subgroupOf K) = Nat.card ↥(H ⊓ K) := by
      exact Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (H := H ⊓ K) (K := K) inf_le_right).toEquiv
    rwa [hcard_eq] at hsub_dvd
  have hHKcop : Nat.Coprime p (Nat.card ↥(H ⊓ K)) :=
    Nat.Coprime.of_dvd_right hHKcard_dvd hKcop
  have hcard_one : Nat.card ↥(H ⊓ K) = 1 := by
    rcases hHKp.card_eq_or_dvd with h1 | hpdiv
    · exact h1
    · exfalso
      exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).1 hHKcop) hpdiv
  exact Subgroup.card_eq_one.mp hcard_one

end

namespace CFSG.RankThree.PartTwo.Sec3.Sims321
open CFSG
open CFSG.RankThree.PartTwo
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.rct_pow_mul_mem {K : Subgroup G} {d : G}
    (hd : d ∈ Subgroup.normalizer (K : Set G)) {k : G} (hk : k ∈ K) (m : ℕ) :
    ∃ k' ∈ K, (d * k) ^ m = d ^ m * k' := by
  induction m with
  | zero => exact ⟨1, K.one_mem, by simp⟩
  | succ m ih =>
    obtain ⟨k', hk', he⟩ := ih
    refine ⟨d⁻¹ * k' * d * k, K.mul_mem ?_ hk, ?_⟩
    · have := (Subgroup.mem_normalizer_iff.mp (inv_mem hd) k').mp hk'
      simpa using this
    · rw [pow_succ, he, pow_succ]
      group

end CFSG.RankThree.PartTwo.Sec3.Sims321

namespace CFSG.GH74.GLS.Stage4.Q9
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_centralizer_of_conj_eq' {z g : G} (h : g * z * g⁻¹ = z) :
    g ∈ Subgroup.centralizer {z} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc g * z = g * z * g⁻¹ * g := by group
    _ = z * g := by rw [h]

end CFSG.GH74.GLS.Stage4.Q9

namespace CFSG.GH74.Uniqueness.SU.K.KI8
open Subgroup
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3T.MFS.isPGroup_two_le_of_odd_index {N : Subgroup H} [N.Normal] (hN : Odd N.index)
    {P : Subgroup H} (hP : IsPGroup 2 P) : P ≤ N := by
  intro x hx
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  have h1 : (QuotientGroup.mk' N x) ^ 2 ^ k = 1 := by
    rw [← map_pow]
    have : x ^ 2 ^ k = 1 := congrArg Subtype.val hk
    rw [this, map_one]
  have h2 : orderOf (QuotientGroup.mk' N x) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one h1
  have h3 : orderOf (QuotientGroup.mk' N x) ∣ N.index := by
    have := orderOf_dvd_natCard (QuotientGroup.mk' N x)
    rwa [← Subgroup.index] at this
  have h4 : Nat.Coprime (orderOf (QuotientGroup.mk' N x)) (2 ^ k) := by
    have : Nat.Coprime (orderOf (QuotientGroup.mk' N x)) 2 :=
      Nat.Coprime.coprime_dvd_left h3 (Nat.coprime_two_right.mpr hN)
    exact Nat.Coprime.pow_right k this
  have h5 : orderOf (QuotientGroup.mk' N x) = 1 := Nat.Coprime.eq_one_of_dvd h4 h2
  have h6 : QuotientGroup.mk' N x = 1 := orderOf_eq_one_iff.mp h5
  exact (QuotientGroup.eq_one_iff x).mp h6

end CFSG.GH74.Uniqueness.SU.K.KI8

namespace CFSG.Quasithin.Kleidman.F53Hss36
open Equiv
open scoped Pointwise

public theorem _root_.CFSG.Quasithin.F53.Stellmacher.S35.Fin.sign_conj_inv (g y : Perm (Fin 5)) : Perm.sign (g⁻¹ * y * g) = Perm.sign y := by
  rw [map_mul, map_mul, map_inv]
  exact (mul_comm _ _).trans (mul_inv_cancel_left _ _)

end CFSG.Quasithin.Kleidman.F53Hss36

namespace CFSG.Sporadic.SmallOddCore

public theorem isPGroup_two_of_card {M : Type*} [Group M] {K : Subgroup M} {k : ℕ}
    (hK : Nat.card K = 2 ^ k) : IsPGroup 2 K :=
  IsPGroup.of_card hK

end CFSG.Sporadic.SmallOddCore

namespace CFSG.KD.G2Three.Sec1.T5Glue

public theorem _root_.CFSG.OddStandard.AltStdSmall4.xor_lt_eight {a b : ℕ} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 := by
  interval_cases a <;> interval_cases b <;> decide

end CFSG.KD.G2Three.Sec1.T5Glue

namespace CFSG
variable {G : Type} [Group G] [Finite G]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec16.Kcd166

public lemma _root_.CFSG.OddStandard.SmallF3.Omega.sec11_conj_mem_zpowers {G : Type} [Group G] {s t y : G}
    (h : s * t = t * s) (hy : y ∈ Subgroup.zpowers t) :
    s * y * s⁻¹ ∈ Subgroup.zpowers t := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hst : s * t * s⁻¹ = t := by rw [h]; group
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  rw [show s * t ^ k * s⁻¹ = (s * t * s⁻¹) ^ k by
        simp, hst]

end CFSG.RankThree.PartTwo.Sec16.Kcd166

namespace CFSG.HardMathSupport.GuralnickMalle
open Module
variable {K : Type} [Field K]

end CFSG.HardMathSupport.GuralnickMalle

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem p65r3_coprime_two_mul {f : ℕ} (hf : f.Prime) (hf2 : f ≠ 2) (hfp : f ≠ p)
    (hp : p.Prime) {E : Subgroup G} (hE : IsPGroup f E) : Nat.Coprime (Nat.card E) (2 * p) := by
  have : Fact f.Prime := ⟨hf⟩
  obtain ⟨k, hk⟩ := hE.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_left k (Nat.Coprime.mul_right
    ((Nat.coprime_primes hf Nat.prime_two).2 hf2) ((Nat.coprime_primes hf hp).2 hfp))

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

namespace CFSG.Quasithin.B45Sp4
open scoped Matrix
variable {ι : Type} {F : Type} [Field F] [CharP F 2] [Fintype ι] [Finite F] {a : ℕ}

omit [Fintype ι] [Finite F] in
public theorem add_frob_ne_zero {θ : F} (hθ : θ ^ 2 ^ a ≠ θ) : θ + θ ^ 2 ^ a ≠ 0 := by
  intro h
  apply hθ
  have := eq_neg_of_add_eq_zero_right h
  rw [this, CharTwo.neg_eq]

end CFSG.Quasithin.B45Sp4

namespace CFSG.ComponentClassification.GrSLit
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

end CFSG.ComponentClassification.GrSLit

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.GF2Type.CenterFour
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
public theorem _root_.CFSG.SeitzReduction.SymplecticPilot.mul_self_inv_conj_eq_one {z : G} (hz : z * z = 1) (g : G) :
    (g⁻¹ * z * g) * (g⁻¹ * z * g) = 1 := by
  rw [show g⁻¹ * z * g * (g⁻¹ * z * g) = g⁻¹ * (z * z) * g by group, hz]
  group

end CFSG.GF2Type.CenterFour

namespace CFSG.ABGTheoremB.V56
open scoped Pointwise
variable {G : Type*} [Group G]

end CFSG.ABGTheoremB.V56

namespace CFSG.GH74.GLS.Balance
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
public theorem _root_.CFSG.r889_isPGroup_sup {P S : Subgroup G} (hP : IsPGroup p ↥P) (hS : IsPGroup p ↥S)
    (h : P ≤ normalizer (S : Set G)) : IsPGroup p ↥(P ⊔ S) := by
  set M : Subgroup G := P ⊔ S with hM
  have hPM : P ≤ M := le_sup_left
  have hSM : S ≤ M := le_sup_right
  have hMn : M ≤ normalizer (S : Set G) := sup_le h Subgroup.le_normalizer
  have : (S.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hSM).2 hMn
  have hP' : IsPGroup p ↥(P.subgroupOf M) := hP.comap_of_injective M.subtype M.subtype_injective
  have hS' : IsPGroup p ↥(S.subgroupOf M) := hS.comap_of_injective M.subtype M.subtype_injective
  have hsup : IsPGroup p ↥(P.subgroupOf M ⊔ S.subgroupOf M) := hP'.to_sup_of_normal_right hS'
  have htop : P.subgroupOf M ⊔ S.subgroupOf M = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hPM hSM, ← hM, Subgroup.subgroupOf_self]
  rw [htop] at hsup
  exact hsup.of_surjective (Subgroup.topEquiv (G := ↥M)).toMonoidHom
    (Subgroup.topEquiv (G := ↥M)).surjective

end CFSG.GH74.GLS.Balance

namespace CFSG.GF2Type.Smith1979.IdxFour

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.CSide.dictFix_card_comap_of_surjective {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H)
    (hf : Function.Surjective f) (N : Subgroup H) :
    Nat.card (N.comap f) = Nat.card f.ker * Nat.card N := by
  have h1 := Subgroup.card_mul_index (N.comap f)
  rw [Subgroup.index_comap_of_surjective _ hf] at h1
  have h2 := Subgroup.card_ker_mul_card_range f
  rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top] at h2
  have h3 := Subgroup.card_mul_index N
  have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h1, ← h2, ← h3]
  ring

end CFSG.GF2Type.Smith1979.IdxFour

namespace CFSG
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem involution_mem_normal_of_odd_index (L : Subgroup G) [L.Normal]
    (hindex : Odd L.index) (x : G) (hx : orderOf x = 2) : x ∈ L := by
  let q := QuotientGroup.mk' L
  have hodd : Odd (Nat.card (G ⧸ L)) := by
    rw [← L.index_eq_card]
    exact hindex
  have hdiv : orderOf (q x) ∣ 2 := hx ▸ orderOf_map_dvd q x
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with hone | htwo
  · exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hone)
  · exact (hodd.not_two_dvd_nat (htwo ▸ orderOf_dvd_natCard (q x))).elim

end CFSG

namespace CFSG.StandardType

public theorem mem_closure_pair_zpow_mul {G : Type*} [Group G] {u v : G} (hcomm : Commute u v)
    {g : G} (hg : g ∈ Subgroup.closure ({u, v} : Set G)) :
    ∃ a c : ℤ, g = u ^ a * v ^ c := by
  refine Subgroup.closure_induction'' (p := fun g _ => ∃ a c : ℤ, g = u ^ a * v ^ c)
    ?_ ?_ ?_ ?_ hg
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨-1, 0, by simp⟩
    · exact ⟨0, -1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · intro r s _ _ hr hs
    obtain ⟨a, c, hrc⟩ := hr
    obtain ⟨a', c', hsc⟩ := hs
    refine ⟨a + a', c + c', ?_⟩
    rw [hrc, hsc]
    have hcvs : Commute (v ^ c) (u ^ a') := (hcomm.symm).zpow_zpow c a'
    calc u ^ a * v ^ c * (u ^ a' * v ^ c')
        = u ^ a * (v ^ c * u ^ a') * v ^ c' := by group
      _ = u ^ a * (u ^ a' * v ^ c) * v ^ c' := by rw [hcvs.eq]
      _ = (u ^ a * u ^ a') * (v ^ c * v ^ c') := by group
      _ = u ^ (a + a') * v ^ (c + c') := by rw [← zpow_add, ← zpow_add]

end CFSG.StandardType

namespace CFSG.OddStandard.AltStdSec
variable {G : Type*} [Group G]

end CFSG.OddStandard.AltStdSec

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.c23a_o2_mem_sup_of_comm {H K : Subgroup G}
    (hcomm : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) (z : G) :
    z ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, a * b = z := by
  constructor
  · intro h
    rw [Subgroup.sup_eq_closure] at h
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ h
    · rintro w (hw | hw)
      · exact ⟨w, hw, 1, K.one_mem, by simp⟩
      · exact ⟨1, H.one_mem, w, hw, by simp⟩
    · exact ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
    · rintro _ _ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
      refine ⟨y₁ * y₂, H.mul_mem hy₁ hy₂, z₁ * z₂, K.mul_mem hz₁ hz₂, ?_⟩
      calc y₁ * y₂ * (z₁ * z₂) = y₁ * (y₂ * z₁) * z₂ := by group
        _ = y₁ * (z₁ * y₂) * z₂ := by rw [hcomm y₂ hy₂ z₁ hz₁]
        _ = y₁ * z₁ * (y₂ * z₂) := by group
    · rintro _ _ ⟨y, hy, z, hz, rfl⟩
      refine ⟨y⁻¹, H.inv_mem hy, z⁻¹, K.inv_mem hz, ?_⟩
      simpa [mul_inv_rev] using (congrArg Inv.inv (hcomm y hy z hz)).symm
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact Subgroup.mul_mem_sup hy hz

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.T75Q

end CFSG.CGT.T75Q

namespace CFSG.RankThree.GF2n.Smith81
open CFSG
open CFSG.RankThree.GF2n
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.pt_commutator_mul {z₁ z₂ r₁ r₂ : G} (h11 : Commute z₁ r₁)
    (h12 : Commute z₁ r₂) (h21 : Commute z₂ r₁) (h22 : Commute z₂ r₂) (hzz : Commute z₁ z₂) :
    ⁅z₁ * r₁, z₂ * r₂⁆ = ⁅r₁, r₂⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  have e1 : z₁ * r₁ * (z₂ * r₂) * (r₁⁻¹ * z₁⁻¹) * (r₂⁻¹ * z₂⁻¹) =
      (z₁ * z₂ * z₁⁻¹ * z₂⁻¹) * (r₁ * r₂ * r₁⁻¹ * r₂⁻¹) := by
    have a1 : r₁ * z₂ = z₂ * r₁ := h21.eq.symm
    have a2 : r₂ * z₁⁻¹ = z₁⁻¹ * r₂ := (h12.inv_left).eq.symm
    have a3 : r₁ * z₁⁻¹ = z₁⁻¹ * r₁ := (h11.inv_left).eq.symm
    have a4 : r₁⁻¹ * z₁⁻¹ = z₁⁻¹ * r₁⁻¹ := (h11.inv_inv).eq.symm
    have a5 : r₂⁻¹ * z₂⁻¹ = z₂⁻¹ * r₂⁻¹ := (h22.inv_inv).eq.symm
    have a6 : r₁⁻¹ * z₂⁻¹ = z₂⁻¹ * r₁⁻¹ := (h21.inv_inv).eq.symm
    have a7 : r₂ * z₂⁻¹ = z₂⁻¹ * r₂ := (h22.inv_left).eq.symm
    have a8 : r₁ * z₂⁻¹ = z₂⁻¹ * r₁ := (h21.inv_left).eq.symm
    calc z₁ * r₁ * (z₂ * r₂) * (r₁⁻¹ * z₁⁻¹) * (r₂⁻¹ * z₂⁻¹)
        = z₁ * (r₁ * z₂) * r₂ * (r₁⁻¹ * z₁⁻¹) * (r₂⁻¹ * z₂⁻¹) := by group
      _ = z₁ * z₂ * r₁ * r₂ * (z₁⁻¹ * r₁⁻¹) * (z₂⁻¹ * r₂⁻¹) := by
          rw [a1, a4, a5]; group
      _ = z₁ * z₂ * (r₁ * (r₂ * z₁⁻¹)) * r₁⁻¹ * z₂⁻¹ * r₂⁻¹ := by group
      _ = z₁ * z₂ * (r₁ * z₁⁻¹) * r₂ * r₁⁻¹ * z₂⁻¹ * r₂⁻¹ := by rw [a2]; group
      _ = z₁ * z₂ * z₁⁻¹ * r₁ * r₂ * (r₁⁻¹ * z₂⁻¹) * r₂⁻¹ := by rw [a3]; group
      _ = z₁ * z₂ * z₁⁻¹ * r₁ * (r₂ * z₂⁻¹) * r₁⁻¹ * r₂⁻¹ := by rw [a6]; group
      _ = z₁ * z₂ * z₁⁻¹ * (r₁ * z₂⁻¹) * r₂ * r₁⁻¹ * r₂⁻¹ := by rw [a7]; group
      _ = (z₁ * z₂ * z₁⁻¹ * z₂⁻¹) * (r₁ * r₂ * r₁⁻¹ * r₂⁻¹) := by rw [a8]; group
  rw [e1]
  have hz : z₁ * z₂ * z₁⁻¹ * z₂⁻¹ = 1 := by
    rw [hzz.eq]
    group
  rw [hz, one_mul]

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.commutator_mul_commuting {x y k l : G}
    (hky : k * y = y * k) (hkl : k * l = l * k) (hlx : l * x = x * l) :
    ⁅x * k, y * l⁆ = ⁅x, y⁆ := by
  have hkyl : ⁅k, y * l⁆ = 1 := by
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.mpr hky,
      commutatorElement_eq_one_iff_mul_comm.mpr hkl]
    group
  have hxyl : ⁅x, y * l⁆ = ⁅x, y⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.mpr hlx.symm]
    group
  rw [commutatorElement_mul_left_eq_conj_mul, hkyl, hxyl]
  group

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.SmallF3.Omega
open scoped commutatorElement
variable {G : Type} [Group G]

public lemma _root_.CFSG.tim77_commutator_mul_left {a b c : G}
    (h : a * ⁅b, c⁆ = ⁅b, c⁆ * a) :
    ⁅a * b, c⁆ = ⁅b, c⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul a b c, h]
  group

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.BenderSuzuki
universe u

public theorem lemma75_involutiveMulAut_eq_inv_of_fixed_eq_one
    {V : Type u} [Group V] [Finite V]
    (tau : MulAut V) (htau : ∀ x : V, tau (tau x) = x)
    (hfix : ∀ x : V, tau x = x → x = 1) :
    ∀ x : V, tau x = x⁻¹ := by
  let f : V → V := fun y => (tau y)⁻¹ * y
  have hf_injective : Function.Injective f := by
    intro a b hab
    change (tau a)⁻¹ * a = (tau b)⁻¹ * b at hab
    have hfixed : tau (b * a⁻¹) = b * a⁻¹ := by
      rw [map_mul, map_inv]
      calc
        tau b * (tau a)⁻¹ =
            tau b * ((tau a)⁻¹ * a) * a⁻¹ := by group
        _ = tau b * ((tau b)⁻¹ * b) * a⁻¹ := by rw [hab]
        _ = b * a⁻¹ := by group
    have hba : b * a⁻¹ = 1 := hfix _ hfixed
    have hba' := congrArg (fun z : V => z * a) hba
    have : b = a := by simpa [mul_assoc] using hba'
    exact this.symm
  have hf_surjective : Function.Surjective f :=
    Finite.injective_iff_surjective.mp hf_injective
  intro x
  obtain ⟨y, rfl⟩ := hf_surjective x
  change tau ((tau y)⁻¹ * y) = ((tau y)⁻¹ * y)⁻¹
  rw [map_mul, map_inv, htau]
  simp

end CFSG.BenderSuzuki

namespace CFSG.RankThree.PartTwo.Sec16.Res162Seven.Conf683
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.conj_pow_odd_eq_inv {x e : G} (h : x * e * x⁻¹ = e⁻¹) {m : ℕ} (hm : Odd m) :
    x ^ m * e * (x ^ m)⁻¹ = e⁻¹ := by
  obtain ⟨k, rfl⟩ := hm
  have hx2 : x ^ 2 * e * (x ^ 2)⁻¹ = e := by
    have hinv : x * e⁻¹ * x⁻¹ = e := by
      simpa [mul_assoc] using congrArg Inv.inv h
    calc x ^ 2 * e * (x ^ 2)⁻¹ = x * (x * e * x⁻¹) * x⁻¹ := by
          rw [pow_two]
          group
      _ = x * e⁻¹ * x⁻¹ := by rw [h]
      _ = e := hinv
  have hx2k : ∀ k : ℕ, (x ^ 2) ^ k * e * ((x ^ 2) ^ k)⁻¹ = e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc (x ^ 2) ^ (k + 1) * e * ((x ^ 2) ^ (k + 1))⁻¹
            = x ^ 2 * ((x ^ 2) ^ k * e * ((x ^ 2) ^ k)⁻¹) * (x ^ 2)⁻¹ := by
              group
          _ = x ^ 2 * e * (x ^ 2)⁻¹ := by rw [ih]
          _ = e := hx2
  have hpow : x ^ (2 * k + 1) = x * (x ^ 2) ^ k := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_one, pow_mul]
  rw [hpow, mul_inv_rev]
  calc x * (x ^ 2) ^ k * e * (((x ^ 2) ^ k)⁻¹ * x⁻¹)
      = x * ((x ^ 2) ^ k * e * ((x ^ 2) ^ k)⁻¹) * x⁻¹ := by group
    _ = x * e * x⁻¹ := by rw [hx2k k]
    _ = e⁻¹ := h

end CFSG.RankThree.PartTwo.Sec16.Res162Seven.Conf683

namespace CFSG.ComponentClassification.Asc76.L26
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.isPGroup_zpowers_mul_conj {S : Subgroup G} (hS : IsPGroup 2 S) {x : G} (hx : x ∈ S) (g : G) :
    IsPGroup 2 (zpowers (g * x * g⁻¹)) := by
  have h : (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers (g * x * g⁻¹) := by
    rw [MonoidHom.map_zpowers]
    rfl
  rw [← h]
  exact (hS.to_le (zpowers_le.mpr hx)).map _

end CFSG.ComponentClassification.Asc76.L26

namespace CFSG

end CFSG

namespace CFSG

public theorem natCast_ne_zero_of_odd {K : Type} [Field K] [CharP K 2] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : (p : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K 2] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm

end CFSG

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped Pointwise
variable {G : Type} [Group G]

public lemma _root_.CFSG.conj_self_apply_of_sq_one {t : G} (ht : t ^ 2 = 1) (x : G) :
    t * (t * x * t⁻¹) * t⁻¹ = x := by
  have ht' : t * t = 1 := by simpa [pow_two] using ht
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht'
  rw [htinv]
  calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
    _ = x := by rw [ht']; simp

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.Quasithin.F53Mod
open Equiv

public theorem _root_.CFSG.Quasithin.F53Mod.sign_conj_five (h b : Perm (Fin 5)) : Perm.sign (h * b * h⁻¹) = Perm.sign b := by
  rw [map_mul, map_mul, map_inv]
  rw [mul_comm (Perm.sign h) (Perm.sign b), mul_assoc, mul_inv_cancel, mul_one]

end CFSG.Quasithin.F53Mod

namespace CFSG.ABGTheoremB

public theorem mem_of_index_eq_two_of_odd {X : Type*} [Group X] {K : Subgroup X}
    (hK : K.index = 2) {h : X} (hh : Odd (orderOf h)) : h ∈ K := by
  obtain ⟨k, hk⟩ := hh
  have heq : h = h ^ (k + 1) * h ^ (k + 1) := by
    rw [← pow_add, show k + 1 + (k + 1) = orderOf h + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [heq]
  exact Subgroup.mul_self_mem_of_index_two hK _

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.GF2Reps136.w136b_mem_of_sq_mem_of_odd {K : Subgroup G} {y : G} (hy : Odd (orderOf y))
    (h : y ^ 2 ∈ K) : y ∈ K := by
  obtain ⟨m, hm⟩ := hy
  have e : (y ^ 2) ^ (m + 1) = y := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf y + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [← e]
  exact K.pow_mem h _

end CFSG.ABGTheoremB

namespace CFSG

public theorem eq_of_orderOf_eq_two_of_cyclic {P : Type} [Group P] [Finite P] [IsCyclic P] {a b : P}
    (ha : orderOf a = 2) (hb : orderOf b = 2) : a = b := by
  have : Fintype P := Fintype.ofFinite P
  have hdvd : 2 ∣ Fintype.card P := by
    rw [← ha]
    exact orderOf_dvd_card
  have hcard := IsCyclic.card_orderOf_eq_totient hdvd
  rw [Nat.totient_two] at hcard
  exact Finset.card_le_one.1 hcard.le a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩) b
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)

end CFSG

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W

public theorem _root_.CFSG.exists_conj_of_odd_order {G : Type*} [Group G] {w s : G} (hw : w * w = 1)
    (hs : s * s = 1) (ho : Odd (orderOf (w⁻¹ * s))) : ∃ g : G, g * w * g⁻¹ = s := by
  obtain ⟨k, hk⟩ := ho
  obtain ⟨o, ho⟩ : ∃ o, o = w⁻¹ * s := ⟨_, rfl⟩
  rw [← ho] at hk
  have hwi : w⁻¹ = w := (eq_inv_of_mul_eq_one_left hw).symm
  have hsi : s⁻¹ = s := (eq_inv_of_mul_eq_one_left hs).symm
  have hom : o ^ (2 * k + 1) = 1 := by rw [← hk]; exact pow_orderOf_eq_one o
  have hinv : w * o * w⁻¹ = o⁻¹ := by
    rw [ho]
    calc w * (w⁻¹ * s) * w⁻¹ = s * w⁻¹ := by group
      _ = s⁻¹ * w⁻¹⁻¹ := by rw [hsi, inv_inv, hwi]
      _ = (w⁻¹ * s)⁻¹ := by group
  obtain ⟨o₁, ho₁⟩ : ∃ o₁, o₁ = o ^ (k + 1) := ⟨_, rfl⟩
  have hinv₁ : w * o₁ * w⁻¹ = o₁⁻¹ := by rw [ho₁, ← conj_pow, hinv, inv_pow]
  have hsq : o₁ * o₁ = o := by
    rw [ho₁, ← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, hom, one_mul]
  have h1 : w * o₁ = o₁⁻¹ * w := by
    calc w * o₁ = (w * o₁ * w⁻¹) * w := by group
      _ = o₁⁻¹ * w := by rw [hinv₁]
  refine ⟨o₁⁻¹, ?_⟩
  calc o₁⁻¹ * w * o₁⁻¹⁻¹ = o₁⁻¹ * (w * o₁) := by group
    _ = (o₁ * o₁)⁻¹ * w := by rw [h1]; group
    _ = s := by rw [hsq, ho, mul_inv_rev, inv_inv, mul_assoc, hw, mul_one, hsi]

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG
variable {G : Type} [Group G]

public theorem gzNo_mem_zpowers_iff {z : G} (hz : orderOf z = 2) {q : G} :
    q ∈ Subgroup.zpowers z ↔ q = 1 ∨ q = z := by
  constructor
  · intro hq
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
    have hmod := zpow_mod_orderOf z k
    rw [hz, Nat.cast_ofNat] at hmod
    rw [← hmod]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left
      rw [h0, zpow_zero]
    · right
      rw [h1, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

end CFSG

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open scoped commutatorElement
variable {X : Type} [Group X]

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.ClassicalInvolution.Q3.Q3TIY

end CFSG.ClassicalInvolution.Q3.Q3TIY

namespace CFSG

public theorem exists_odd_orderOf_preimage {G K : Type*} [Group G] [Finite G] [Group K]
    (f : G →* K) (hf : Function.Surjective f) {y : K} (hy : Odd (orderOf y)) :
    ∃ x : G, f x = y ∧ Odd (orderOf x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hf y
  obtain ⟨e, m, hm, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x₀).ne'
  have hpow : (x₀ ^ 2 ^ e) ^ m = 1 := by
    rw [← pow_mul, ← hord, pow_orderOf_eq_one]
  have hodd : Odd (orderOf (x₀ ^ 2 ^ e)) :=
    hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one hpow)
  have hcop : Nat.Coprime (2 ^ e) (orderOf y) :=
    (hy.coprime_two_right.pow_right e).symm
  obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime (x := y) hcop
  refine ⟨(x₀ ^ 2 ^ e) ^ t, ?_, hodd.of_dvd_nat (orderOf_pow_dvd t)⟩
  rw [map_pow, map_pow, hx₀, ht]

end CFSG

namespace CFSG

public theorem eq_one_of_odd_of_pow {M : Type*} [Monoid M] {z : M} (hodd : Odd (orderOf z)) {k : ℕ}
    (hk : z ^ 2 ^ k = 1) : z = 1 := by
  have hdvd := orderOf_dvd_of_pow_eq_one hk
  have hcop : Nat.Coprime (orderOf z) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop hdvd)

end CFSG

namespace CFSG.ABGTheoremB

public theorem exists_zpow_eq_zpow_of_isCyclic {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q]
    {p : ℕ} [Fact p.Prime] (hQ : IsPGroup p Q) {a b : Q} (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ m n : ℤ, a ^ m = b ^ n ∧ a ^ m ≠ 1 := by
  have hdvd : ∀ c : Q, c ≠ 1 → p ∣ Nat.card (Subgroup.zpowers c) := by
    intro c hc
    rcases (hQ.to_subgroup (Subgroup.zpowers c)).card_eq_or_dvd with h | h
    · exfalso
      rw [Nat.card_zpowers, orderOf_eq_one_iff] at h
      exact hc h
    · exact h
  obtain ⟨a', ha'⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.zpowers a) p (hdvd a ha)
  obtain ⟨b', hb'⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.zpowers b) p (hdvd b hb)
  have heq : Subgroup.zpowers (a' : Q) = Subgroup.zpowers (b' : Q) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_coe, Subgroup.orderOf_coe, ha', hb']
  have hmem : (a' : Q) ∈ Subgroup.zpowers (b' : Q) := heq ▸ Subgroup.mem_zpowers _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a'.2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b'.2
  refine ⟨m, n * j, ?_, ?_⟩
  · rw [hm, zpow_mul, hn, hj]
  · rw [hm]
    intro h
    have : orderOf (a' : Q) = 1 := by rw [h, orderOf_one]
    rw [Subgroup.orderOf_coe, ha'] at this
    exact (Fact.out : p.Prime).one_lt.ne' this

end CFSG.ABGTheoremB

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.FFExc

end CFSG.HardMathSupport.Cooperstein.Coordinator.FFExc

namespace CFSG.OddTranspositions.PartThree.Nine.IsTranslationSubgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {X : Type*} [Group X]

public theorem _root_.CFSG.eq_one_of_mem_odd_of_mem_isPGroup {L P : Subgroup X} (hL : Odd (Nat.card L))
    (hP : IsPGroup 2 P) {x : X} (hxL : x ∈ L) (hxP : x ∈ P) : x = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP ⟨x, hxP⟩
  rw [Subgroup.orderOf_mk] at hk
  have hdvd := Subgroup.orderOf_dvd_natCard L hxL
  rw [hk] at hdvd
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rwa [hk0, pow_zero, orderOf_eq_one_iff] at hk
  · exact absurd (Odd.of_dvd_nat hL hdvd)
      (Nat.not_odd_iff_even.mpr (Nat.even_pow.mpr ⟨even_two, hk0.ne'⟩))

end CFSG.OddTranspositions.PartThree.Nine.IsTranslationSubgroup

namespace CFSG.Goldschmidt.Ppp
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

end CFSG.Goldschmidt.Ppp

namespace CFSG.LocalAnalysis.WeakClosure81.NOne
open Subgroup
open scoped Pointwise
variable {Ω : Type} [Group Ω] [Finite Ω]

omit [Finite Ω] in
public theorem _root_.CFSG.y7a_comm_conj_mem {O : Subgroup Ω} {r : Ω}
    (hr : ∀ o ∈ O, r * o * r⁻¹ ∈ O) {d : Ω} (hd : d ∈ ⁅O, O⁆) :
    r * d * r⁻¹ ∈ ⁅O, O⁆ := by
  rw [Subgroup.commutator_def] at hd ⊢
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hd
  · rintro x ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.subset_closure
      ⟨r * a * r⁻¹, hr a ha, r * b * r⁻¹, hr b hb, by
        simp only [commutatorElement_def]; group⟩
  · simp
  · intro x y _ _ hpx hpy
    have hxy : r * (x * y) * r⁻¹ = (r * x * r⁻¹) * (r * y * r⁻¹) := by group
    rw [hxy]
    exact Subgroup.mul_mem _ hpx hpy
  · intro x _ hpx
    have hx : r * x⁻¹ * r⁻¹ = (r * x * r⁻¹)⁻¹ := by group
    rw [hx]
    exact Subgroup.inv_mem _ hpx

end CFSG.LocalAnalysis.WeakClosure81.NOne

namespace CFSG.EvenSporadicStandard.Co3Std.CentT

public theorem factorization_95040_two : Nat.factorization 95040 2 = 6 := by
  have h : (95040 : ℕ) = 2 ^ 6 * 1485 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
    Nat.factorization_pow_self (p := 2) (n := 6) Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1485), add_zero]

end CFSG.EvenSporadicStandard.Co3Std.CentT

namespace CFSG.ComponentClassification.UnbalancedGS.AHelpers
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

end CFSG.ComponentClassification.UnbalancedGS.AHelpers

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem y9x_mem_sup_of_normalizes {H K : Subgroup G}
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) :
    ∀ x ∈ H ⊔ K, ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  let T : Subgroup G :=
    { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨h1, hh1, k1, hk1, rfl⟩ := hx
        obtain ⟨h2, hh2, k2, hk2, rfl⟩ := hy
        have hconj : h2⁻¹ * k1 * h2⁻¹⁻¹ ∈ K :=
          (Subgroup.mem_normalizer_iff.1 (hHK (H.inv_mem hh2)) k1).1 hk1
        refine ⟨h1 * h2, H.mul_mem hh1 hh2, (h2⁻¹ * k1 * h2⁻¹⁻¹) * k2, K.mul_mem hconj hk2, ?_⟩
        group
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by group⟩
      inv_mem' := fun {x} hx => by
        obtain ⟨h, hh, k, hk, rfl⟩ := hx
        have hconjK : h * k⁻¹ * h⁻¹ ∈ K :=
          (Subgroup.mem_normalizer_iff.1 (hHK hh) k⁻¹).1 (K.inv_mem hk)
        refine ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹, hconjK, ?_⟩
        group }
  have hle : H ⊔ K ≤ T :=
    sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by group⟩) (fun k hk => ⟨1, H.one_mem, k, hk, by group⟩)
  intro x hx
  exact hle hx

end CFSG.LocalAnalysis.GLTheoremA.S10

namespace CFSG.ClassicalInvolution.Q3.Sec13.EndHyp
open CFSG
open CFSG.ClassicalInvolution
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem e16e2_eq_or_inv {v x : G} (hv4 : orderOf v = 4) (hx : x ∈ Subgroup.zpowers v)
    (hx2 : x * x ≠ 1) : x = v ∨ x = v⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have h4 : (orderOf v : ℤ) = 4 := by rw [hv4]; norm_num
  have hk : v ^ k = v ^ (k % 4) := by
    rw [← h4]
    exact (zpow_mod_orderOf v k).symm
  have hv4' : v ^ (4 : ℤ) = 1 := by
    have h1 := pow_orderOf_eq_one v
    rw [hv4] at h1
    exact_mod_cast h1
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · exfalso
    apply hx2
    rw [hk, h0, zpow_zero, one_mul]
  · left
    rw [hk, h1, zpow_one]
  · exfalso
    apply hx2
    rw [hk, h2, ← zpow_add, show (2 : ℤ) + 2 = 4 by norm_num, hv4']
  · right
    rw [hk, h3]
    apply eq_inv_of_mul_eq_one_left
    rw [← zpow_add_one, show (3 : ℤ) + 1 = 4 by norm_num, hv4']

end CFSG.ClassicalInvolution.Q3.Sec13.EndHyp

namespace CFSG.EvenSporadicStandard.HNRecog.HaradaModel
variable {G : Type} [Group G]

public lemma conj_conj_apply' (c d : G) : (MulAut.conj c) ((MulAut.conj c⁻¹) d) = d := by
  simp only [MulAut.conj_apply]
  group

end CFSG.EvenSporadicStandard.HNRecog.HaradaModel

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.AGL81TheoremCD.Section8.P812Hyp.pow_three_of_mem_card_three {S : Subgroup G} (hS : Nat.card S = 3) {c : G} (hc : c ∈ S) :
    c ^ 3 = 1 := by
  have h : (⟨c, hc⟩ : ↥S) ^ Nat.card ↥S = 1 := pow_card_eq_one'
  rw [hS] at h
  simpa using congrArg Subtype.val h

end CFSG

namespace CFSG.BenderSuzuki.PFchapter1section1

public theorem _root_.CFSG.BenderSuzuki.PFchapter1section1.proposition_6_b_mem_normalizer_zpowers_of_commute
    {G : Type*} [Group G] {a g : G} (hga : Commute g a) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers a : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, rfl⟩
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨n, ?_⟩
    have hcomm : g * a ^ n = a ^ n * g := (hga.zpow_right n).eq
    exact (calc
      g * a ^ n * g⁻¹ = a ^ n := by
        rw [hcomm]
        simp [mul_assoc]).symm
  · intro hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨n, ?_⟩
    have hcomm : g * a ^ n = a ^ n * g := (hga.zpow_right n).eq
    have hx_eq : x = a ^ n := by
      calc
        x = g⁻¹ * (g * x * g⁻¹) * g := by group
        _ = g⁻¹ * a ^ n * g := by rw [← hn]
        _ = a ^ n := by
          calc
            g⁻¹ * a ^ n * g = g⁻¹ * (a ^ n * g) := by rw [mul_assoc]
            _ = g⁻¹ * (g * a ^ n) := by rw [← hcomm]
            _ = a ^ n := by simp
    exact hx_eq.symm

end CFSG.BenderSuzuki.PFchapter1section1

namespace CFSG
variable {V : Type} [CommGroup V]

public theorem card_sup_mul_inf_V [Finite V] (H K : Subgroup V) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K := by
  have h1 : H.relIndex (H ⊔ K) = H.relIndex K := Subgroup.relIndex_sup_left K H
  have h2 := Subgroup.relIndex_mul_card H (H ⊔ K)
  have h3 := Subgroup.relIndex_mul_card H K
  rw [inf_sup_self, h1] at h2
  rw [← h2, ← h3]
  ring

end CFSG

namespace CFSG.Quasithin.F53.Stellmacher.S42Gt

public theorem perm_three_conj :
    ∀ σ c : Equiv.Perm (Fin 3), c * c * c = 1 → σ * c * σ⁻¹ = c ∨ σ * c * σ⁻¹ = c⁻¹ := by
  decide +kernel

end CFSG.Quasithin.F53.Stellmacher.S42Gt

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.pow_mul_inv_mem {M : Subgroup G} {c g : G} (hc : c ∈ M)
    (hg : g ∈ Subgroup.normalizer (M : Set G)) (n : ℕ) : (c * g) ^ n * (g ^ n)⁻¹ ∈ M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hgn : g ^ n * c * (g ^ n)⁻¹ ∈ M :=
      (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ hg n) c).mp hc
    have := M.mul_mem ih hgn
    convert this using 1
    rw [pow_succ, pow_succ]
    group

end CFSG.ABGTheoremB

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.CommutingPair

public theorem _root_.CFSG.factorization_pow_mul' {p : ℕ} (hp : p.Prime) (k m : ℕ) (hm : ¬ p ∣ m) :
    (p ^ k * m).factorization p = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
    add_zero]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.CommutingPair

namespace CFSG.ComponentClassification.RankTwoOddLie
open Subgroup
open CFSG.ClassicalInvolution

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.b3Lie_center_eq_bot {G : Type*} [Group G] [IsSimpleGroup G]
    (hna : ∃ a b : G, a * b ≠ b * a) : center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hna
    have : a ∈ center G := h ▸ Subgroup.mem_top a
    exact hab ((Subgroup.mem_center_iff.mp this b).symm)

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG
universe u

open scoped Pointwise in
/-- If a normal complement is centralized by its complementary subgroup,
then the complementary subgroup is normal as well. -/
public theorem normal_of_complement_centralizes
    {G : Type u} [Group G]
    {K P : Subgroup G} [K.Normal]
    (hcomp : K.IsComplement' P)
    (hcent : P ≤ Subgroup.centralizer (K : Set G)) :
    P.Normal := by
  have hK_le_normP : K ≤ Subgroup.normalizer (P : Set G) := by
    intro k hk
    rw [Subgroup.mem_normalizer_iff]
    intro p
    constructor
    · intro hp
      have hpcent := Subgroup.mem_centralizer_iff.mp (hcent hp) k hk
      have hconj : k * p * k⁻¹ = p := by
        calc
          k * p * k⁻¹ = (p * k) * k⁻¹ := by rw [hpcent]
          _ = p := by simp [mul_assoc]
      simpa [hconj] using hp
    · intro hconj
      let s : G := k * p * k⁻¹
      have hscent := Subgroup.mem_centralizer_iff.mp (hcent hconj) k hk
      have hback : k⁻¹ * s * k = s := by
        calc
          k⁻¹ * s * k = k⁻¹ * (s * k) := by rw [mul_assoc]
          _ = k⁻¹ * (k * s) := by rw [← hscent]
          _ = s := by simp
      have hp_eq : p = s := by
        calc
          p = k⁻¹ * (k * p * k⁻¹) * k := by simp [mul_assoc]
          _ = k⁻¹ * s * k := by rfl
          _ = s := hback
      rw [hp_eq]
      exact hconj
  have htop_le : (⊤ : Subgroup G) ≤
      Subgroup.normalizer (P : Set G) := by
    rw [← hcomp.sup_eq_top]
    exact sup_le hK_le_normP Subgroup.le_normalizer
  exact Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp htop_le)

end CFSG

namespace CFSG.LargeExtraspecial.RepresentationSupport.ExtraspecialTwoOperatorIndependent
open Subgroup
open scoped commutatorElement
variable {E : Type*} [Group E]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.commutatorElement_mul_left_of_mem_center' {g h a : E} (hc : ⁅h, a⁆ ∈ Subgroup.center E) :
    ⁅g * h, a⁆ = ⁅g, a⁆ * ⁅h, a⁆ := by
  have h1 := Subgroup.mem_center_iff.1 hc g
  simp only [commutatorElement_def] at h1 ⊢
  calc g * h * a * (g * h)⁻¹ * a⁻¹
      = g * (h * a * h⁻¹ * a⁻¹) * g⁻¹ * (g * a * g⁻¹ * a⁻¹) := by group
    _ = (g * (h * a * h⁻¹ * a⁻¹)) * g⁻¹ * (g * a * g⁻¹ * a⁻¹) := rfl
    _ = ((h * a * h⁻¹ * a⁻¹) * g) * g⁻¹ * (g * a * g⁻¹ * a⁻¹) := by rw [← h1]
    _ = (g * a * g⁻¹ * a⁻¹) * (h * a * h⁻¹ * a⁻¹) := by
        have h2 : ((h * a * h⁻¹ * a⁻¹) * g) * g⁻¹ * (g * a * g⁻¹ * a⁻¹)
            = (h * a * h⁻¹ * a⁻¹) * (g * a * g⁻¹ * a⁻¹) := by group
        rw [h2]
        have h3 := Subgroup.mem_center_iff.1 hc (g * a * g⁻¹ * a⁻¹)
        exact h3.symm

end CFSG.LargeExtraspecial.RepresentationSupport.ExtraspecialTwoOperatorIndependent

namespace CFSG.EvenSporadicStandard.J1Std
open Subgroup
variable {G : Type} [Group G] [Finite G]

end CFSG.EvenSporadicStandard.J1Std

namespace CFSG

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.Zassenhaus.ONan.center_eq_bot_of_isSimpleGroup_of_not_prime_card {Y : Type*} [Group Y] [IsSimpleGroup Y]
    (hY : ¬ (Nat.card Y).Prime) : Subgroup.center Y = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
  · exact h
  · exfalso
    have hc : IsMulCommutative Y := Subgroup.center_eq_top_iff.mp h
    exact hY (Group.is_simple_iff_prime_card.mp inferInstance)

end CFSG

namespace CFSG

public theorem eq_one_of_pgroup_of_pow {X : Type*} [Group X] {K : Subgroup X}
    (hK : IsPGroup 2 K) {g : X} (hg : g ∈ K) {n : ℕ} (hn : Odd n) (hgn : g ^ n = 1) : g = 1 := by
  obtain ⟨k, hk⟩ := hK ⟨g, hg⟩
  have hk' : g ^ (2 ^ k) = 1 := by simpa using congrArg Subtype.val hk
  have hcop : Nat.Coprime (2 ^ k) n := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hn)
  have h1 := pow_gcd_eq_one.mpr ⟨hk', hgn⟩
  rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at h1

end CFSG

namespace CFSG.ProperTwoGeneratedCore.LocalCriterionProperHull
open scoped commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem properHull_commutator_normalized (P A : Subgroup G) :
    P ⊔ A ≤ Subgroup.normalizer ((⁅P, A⁆ : Subgroup G) : Set G) := by
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer
    (CFSG.commutator_le_sup P A)).mp (CFSG.commutator_normal_in_sup P A)

end CFSG.ProperTwoGeneratedCore.LocalCriterionProperHull

namespace CFSG.GF2Type.Aschbacher1976Full.Z4Q8
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.eq_one_or_eq_of_mem_zpowers_two {z x : G} (hz : orderOf z = 2) (hx : x ∈ Subgroup.zpowers z) :
    x = 1 ∨ x = z := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk : z ^ k = z ^ (k % 2) := by
    have h := zpow_mod_orderOf z k
    rw [hz] at h
    exact_mod_cast h.symm
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [hk, h, zpow_zero]
  · right
    rw [hk, h, zpow_one]

end CFSG.GF2Type.Aschbacher1976Full.Z4Q8

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.R847O3
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.stepA_mem_normalizer {a b : G} (h : b * a * b⁻¹ = a⁻¹) :
    b ∈ normalizer ((zpowers a : Subgroup G) : Set G) := by
  have h1 : b * a⁻¹ * b⁻¹ = a := by simpa [mul_assoc] using congrArg (·⁻¹) h
  have h' : b⁻¹ * a * b = a⁻¹ := by
    calc b⁻¹ * a * b = b⁻¹ * (b * a⁻¹ * b⁻¹) * b := by rw [h1]
      _ = a⁻¹ := by group
  refine mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
    refine mem_zpowers_iff.2 ⟨-k, ?_⟩
    rw [← conj_zpow, h, inv_zpow, zpow_neg]
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hy
    have hc := conj_zpow (a := b⁻¹) (b := a) (i := k)
    rw [inv_inv, h', inv_zpow, ← zpow_neg, hk] at hc
    exact mem_zpowers_iff.2 ⟨-k, hc.trans (by group)⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.R847O3

namespace CFSG.RankThree.GF2n.Parrott.SylowHAux

end CFSG.RankThree.GF2n.Parrott.SylowHAux

namespace CFSG.Semidihedral.AllPrime
open scoped Pointwise
variable {N : Type*} {Q : Type*} [Group N] [Group Q] [Finite N] [Finite Q] {φ : Q →* MulAut N}

public theorem _root_.CFSG.Semidihedral.AllPrime.r1n_finite_semidirect : Finite (N ⋊[φ] Q) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

end CFSG.Semidihedral.AllPrime

namespace CFSG.RankThree.PartTwo.Sec16.Ctr166
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ggQ2x_commutator_zpowers_le {K N : Subgroup G} {d : G}
    (hdN : d ∈ Subgroup.normalizer (N : Set G))
    (h : ∀ x ∈ K, ⁅x, d⁆ ∈ N) :
    ⁅K, Subgroup.zpowers d⁆ ≤ N := by
  have key : ∀ t ∈ Subgroup.zpowers d, t ∈ Subgroup.normalizer (N : Set G) ∧
      ∀ x ∈ K, ⁅x, t⁆ ∈ N := by
    intro t ht
    rw [Subgroup.zpowers_eq_closure] at ht
    induction ht using Subgroup.closure_induction with
    | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨hdN, h⟩
    | one =>
        exact ⟨Subgroup.one_mem _, fun x _ => by
          rw [commutatorElement_one_right]
          exact N.one_mem⟩
    | mul a b ha hb iha ihb =>
        refine ⟨Subgroup.mul_mem _ iha.1 ihb.1, fun x hx => ?_⟩
        rw [commutatorElement_mul_right_eq_mul_conj,
          show ⁅x, a⁆ * a * ⁅x, b⁆ * a⁻¹ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) by group]
        exact N.mul_mem (iha.2 x hx)
          ((Subgroup.mem_normalizer_iff.mp iha.1 ⁅x, b⁆).mp (ihb.2 x hx))
    | inv a ha iha =>
        refine ⟨Subgroup.inv_mem _ iha.1, fun x hx => ?_⟩
        have hxa : ⁅a, x⁆ ∈ N := by
          have h1 := N.inv_mem (iha.2 x hx)
          rwa [commutatorElement_inv] at h1
        rw [commutatorElement_inv_right]
        simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ iha.1) ⁅a, x⁆).mp hxa
  rw [Subgroup.commutator_le]
  exact fun x hx t ht => (key t ht).2 x hx

end CFSG.RankThree.PartTwo.Sec16.Ctr166

namespace CFSG
variable {G : Type} [Group G]

public theorem card_sup_mul_card_inf_ch62 [Finite G] {A C : Subgroup G}
    (hC : C ≤ Subgroup.normalizer (A : Set G)) :
    Nat.card ↥(A ⊔ C) * Nat.card ↥(A ⊓ C) = Nat.card A * Nat.card C := by
  have hA : A ≤ A ⊔ C := le_sup_left
  have hCL : C ≤ A ⊔ C := le_sup_right
  have : (A.subgroupOf (A ⊔ C)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hA).mpr (sup_le Subgroup.le_normalizer hC)
  have h1 := Subgroup.relIndex_sup_left (C.subgroupOf (A ⊔ C)) (A.subgroupOf (A ⊔ C))
  rw [← Subgroup.subgroupOf_sup hA hCL, Subgroup.subgroupOf_self, Subgroup.relIndex_top_right,
    Subgroup.relIndex_subgroupOf hCL] at h1
  have h2 := Subgroup.relIndex_mul_card (H := A) (K := A ⊔ C)
  have h3 := Subgroup.relIndex_mul_card (H := A) (K := C)
  rw [inf_eq_left.mpr hA] at h2
  have h4 : A.relIndex (A ⊔ C) = A.relIndex C := by
    rw [Subgroup.relIndex, ← h1]
  rw [← h2, ← h3, h4]
  ring

end CFSG

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {Γ : Type} [Group Γ] [Finite Γ]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.GH74.GLS.LU.Local.Five
open Subgroup
open CFSG
open CFSG.GH74.GLS.LU.Local
open CFSG.GH74.GLS
open CFSG.GH74.GLS.LU
variable {G : Type} [Group G]

public theorem _root_.CFSG.uc22pwr1_pow_card [Finite G] {K : Subgroup G} {w : G} (hw : w ∈ K) :
    w ^ Nat.card ↥K = 1 :=
  congrArg Subtype.val (pow_card_eq_one' (G := ↥K) (x := ⟨w, hw⟩))

end CFSG.GH74.GLS.LU.Local.Five

namespace CFSG.Timmesfeld.Bridge

end CFSG.Timmesfeld.Bridge

namespace CFSG.GH72.G4c
open Subgroup
variable {G : Type*} [Group G]

end CFSG.GH72.G4c

namespace CFSG.Quasithin.H13.QRC
open Subgroup
variable {G : Type*} [Group G] [Finite G]

end CFSG.Quasithin.H13.QRC

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.FTG

public theorem _root_.CFSG.eq_one_of_two_elem {K : Type*} [Group K] [Finite K] {N : Subgroup K}
    (hN : Odd (Nat.card N)) {x : K} (hx : x ∈ N) {a : ℕ} (ha : x ^ (2 ^ a) = 1) : x = 1 := by
  have h1 : orderOf (⟨x, hx⟩ : ↥N) ∣ 2 ^ a :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using ha))
  have h2 := orderOf_dvd_natCard (⟨x, hx⟩ : ↥N)
  have hcop : Nat.Coprime (2 ^ a) (Nat.card N) :=
    Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hN)
  have h3 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop) h2
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp h3)

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.FTG

namespace CFSG.LieType.Multipliers.L34Upper
open Subgroup
open CFSG.LieType.Multipliers
open scoped commutatorElement
variable {E : Type*} [Group E] {K : Subgroup E}

public theorem _root_.CFSG.sq_eq_one_of_mem_card_two (hK : Nat.card K = 2) {y : E} (hy : y ∈ K) : y ^ 2 = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have h := pow_card_eq_one' (G := K) (x := ⟨y, hy⟩)
  rw [hK] at h
  exact congrArg Subtype.val h

end CFSG.LieType.Multipliers.L34Upper

namespace CFSG

public lemma sq_eq_one_of_isConj_orderOf_two {G : Type*} [Group G] {a c : G} (ha : orderOf a = 2)
    (hc : IsConj a c) : c ^ 2 = 1 := by
  have ha2 : a ^ 2 = 1 := by
    have h := pow_orderOf_eq_one a
    rwa [ha] at h
  have h1 : IsConj (a ^ 2) (c ^ 2) := hc.pow 2
  rw [ha2] at h1
  exact isConj_one_right.mp h1

end CFSG

namespace CFSG

public theorem eq_zpowers_of_mem_of_card {G : Type} [Group G] [Finite G] {A : Subgroup G} {a : G}
    (hcard : Nat.card A = 3) (haA : a ∈ A) (haord : orderOf a = 3) :
    A = Subgroup.zpowers a := by
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr haA) (by
    rw [Nat.card_zpowers, haord]
    exact le_of_eq hcard)).symm

end CFSG

namespace CFSG.OddStandard.Solomon75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem sca_orderOf_two {g : X} (hg : g * g = 1) (h1 : g ≠ 1) : orderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq]; exact hg) h1

end CFSG.OddStandard.Solomon75

namespace CFSG

public theorem _root_.CFSG.section14_mem_zpowers_mul_of_commute_of_coprime_order {X : Type*} [Group X] {a b : X} (hab : Commute a b)
    (hcop : Nat.Coprime (orderOf a) (orderOf b)) : a ∈ Subgroup.zpowers (a * b) := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 0
  have hka : a ^ k = a := by
    rw [← pow_mod_orderOf a k, hk1, pow_mod_orderOf a 1, pow_one]
  have hkb : b ^ k = 1 := by
    rw [← pow_mod_orderOf b k, hk2, pow_mod_orderOf b 0, pow_zero]
  refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, hab.mul_pow, hka, hkb, mul_one]

end CFSG

namespace CFSG.Quasithin.H13.KG4413
open scoped Pointwise commutatorElement
variable {X : Type} [Group X]

public theorem eq_one_of_odd_of_pow_two_pow {x : X} (hx : Odd (orderOf x)) {m : ℕ}
    (h : x ^ 2 ^ m = 1) : x = 1 := by
  have hdvd : orderOf x ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one h
  have hcop : Nat.Coprime (orderOf x) (2 ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_two_right.2 hx)
  exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd hcop hdvd)

end CFSG.Quasithin.H13.KG4413

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L1547

public theorem _root_.CFSG.commute_of_card_three_ch615 {H : Type*} [Group H] {R : Subgroup H} (hR : Nat.card R = 3) :
    ∀ a ∈ R, ∀ b ∈ R, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic R := isCyclic_of_prime_card hR
  intro a ha b hb
  have := (IsCyclic.commGroup (α := R)).mul_comm ⟨a, ha⟩ ⟨b, hb⟩
  exact congrArg Subtype.val this

end CFSG.Quasithin.EmptyFaithfulMultiple.L1547

namespace CFSG.RankThree.PartTwo.Late
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.MS93.S46.exists_mul_eq_of_mem_sup_of_conj {S T : Subgroup G}
    (hT : ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ S) {x : G} (hx : x ∈ S ⊔ T) :
    ∃ s ∈ S, ∃ t ∈ T, s * t = x := by
  let U : Subgroup G :=
    { carrier := {x | ∃ s ∈ S, ∃ t ∈ T, s * t = x}
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, rfl⟩
        exact ⟨s₁ * (t₁ * s₂ * t₁⁻¹), S.mul_mem hs₁ (hT t₁ ht₁ s₂ hs₂), t₁ * t₂,
          T.mul_mem ht₁ ht₂, by group⟩
      one_mem' := ⟨1, S.one_mem, 1, T.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨s, hs, t, ht, rfl⟩
        exact ⟨t⁻¹ * s⁻¹ * t⁻¹⁻¹, hT t⁻¹ (T.inv_mem ht) s⁻¹ (S.inv_mem hs), t⁻¹,
          T.inv_mem ht, by group⟩ }
  have hSU : S ≤ U := fun s hs => ⟨s, hs, 1, T.one_mem, by simp⟩
  have hTU : T ≤ U := fun t ht => ⟨1, S.one_mem, t, ht, by simp⟩
  obtain ⟨s, hs, t, ht, hst⟩ := (sup_le hSU hTU) hx
  exact ⟨s, hs, t, ht, hst⟩

end CFSG.RankThree.PartTwo.Late

namespace CFSG
variable {K : Type} [Field K]

public theorem three_ne_zero_char_two [CharP K 2] : (3 : K) ≠ 0 := by
  have h := CharP.cast_eq_zero_iff K 2 3
  norm_num at h
  exact h

end CFSG

namespace CFSG
open scoped commutatorElement Matrix
open Multiplicative
variable {G : Type} [Group G]

public lemma toAdd_eq_zero_iff_ker {V Z : Subgroup G} {F : Type} [Field F]
    {β₁ : ↥V →* Multiplicative (Fin 2 → F)} (hker : β₁.ker = Z.subgroupOf V)
    (x : ↥V) : toAdd (β₁ x) = 0 ↔ (x : G) ∈ Z := by
  rw [toAdd_eq_zero, ← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]

end CFSG

namespace CFSG.GH74.GLS.Stage4
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ShultStronglyClosedTI.PairInvolutionFixedField.orderOf_conj_eq (t x : G) : orderOf (x⁻¹ * t * x) = orderOf t := by
  have := orderOf_injective (MulAut.conj x⁻¹).toMonoidHom (MulAut.conj x⁻¹).injective t
  simpa [MulAut.conj_apply, mul_assoc] using this

end CFSG.GH74.GLS.Stage4

namespace CFSG

public theorem _root_.CFSG.HardMathSupport.Meierfrankenfeld.Proving.eq_one_of_mem_center_of_mul_self {X : Type} [Group X] [Finite X]
    (hZ : Odd (Nat.card (Subgroup.center X))) {x : X} (hx : x ∈ Subgroup.center X)
    (h2 : x * x = 1) : x = 1 := by
  have hdvd2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, h2])
  have hdvdZ : orderOf x ∣ Nat.card (Subgroup.center X) := by
    rw [← Subgroup.orderOf_mk x hx]
    exact orderOf_dvd_natCard _
  have h1 : orderOf x = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h | h
    · exact h
    · rw [h] at hdvdZ
      exact absurd (even_iff_two_dvd.mpr hdvdZ) (Nat.not_even_iff_odd.mpr hZ)
  exact orderOf_eq_one_iff.mp h1

end CFSG

namespace CFSG.Quasithin.SimsE2.E213M
variable {Γ : Type} [Group Γ]

public theorem exists_relIndex_eq_two_pow [Finite Γ] {X : Subgroup Γ} (hX : IsPGroup 2 X)
    (U : Subgroup Γ) : ∃ a : ℕ, U.relIndex X = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv⟩ := IsPGroup.iff_card.mp hX
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (hv ▸ Subgroup.relIndex_dvd_card U X)
  exact ⟨a, ha⟩

end CFSG.Quasithin.SimsE2.E213M

namespace CFSG.Quasithin.H13.S127.Mod

public theorem sign_eq_one_of_odd {α : Type} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (h : Odd (orderOf σ)) : Equiv.Perm.sign σ = 1 := by
  have h1 : (Equiv.Perm.sign σ) ^ orderOf σ = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2, h.neg_one_pow] at h1
    exact absurd h1 (by decide)

end CFSG.Quasithin.H13.S127.Mod

namespace CFSG.RankThree.PartTwo.Sec14.Desc143X.A6
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem mem_normalizer_map_conj {M : Subgroup X} {g p : X}
    (hg : p⁻¹ * g * p ∈ Subgroup.normalizer (M : Set X)) :
    g ∈ Subgroup.normalizer ((M.map (MulAut.conj p).toMonoidHom : Subgroup X) : Set X) := by
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro y
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨p⁻¹ * g * p * m * (p⁻¹ * g * p)⁻¹, (hg m).mp hm, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · rintro ⟨m, hm, hmy⟩
    refine ⟨(p⁻¹ * g * p)⁻¹ * m * (p⁻¹ * g * p), ?_, ?_⟩
    · have := (hg ((p⁻¹ * g * p)⁻¹ * m * (p⁻¹ * g * p))).mpr (by
        rw [show p⁻¹ * g * p * ((p⁻¹ * g * p)⁻¹ * m * (p⁻¹ * g * p)) * (p⁻¹ * g * p)⁻¹ = m by
          group]
        exact hm)
      exact this
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hmy ⊢
      calc p * ((p⁻¹ * g * p)⁻¹ * m * (p⁻¹ * g * p)) * p⁻¹ = g⁻¹ * (p * m * p⁻¹) * g := by group
        _ = y := by rw [hmy]; group

end CFSG.RankThree.PartTwo.Sec14.Desc143X.A6

namespace CFSG.GH74.Generic.BProg.B3.S45EvenN3Core
open Subgroup
open scoped commutatorElement

public theorem isPGroup_sup_zpowers {G : Type*} [Group G] {u v : G} (hu : u * u = 1) (hv : v * v = 1)
    (huv : u * v = v * u) : IsPGroup 2 ↥(zpowers u ⊔ zpowers v) := by
  have hz : ∀ {a : G}, a * a = 1 → IsPGroup 2 ↥(zpowers a) := by
    intro a ha2
    by_cases ha1 : a = 1
    · subst ha1
      exact IsPGroup.of_card (n := 0) (by simp)
    · refine IsPGroup.of_card (n := 1) ?_
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_eq_prime (by rw [sq]; exact ha2) ha1
  refine IsPGroup.to_sup_of_normal_right' (hz hu) (hz hv) ?_
  rw [Subgroup.zpowers_le]
  apply Subgroup.centralizer_le_normalizer _
  rw [mem_centralizer_iff]
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact ((show Commute u v from huv).zpow_right k).symm.eq

end CFSG.GH74.Generic.BProg.B3.S45EvenN3Core

namespace CFSG.Walter
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutatorElement_mul_left_of_commute {a c y : G} (h : Commute c y) :
    ⁅a * c, y⁆ = ⁅a, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc a * c * y * (c⁻¹ * a⁻¹) * y⁻¹ = a * (c * y * c⁻¹) * a⁻¹ * y⁻¹ := by group
    _ = a * y * a⁻¹ * y⁻¹ := by rw [h.eq, mul_inv_cancel_right]

end CFSG.Walter

namespace CFSG.ComponentClassification.StandardRecognition
open Subgroup

public theorem center_eq_bot_of_not_prime {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hQ : ¬ (Nat.card Q).Prime) : center Q = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Q) with h | h
  · exact h
  · exfalso
    have : IsMulCommutative Q :=
      ⟨⟨fun a b => (mem_center_iff.mp (h ▸ mem_top b : b ∈ center Q) a)⟩⟩
    exact hQ (Group.is_simple_iff_prime_card.mp inferInstance)

end CFSG.ComponentClassification.StandardRecognition

namespace CFSG.CGT.Foote82
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem inf_centralizer_ne_bot {Q : Subgroup G} (hQ : IsPGroup 2 Q) (hQ0 : Q ≠ ⊥) :
    Q ⊓ Subgroup.centralizer (Q : Set G) ≠ ⊥ := by
  have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ0
  have : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center Q)
  intro hbot
  have hzmem : (z : G) ∈ Q ⊓ Subgroup.centralizer (Q : Set G) := by
    refine ⟨z.2, Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩
    have := Subgroup.mem_center_iff.mp hz ⟨h, hh⟩
    exact congrArg Subtype.val this
  rw [hbot, Subgroup.mem_bot] at hzmem
  apply hz1
  exact Subtype.ext (Subtype.ext hzmem)

end CFSG.CGT.Foote82

namespace CFSG.Walter.Transitivity

public theorem card_le_two_of_isCyclic {E : Type*} [Group E] [IsCyclic E]
    (hexp : ∀ x : E, x ^ 2 = 1) : Nat.card E ≤ 2 := by
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd two_pos (Monoid.exponent_dvd_of_forall_pow_eq_one hexp)

end CFSG.Walter.Transitivity

namespace CFSG.ComponentClassification.CatFactsSp4
open Subgroup

public theorem card_centralizer_conj' {G : Type*} [Group G] (g x : G) :
    Nat.card (centralizer ({g⁻¹ * x * g} : Set G)) = Nat.card (centralizer ({x} : Set G)) := by
  have h : (centralizer ({x} : Set G)).map (MulAut.conj g⁻¹).toMonoidHom =
      centralizer ({g⁻¹ * x * g} : Set G) := by
    ext z
    rw [Subgroup.mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
    simp only [inv_inv, MulAut.conj_symm_apply]
    constructor
    · intro hz
      calc z * (g⁻¹ * x * g) = g⁻¹ * ((g * z * g⁻¹) * x) * g := by group
        _ = g⁻¹ * (x * (g * z * g⁻¹)) * g := by rw [hz]
        _ = g⁻¹ * x * g * z := by group
    · intro hz
      calc g * z * g⁻¹ * x = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by rw [hz]
        _ = x * (g * z * g⁻¹) := by group
  rw [← h, Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective]

end CFSG.ComponentClassification.CatFactsSp4

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts2

public theorem isPGroup_zpowers_two {T : Type*} [Group T] {a : T} (ha : ∃ k : ℕ, a ^ 2 ^ k = 1) :
    IsPGroup 2 ↥(Subgroup.zpowers a) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hk)
  exact IsPGroup.of_card (by rw [Nat.card_zpowers, hm])

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts2

namespace CFSG.LocalAnalysis.GLTheoremA.S267.HqRank
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem commutatorElement_mul_mul {a b u v : X} (hub : Commute u b) (huv : Commute u v)
    (hva : Commute v a) : ⁅a * u, b * v⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * u * (b * v) * (a * u)⁻¹ * (b * v)⁻¹ = a * (u * (b * v)) * u⁻¹ * a⁻¹ * (b * v)⁻¹ := by
        group
    _ = a * ((b * v) * u) * u⁻¹ * a⁻¹ * (b * v)⁻¹ := by rw [(hub.mul_right huv).eq]
    _ = a * b * (v * a⁻¹) * v⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * v) * v⁻¹ * b⁻¹ := by rw [hva.inv_right.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end CFSG.LocalAnalysis.GLTheoremA.S267.HqRank

namespace CFSG.ComponentClassification.EvenPump
open Subgroup

public theorem sq_eq_one_of_mem_zpowers {G : Type*} [Group G] {x e : G} (hx : orderOf x = 2)
    (he : e ∈ zpowers x) : e ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp he
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx, pow_orderOf_eq_one,
    one_zpow]

end CFSG.ComponentClassification.EvenPump

namespace CFSG

public theorem _root_.CFSG.Open.ASVolIRegistered.odd_pow_of_ne_two {p f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Odd (p ^ f) :=
  (hp.odd_of_ne_two hp2).pow

end CFSG

namespace CFSG.RankThree.PartTwo.Sec3.Sims321
open CFSG
variable {G : Type*} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem exists_pow_mem_of_sup {K T : Subgroup G} (hT2 : IsPGroup 2 T)
    (hTK : T ≤ Subgroup.normalizer (K : Set G)) {x : G} (hx : x ∈ K ⊔ T) :
    ∃ a : ℕ, x ^ 2 ^ a ∈ K := by
  have hx' : x ∈ ((T ⊔ K : Subgroup G) : Set G) := by rw [sup_comm]; exact hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right T K hTK] at hx'
  obtain ⟨t, ht, k, hk, rfl⟩ := hx'
  obtain ⟨a, ha⟩ := hT2 ⟨t, ht⟩
  have ha' : t ^ 2 ^ a = 1 := by
    have := congrArg Subtype.val ha
    simpa using this
  obtain ⟨k', hk', he⟩ := rct_pow_mul_mem (hTK ht) hk (2 ^ a)
  refine ⟨a, ?_⟩
  rw [he, ha', one_mul]
  exact hk'

end CFSG.RankThree.PartTwo.Sec3.Sims321

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public lemma eq_one_or_eq_of_mem_zpowers_of_sq_eq_one {G : Type} [Group G] {u y : G}
    (hu : u ^ 2 = 1) (hy : y ∈ Subgroup.zpowers u) : y = 1 ∨ y = u := by
  rw [Subgroup.mem_zpowers_iff] at hy
  obtain ⟨n, rfl⟩ := hy
  have huz : u ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, hu]
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · left
    rw [hk, zpow_mul, huz, one_zpow]
  · right
    rw [hk, zpow_add, zpow_mul, huz, one_zpow, one_mul, zpow_one]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem sq_eq_one_of_orderOf {x : X} (hx : orderOf x = 2) : x ^ 2 = 1 :=
  hx ▸ pow_orderOf_eq_one x

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.HardMathSupport.Lang.E6Descent.DiagTorus
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Finite K]

public theorem exists_cube_root (h3 : 3 ∣ Nat.card K - 1) : ∃ ζ : Kˣ, ζ ^ 3 = 1 ∧ orderOf ζ = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype Kˣ := Fintype.ofFinite _
  have hdvd : 3 ∣ Fintype.card Kˣ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
    exact h3
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  exact ⟨ζ, by rw [← hζ]; exact pow_orderOf_eq_one ζ, hζ⟩

end CFSG.HardMathSupport.Lang.E6Descent.DiagTorus

namespace CFSG.Quasithin.E3

public theorem eq_bot_of_isPGroup_of_odd {M : Type*} [Group M] [Finite M] {Z P : Subgroup M}
    (hP : IsPGroup 2 P) (hPZ : P ≤ Z) (hZ : Odd (Nat.card Z)) : P = ⊥ := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).mp hP
  have hdvd : Nat.card P ∣ Nat.card Z := Subgroup.card_dvd_of_le hPZ
  rw [hk] at hdvd
  have hk0 : k = 0 := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hZ) (even_iff_two_dvd.mpr ((dvd_pow_self 2 hne).trans hdvd))
  rw [hk0, pow_zero] at hk
  exact Subgroup.card_eq_one.mp hk

end CFSG.Quasithin.E3

namespace CFSG.Quasithin.FFC
variable {V : Type} [CommGroup V]

omit [CommGroup V] in
public theorem card_zpowers_of_sq {M : Type*} [Group M] {u : M} (hu : u ^ 2 = 1) (hne : u ≠ 1) :
    Nat.card ↥(Subgroup.zpowers u) = 2 := by
  have h1 : orderOf u = 2 := orderOf_eq_prime hu hne
  rw [Nat.card_zpowers, h1]

end CFSG.Quasithin.FFC

namespace CFSG.LocalAnalysis.GLTheoremB

public theorem coprime_card_of_isPGroup_two {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {X : Subgroup G} (hX : IsPGroup 2 X) : Nat.Coprime p (Nat.card X) := by
  obtain ⟨k, hk⟩ := hX.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_right k ((Nat.coprime_primes hp Nat.prime_two).2 hp2)

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.RankThree.PartTwo.Sec21.FF84.S4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF84
variable {G : Type} [Group G] [Finite G]

public theorem not_three_dvd_of_isPGroup_two {X : Subgroup G} (hX : IsPGroup 2 X) :
    ¬ 3 ∣ Nat.card X := by
  obtain ⟨k, hk⟩ := hX.exists_card_eq
  rw [hk]
  intro h
  have h3 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

end CFSG.RankThree.PartTwo.Sec21.FF84.S4

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12.ZN2.centralizer_normal {R U : Subgroup G}
    (hUn : R ≤ Subgroup.normalizer (U : Set G)) :
    ((Subgroup.centralizer (U : Set G)).subgroupOf R).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hg : (g : G) ∈ Subgroup.normalizer (U : Set G) := hUn g.2
  rw [Subgroup.mem_centralizer_iff] at hn ⊢
  intro u hu
  have hv : (g : G)⁻¹ * u * g ∈ U := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) u).1 hu
    simpa using this
  have key := hn _ hv
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc u * ((g : G) * n * (g : G)⁻¹)
      = (g : G) * (((g : G)⁻¹ * u * g) * n) * (g : G)⁻¹ := by group
    _ = (g : G) * (n * ((g : G)⁻¹ * u * g)) * (g : G)⁻¹ := by rw [key]
    _ = (g : G) * n * (g : G)⁻¹ * u := by group

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.Quasithin.S153E57
variable {Q : Type*} [CommGroup Q]

public theorem exists_fixed_of_isPGroup [Finite Q] {S : Subgroup (MulAut Q)} (hS : IsPGroup 2 S)
    {B : Subgroup Q} (hB : ∀ s ∈ S, ∀ b ∈ B, s b ∈ B) (hBne : B ≠ ⊥) (hB2 : IsPGroup 2 B) :
    ∃ x ∈ B, x ≠ 1 ∧ ∀ s ∈ S, s x = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction S B :=
    { smul := fun s u => ⟨(s : MulAut Q) u, hB s s.2 u u.2⟩
      one_smul := fun u => Subtype.ext rfl
      mul_smul := fun s t u => Subtype.ext rfl }
  have hdvd : 2 ∣ Nat.card B := by
    obtain ⟨n, hn⟩ := hB2.exists_card_eq
    rcases n with _ | n
    · exact absurd (Subgroup.card_eq_one.mp (by simpa using hn)) hBne
    · rw [hn]
      exact dvd_pow_self 2 (Nat.succ_ne_zero n)
  have h1 : (1 : B) ∈ MulAction.fixedPoints S B := fun s =>
    Subtype.ext (map_one (s : MulAut Q))
  obtain ⟨b, hb, hb1⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point B hdvd h1
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), fun s hs => ?_⟩
  exact congrArg Subtype.val (hb ⟨s, hs⟩)

end CFSG.Quasithin.S153E57

namespace CFSG.Quasithin.C1Pack5

public theorem exists_pow_eq_zpow {A : Type*} [Group A] [Finite A] (g : A) (j : ℤ) :
    ∃ n : ℕ, g ^ n = g ^ j := by
  have hpos : 0 < (orderOf g : ℤ) := by exact_mod_cast orderOf_pos g
  refine ⟨(j % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne'), zpow_mod_orderOf]

end CFSG.Quasithin.C1Pack5

namespace CFSG.LargeExtraspecial.S11
variable {H : Type*} [Group H]

public theorem eq_one_of_pow_two_pow_of_odd {a : H} {m n : ℕ} (ha : a ^ (2 ^ n) = 1) (hm : Odd m)
    (ham : a ^ m = 1) : a = 1 := by
  have hcop : Nat.Coprime (2 ^ n) m := Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hm)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one ha)
    (orderOf_dvd_of_pow_eq_one ham))

end CFSG.LargeExtraspecial.S11

namespace CFSG.RankThree.PartTwo.Sec4.Item462Proof

public theorem center_eq_bot_of_isSimpleGroup {S : Type*} [Group S] (hS : IsSimpleGroup S)
    (hp : ¬ (Nat.card S).Prime) : Subgroup.center S = ⊥ := by
  obtain ⟨a, b, hab⟩ : ∃ a b : S, a * b ≠ b * a := by
    by_contra h
    push Not at h
    let _ : CommGroup S := { ‹Group S› with mul_comm := h }
    exact hp (CommGroup.is_simple_iff_prime_card.mp hS)
  rcases hS.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · exact absurd (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a) hab

end CFSG.RankThree.PartTwo.Sec4.Item462Proof

namespace CFSG.CGT.M24S
open scoped Pointwise
variable {G : Type} [Group G]

public theorem eq_one_of_sq_eq_one_of_odd {x : G} (h2 : x ^ 2 = 1) (hodd : Odd (orderOf x)) :
    x = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2) with h | h
  · exact orderOf_eq_one_iff.mp h
  · rw [h] at hodd
    exact absurd hodd (Nat.not_odd_iff_even.mpr even_two)

end CFSG.CGT.M24S

namespace CFSG.OddStandard.AltStdSmall4
open Equiv
variable {n : ℕ}

public theorem sign_swap_mul_swap {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    Perm.sign (swap a b * swap c d) = 1 := by
  rw [Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  decide

end CFSG.OddStandard.AltStdSmall4

namespace CFSG.RankThree.GF2n.Parrott.Remarks
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.S3.S36_z_mul_self {z c : G} (hz : orderOf z = 2)
    (hc : c ∈ Subgroup.zpowers z) : c * c = 1 := by
  rcases eq_one_or_eq_of_mem_zpowers_two hz hc with h | h
  · rw [h, one_mul]
  · rw [h, ← pow_two, ← hz, pow_orderOf_eq_one]

end CFSG.RankThree.GF2n.Parrott.Remarks

namespace CFSG.Quasithin.F53Push
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem eq_one_of_odd_of_mem {R : Subgroup G} (hR : IsPGroup 2 R) {x : G} (hx : x ∈ R)
    (ho : Odd (orderOf x)) : x = 1 := by
  obtain ⟨k, hk⟩ := hR ⟨x, hx⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hcop : Nat.Coprime (orderOf x) (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr ho)
  have h := Nat.dvd_gcd (dvd_refl (orderOf x)) (orderOf_dvd_of_pow_eq_one hk')
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h
  exact h

end CFSG.Quasithin.F53Push

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6Delta

public theorem comm_of_isCyclic {G : Type} [Group G] [IsCyclic G] (a b : G) : a * b = b * a := by
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6Delta

namespace CFSG

public theorem _root_.CFSG.Quasithin.H13.NQRigid.not_isPGroup_two_of_simple {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hnab : ∃ a b : T, a * b ≠ b * a) : ¬ IsPGroup 2 T := by
  intro hT
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial T := IsSimpleGroup.toNontrivial
  have := hT.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h1 | h1
  · exact (Subgroup.nontrivial_iff_ne_bot _).1 inferInstance h1
  · obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have ha : a ∈ Subgroup.center T := by rw [h1]; trivial
    exact ((Subgroup.mem_center_iff.1 ha) b).symm

end CFSG

namespace CFSG.StandardType.TableCRes

public theorem eq_of_conj_eq_of_center_eq_bot {Q : Type*} [Group Q]
    (hc : Subgroup.center Q = ⊥) {u v : Q} (h : ∀ w : Q, u * w * u⁻¹ = v * w * v⁻¹) :
    u = v := by
  have key : ∀ g : Q, v⁻¹ * u * g = g * (v⁻¹ * u) := by
    intro g
    calc v⁻¹ * u * g = v⁻¹ * (u * g * u⁻¹) * u := by group
      _ = v⁻¹ * (v * g * v⁻¹) * u := by rw [h g]
      _ = g * (v⁻¹ * u) := by group
  have hz : v⁻¹ * u ∈ Subgroup.center Q :=
    Subgroup.mem_center_iff.mpr (fun g => (key g).symm)
  rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at hz
  exact hz.symm

end CFSG.StandardType.TableCRes

namespace CFSG.LocalAnalysis.GLTheoremA.T123C

public theorem two_pow_mod_three {n : ℕ} (hn : Odd n) : 2 ^ n % 3 = 2 := by
  obtain ⟨m, hm⟩ := hn
  rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

end CFSG.LocalAnalysis.GLTheoremA.T123C

namespace CFSG.AGLEmbedding.CharPGen

public theorem _root_.CFSG.RankThree.Chevalley.two_ne_zero_of_charP {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast h0)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hdvd)

end CFSG.AGLEmbedding.CharPGen

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.XRep.conj_mem_commutator {D : Subgroup G} {c : G}
    (hc : c ∈ Subgroup.normalizer (D : Set G)) {w : G} (hw : w ∈ ⁅D, D⁆) :
    c * w * c⁻¹ ∈ ⁅D, D⁆ := by
  have hle : ⁅D, D⁆ ≤ ⁅D, D⁆.comap (MulAut.conj c).toMonoidHom := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have ha' : c * a * c⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hc a).mp ha
    have hb' : c * b * c⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hc b).mp hb
    have e : (MulAut.conj c).toMonoidHom ⁅a, b⁆ = ⁅c * a * c⁻¹, c * b * c⁻¹⁆ := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, commutatorElement_def]
      group
    rw [Subgroup.mem_comap, e]
    exact Subgroup.commutator_mem_commutator ha' hb'
  simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hle hw

end CFSG.StandardType

namespace CFSG.CGT.M24S.NSSecond
variable {G : Type} [Group G]

public theorem card_zpowers_le_two {a : G} (ha : a * a = 1) : Nat.card (Subgroup.zpowers a) ≤ 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_le_of_pow_eq_one two_pos (by rw [pow_two, ha])

end CFSG.CGT.M24S.NSSecond

namespace CFSG.CGT.PushingUpLit.LIT.Foote.L54
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_zpowers {y : G} (h2 : ∃ n : ℕ, y ^ 2 ^ n = 1) :
    IsPGroup 2 (Subgroup.zpowers y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := h2
  have : orderOf y ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
  exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])

end CFSG.CGT.PushingUpLit.LIT.Foote.L54

namespace CFSG.RankThree.GF2n.Parrott
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_mul_card_inf_of_commute' {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have hBN : B ≤ Subgroup.normalizer (A : Set G) := by
    intro b hb
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have h1 : b * x * b⁻¹ = x := by rw [← hc x hx b hb]; group
      rwa [h1]
    · intro hx
      have hcomm := hc _ hx b hb
      have h1 : x = b * x * b⁻¹ := by
        calc x = b⁻¹ * ((b * x * b⁻¹) * b) := by group
          _ = b⁻¹ * (b * (b * x * b⁻¹)) := by rw [hcomm]
          _ = b * x * b⁻¹ := by group
      rwa [h1]
  set M := B ⊔ A with hM
  have hBM : B ≤ M := le_sup_left
  have hAM : A ≤ M := le_sup_right
  have : (A.subgroupOf M).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer hBN
  have hsup : B.subgroupOf M ⊔ A.subgroupOf M = ⊤ :=
    codisjoint_iff.1 (Subgroup.codisjoint_subgroupOf_sup B A)
  have h1 := Subgroup.relIndex_sup_right (H := B.subgroupOf M) (K := A.subgroupOf M)
  rw [hsup, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hBM] at h1
  have h2 := Subgroup.card_mul_index (A.subgroupOf M)
  have h3 : Nat.card ↥(A.subgroupOf M) = Nat.card ↥A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAM).toEquiv
  rw [h1, h3] at h2
  have h4 := Subgroup.relIndex_mul_card A B
  rw [sup_comm] at hM
  rw [← hM, ← h2, mul_assoc, h4]

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.ShultStronglyClosedTI.UnitaryExcluded
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem card_sup_mul_card_inf [Finite G] {T W : Subgroup G}
    (hW : W ≤ Subgroup.normalizer (T : Set G)) :
    Nat.card (T ⊔ W : Subgroup G) * Nat.card (T ⊓ W : Subgroup G) = Nat.card T * Nat.card W := by
  set N : Subgroup G := Subgroup.normalizer (T : Set G)
  have hTN : T ≤ N := Subgroup.le_normalizer
  have hTWN : T ⊔ W ≤ N := sup_le hTN hW
  have : (T.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hTN).mpr le_rfl
  have hrel : T.relIndex (T ⊔ W) = (T ⊓ W).relIndex W := by
    rw [← Subgroup.relIndex_subgroupOf hTWN, Subgroup.subgroupOf_sup hTN hW,
      Subgroup.relIndex_sup_left, Subgroup.relIndex_subgroupOf hW, Subgroup.inf_relIndex_right]
  have h1 := Subgroup.relIndex_mul_card T (T ⊔ W)
  rw [inf_of_le_left le_sup_left] at h1
  have h2 := Subgroup.relIndex_mul_card (T ⊓ W) W
  rw [inf_of_le_left inf_le_right] at h2
  rw [← h1, ← h2, hrel]
  ring

end CFSG.ShultStronglyClosedTI.UnitaryExcluded

namespace CFSG.GH74.GLS.Balance
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_of_pow_mem_of_coprime {O : Subgroup G} {x : G} {n : ℕ}
    (hcop : Nat.Coprime n (orderOf x)) (h : x ^ n ∈ O) : x ∈ O := by
  have hbez := Nat.gcd_eq_gcd_ab n (orderOf x)
  rw [hcop.gcd_eq_one] at hbez
  have hx : x = (x ^ n) ^ (Nat.gcdA n (orderOf x)) := by
    have h1 : x ^ (1 : ℤ) = x ^ ((n : ℤ) * Nat.gcdA n (orderOf x) + (orderOf x : ℤ) * Nat.gcdB n (orderOf x)) := by
      rw [← hbez]; rfl
    rw [zpow_one, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow,
      mul_one] at h1
    exact h1
  rw [hx]
  exact O.zpow_mem h _

end CFSG.GH74.GLS.Balance

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.SignedFacts

public theorem ringChar_ne_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : ringChar K ≠ 2 := by
  intro h
  have : CharP K 2 := ringChar.of_eq h
  exact h2 (CharP.cast_eq_zero K 2)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.SignedFacts

namespace CFSG.GroupTheory
variable {G : Type*} [Group G]

public theorem exists_ne_one_commute_of_normalizes {p : ℕ} [Fact p.Prime] {P O : Subgroup G}
    [Finite O] (hP : IsPGroup p P) (hO : IsPGroup p O) (hO1 : O ≠ ⊥)
    (hn : ∀ g ∈ P, ∀ o ∈ O, g * o * g⁻¹ ∈ O) : ∃ o ∈ O, o ≠ 1 ∧ ∀ g ∈ P, g * o = o * g := by
  let _ : MulAction P O :=
    { smul := fun g o => ⟨(g : G) * o * (g : G)⁻¹, hn g g.2 o o.2⟩
      one_smul := fun o => Subtype.ext (by
        change ((1 : P) : G) * (o : G) * ((1 : P) : G)⁻¹ = o
        rw [Subgroup.coe_one, one_mul, inv_one, mul_one])
      mul_smul := fun a b o => Subtype.ext (by
        change ((a * b : P) : G) * (o : G) * ((a * b : P) : G)⁻¹ =
          (a : G) * ((b : G) * o * (b : G)⁻¹) * (a : G)⁻¹
        rw [Subgroup.coe_mul, mul_inv_rev]
        simp only [mul_assoc]) }
  have h1 : (1 : O) ∈ MulAction.fixedPoints P O := fun g => Subtype.ext (by
    change (g : G) * 1 * (g : G)⁻¹ = 1
    rw [mul_one, mul_inv_cancel])
  have hdvd : p ∣ Nat.card O := by
    obtain ⟨k, hk⟩ := hO.exists_card_eq
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      exact hO1 ((Subgroup.card_eq_one).mp hk)
    rw [hk]
    exact dvd_pow_self p hk0
  obtain ⟨b, hb, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point O hdvd h1
  refine ⟨b, b.2, fun h => hne (Subtype.ext h.symm), fun g hg => ?_⟩
  have e : (g : G) * b * (g : G)⁻¹ = b := congrArg Subtype.val (hb ⟨g, hg⟩)
  calc g * (b : G) = g * b * g⁻¹ * g := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = b * g := by rw [e]

end CFSG.GroupTheory

namespace CFSG.Goldschmidt.Sec82
variable {G : Type*} [Group G]

public theorem odd_card_sup_of_le_normalizer [Finite G] {H N : Subgroup G}
    (hHN : H ≤ Subgroup.normalizer (N : Set G)) (hH : Odd (Nat.card H)) (hN : Odd (Nat.card N)) :
    Odd (Nat.card (H ⊔ N : Subgroup G)) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N)),
    ← Nat.card_congr e.toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv]
  exact (Odd.of_dvd_nat hH (Subgroup.card_quotient_dvd_card _)).mul hN

end CFSG.Goldschmidt.Sec82

namespace CFSG.BrauerLinearThree
variable {G : Type} [Group G]

public theorem isPGroup_of_forall_pow {p : ℕ} {H : Subgroup G} (h : ∀ x ∈ H, x ^ p = 1) :
    IsPGroup p H := fun x => ⟨1, by rw [pow_one]; exact Subtype.ext (by simpa using h x x.2)⟩

end CFSG.BrauerLinearThree

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig

public theorem exists_noncomm_of_card {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hc : ¬ (Nat.card Q).Prime) : ∃ a b : Q, a * b ≠ b * a := by
  by_contra h
  push Not at h
  let _ : CommGroup Q := { ‹Group Q› with mul_comm := fun a b => h a b }
  exact hc (IsSimpleGroup.prime_card (α := Q))

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.UniversalCoverMonster.PointSig

namespace CFSG.RankThree.PartTwo.Sec4.Res6L364

public theorem inv_mem_of_closed {G : Type*} [Group G] [Finite G] {S : Set G} (h1 : (1 : G) ∈ S)
    (hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) {x : G} (hx : x ∈ S) : x⁻¹ ∈ S := by
  have hpow : ∀ n : ℕ, x ^ n ∈ S := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hpos := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [this]; exact hpow _

end CFSG.RankThree.PartTwo.Sec4.Res6L364

namespace CFSG.OddStandard.HigherRank.YamadaG23
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {t : G} {g : G}

omit [Finite G] in
public lemma conj_comm_zpowers {t g v : G} (htg : t * g = g * t) (hgv : g * v = v * g) :
    g * (t * v * t⁻¹) = (t * v * t⁻¹) * g := by
  have hgtinv : g * t⁻¹ = t⁻¹ * g := by
    calc g * t⁻¹ = (t⁻¹ * (t * g)) * t⁻¹ := by group
      _ = (t⁻¹ * (g * t)) * t⁻¹ := by rw [htg]
      _ = t⁻¹ * g := by group
  calc g * (t * v * t⁻¹) = (g * t) * v * t⁻¹ := by group
    _ = (t * g) * v * t⁻¹ := by rw [← htg]
    _ = t * (g * v) * t⁻¹ := by group
    _ = t * (v * g) * t⁻¹ := by rw [hgv]
    _ = t * v * (g * t⁻¹) := by group
    _ = t * v * (t⁻¹ * g) := by rw [hgtinv]
    _ = (t * v * t⁻¹) * g := by group

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.SmallF3.HarrisU33

public theorem commutator_le_of_index_le_two {X : Type*} [Group X] [Finite X]
    (K : Subgroup X) [K.Normal] (hK : K.index ≤ 2) :
    _root_.commutator X ≤ K := by
  rcases Nat.lt_or_ge K.index 2 with hlt | hge
  · have h1 : K.index = 1 := by
      have h0 := K.index_ne_zero_of_finite
      omega
    rw [Subgroup.index_eq_one] at h1
    rw [h1]
    exact le_top
  · have h2 : K.index = 2 := le_antisymm hK hge
    change ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆ ≤ K
    rw [Subgroup.commutator_le]
    intro x _ y _
    have hx2 : x ^ 2 ∈ K := Subgroup.sq_mem_of_index_two h2 x
    have hy2 : y ^ 2 ∈ K := Subgroup.sq_mem_of_index_two h2 y
    have hxy2 : (x * y) ^ 2 ∈ K := Subgroup.sq_mem_of_index_two h2 (x * y)
    have hxinv : x⁻¹ = x * (x ^ 2)⁻¹ := by group
    have hyinv : y⁻¹ = y * (y ^ 2)⁻¹ := by group
    have hconj : y⁻¹ * (x ^ 2)⁻¹ * y ∈ K := by
      simpa using (inferInstance : K.Normal).conj_mem (x ^ 2)⁻¹ (K.inv_mem hx2) y⁻¹
    rw [commutatorElement_def, hxinv, hyinv]
    have hrw : x * y * (x * (x ^ 2)⁻¹) * (y * (y ^ 2)⁻¹) =
        (x * y) ^ 2 * (y⁻¹ * (x ^ 2)⁻¹ * y) * (y ^ 2)⁻¹ := by
      rw [pow_two (x * y)]
      group
    rw [hrw]
    exact K.mul_mem (K.mul_mem hxy2 hconj) (K.inv_mem hy2)

end CFSG.OddStandard.SmallF3.HarrisU33

namespace CFSG.OddTranspositions.PartThree

public theorem commutator_le_of_index_le_two {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    [K.Normal] (h : K.index ≤ 2) : commutator G ≤ K := by
  have hpos : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases (by omega : K.index = 1 ∨ K.index = 2) with h1 | h2
  · rw [Subgroup.index_eq_one] at h1
    rw [h1]
    exact le_top
  · rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    have hcard : Nat.card (G ⧸ K) = 2 := by rw [← Subgroup.index_eq_card]; exact h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (G ⧸ K) := isCyclic_of_prime_card hcard
    infer_instance

end CFSG.OddTranspositions.PartThree

namespace CFSG

public theorem _root_.CFSG.QuasithinUnique.Setup.Family.odd_card_of_pow_three {Z : Type*} [Group Z] [Finite Z] (h : ∀ z : Z, z ^ 3 = 1) :
    Odd (Nat.card Z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 Z := fun z => ⟨1, by rw [pow_one, h z]⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  rw [hn]
  exact Odd.pow (by decide)

end CFSG

namespace CFSG.OddStandard.SmallF3.Omega
open scoped commutatorElement
variable {G : Type} [Group G]

public lemma commutatorElement_mul_right_central {x y b : G} (hbx : x * b = b * x) :
    ⁅x, y * b⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj x y b]
  have h1 : ⁅x, b⁆ = 1 := by
    rw [commutatorElement_def, hbx]
    group
  rw [h1]
  group

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.FinAltW
open Equiv
open Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]

public theorem sign_swap_mul_swap {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    Perm.sign (swap a b * swap c d) = 1 := by
  rw [Perm.sign_mul, Perm.sign_swap hab, Perm.sign_swap hcd]
  rfl

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.FinAltW

namespace CFSG.RankThree.GF2n.Parrott

public theorem commute_of_conj_eq {G : Type*} [Group G] {y j : G}
    (h : y * j * y⁻¹ = j) : j * y = y * j := by
  calc j * y = (y * j * y⁻¹) * y := by rw [h]
    _ = y * j := by group

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.ComponentClassification.UnbalancedLayer
open Subgroup
variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
public theorem orderOf_mk_eq_two {R : Subgroup H} [R.Normal] (hR : Odd (Nat.card R)) {t : H}
    (ht : orderOf t = 2) : orderOf (QuotientGroup.mk' R t) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htR : t ∉ R := fun h => by
    have hdvd := R.orderOf_dvd_natCard h
    rw [ht] at hdvd
    exact (Nat.not_even_iff_odd.mpr hR) (even_iff_two_dvd.mpr hdvd)
  apply orderOf_eq_prime
  · rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  · intro h
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
    exact htR h

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem isPGroup_zpowers {p j : ℕ} {g : Y} (h : g ^ p ^ j = 1) :
    IsPGroup p (Subgroup.zpowers g) := by
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨j, Subtype.ext ?_⟩
  show (g ^ k) ^ p ^ j = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

end CFSG.ClassicalInvolution.Q3

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf6
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem isPGroup_zpowers_of_pow_four {x : G} (h : x ^ 4 = 1) : IsPGroup 2 (Subgroup.zpowers x) := by
  intro g
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
  refine ⟨2, ?_⟩
  apply Subtype.ext
  show (g : G) ^ (2 ^ 2) = 1
  rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  norm_num [h]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf6

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_centralizer_of_normalizer {U : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (U : Set G)) {n : G}
    (hn : n ∈ Subgroup.centralizer (U : Set G)) :
    g * n * g⁻¹ ∈ Subgroup.centralizer (U : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hn ⊢
  intro u hu
  have hv : g⁻¹ * u * g ∈ U := by
    have h1 : g * (g⁻¹ * u * g) * g⁻¹ = u := by group
    exact (Subgroup.mem_normalizer_iff.1 hg (g⁻¹ * u * g)).2 (by rw [h1]; exact hu)
  have key := hn (g⁻¹ * u * g) hv
  calc u * (g * n * g⁻¹) = g * ((g⁻¹ * u * g) * n) * g⁻¹ := by group
    _ = g * (n * (g⁻¹ * u * g)) * g⁻¹ := by rw [key]
    _ = g * n * g⁻¹ * u := by group

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.Semidihedral.Local
universe u
variable {Q : Type u} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem le_of_isPGroup_of_odd_index {L : Subgroup Q} [L.Normal] (hodd : Odd L.index)
    {P : Subgroup Q} (hP : IsPGroup 2 P) : P ≤ L := by
  have hmap := hP.map (QuotientGroup.mk' L)
  rcases hmap.card_eq_or_dvd with h1 | h2
  · have hbot : P.map (QuotientGroup.mk' L) = ⊥ := Subgroup.card_eq_one.mp h1
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    exact hbot
  · exfalso
    have h3 : 2 ∣ L.index := by
      rw [Subgroup.index_eq_card]
      exact h2.trans (Subgroup.card_subgroup_dvd_card _)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h3)

end CFSG.Semidihedral.Local

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148A
open CFSG
variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
public theorem conj_mem_centralizer_iff {J : Subgroup Γ} {z : Γ}
    (hz : z ∈ Subgroup.normalizer (J : Set Γ)) (n : Γ) :
    z * n * z⁻¹ ∈ Subgroup.centralizer (J : Set Γ) ↔ n ∈ Subgroup.centralizer (J : Set Γ) := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro H j hj
    have hj' : z * j * z⁻¹ ∈ (J : Set Γ) := (Subgroup.mem_normalizer_iff.mp hz j).mp hj
    have h1 := H (z * j * z⁻¹) hj'
    calc j * n = z⁻¹ * (z * j * z⁻¹ * (z * n * z⁻¹)) * z := by group
      _ = z⁻¹ * (z * n * z⁻¹ * (z * j * z⁻¹)) * z := by rw [h1]
      _ = n * j := by group
  · intro H h hh
    have hj' : z⁻¹ * h * z ∈ (J : Set Γ) := by
      refine (Subgroup.mem_normalizer_iff.mp hz (z⁻¹ * h * z)).mpr ?_
      have e1 : z * (z⁻¹ * h * z) * z⁻¹ = h := by group
      rw [e1]
      exact hh
    have h1 := H (z⁻¹ * h * z) hj'
    calc h * (z * n * z⁻¹) = z * (z⁻¹ * h * z * n) * z⁻¹ := by group
      _ = z * (n * (z⁻¹ * h * z)) * z⁻¹ := by rw [h1]
      _ = z * n * z⁻¹ * h := by group

end CFSG.RankThree.PartTwo.Sec14.Ronan148A

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111
variable {A : Type*} [Group A]

public theorem mul_comm_of_comm_eq_one {w x : A} (h : w * x * w⁻¹ * x⁻¹ = 1) :
    x * w = w * x := by
  have e : w * x = (w * x * w⁻¹ * x⁻¹) * (x * w) := by group
  rw [h, one_mul] at e
  exact e.symm

end CFSG.LocalAnalysis.RankThreeTheoremC.Hyp111

namespace CFSG.Quasithin.ModH

public theorem exists_central_involution {G : Type*} [Group G] [Finite G] {T : Subgroup G}
    (hTp : IsPGroup 2 T) (hT1 : T ≠ ⊥) :
    ∃ z ∈ T, z ≠ 1 ∧ z * z = 1 ∧ ∀ t ∈ T, z * t = t * z := by
  have hnt : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).2 hT1
  have hZn : Nontrivial (Subgroup.center T) := hTp.center_nontrivial
  have hZp : IsPGroup 2 (Subgroup.center T) :=
    hTp.of_injective (Subgroup.center T).subtype Subtype.val_injective
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hZp
  have he0 : e ≠ 0 := by
    rintro rfl
    have : Nat.card (Subgroup.center T) = 1 := by rw [he, pow_zero]
    exact (Finite.one_lt_card_iff_nontrivial.2 hZn).ne' this
  have hdvd : 2 ∣ Nat.card (Subgroup.center T) := by
    rw [he]
    exact dvd_pow_self 2 he0
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center T) 2 hdvd
  set z : G := (((y : Subgroup.center T) : T) : G) with hz
  have hord : orderOf z = 2 := by
    rw [hz, Subgroup.orderOf_coe, Subgroup.orderOf_coe, hy]
  refine ⟨z, ((y : Subgroup.center T) : T).2, ?_, ?_, fun t ht => ?_⟩
  · intro h1
    rw [h1, orderOf_one] at hord
    exact absurd hord (by norm_num)
  · rw [← sq]
    exact hord ▸ pow_orderOf_eq_one z
  · have := Subgroup.mem_center_iff.1 y.2 ⟨t, ht⟩
    exact (congrArg Subtype.val this).symm

end CFSG.Quasithin.ModH

namespace CFSG.LocalAnalysis.GLTheoremA.H248L227

public theorem commutatorElement_mul_central_right' {K : Type*} [Group K] {a b z : K}
    (hz : z ∈ Subgroup.center K) :
    a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hz' := Subgroup.mem_center_iff.mp hz a⁻¹
  calc a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * (a⁻¹ * z) * z⁻¹ * b⁻¹ := by rw [hz']; group
    _ = a * b * a⁻¹ * b⁻¹ := by group

end CFSG.LocalAnalysis.GLTheoremA.H248L227

namespace CFSG.LocalAnalysis.GLTheoremA.H248L227

public theorem commutatorElement_mul_central' {K : Type*} [Group K] {a b z : K}
    (hz : z ∈ Subgroup.center K) :
    a * z * b * (a * z)⁻¹ * b⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hz' := Subgroup.mem_center_iff.mp hz b
  calc a * z * b * (a * z)⁻¹ * b⁻¹ = a * (b * z) * z⁻¹ * a⁻¹ * b⁻¹ := by rw [hz']; group
    _ = a * b * a⁻¹ * b⁻¹ := by group

end CFSG.LocalAnalysis.GLTheoremA.H248L227

namespace CFSG.ClassicalInvolution.Q3.Q3T
open scoped commutatorElement
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem isPGroup_zpowers_of_pow_eq_one {p k : ℕ} (hp : p.Prime) {g : Y} (hg : g ^ p ^ k = 1) :
    IsPGroup p (Subgroup.zpowers g) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hg)
  exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])

end CFSG.ClassicalInvolution.Q3.Q3T

namespace CFSG

public theorem center_eq_bot_of_isSimpleGroup_of_not_prime {S : Type} [Group S] [IsSimpleGroup S]
    (hS : ¬ (Nat.card S).Prime) : Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · exfalso
    have : IsMulCommutative S := Subgroup.center_eq_top_iff.mp h
    exact hS (Group.is_simple_iff_prime_card.mp ‹IsSimpleGroup S›)

end CFSG

namespace CFSG.RankThree.PartOne.TCF
variable {G : Type*} [Group G]

public theorem exists_orderOf_two_pow {g : G} {k : ℕ} (h : g ^ (2 ^ k) = 1) :
    ∃ j : ℕ, orderOf g = 2 ^ j := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h)
  exact ⟨j, hj⟩

end CFSG.RankThree.PartOne.TCF

namespace CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GF2Type.CenterFour.orderOf_conj_eq' (x g : G) : orderOf (g⁻¹ * x * g) = orderOf x := by
  simpa only [MulAut.conj_apply, inv_inv] using (MulAut.conj g⁻¹).orderOf_eq x

end CFSG

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12
open CFSG.Quasithin
open CFSG.Quasithin.H13
open Matrix
variable {G : Type} [Group G] [Finite G]

public theorem eq_zpowers_of_card_three {A : Subgroup G} (hA : Nat.card ↥A = 3) {x : G} (hx : x ∈ A)
    (hx1 : x ≠ 1) : A = Subgroup.zpowers x ∧ orderOf x = 3 := by
  have h3 : orderOf x = 3 := by
    have hd : orderOf x ∣ 3 := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : ↥A)
      rwa [hA, Subgroup.orderOf_mk] at this
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hx1
    · exact h
  refine ⟨(Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx) ?_).symm, h3⟩
  rw [Nat.card_zpowers, h3, hA]

end CFSG.Quasithin.Vol2.Ch11.SecS.C11AmS.S12

namespace CFSG.Wreathed.ComponentCoverFactorizations

public theorem eq_of_orderOf_eq_two_of_isCyclic {A : Type*} [Group A] [Finite A] [IsCyclic A]
    {u v : A} (hu : orderOf u = 2) (hv : orderOf v = 2) : u = v := by
  classical
  let _ := Fintype.ofFinite A
  have hd : 2 ∣ Fintype.card A := by
    rw [← hu, ← Nat.card_eq_fintype_card]; exact orderOf_dvd_natCard u
  have hcard := IsCyclic.card_orderOf_eq_totient hd
  rw [Nat.totient_two] at hcard
  have hmu : u ∈ Finset.univ.filter (fun a : A => orderOf a = 2) := by simp [hu]
  have hmv : v ∈ Finset.univ.filter (fun a : A => orderOf a = 2) := by simp [hv]
  exact Finset.card_le_one.mp hcard.le u hmu v hmv

end CFSG.Wreathed.ComponentCoverFactorizations

namespace CFSG.RankThree.PartTwo.Late
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem not_mem_of_isPGroup_two {P : Subgroup G} (hP : IsPGroup 2 P) {x : G}
    (hx : orderOf x = 3) : x ∉ P := by
  intro hxP
  obtain ⟨k, hk⟩ := hP ⟨x, hxP⟩
  have h1 : x ^ 2 ^ k = 1 := by
    have := congrArg Subtype.val hk
    simpa using this
  have h2 : 3 ∣ 2 ^ k := by
    rw [← hx]
    exact orderOf_dvd_of_pow_eq_one h1
  have h3 : (3 : ℕ) ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2
  norm_num at h3

end CFSG.RankThree.PartTwo.Late

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD309M
variable {K : Type} [Field K]

public theorem pow_five_of_orderOf {ζ : Kˣ} (h : orderOf ζ = 5) : ζ ^ 5 = 1 := by
  rw [← h]
  exact pow_orderOf_eq_one ζ

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD309M

namespace CFSG.ComponentClassification.GrSLit.HeSN
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem eq_zpowers_of_card_two {H : Subgroup X} (hH : Nat.card H = 2) {f : X} (hfH : f ∈ H)
    (hf1 : f ≠ 1) : H = zpowers f := by
  have hf2 : orderOf f = 2 := by
    have h1 := Subgroup.orderOf_dvd_natCard H hfH
    rw [hH] at h1
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hf1
    · exact h
  exact (eq_of_le_of_card_ge (zpowers_le.mpr hfH) (by rw [Nat.card_zpowers, hf2, hH])).symm

end CFSG.ComponentClassification.GrSLit.HeSN

namespace CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent.OutFacts
open Subgroup
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
public theorem isPGroup_zpowers {p : ℕ} [Fact p.Prime] {c : A} {n : ℕ} (hc : c ^ (p ^ n) = 1) :
    IsPGroup p (zpowers c) := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one hc)
  exact IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])

end CFSG.LocalAnalysis.RankThreeTheoremC.RankOneCent.OutFacts

namespace CFSG.RankThree.PartTwo.Sec12.Hering129KEa

public theorem isPGroup_sup_of_le_normalizer {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    {F B : Subgroup P} (hF : IsPGroup p F) (hB : IsPGroup p B)
    (hBF : B ≤ Subgroup.normalizer (F : Set P)) : IsPGroup p ↥(F ⊔ B) :=
  hF.to_sup_of_normal_left' hB hBF

end CFSG.RankThree.PartTwo.Sec12.Hering129KEa

namespace CFSG.Quasithin.Vol2.Ch10.SecC.KRS
open scoped Pointwise
variable {G : Type} [Group G]

public theorem eq_one_of_two_three {g : G} {m n : ℕ} (h2 : g ^ 2 ^ m = 1) (h3 : g ^ 3 ^ n = 1) :
    g = 1 := by
  have h1 : orderOf g ∣ 2 ^ m := orderOf_dvd_of_pow_eq_one h2
  have h1' : orderOf g ∣ 3 ^ n := orderOf_dvd_of_pow_eq_one h3
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow m n (by norm_num)) h1 h1')

end CFSG.Quasithin.Vol2.Ch10.SecC.KRS

namespace CFSG.EvenSporadicStandard.TwoHS.GH312

public lemma mem_centralizer_singleton_iff_conj {G : Type*} [Group G] {u x : G} :
    x ∈ Subgroup.centralizer ({u} : Set G) ↔ MulAut.conj u x = x := by
  rw [Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply]
  constructor
  · intro h
    calc u * x * u⁻¹ = (x * u) * u⁻¹ := by rw [h]
      _ = x := by group
  · intro h
    calc x * u = (u * x * u⁻¹) * u := by rw [h]
      _ = u * x := by group

end CFSG.EvenSporadicStandard.TwoHS.GH312

namespace CFSG.ClassicalInvolution.NDB.Lift

public theorem isPGroup_sup_of_commute {M : Type*} [Group M] {A B : Subgroup M} (hA : IsPGroup 2 A)
    (hB : IsPGroup 2 B) (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : IsPGroup 2 ↥(A ⊔ B) :=
  hA.to_sup_of_normal_right' hB fun a ha =>
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (hAB a ha b hb).symm)

end CFSG.ClassicalInvolution.NDB.Lift

namespace CFSG.CGT.PushingUpLit.BHS

public theorem sign_eq_one_of_odd_orderOf {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (h : Odd (orderOf σ)) : Equiv.Perm.sign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · exact h1
  · have h2 := congrArg Equiv.Perm.sign (pow_orderOf_eq_one σ)
    rw [map_pow, h1, h.neg_one_pow, map_one] at h2
    exact absurd h2 (by decide)

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.ClassicalInvolution.Sp62Rec
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_centralizer_singleton {b z x : G}
    (hx : x ∈ Subgroup.centralizer ({z} : Set G)) :
    b * x * b⁻¹ ∈ Subgroup.centralizer ({b * z * b⁻¹} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  calc (b * x * b⁻¹) * (b * z * b⁻¹) = b * (x * z) * b⁻¹ := by group
    _ = b * (z * x) * b⁻¹ := by rw [hx]
    _ = (b * z * b⁻¹) * (b * x * b⁻¹) := by group

end CFSG.ClassicalInvolution.Sp62Rec

namespace CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G]

public theorem _root_.CFSG.AGLEmbeddingD2.exists_eq_zpowers_of_card_three [Finite G] {H : Subgroup G} (h : Nat.card H = 3) :
    ∃ b ∈ H, b ≠ 1 ∧ H = Subgroup.zpowers b := by
  have hne : ∃ x ∈ H, x ≠ 1 := by
    by_contra hc
    push Not at hc
    have hbot : H = ⊥ := (Subgroup.eq_bot_iff_forall H).mpr hc
    rw [hbot, Subgroup.card_bot] at h
    exact absurd h (by norm_num)
  obtain ⟨x, hxH, hx1⟩ := hne
  have hzle : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr hxH
  have hdvd : Nat.card (Subgroup.zpowers x) ∣ 3 := by
    rw [← h]
    exact Subgroup.card_dvd_of_le hzle
  rw [Nat.card_zpowers] at hdvd
  have h3 : orderOf x = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact h1
  refine ⟨x, hxH, hx1, ?_⟩
  have hcard : Nat.card H ≤ Nat.card (Subgroup.zpowers x) :=
    le_of_eq (by rw [Nat.card_zpowers, h3, h])
  exact (Subgroup.eq_of_le_of_card_ge hzle hcard).symm

end CFSG.RankThree.PartTwo.Sec21

namespace CFSG.Quasithin.H13.L3312.NQ
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem mulAut_comm_of_isCyclic {X : Type} [Group X] [IsCyclic X] (σ τ : MulAut X) :
    σ * τ = τ * σ := by
  apply (IsCyclic.mulAutMulEquiv X).injective
  rw [map_mul, map_mul, mul_comm]

end CFSG.Quasithin.H13.L3312.NQ

namespace CFSG.GH74.Uniqueness.SU.SU8.Setup

public theorem eq_one_of_pow_odd {M : Type*} [Monoid M] {u : M} {k m : ℕ} (hk : u ^ (2 ^ k) = 1)
    (hm : u ^ m = 1) (hodd : Odd m) : u = 1 := by
  have h1 : orderOf u ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
  have h2 : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hc : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  have h3 : orderOf u = 1 := Nat.Coprime.eq_one_of_dvd (hc.coprime_dvd_left h1) h2
  exact orderOf_eq_one_iff.mp h3

end CFSG.GH74.Uniqueness.SU.SU8.Setup

namespace CFSG.Quasithin.H13
open scoped Pointwise
variable {G : Type} [Group G]

public theorem odd_card_sup [Finite G] {D B : Subgroup G} (hBD : B ≤ Subgroup.normalizer (D : Set G))
    (hD : Odd (Nat.card D)) (hB : Odd (Nat.card B)) : Odd (Nat.card ↥(D ⊔ B)) := by
  have hDX : D ≤ D ⊔ B := le_sup_left
  have hBX : B ≤ D ⊔ B := le_sup_right
  have : (D.subgroupOf (D ⊔ B)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hDX).mpr (sup_le Subgroup.le_normalizer hBD)
  have htop : B.subgroupOf (D ⊔ B) ⊔ D.subgroupOf (D ⊔ B) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hBX hDX, sup_comm, Subgroup.subgroupOf_self]
  have h1 := Subgroup.card_mul_index (D.subgroupOf (D ⊔ B))
  have h2 : (D.subgroupOf (D ⊔ B)).index =
      (D.subgroupOf (D ⊔ B)).relIndex (B.subgroupOf (D ⊔ B)) := by
    rw [← Subgroup.relIndex_sup_right, htop, Subgroup.relIndex_top_right]
  have hcD : Nat.card ↥(D.subgroupOf (D ⊔ B)) = Nat.card D :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDX).toEquiv
  have hcB : Nat.card ↥(B.subgroupOf (D ⊔ B)) = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBX).toEquiv
  have h3 : (D.subgroupOf (D ⊔ B)).relIndex (B.subgroupOf (D ⊔ B)) ∣ Nat.card B := by
    rw [← hcB]
    exact Subgroup.relIndex_dvd_card _ _
  rw [← h1, hcD, h2]
  exact hD.mul (Odd.of_dvd_nat hB h3)

end CFSG.Quasithin.H13

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem inv_pow_mul_pow_mem {L : Subgroup G} {x l : G}
    (hx : x ∈ Subgroup.normalizer (L : Set G)) (hl : l ∈ L) (n : ℕ) :
    (x ^ n)⁻¹ * (x * l) ^ n ∈ L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx' : x⁻¹ ∈ Subgroup.normalizer (L : Set G) := Subgroup.inv_mem _ hx
    have h1 := (Subgroup.mem_normalizer_iff.mp hx' _).mp ih
    have e : (x ^ (n + 1))⁻¹ * (x * l) ^ (n + 1) =
        x⁻¹ * ((x ^ n)⁻¹ * (x * l) ^ n) * x⁻¹⁻¹ * l := by
      rw [pow_succ, pow_succ]
      group
    rw [e]
    exact L.mul_mem h1 hl

end CFSG.ABGTheoremB

namespace CFSG.CGT.PushingUpLit.A4.L35
variable {G : Type} [Group G] [Finite G]

public theorem even_card_of_isPGroup {R : Subgroup G} (hR2 : IsPGroup 2 R) (hR1 : R ≠ ⊥) :
    Even (Nat.card R) := by
  obtain ⟨m, hm⟩ := hR2.exists_card_eq
  rw [hm]
  have : m ≠ 0 := by
    rintro rfl
    apply hR1
    rw [pow_zero] at hm
    exact Subgroup.card_eq_one.1 hm
  exact (Nat.even_pow' this).2 even_two

end CFSG.CGT.PushingUpLit.A4.L35

namespace CFSG.AGLEmbedding.LeviBlock

public theorem dvd_of_dvd_two_pow_mul {p a m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 2 ^ a * m) :
    p ∣ m :=
  (Nat.Coprime.pow_right a ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).dvd_of_dvd_mul_left h

end CFSG.AGLEmbedding.LeviBlock

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma le_normalizer_of_commutator_le {H N C : Subgroup G} (h : ⁅H, N⁆ ≤ C)
    (hC : C ≤ N) : H ≤ Subgroup.normalizer N := by
  rw [Subgroup.le_normalizer_iff]
  intro h' hh n hn
  have h1 : ⁅h', n⁆ ∈ ⁅H, N⁆ := Subgroup.commutator_mem_commutator hh hn
  have h2 : ⁅h', n⁆ ∈ N := hC (h h1)
  have hmul : h' * n * h'⁻¹ = ⁅h', n⁆ * n := by
    rw [commutatorElement_def]; group
  rw [hmul]
  exact N.mul_mem h2 hn

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral

public theorem conj_mul_conj {G : Type*} [Group G] (a b v : G) :
    a * b * v * (a * b)⁻¹ = a * (b * v * b⁻¹) * a⁻¹ := by group

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG.ComponentClassification.GSThmB.A10Side

public theorem exists_fixed_lift {X : Type} [Group X] [Finite X] (β : MulAut X)
    (hβ : ∀ y, β (β y) = y) {N : Subgroup X} (hN : ∀ n ∈ N, β n ∈ N) (hodd : Odd (Nat.card N))
    (x : X) (hx : x⁻¹ * β x ∈ N) : ∃ y : X, β y = y ∧ x⁻¹ * y ∈ N := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hmapS : ∀ y : X, x⁻¹ * y ∈ N → x⁻¹ * β y ∈ N := by
    intro y hy
    have h1 : β (x⁻¹ * y) ∈ N := hN _ hy
    rw [map_mul, map_inv] at h1
    have h2 : x⁻¹ * β y = (x⁻¹ * β x) * ((β x)⁻¹ * β y) := by group
    rw [h2]
    exact N.mul_mem hx h1
  let σ : Equiv.Perm {y : X // x⁻¹ * y ∈ N} :=
    { toFun := fun y => ⟨β y.1, hmapS y.1 y.2⟩
      invFun := fun y => ⟨β y.1, hmapS y.1 y.2⟩
      left_inv := fun y => Subtype.ext (hβ y.1)
      right_inv := fun y => Subtype.ext (hβ y.1) }
  have hσ2 : σ ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    ext y
    exact hβ y.1
  have hS : Fintype.card {y : X // x⁻¹ * y ∈ N} = Nat.card N := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun y => ⟨x⁻¹ * y.1, y.2⟩
        invFun := fun n => ⟨x * n.1, by simp [n.2]⟩
        left_inv := fun y => Subtype.ext (by simp)
        right_inv := fun n => Subtype.ext (by simp) }
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq (p := 2) (n := 1) hσ2
  rw [hS] at hmod
  obtain ⟨y, hy⟩ : σ.supportFinsetᶜ.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0' : σ.supportFinsetᶜ.card = 0 := by omega
    rw [h0'] at hmod
    obtain ⟨k, hk⟩ := hodd
    unfold Nat.ModEq at hmod
    omega
  rw [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, not_not] at hy
  exact ⟨y.1, congrArg Subtype.val hy, y.2⟩

end CFSG.ComponentClassification.GSThmB.A10Side

namespace CFSG.ComponentClassification.UnbalancedAltSeven
open Subgroup
variable {E : Type*} [Group E]

public theorem mem_zpowers_of_orderOf_eq_two {z : E} (hz : orderOf z = 2) {g : E} :
    g ∈ zpowers z ↔ g = 1 ∨ g = z := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 h
    rw [← zpow_mod_orderOf, hz, Nat.cast_ofNat]
    rcases Int.emod_two_eq k with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

end CFSG.ComponentClassification.UnbalancedAltSeven

namespace CFSG.Quasithin.H13.F431.TwoF4

public theorem commutator_eq_self_of_simple {G : Type*} [Group G] (R : Subgroup G) [IsSimpleGroup ↥R]
    (hn : ∃ x y : ↥R, x * y ≠ y * x) : ⁅R, R⁆ = R := by
  have hW : ⁅(⊤ : Subgroup ↥R), (⊤ : Subgroup ↥R)⁆ = ⊤ := by
    rcases (Subgroup.commutator_normal (⊤ : Subgroup ↥R) ⊤).eq_bot_or_eq_top with h | h
    · exfalso
      obtain ⟨x, y, hxy⟩ := hn
      apply hxy
      have hmem : ⁅x, y⁆ ∈ ⁅(⊤ : Subgroup ↥R), (⊤ : Subgroup ↥R)⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
      exact hmem
    · exact h
  have h2 : ⁅R, R⁆ = Subgroup.map R.subtype ⁅(⊤ : Subgroup ↥R), (⊤ : Subgroup ↥R)⁆ := by
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [h2, hW, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end CFSG.Quasithin.H13.F431.TwoF4

namespace CFSG.RankThree.S4Free

public theorem _root_.CFSG.two_dvd_card_of_ne_bot {G : Type*} [Group G] [Finite G] {Q : Subgroup G}
    (hQ : IsPGroup 2 Q) (hQ1 : Q ≠ ⊥) : 2 ∣ Nat.card Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).2 hQ1
  obtain ⟨n, hn, hcard⟩ := hQ.nontrivial_iff_card.1 this
  rw [hcard]
  exact dvd_pow_self 2 hn.ne'

end CFSG.RankThree.S4Free

namespace CFSG.Goldschmidt
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem isPGroup_zpowers_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime] {x : G} {k : ℕ}
    (hk : x ^ (p ^ k) = 1) : IsPGroup p (Subgroup.zpowers x) := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hk)
  exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])

end CFSG.Goldschmidt

namespace CFSG.RankThree
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.Sp48Cfg.zpowers_inf_eq_bot {q : ℕ} (hq : q.Prime) {v : G} (hv : orderOf v = q)
    {S : Subgroup G} (hvS : v ∉ S) : zpowers v ⊓ S = ⊥ := by
  have hdvd : Nat.card (zpowers v ⊓ S : Subgroup G) ∣ q := by
    rw [← hv, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
  · exact Subgroup.card_eq_one.mp h1
  · exfalso
    have heq : zpowers v ⊓ S = zpowers v :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq', Nat.card_zpowers, hv])
    exact hvS ((le_of_eq heq.symm).trans inf_le_right (mem_zpowers v))

end CFSG.RankThree

namespace CFSG.ComponentClassification.RankTwoClassical
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
public theorem orderOf_conj' {M : Type*} [Group M] (x b : M) : orderOf (b * x * b⁻¹) = orderOf x := by
  rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]

end CFSG.ComponentClassification.RankTwoClassical
