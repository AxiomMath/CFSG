module

public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.SignalizerFunctorTheorem.Quadratic

@[expose] def IsElemAb (p : ℕ) {G : Type*} [Group G] (E : Subgroup G) : Prop :=
  CFSG.Open.IsElemAbelian p E

@[expose] def IsSyl (p : ℕ) {G : Type*} [Group G] (T U : Subgroup G) : Prop :=
  ∃ P : Sylow p U, (P : Subgroup U).map U.subtype = T

abbrev LGL (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] := V ≃ₗ[ZMod p] V

instance {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Finite (LGL p V) :=
  Finite.of_injective (fun f : LGL p V => (f : V → V)) fun _ _ h => LinearEquiv.ext (congrFun h)

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

@[expose] def fixSub (A : Subgroup (LGL p V)) : Submodule (ZMod p) V where
  carrier := {v | ∀ a ∈ A, a v = v}
  add_mem' := fun {x y} hx hy a ha => by rw [map_add, hx a ha, hy a ha]
  zero_mem' := fun a _ => map_zero a
  smul_mem' := fun c x hx a ha => by rw [map_smul, hx a ha]

@[expose] def commSub (A : Subgroup (LGL p V)) : Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {w | ∃ a ∈ A, ∃ v : V, w = a v - v}

@[expose] def QOne (A : Subgroup (LGL p V)) : Prop :=
  ∀ B : Subgroup (LGL p V), B ≤ A →
    Nat.card B * Nat.card (fixSub B) ≤ Nat.card A * Nat.card (fixSub A)

@[expose] def IsAV (H A : Subgroup (LGL p V)) : Prop :=
  A ≤ H ∧ IsElemAb p A ∧ QOne A

@[expose] def IsAVMin (H A : Subgroup (LGL p V)) : Prop :=
  IsAV H A ∧ commSub A ≠ ⊥ ∧
    ∀ B : Subgroup (LGL p V), IsAV H B → commSub B ≠ ⊥ → B ≤ A → B = A

@[expose] def blk (H A : Subgroup (LGL p V)) : Subgroup (LGL p V) :=
  ⨆ h ∈ H, A.map (MulAut.conj h).toMonoidHom

@[expose] def cj (g : LGL p V) (A : Subgroup (LGL p V)) : Subgroup (LGL p V) :=
  A.map (MulAut.conj g).toMonoidHom

structure IsBlock (p : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (E : Subgroup (LGL p V)) : Prop where
  card_comm : Nat.card (commSub E) = p ^ 2
  faithful : ∀ g ∈ E, (∀ w ∈ commSub E, g w = w) → g = 1
  card : Nat.card E = p * (p ^ 2 - 1)
  gen : ∃ A ≤ E, Nat.card A = p ∧ ⨆ e ∈ E, cj e A = E

structure IsBlockSystem (p : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (𝓔 : Set (Subgroup (LGL p V))) : Prop where
  isBlock : ∀ E ∈ 𝓔, IsBlock p E
  commute : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ≠ E' → ∀ g ∈ E, ∀ g' ∈ E', g * g' = g' * g
  trivial_on : ∀ E ∈ 𝓔, ∀ E' ∈ 𝓔, E ≠ E' → ∀ g ∈ E, ∀ w ∈ commSub E', g w = w
  indep : iSupIndep (fun E : 𝓔 => commSub (E : Subgroup (LGL p V)))

structure Hyp (H : Subgroup (LGL p V)) : Prop where
  solvable : Group.IsSolvable H
  noP : ∀ N : Subgroup (LGL p V), N ≤ H → (N.subgroupOf H).Normal → IsPGroup p N → N = ⊥

@[expose] def blocks (H : Subgroup (LGL p V)) : Set (Subgroup (LGL p V)) :=
  {E | ∃ A, IsAVMin H A ∧ E = blk H A}

@[expose] def Qp (p : ℕ) {G : Type*} [Group G] (H : Subgroup G) : Subgroup G :=
  ⨆ (N : Subgroup G) (_ : N ≤ H ∧ (N.subgroupOf H).Normal ∧ Nat.Coprime p (Nat.card N)), N

@[expose] def rp (p : ℕ) : ℕ := if p = 2 then 3 else 2

@[expose] def kerOn (H : Subgroup (LGL p V)) (W : Submodule (ZMod p) V) : Subgroup (LGL p V) where
  carrier := {g | g ∈ H ∧ ∀ w ∈ W, g w = w}
  one_mem' := ⟨H.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨H.mul_mem ha.1 hb.1, fun w hw => by
      change a (b w) = w
      rw [hb.2 w hw, ha.2 w hw]⟩
  inv_mem' := fun {a} ha =>
    ⟨H.inv_mem ha.1, fun w hw => by
      conv_lhs => rw [← ha.2 w hw]
      exact a.symm_apply_apply w⟩

end CFSG.SignalizerFunctorTheorem.Quadratic

end

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem cj_zpowers (g a : LGL 2 V) :
    cj g (Subgroup.zpowers a) = Subgroup.zpowers (g * a * g⁻¹) := by
  unfold cj
  rw [MonoidHom.map_zpowers]
  rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem w183b2_fixSub_sup (A B : Subgroup (LGL 2 V)) :
    fixSub (A ⊔ B) = fixSub A ⊓ fixSub B := by
  refine le_antisymm ?_ ?_
  · intro v hv
    exact ⟨fun a ha => hv a (Subgroup.mem_sup_left ha),
      fun b hb => hv b (Subgroup.mem_sup_right hb)⟩
  · intro v hv
    let S : Subgroup (LGL 2 V) :=
      { carrier := {g | g v = v}
        one_mem' := rfl
        mul_mem' := by
          intro a b ha hb
          show a (b v) = v
          rw [hb, ha]
        inv_mem' := by
          intro a ha
          show a⁻¹ v = v
          calc a⁻¹ v = a⁻¹ (a v) := by rw [ha]
            _ = v := LinearEquiv.symm_apply_apply a v }
    have hle : A ⊔ B ≤ S :=
      sup_le (fun a ha => hv.1 a ha) (fun b hb => hv.2 b hb)
    exact fun g hg => hle hg

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open scoped IsMulCommutative commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

public theorem w183_finite_lgl : Finite (LGL 2 V) :=
  Finite.of_injective (fun _e : LGL 2 V => fun v : V => _e v)
    (fun _e _f h => LinearEquiv.ext (congrFun h))

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.kpack_mem_normalizer_iff_cj_eq {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    {g : LGL 2 W} {A : Subgroup (LGL 2 W)} :
    g ∈ Subgroup.normalizer (A : Set (LGL 2 W)) ↔ cj g A = A :=
  Subgroup.mem_normalizer_iff_map_conj_eq

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem w183two_le_normalizer_of_comm {A B : Subgroup (LGL 2 V)}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    A ≤ Subgroup.normalizer (B : Set (LGL 2 V)) := by
  rw [Subgroup.le_normalizer_iff]
  intro a ha b hb
  rw [h a ha b hb, mul_assoc, mul_inv_cancel, mul_one]
  exact hb

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.SignalizerFunctorTheorem.Quadratic
open Subgroup
open scoped MatrixGroups
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

omit [Finite W] in
public theorem pgl_mem_fixSub_zpowers {x : LGL 2 W} {u : W} (hxu : x u = u) :
    u ∈ fixSub (Subgroup.zpowers x) := by
  intro z hz
  let H : Subgroup (LGL 2 W) :=
    { carrier := {z | z u = u}
      mul_mem' := fun {p q} hp hq => by
        have hp' : p u = u := hp
        have hq' : q u = u := hq
        change (p * q) u = u
        rw [mul_apply_eq_comp, hq', hp']
      one_mem' := rfl
      inv_mem' := fun {p} hp => by
        have hp' : p u = u := hp
        have h := LinearEquiv.symm_apply_apply p u
        rwa [hp'] at h }
  exact Subgroup.zpowers_le.2 (show x ∈ H from hxu) hz

end CFSG.LocalAnalysis.WeakClosure81
