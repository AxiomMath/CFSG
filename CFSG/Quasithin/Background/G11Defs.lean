module

public import CFSG.Quasithin.Vol2.Ch12Sec8NonabG112Def

public section

namespace CFSG.Quasithin

open CFSG.Open

namespace G11

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

abbrev GLV (V : Type) [AddCommGroup V] [Module (ZMod 2) V] : Type := V ≃ₗ[ZMod 2] V

@[expose] def Invariant (K : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ k ∈ K, ∀ u ∈ U, k u ∈ U

@[expose] def fixedSpace (K : Subgroup (GLV V)) : Submodule (ZMod 2) V where
  carrier := {v | ∀ k ∈ K, k v = v}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero k
  smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk]

@[expose] def commSpace (K : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) :
    Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) {w | ∃ k ∈ K, ∃ u ∈ U, w = k u - u}

@[expose] def conjSub (g : GLV V) (U : Submodule (ZMod 2) V) : Submodule (ZMod 2) V :=
  U.map (g : V →ₗ[ZMod 2] V)

@[expose] def centralizerOn (K : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) :
    Subgroup (GLV V) where
  carrier := {k | k ∈ K ∧ ∀ u ∈ U, k u = u}
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, fun u hu => by
    show a (b u) = u
    rw [hb.2 u hu, ha.2 u hu]⟩
  one_mem' := ⟨K.one_mem, fun u _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, fun u hu => by
    show a.symm u = u
    rw [LinearEquiv.symm_apply_eq]
    exact (ha.2 u hu).symm⟩

@[expose] def stabilizerOf (K : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) :
    Subgroup (GLV V) where
  carrier := {k | k ∈ K ∧ conjSub k U = U}
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
    have h1 : Submodule.map (b : V →ₗ[ZMod 2] V) U = U := hb.2
    have h2 : Submodule.map (a : V →ₗ[ZMod 2] V) U = U := ha.2
    show Submodule.map ((a * b : GLV V) : V →ₗ[ZMod 2] V) U = U
    calc Submodule.map ((a * b : GLV V) : V →ₗ[ZMod 2] V) U
        = Submodule.map (a : V →ₗ[ZMod 2] V) (Submodule.map (b : V →ₗ[ZMod 2] V) U) := by
          rw [← Submodule.map_comp]
          rfl
      _ = U := by rw [h1, h2]⟩
  one_mem' := ⟨K.one_mem, by
    show Submodule.map ((1 : GLV V) : V →ₗ[ZMod 2] V) U = U
    exact Submodule.map_id U⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
    have h2 : Submodule.map (a : V →ₗ[ZMod 2] V) U = U := ha.2
    have hid : ((a⁻¹ : GLV V) : V →ₗ[ZMod 2] V) ∘ₗ (a : V →ₗ[ZMod 2] V) = LinearMap.id := by
      ext v
      simp
    show Submodule.map ((a⁻¹ : GLV V) : V →ₗ[ZMod 2] V) U = U
    calc Submodule.map ((a⁻¹ : GLV V) : V →ₗ[ZMod 2] V) U
        = Submodule.map ((a⁻¹ : GLV V) : V →ₗ[ZMod 2] V)
            (Submodule.map (a : V →ₗ[ZMod 2] V) U) := by rw [h2]
      _ = Submodule.map (((a⁻¹ : GLV V) : V →ₗ[ZMod 2] V) ∘ₗ (a : V →ₗ[ZMod 2] V)) U := by
          rw [← Submodule.map_comp]
      _ = U := by rw [hid, Submodule.map_id]⟩

@[expose] def IrrSec (K : Subgroup (GLV V)) (C L : Submodule (ZMod 2) V) : Prop :=
  C < L ∧ ∀ J : Submodule (ZMod 2) V, Invariant K J → C ≤ J → J ≤ L → J = C ∨ J = L

@[expose] def IsIrr (K : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) : Prop :=
  Invariant K U ∧ IrrSec K ⊥ U

@[expose] def IrrPlus (K : Subgroup (GLV V)) (I : Submodule (ZMod 2) V) : Prop :=
  Invariant K I ∧ commSpace K I = I ∧ IrrSec K (fixedSpace K ⊓ I) I

@[expose] def HIso (K : Subgroup (GLV V)) (I J : Submodule (ZMod 2) V) : Prop :=
  ∃ φ : I ≃ₗ[ZMod 2] J, ∀ k ∈ K, ∀ i j : I, k (i : V) = (j : V) →
    k ((φ i : J) : V) = ((φ j : J) : V)

@[expose] def Homogeneous (K : Subgroup (GLV V)) : Prop :=
  ∀ I J : Submodule (ZMod 2) V, IrrPlus K I → IrrPlus K J → HIso K I J

@[expose] def FaithfulOn (K : Subgroup (GLV V)) (I : Submodule (ZMod 2) V) : Prop :=
  centralizerOn K I = ⊥

@[expose] def SelfDual (K : Subgroup (GLV V)) (I : Submodule (ZMod 2) V) : Prop :=
  ∃ f : LinearMap.BilinForm (ZMod 2) I, f.Nondegenerate ∧
    ∀ k ∈ K, ∀ i j i' j' : I, k (i : V) = (i' : V) → k (j : V) = (j' : V) → f i' j' = f i j

@[expose] def AutAll (K : Subgroup (GLV V)) (I : Submodule (ZMod 2) V) : Prop :=
  ∀ g : I ≃ₗ[ZMod 2] I, ∃ k ∈ K, ∀ i : I, k (i : V) = ((g i : I) : V)

@[expose] def Isotropic (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, B u u' = 0

@[expose] def NondegOn (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ u ∈ U, (∀ w ∈ U, B u w = 0) → u = 0

@[expose] def perp (B : LinearMap.BilinForm (ZMod 2) V) (v : V) : Submodule (ZMod 2) V :=
  LinearMap.ker (B v)

@[expose] def InducesTransvection (x : GLV V) (U : Submodule (ZMod 2) V) (c : V) : Prop :=
  (∀ u ∈ U, x u - u ∈ Submodule.span (ZMod 2) {c}) ∧ ∃ u ∈ U, x u ≠ u

@[expose] def FullTransvections (Y : Subgroup (GLV V)) (U : Submodule (ZMod 2) V) (c : V)
    (hc : c ∈ U) : Prop :=
  (∀ y ∈ Y, ∃ f : U →ₗ[ZMod 2] ZMod 2, f ⟨c, hc⟩ = 0 ∧ ∀ u : U, y (u : V) = (u : V) + f u • c) ∧
    ∀ f : U →ₗ[ZMod 2] ZMod 2, f ⟨c, hc⟩ = 0 →
      ∃ y ∈ Y, ∀ u : U, y (u : V) = (u : V) + f u • c

@[expose] def normalClosure (Γ L : Subgroup (GLV V)) : Subgroup (GLV V) :=
  Subgroup.closure {x | ∃ γ ∈ Γ, ∃ l ∈ L, x = γ * l * γ⁻¹}

@[expose] noncomputable def numConjugates (Γ L : Subgroup (GLV V)) : ℕ :=
  Set.ncard {M : Subgroup (GLV V) | ∃ γ ∈ Γ, M = L.map (MulAut.conj γ).toMonoidHom}

@[expose] def IsA5Module (L : Subgroup (GLV V)) (I : Submodule (ZMod 2) V) : Prop :=
  ∃ (φ : ↥L ≃* ↥(alternatingGroup (Fin 5))) (ψ : ↥I ≃ₗ[ZMod 2] ↥(permCore 5)),
    ∀ (γ : ↥L) (v w : ↥I), (w : V) = (γ : GLV V) (v : V) →
      (ψ w : Fin 5 → ZMod 2) =
        permAct ((φ γ : ↥(alternatingGroup (Fin 5))) : Equiv.Perm (Fin 5)) (ψ v)

end G11

end CFSG.Quasithin

end

namespace CFSG.Quasithin.G11.Canon.F4Tensor
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.Quasithin.SzN31.SmD6Heis.apply_cube {c : GLV V} (hc3 : c ^ 3 = 1) (v : V) : c (c (c v)) = v := by
  have h := congrArg (fun g : GLV V => g v) hc3
  simpa [pow_three, mul_apply_eq_comp] using h

end CFSG.Quasithin.G11.Canon.F4Tensor

namespace CFSG.Quasithin.G11.Canon.F4Tensor
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem inv_apply_of_cube {c : GLV V} (hc3 : c ^ 3 = 1) (v : V) : c⁻¹ v = c (c v) := by
  have h : c⁻¹ = c * c :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← pow_three']; exact hc3)
  rw [h]
  rfl

end CFSG.Quasithin.G11.Canon.F4Tensor

namespace CFSG.CGT.Foote82.BridgeG
open CFSG.Quasithin.G11
open scoped commutatorElement

public theorem normalClosure_conj_mem {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {Γ L : Subgroup (GLV V)} {γ x : GLV V} (hγ : γ ∈ Γ) (hx : x ∈ normalClosure Γ L) :
    γ * x * γ⁻¹ ∈ normalClosure Γ L := by
  unfold normalClosure at hx ⊢
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨γ', hγ', l, hl, rfl⟩ := hy
    exact Subgroup.subset_closure ⟨γ * γ', Γ.mul_mem hγ hγ', l, hl, by group⟩
  | one => simp
  | mul y z _ _ hy hz =>
    have : γ * (y * z) * γ⁻¹ = (γ * y * γ⁻¹) * (γ * z * γ⁻¹) := by group
    rw [this]; exact mul_mem hy hz
  | inv y _ hy =>
    have : γ * y⁻¹ * γ⁻¹ = (γ * y * γ⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hy

end CFSG.CGT.Foote82.BridgeG

namespace CFSG.CGT.Foote82.BAS
open CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem glv_mul_apply (a b : GLV V) (v : V) : (a * b) v = a (b v) := rfl

end CFSG.CGT.Foote82.BAS

namespace CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem eq_one_of_fixes_isCompl {I J : Submodule (ZMod 2) V} (h : IsCompl I J) {g : GLV V}
    (hI : ∀ v ∈ I, g v = v) (hJ : ∀ v ∈ J, g v = v) : g = 1 := by
  ext v
  have hv : v ∈ I ⊔ J := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, hI a ha, hJ b hb]
  simp

end CFSG.Quasithin.G11

namespace CFSG.Quasithin.G11.SzG11S.M12Vec
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

public theorem finite_glv : Finite (GLV V) :=
  Finite.of_injective (fun f : GLV V => (f : V → V)) fun _ _ h => LinearEquiv.ext (congrFun h)

end CFSG.Quasithin.G11.SzG11S.M12Vec

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Quasithin.G11
open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem normalClosure_mono' {Γ Γ' L L' : Subgroup (GLV V)} (hΓ : Γ ≤ Γ') (hL : L ≤ L') :
    normalClosure Γ L ≤ normalClosure Γ' L' := by
  refine Subgroup.closure_mono ?_
  rintro _ ⟨γ, hγ, l, hl, rfl⟩
  exact ⟨γ, hΓ hγ, l, hL hl, rfl⟩

end CFSG.CGT.Foote82.CaseIClimbAux

namespace CFSG.CGT.Foote82.BASMaxAlt
open CFSG.Quasithin.G11
open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem _root_.CFSG.CGT.Foote82.BAS.glv_apply_inv_apply (d : GLV V) (u : V) : d (d⁻¹ u) = u := by
  rw [← mul_apply_eq_comp, mul_inv_cancel]
  rfl

end CFSG.CGT.Foote82.BASMaxAlt

namespace CFSG.CGT.Foote82.BASMaxAlt
open CFSG.Quasithin.G11
open scoped Pointwise
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem _root_.CFSG.CGT.Foote82.BAS.glv_inv_apply_apply (d : GLV V) (u : V) : d⁻¹ (d u) = u := by
  rw [← mul_apply_eq_comp, inv_mul_cancel]
  rfl

end CFSG.CGT.Foote82.BASMaxAlt

namespace CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem _root_.CFSG.Quasithin.G11.mem_perp_iff_decomp {B : LinearMap.BilinForm (ZMod 2) V} {v x : V} : x ∈ perp B v ↔ B v x = 0 :=
  LinearMap.mem_ker

end CFSG.Quasithin.G11

namespace CFSG.CGT.Foote82.BridgeG
open CFSG.Quasithin.G11
open scoped commutatorElement

public theorem normalClosure_le {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {Γ L : Subgroup (GLV V)} (h : L ≤ Γ) : normalClosure Γ L ≤ Γ := by
  unfold normalClosure
  rw [Subgroup.closure_le]
  rintro _ ⟨γ, hγ, l, hl, rfl⟩
  exact Γ.mul_mem (Γ.mul_mem hγ (h hl)) (Γ.inv_mem hγ)

end CFSG.CGT.Foote82.BridgeG

namespace CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem isPerfect_normalClosure {Γ L : Subgroup (GLV V)} (hL : Group.IsPerfect ↥L) :
    Group.IsPerfect ↥(normalClosure Γ L) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ?_) ?_
  · rw [commutatorElement_def]
    exact (normalClosure Γ L).mul_mem ((normalClosure Γ L).mul_mem
      ((normalClosure Γ L).mul_mem h₁ h₂) ((normalClosure Γ L).inv_mem h₁))
      ((normalClosure Γ L).inv_mem h₂)
  · unfold normalClosure
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, l, hl, rfl⟩
    have hLL : ⁅L, L⁆ = L := Subgroup.commutator_eq_self (H := L)
    have hl' : l ∈ ⁅L, L⁆ := by rw [hLL]; exact hl
    have h1 : γ * l * γ⁻¹ ∈ (⁅L, L⁆).map (MulAut.conj γ).toMonoidHom :=
      ⟨l, hl', by simp [MulAut.conj_apply]⟩
    rw [Subgroup.map_commutator] at h1
    have hconj : L.map (MulAut.conj γ).toMonoidHom ≤
        Subgroup.closure {x | ∃ γ ∈ Γ, ∃ l ∈ L, x = γ * l * γ⁻¹} := by
      rintro _ ⟨l', hl'', rfl⟩
      exact Subgroup.subset_closure ⟨γ, hγ, l', hl'', by simp [MulAut.conj_apply]⟩
    exact Subgroup.commutator_mono hconj hconj h1

end CFSG.Quasithin.G11

namespace CFSG.CGT.Foote82.OmegaMinusMat
open CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem apply_mem_fixedSpace {L : Subgroup (GLV V)} {x : GLV V}
    (hx : x ∈ Subgroup.normalizer (L : Set (GLV V))) {w : V} (hw : w ∈ fixedSpace L) :
    x w ∈ fixedSpace L := by
  intro k hk
  have hk' : x⁻¹ * k * x ∈ L := by
    have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hx) k).1 hk
    simpa using this
  have := hw _ hk'
  rw [BAS.glv_mul_apply, BAS.glv_mul_apply] at this
  have h2 := congrArg x this
  rwa [BAS.glv_apply_inv_apply] at h2

end CFSG.CGT.Foote82.OmegaMinusMat

namespace CFSG.Quasithin.G11
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem le_normalClosure (Γ L : Subgroup (GLV V)) : L ≤ normalClosure Γ L := by
  intro l hl
  apply Subgroup.subset_closure
  exact ⟨1, Γ.one_mem, l, hl, by simp⟩

end CFSG.Quasithin.G11

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Quasithin.G11
open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem centralizer_zpowers' (r : GLV V) :
    Subgroup.centralizer ((Subgroup.zpowers r : Subgroup (GLV V)) : Set (GLV V)) =
      Subgroup.centralizer ({r} : Set (GLV V)) := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

end CFSG.CGT.Foote82.CaseIClimbAux

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Open
open CFSG.Quasithin.G11
open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public theorem trivial_of_trivial {L L₀ : Subgroup (GLV V)} (hLL₀ : L ≤ L₀)
    (hL₀ : Open.IsQuasisimple ↥L₀) (hperf : ⁅L, L⁆ = L) (hLne : L ≠ ⊥)
    {J : Submodule (ZMod 2) V} (hJ : Invariant L₀ J) (htriv : ∀ l ∈ L, ∀ j ∈ J, l j = j) :
    ∀ x ∈ L₀, ∀ j ∈ J, x j = j := by
  have hN : centralizerOn L₀ J = L₀ := by
    refine eq_of_perfect_le hL₀ hperf hLne (fun l hl => ⟨hLL₀ hl, htriv l hl⟩)
      (fun x hx => hx.1) fun g hg x hx => ⟨L₀.mul_mem (L₀.mul_mem hg hx.1) (L₀.inv_mem hg),
        fun j hj => ?_⟩
    have h1 : g⁻¹ j ∈ J := hJ _ (L₀.inv_mem hg) j hj
    simp only [mul_apply_eq_comp]
    rw [hx.2 _ h1]
    simp
  intro x hx j hj
  have hx' : x ∈ centralizerOn L₀ J := by rw [hN]; exact hx
  exact hx'.2 j hj

end CFSG.CGT.Foote82.CaseIClimbAux
