module

public import CFSG.LocalAnalysis.StandardType.ZS.Support

public section

namespace CFSG.StandardType.ZS

section Field

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]

theorem apply_mem_commutatorSpace {H : Subgroup (U ≃ₗ[K] U)} {h : U ≃ₗ[K] U} (hh : h ∈ H)
    {v : U} (hv : v ∈ HardMathSupport.Kantor79.commutatorSpace H) :
    h v ∈ HardMathSupport.Kantor79.commutatorSpace H := by
  have key : HardMathSupport.Kantor79.commutatorSpace H ≤
      (HardMathSupport.Kantor79.commutatorSpace H).comap (h : U →ₗ[K] U) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨g, hg, u, rfl⟩
    have h1 : (h * g) u - u ∈ HardMathSupport.Kantor79.commutatorSpace H :=
      Submodule.subset_span ⟨h * g, H.mul_mem hh hg, u, rfl⟩
    have h2 : h u - u ∈ HardMathSupport.Kantor79.commutatorSpace H :=
      Submodule.subset_span ⟨h, hh, u, rfl⟩
    have heq : h (g u - u) = (h * g) u - u - (h u - u) := by
      rw [map_sub, mul_apply_eq_comp]
      abel
    change h (g u - u) ∈ HardMathSupport.Kantor79.commutatorSpace H
    rw [heq]
    exact sub_mem h1 h2
  exact key hv

@[expose] def restrictHom (H : Subgroup (U ≃ₗ[K] U)) (W : Submodule K U)
    (hW : ∀ h ∈ H, ∀ w ∈ W, h w ∈ W) : H →* (W ≃ₗ[K] W) where
  toFun h := (h : U ≃ₗ[K] U).ofSubmodules W W (map_eq_self_of_invariant hW h.2)
  map_one' := LinearEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem restrictHom_apply (H : Subgroup (U ≃ₗ[K] U)) (W : Submodule K U)
    (hW : ∀ h ∈ H, ∀ w ∈ W, h w ∈ W) (h : H) (w : W) :
    ((restrictHom H W hW h w : W) : U) = (h : U ≃ₗ[K] U) w :=
  rfl

@[expose] def movedGroup (H : Subgroup (U ≃ₗ[K] U)) :
    Subgroup (HardMathSupport.Kantor79.commutatorSpace H ≃ₗ[K]
      HardMathSupport.Kantor79.commutatorSpace H) :=
  (restrictHom H _ fun _ hh _ hv => apply_mem_commutatorSpace hh hv).range

end Field

@[expose] def IsOrthType (p : ℕ) {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (A : Subgroup (W ≃ₗ[ZMod p] W)) : Prop :=
  ∃ Q : QuadraticForm (ZMod p) W, (QuadraticMap.polarBilin Q).Nondegenerate ∧
    ((∀ g, g ∈ A ↔ IsIsom p Q g) ∨
      ∃ c : ZMod p, c ≠ 0 ∧ A = Subgroup.closure (ClassRefl p Q c))

end CFSG.StandardType.ZS

end

namespace CFSG.StandardType.ZS.ImpExtStd
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U] [Module.Finite (ZMod p) U] {H : Subgroup (U ≃ₗ[ZMod p] U)} {e : Module.Basis (Fin (Module.finrank (ZMod p) U - 1)) (ZMod p)
    (HardMathSupport.Kantor79.commutatorSpace H)}

omit [Module.Finite (ZMod p) U] in
public theorem zsnc_span_castSucc {H : Subgroup (U ≃ₗ[ZMod p] U)}
    {e : Module.Basis (Fin (Module.finrank (ZMod p) U - 1)) (ZMod p)
      (HardMathSupport.Kantor79.commutatorSpace H)}
    {f : Module.Basis (Fin 4) (ZMod p) U}
    {σ : Fin 3 ≃ Fin (Module.finrank (ZMod p) U - 1)}
    (hf : ∀ i : Fin 3, f i.castSucc = e (σ i)) :
    Submodule.span (ZMod p) (Set.range fun i : Fin 3 => f i.castSucc) =
      HardMathSupport.Kantor79.commutatorSpace H := by
  have hrange : Set.range (fun i : Fin 3 => f i.castSucc) =
      Set.range (fun j : Fin (Module.finrank (ZMod p) U - 1) => (e j : U)) := by
    ext w; constructor
    · rintro ⟨i, rfl⟩; exact ⟨σ i, (hf i).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ.symm j, by
        change f (σ.symm j).castSucc = (e j : U)
        rw [hf (σ.symm j), Equiv.apply_symm_apply]⟩
  have hrangeE : Set.range (fun j : Fin (Module.finrank (ZMod p) U - 1) => (e j : U)) =
      (HardMathSupport.Kantor79.commutatorSpace H).subtype '' Set.range e := by
    ext w; constructor
    · rintro ⟨j, rfl⟩; exact ⟨e j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  rw [hrange, hrangeE, ← Submodule.map_span, e.span_eq, Submodule.map_top,
    Submodule.range_subtype]

end CFSG.StandardType.ZS.ImpExtStd

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public lemma movedSpace_conj_eq (g x : U ≃ₗ[ZMod p] U) :
    HardMathSupport.Kantor79.movedSpace (g * x * g⁻¹) =
      (HardMathSupport.Kantor79.movedSpace x).map (g : U →ₗ[ZMod p] U) := by
  unfold HardMathSupport.Kantor79.movedSpace
  ext y
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨((x : U →ₗ[ZMod p] U) - 1) (g⁻¹ z), ⟨g⁻¹ z, rfl⟩, ?_⟩
    rw [← hz]
    simp
  · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
    refine ⟨g z, ?_⟩
    simp

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem apply_mem_movedSpace_conj {g t : U ≃ₗ[ZMod p] U} {w : U}
    (hw : w ∈ HardMathSupport.Kantor79.movedSpace t) :
    g w ∈ HardMathSupport.Kantor79.movedSpace (g * t * g⁻¹) := by
  obtain ⟨v, hv⟩ := hw
  refine ⟨g v, ?_⟩
  change (g * t * g⁻¹) (g v) - g v = g w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, show g⁻¹ (g v) = v from by simp, ← map_sub,
    show t v - v = w from hv]

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public lemma movedSpace_reflection_eq_span (hp : p ≠ 2) {a : U}
    {φ : Module.Dual (ZMod p) U} (hφ : φ a = 2) :
    HardMathSupport.Kantor79.movedSpace (Module.reflection hφ) =
      Submodule.span (ZMod p) {a} := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    change Module.reflection hφ v - v ∈ Submodule.span (ZMod p) {a}
    rw [Module.reflection_apply]
    rw [show v - φ v • a - v = -(φ v • a) by abel]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ (φ v)
      (Submodule.subset_span (Set.mem_singleton a)))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨-((2 : ZMod p)⁻¹) • a, ?_⟩
    change Module.reflection hφ (-((2 : ZMod p)⁻¹) • a) - (-((2 : ZMod p)⁻¹) • a) = a
    rw [Module.reflection_apply]
    have h2 : (2 : ZMod p) ≠ 0 := ZMod.prime_ne_zero p 2 hp
    have hφa : φ (-((2 : ZMod p)⁻¹) • a) = -1 := by
      rw [map_smul, hφ, smul_eq_mul, neg_mul, inv_mul_cancel₀ h2]
    rw [hφa]
    simp

end CFSG.StandardType.ZS
