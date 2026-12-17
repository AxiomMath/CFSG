module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.ClassicalInvolution.Phan.Defs

public section

namespace CFSG.ClassicalInvolution.WeakCT

open Matrix
open CFSG.ClassicalInvolution.Phan (blockMat blockMat_mul blockMat_one det_blockMat)
open scoped MatrixGroups

section Blocks

variable (K : Type) [Field K]

@[expose] def blockSL (m k i : ℕ) (h : i + k ≤ m) : SL(k, K) →* SL(m, K) where
  toFun A := ⟨blockMat m i (A : Matrix (Fin k) (Fin k) K), by rw [det_blockMat h, A.2]⟩
  map_one' := Subtype.ext blockMat_one
  map_mul' A B := Subtype.ext (blockMat_mul h (A : Matrix (Fin k) (Fin k) K) B)

variable {K}

theorem coe_blockSL {m k i : ℕ} (h : i + k ≤ m) (A : SL(k, K)) :
    ((blockSL K m k i h A : SL(m, K)) : Matrix (Fin m) (Fin m) K) =
      blockMat m i (A : Matrix (Fin k) (Fin k) K) :=
  rfl

variable (K)

@[expose] def blockSL2 (n : ℕ) (i : Fin n) : SL(2, K) →* SL(n + 1, K) :=
  blockSL K (n + 1) 2 i (by omega)

@[expose] def blockSL3 (n : ℕ) (i : Fin n) (h : (i : ℕ) + 1 < n) : SL(3, K) →* SL(n + 1, K) :=
  blockSL K (n + 1) 3 i (by omega)

@[expose] def B12 : Subgroup SL(3, K) :=
  (blockSL K 3 2 0 (by omega)).range

@[expose] def B23 : Subgroup SL(3, K) :=
  (blockSL K 3 2 1 (by omega)).range

end Blocks

section Systems

variable (K : Type) [Field K]

@[expose] def LinearBlockStandardPair {X : Type} [Group X] (W U V : Subgroup X) : Prop :=
  ∃ (θ : SL(3, K) →* X) (c : SL(3, K)), θ.range = W ∧ θ.ker ≤ Subgroup.center SL(3, K) ∧
    ((((B12 K).map (MulAut.conj c⁻¹).toMonoidHom).map θ = U ∧
      ((B23 K).map (MulAut.conj c⁻¹).toMonoidHom).map θ = V) ∨
     (((B12 K).map (MulAut.conj c⁻¹).toMonoidHom).map θ = V ∧
      ((B23 K).map (MulAut.conj c⁻¹).toMonoidHom).map θ = U))

structure WeakCTSystem {X : Type} [Group X] (n : ℕ) (U : Fin n → Subgroup X)
    (W : Fin n → Fin n → Subgroup X) : Prop where
  iso : ∀ i, Nonempty (SL(2, K) ≃* U i)
  join : ∀ i j, i < j → W i j = U i ⊔ U j
  comm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ x ∈ U i, ∀ y ∈ U j, x * y = y * x
  pair : ∀ i j : Fin n, (j : ℕ) = i + 1 → LinearBlockStandardPair K (W i j) (U i) (U j)
  gen : ⨆ i, U i = ⊤

structure CTFamily (Y : Type) [Group Y] (n : ℕ) where
  ι : Fin n → (SL(2, K) →* Y)
  θ : Fin n → (SL(3, K) →* Y)
  left : ∀ i : Fin n, (i : ℕ) + 1 < n → (θ i).comp (blockSL K 3 2 0 (by omega)) = ι i
  right : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    (θ i).comp (blockSL K 3 2 1 (by omega)) = ι ⟨i + 1, h⟩
  comm : ∀ i j : Fin n, (i : ℕ) + 1 < j → ∀ a b, ι i a * ι j b = ι j b * ι i a

end Systems

end CFSG.ClassicalInvolution.WeakCT

end

namespace CFSG.StandardType
open CFSG.ClassicalInvolution.WeakCT (blockSL2)
open scoped MatrixGroups

public theorem coe_blockSL2_matrix {F : Type} [Field F] {m : ℕ} (a : Fin m) (A : SL(2, F)) :
    ((blockSL2 F m a A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) =
      CFSG.ClassicalInvolution.Phan.blockMat (m + 1) a.val (A : Matrix (Fin 2) (Fin 2) F) :=
  rfl

end CFSG.StandardType

namespace CFSG.StandardType.FrameRoute.FS81.D6M
open CFSG.ClassicalInvolution.WeakCT
variable {H : Type} [Group H]

public theorem _root_.CFSG.StandardType.FF81.lbsp_symm {W X Y : Subgroup H} (h : LinearBlockStandardPair (ZMod 2) W X Y) :
    LinearBlockStandardPair (ZMod 2) W Y X := by
  obtain ⟨θ, c, h1, h2, h3⟩ := h
  exact ⟨θ, c, h1, h2, h3.symm⟩

end CFSG.StandardType.FrameRoute.FS81.D6M

namespace CFSG.ClassicalInvolution.Models
open Matrix
open CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {K : Type} [Field K]

public theorem linearBlockStandardPair_map {X Y : Type} [Group X] [Group Y] {W U V : Subgroup X}
    (h : LinearBlockStandardPair K W U V) (φ : X →* Y) (hφ : Function.Injective φ) :
    LinearBlockStandardPair K (W.map φ) (U.map φ) (V.map φ) := by
  obtain ⟨θ, c, hrange, hker, h'⟩ := h
  refine ⟨φ.comp θ, c, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, hrange]
  · rwa [MonoidHom.ker_comp_of_injective θ φ hφ]
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← Subgroup.map_map, ← Subgroup.map_map, h1, h2]
      exact ⟨rfl, rfl⟩
    · right
      rw [← Subgroup.map_map, ← Subgroup.map_map, h1, h2]
      exact ⟨rfl, rfl⟩

end CFSG.ClassicalInvolution.Models

namespace CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups
variable {X : Type} [Group X]

public theorem linearBlockStandardPair_symm {K : Type} [Field K] {W U V : Subgroup X}
    (h : WeakCT.LinearBlockStandardPair K W U V) : WeakCT.LinearBlockStandardPair K W V U := by
  obtain ⟨θ, c, hr, hk, h1 | h1⟩ := h
  · exact ⟨θ, c, hr, hk, Or.inr h1⟩
  · exact ⟨θ, c, hr, hk, Or.inl h1⟩

end CFSG.ClassicalInvolution.Generic

namespace CFSG.StandardType
open CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {F : Type} [Field F] {X : Type} [Group X] {W : Subgroup X} {U : Subgroup X} {V : Subgroup X}

public theorem ggLinearBlockPair_map_conj (h : LinearBlockStandardPair F W U V) (g : X) :
    LinearBlockStandardPair F (W.map (MulAut.conj g).toMonoidHom)
      (U.map (MulAut.conj g).toMonoidHom) (V.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨θ, c, hW, hker, hUV⟩ := h
  refine ⟨(MulAut.conj g).toMonoidHom.comp θ, c, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, hW]
  · rw [MonoidHom.ker_comp_of_injective θ (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective]
    exact hker
  · have hmap : ∀ S : Subgroup SL(3, F),
        ((S.map (MulAut.conj c⁻¹).toMonoidHom).map
            ((MulAut.conj g).toMonoidHom.comp θ)) =
          ((S.map (MulAut.conj c⁻¹).toMonoidHom).map θ).map
            (MulAut.conj g).toMonoidHom := by
      intro S
      exact (Subgroup.map_map (S.map (MulAut.conj c⁻¹).toMonoidHom)
        (MulAut.conj g).toMonoidHom θ).symm
    rcases hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hmap, h1], by rw [hmap, h2]⟩
    · exact Or.inr ⟨by rw [hmap, h1], by rw [hmap, h2]⟩

end CFSG.StandardType

namespace CFSG.ClassicalInvolution.Models.OrthogonalPairs
open Matrix
open CFSG.ClassicalInvolution.WeakCT
open scoped MatrixGroups
variable {K : Type} {V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite K] [FiniteDimensional K V]

omit [Finite K] in
public theorem linearBlockStandardPair_subgroupOf {X : Type} [Group X] {W U V : Subgroup X}
    (H : Subgroup X) (hW : W ≤ H) (h : LinearBlockStandardPair K W U V) :
    LinearBlockStandardPair K (W.subgroupOf H) (U.subgroupOf H) (V.subgroupOf H) := by
  obtain ⟨θ, c, hrange, hker, h'⟩ := h
  have hθ : ∀ g, θ g ∈ H := fun g => hW (hrange ▸ ⟨g, rfl⟩)
  let θ' : SL(3, K) →* H := θ.codRestrict H hθ
  have hsub : ∀ S : Subgroup SL(3, K), S.map θ ≤ W := fun S => by
    rintro _ ⟨g, -, rfl⟩
    exact hrange ▸ ⟨g, rfl⟩
  have hmap : ∀ (S : Subgroup SL(3, K)) (T : Subgroup X), S.map θ = T → S.map θ' = T.subgroupOf H :=
    fun S T hST => by
      have hTH : T ≤ H := hST ▸ (hsub S).trans hW
      refine Subgroup.map_injective (f := H.subtype) Subtype.val_injective ?_
      rw [Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hTH, ← hST]
      rfl
  refine ⟨θ', c, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_eq_map]
    exact hmap ⊤ W (by rw [← MonoidHom.range_eq_map]; exact hrange)
  · rwa [MonoidHom.ker_codRestrict]
  · rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hmap _ _ h1, hmap _ _ h2⟩
    · exact Or.inr ⟨hmap _ _ h1, hmap _ _ h2⟩

end CFSG.ClassicalInvolution.Models.OrthogonalPairs
