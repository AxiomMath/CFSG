module

public import CFSG.ClassicalGroups.Orthogonal.Eichler

public section

namespace CFSG.StandardType.ClassicalPosition

@[expose] def IsGLLift {U X ι F : Type} [Group U] [Group X] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (ψ : U →* X) (s : GL ι F) (b : X) : Prop :=
  ∀ u : U, ∃ u' : U, j u' = s * j u * s⁻¹ ∧ b⁻¹ * ψ u * b = ψ u'

@[expose] def glFixing {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (P : Matrix ι ι F) :
    Subgroup (GL ι F) where
  carrier := {g | (g : Matrix ι ι F) * P = P}
  mul_mem' {a b} ha hb := by
    change ((a * b : GL ι F) : Matrix ι ι F) * P = P
    have ha' : (a : Matrix ι ι F) * P = P := ha
    have hb' : (b : Matrix ι ι F) * P = P := hb
    rw [Units.val_mul, Matrix.mul_assoc, hb', ha']
  one_mem' := by
    change ((1 : GL ι F) : Matrix ι ι F) * P = P
    rw [Units.val_one, Matrix.one_mul]
  inv_mem' {a} ha := by
    change ((a⁻¹ : GL ι F) : Matrix ι ι F) * P = P
    have ha' : (a : Matrix ι ι F) * P = P := ha
    calc ((a⁻¹ : GL ι F) : Matrix ι ι F) * P
        = ((a⁻¹ : GL ι F) : Matrix ι ι F) * ((a : Matrix ι ι F) * P) := by rw [ha']
      _ = P := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]

@[expose] def glBlockCentralizer {U ι F : Type} [Group U] [Fintype ι] [DecidableEq ι] [Field F]
    (j : U →* GL ι F) (S : Set (GL ι F)) (ε : Matrix ι ι F) : Subgroup U :=
  (Subgroup.centralizer S ⊓ glFixing (1 - ε)).comap j

@[expose] noncomputable def formAdj {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (σ : F →+* F) (G a : Matrix ι ι F) : Matrix ι ι F :=
  G⁻¹ * Matrix.transpose (a.map σ) * G

@[expose] def IsPrimIdemIn {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (e : Matrix ι ι F) : Prop :=
  e ∈ A ∧ IsIdempotentElem e ∧ e ≠ 0 ∧
    ∀ e' ∈ A, IsIdempotentElem e' → e' * e = e' → e' = 0 ∨ e' = e

@[expose] def IsPrimAdjIdemIn {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G : Matrix ι ι F) (A : Subalgebra F (Matrix ι ι F)) (ε : Matrix ι ι F) : Prop :=
  ε ∈ A ∧ IsIdempotentElem ε ∧ ε ≠ 0 ∧ formAdj σ G ε = ε ∧
    ∀ e' ∈ A, IsIdempotentElem e' → formAdj σ G e' = e' → e' * ε = e' → e' = 0 ∨ e' = ε

@[expose] noncomputable def blockDegree {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (e : Matrix ι ι F) : ℕ :=
  Module.finrank F ((Subalgebra.toSubmodule A).map (LinearMap.mulRight F e))

@[expose] def matTransvGroup {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (v φ : ι → F) :
    Subgroup (GL ι F) :=
  Subgroup.closure {g | ∃ c : F, (g : Matrix ι ι F) = 1 + c • Matrix.vecMulVec v φ}

@[expose] def unitTransvGroup {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G : Matrix ι ι F) (v : ι → F) : Subgroup (GL ι F) :=
  Subgroup.closure {g | ∃ c : F, σ c = c ∧
    (g : Matrix ι ι F) = 1 + c • Matrix.vecMulVec v (Matrix.vecMul (fun i => σ (v i)) G)}

@[expose] def unitPairGroup {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G : Matrix ι ι F) (v w : ι → F) : Subgroup (GL ι F) :=
  Subgroup.closure {g | ∃ c : F, (g : Matrix ι ι F) =
    1 + c • Matrix.vecMulVec v (Matrix.vecMul (fun i => σ (w i)) G) -
      σ c • Matrix.vecMulVec w (Matrix.vecMul (fun i => σ (v i)) G)}

@[expose] def altSiegelGroup {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Matrix ι ι F) (v w : ι → F) : Subgroup (GL ι F) :=
  Subgroup.closure {g | ∃ c : F, (g : Matrix ι ι F) =
    1 + c • (Matrix.vecMulVec v (Matrix.mulVec G w) + Matrix.vecMulVec w (Matrix.mulVec G v))}

@[expose] def siegelGroup {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w : V) : Subgroup (V ≃ₗ[K] V) :=
  Subgroup.closure {g | ∃ c : K, g = CFSG.ClassicalGroups.Orthogonal.eichler Q u (c • w)}

end CFSG.StandardType.ClassicalPosition

end

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_formAdj_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Matrix ι ι F) : formAdj (RingHom.id F) G (0 : Matrix ι ι F) = 0 := by
  unfold formAdj
  rw [Matrix.map_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
  rfl

end CFSG.StandardType.TableC

namespace CFSG.StandardType.ClassicalPosition.Geo

public lemma gDP_block_scalar {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {A : Subalgebra F (Matrix ι ι F)} {e : Matrix ι ι F}
    (he : IsPrimIdemIn A e) (hdeg : blockDegree A e = 1) {a : Matrix ι ι F} (ha : a ∈ A) :
    ∃ c : F, a * e = c • e := by
  let M : Submodule F (Matrix ι ι F) :=
    (Subalgebra.toSubmodule A).map (LinearMap.mulRight F e)
  have hMdeg : Module.finrank F M = 1 := hdeg
  have heM : e ∈ M := ⟨e, he.1, by rw [LinearMap.mulRight_apply, he.2.1.eq]⟩
  have hene : (⟨e, heM⟩ : M) ≠ 0 := by
    intro h
    exact he.2.2.1 (by simpa using congrArg Subtype.val h)
  have haM : a * e ∈ M := ⟨a, ha, by rw [LinearMap.mulRight_apply]⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨e, heM⟩ : M) hene).mp hMdeg
    (⟨a * e, haM⟩ : M)
  exact ⟨c, by simpa using congrArg Subtype.val hc.symm⟩

end CFSG.StandardType.ClassicalPosition.Geo

namespace CFSG.StandardType.ClassicalPosition

public lemma cpOm_formAdj_id {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G a : Matrix ι ι F) : formAdj (RingHom.id F) G a = G⁻¹ * a.transpose * G := by
  unfold formAdj
  rw [show a.map (⇑(RingHom.id F)) = a from by ext i j; rfl]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.ClassicalBlocks
open CFSG
open CFSG.StandardType
open CFSG.StandardType.ClassicalPosition
open Matrix

public lemma ggJS2_mem_glFixing_iff {K : Type} [Field K] {ι : Type} [Fintype ι]
    [DecidableEq ι] (u : GL ι K) (P : Matrix ι ι K) :
    u ∈ glFixing P ↔
      ∀ v, Matrix.toLin' (u : Matrix ι ι K) (Matrix.toLin' P v) = Matrix.toLin' P v := by
  constructor
  · intro h v
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h]
  · intro h
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simpa using h v

end CFSG.StandardType.ClassicalBlocks

namespace CFSG.StandardType.RCKRP
open scoped Matrix
open CFSG.StandardType.ClassicalPosition

public lemma rckRPdp_formAdj_neg {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (σ : F →+* F) (G a : Matrix ι ι F) :
    formAdj σ G (-a) = -formAdj σ G a := by
  unfold formAdj
  rw [Matrix.map_neg σ (map_neg σ), Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul]

end CFSG.StandardType.RCKRP

namespace CFSG.StandardType.ClassicalPosition.Geo

public lemma gDP_formAdj_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (σ : F →+* F) (G : Matrix ι ι F) : formAdj σ G 0 = 0 := by
  unfold formAdj
  rw [Matrix.map_zero σ (map_zero σ), Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]

end CFSG.StandardType.ClassicalPosition.Geo

namespace CFSG.StandardType.ClassicalPosition.NbrLeaf

public lemma rank_formAdj {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {G M : Matrix ι ι F} (hG : IsUnit G.det) :
    Matrix.rank (formAdj (RingHom.id F) G M) = Matrix.rank M := by
  have hM : M.map (RingHom.id F) = M := by ext i j; rfl
  have hX : (G⁻¹ * Matrix.transpose M).rank = M.rank := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det G⁻¹ (Matrix.transpose M)
      (Matrix.isUnit_nonsing_inv_det G hG), Matrix.rank_transpose]
  unfold formAdj
  rw [hM, Matrix.rank_mul_eq_left_of_isUnit_det G (G⁻¹ * Matrix.transpose M) hG, hX]

end CFSG.StandardType.ClassicalPosition.NbrLeaf

namespace CFSG.StandardType
open CFSG.StandardType.ClassicalPosition

public lemma g_centralizer_comap_eq {U X : Type} [Group U] [Group X]
    {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]
    (j : U →* GL ι F) (hj : Function.Injective j)
    (ψ : U →* X) (hψ : Function.Injective ψ)
    (s : U) (b : X) (hL : IsGLLift j ψ (j s) b) :
    Subgroup.comap ψ (Subgroup.centralizer ({b} : Set X)) =
      Subgroup.centralizer ({s} : Set U) := by
  ext u
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    obtain ⟨u', hu'j, hu'psi⟩ := hL u
    have hconj : b⁻¹ * ψ u * b = ψ u := by
      calc b⁻¹ * ψ u * b = b⁻¹ * (ψ u * b) := by group
        _ = b⁻¹ * (b * ψ u) := by rw [h]
        _ = ψ u := by group
    have hpsi : ψ u' = ψ u := by rw [← hu'psi, hconj]
    have hu' : u' = u := hψ hpsi
    have hju : j s * j u * (j s)⁻¹ = j u := by rw [← hu'j, hu']
    have h2 : j s * j u = j u * j s := by
      calc j s * j u = j s * j u * (j s)⁻¹ * j s := by group
        _ = j u * j s := by rw [hju]
    apply hj
    simp only [map_mul]
    exact h2.symm
  · intro h
    obtain ⟨u', hu'j, hu'psi⟩ := hL u
    have hju : j u' = j u := by
      rw [hu'j]
      have h' : j u * j s = j s * j u := by simpa only [map_mul] using congrArg j h
      rw [← h', mul_assoc, mul_inv_cancel, mul_one]
    have hu' : u' = u := hj hju
    have hconj : b⁻¹ * ψ u * b = ψ u := by simpa [hu'] using hu'psi
    calc ψ u * b = b * (b⁻¹ * ψ u * b) := by group
      _ = b * ψ u := by rw [hconj]

end CFSG.StandardType

namespace CFSG.StandardType.ClassicalPosition

public lemma cpOm_formAdj_mulVec {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {G a : Matrix ι ι F} (hG : IsUnit G.det) (y : ι → F) :
    G.mulVec ((formAdj (RingHom.id F) G a).mulVec y) = a.transpose.mulVec (G.mulVec y) := by
  have hmat : G * (G⁻¹ * a.transpose * G) = a.transpose * G := by
    rw [← Matrix.mul_assoc G (G⁻¹ * a.transpose) G,
      ← Matrix.mul_assoc G G⁻¹ a.transpose, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
  rw [cpOm_formAdj_id, Matrix.mulVec_mulVec, hmat, Matrix.mulVec_mulVec]

end CFSG.StandardType.ClassicalPosition
