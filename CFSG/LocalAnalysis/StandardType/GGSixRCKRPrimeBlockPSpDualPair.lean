module

public import CFSG.LocalAnalysis.StandardType.GGSixRCKRPrimeIRGStep
public import CFSG.LocalAnalysis.StandardType.GGSixRCKRPrimeGeoFlagBase
public import CFSG.LocalAnalysis.StandardType.GGSixRCKRPrimeGeoCard
public import CFSG.LocalAnalysis.StandardType.GGSixRCKRPrimeSmall
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.BlockModelDualPairPSp
public import CFSG.LocalAnalysis.StandardType.GGSixRCKRPrimeRootSubGeo
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CFSG.Mathlib.Data.Matrix.Block

public section

namespace CFSG.StandardType.RCKRP

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem CFSG.StandardType
  CFSG.StandardType.S2MathFi1035Pos CFSG.StandardType.RCKC1 CFSG.StandardType.ClassicalPosition

private theorem rckRPb3_J_linearIndependent {F : Type} [Field F] (n : ℕ)
    {a₁ a₂ b₁ b₂ : Fin n ⊕ Fin n → F}
    (h1 : a₁ ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₁ = 1)
    (h2 : a₂ ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₂ = 1)
    (h3 : a₁ ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₂ = 0)
    (h4 : a₂ ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₁ = 0) :
    LinearIndependent F ![a₁, a₂] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  constructor
  · have := congrArg (fun z => z ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₁) hst
    simpa [smul_eq_mul, h1, h4] using this
  · have := congrArg (fun z => z ⬝ᵥ (Matrix.fromBlocks 0 1 (-1) 0 :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).mulVec b₂) hst
    simpa [smul_eq_mul, h2, h3] using this

theorem rckRP_flaggedModel_PSp_dualPair
    (n f : ℕ) (hf : 1 ≤ f) (S : Set (GL (Fin n ⊕ Fin n) (GaloisField 2 f)))
    (hSU : ∀ s ∈ S, s ∈ CFSG.Open.StatedSp n (GaloisField 2 f))
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    {e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)}
    (he : IsPrimIdemIn (Algebra.adjoin (GaloisField 2 f) (Units.val '' S)) e)
    (hpair : formAdj (RingHom.id (GaloisField 2 f))
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) e ≠
      e) (hdeg : blockDegree (Algebra.adjoin (GaloisField 2 f) (Units.val '' S)) e < 2)
    {J' : Subgroup ↥(CFSG.Open.StatedSp n (GaloisField 2 f))}
    (hJe : IsComponentOf J'
      ⁅glBlockCentralizer ((CFSG.Open.StatedSp n (GaloisField 2 f)).subtype) S
      (e + formAdj (RingHom.id (GaloisField 2 f))
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) e),
      glBlockCentralizer ((CFSG.Open.StatedSp n (GaloisField 2 f)).subtype) S
        (e + formAdj (RingHom.id (GaloisField 2 f))
        (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f))
        e)⁆) :
    RCKRPFlaggedModel (CFSG.Open.StatedSp n (GaloisField 2 f)).subtype
      (spForm n (GaloisField 2 f)) J' := by
  obtain ⟨k, ι, β₀, -, hlong, hcenter, hrange, a₁, a₂, b₁, b₂, h1, h2, h34, hflag, -⟩ :=
    ClassicalPosition.bmDPS_dualPair_PSp_explicit_aux n f S hSU hS he hpair hdeg hJe
  have hq : CFSG.Assembly.IsQuasisimple ↥ι.range := by
    rw [hrange]
    exact hJe.2.2
  have hnorm : RCKNormalizedModel .PSL (k + 1) f :=
    ⟨by simp [GGPosTag], rckRP_admissible_PSL_of_quasisimple_range hf ι hq⟩
  refine ⟨.PSL, k + 1, f, ι, hnorm, hrange, hcenter, ?_⟩
  refine rckRP_rootFlags_of_long
    (j := (CFSG.Open.StatedSp n (GaloisField 2 f)).subtype)
    (B := spForm n (GaloisField 2 f)) ?_ hnorm (by simp) ι ?_ hlong ?_
  · intro y b hb m m'
    exact spForm_isometry n (GaloisField 2 f) (y : GL (Fin n ⊕ Fin n) (GaloisField 2 f)) y.2
      b hb m m'
  · exact ggLongRoot_mem_roots hlong
  · rw [hflag]
    exact glGeoFlag_altSiegelGroup (rckRPdp_J_isUnit_det n) (rckRPdp_J_transpose n)
      (rckRPdp_J_alt n) (rckRPb3_J_linearIndependent n h1 h2 h34.2.2.1 h34.2.2.2) h34.1

theorem rckRP_modelII_PSp_dualPair
    (n f : ℕ) (hf : 1 ≤ f) (S : Set (GL (Fin n ⊕ Fin n) (GaloisField 2 f)))
    (hSU : ∀ s ∈ S, s ∈ CFSG.Open.StatedSp n (GaloisField 2 f))
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    {e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)}
    (he : IsPrimIdemIn (Algebra.adjoin (GaloisField 2 f) (Units.val '' S)) e)
    (hpair : formAdj (RingHom.id (GaloisField 2 f))
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) e ≠
      e) (hdeg : blockDegree (Algebra.adjoin (GaloisField 2 f) (Units.val '' S)) e < 2)
    {J' : Subgroup ↥(CFSG.Open.StatedSp n (GaloisField 2 f))}
    (hJe : IsComponentOf J'
      ⁅glBlockCentralizer ((CFSG.Open.StatedSp n (GaloisField 2 f)).subtype) S
      (e + formAdj (RingHom.id (GaloisField 2 f))
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f)) e),
      glBlockCentralizer ((CFSG.Open.StatedSp n (GaloisField 2 f)).subtype) S
        (e + formAdj (RingHom.id (GaloisField 2 f))
        (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (GaloisField 2 f))
        e)⁆) :
    RCKRPModelII (RCKRPRootSubOf (ggU .PSp n f)) J' := by
  obtain ⟨k, ι, β₀, -, hlong, hcenter, hrange, a₁, a₂, b₁, b₂, h1, h2, h34, hflag, -⟩ :=
    ClassicalPosition.bmDPS_dualPair_PSp_explicit_aux n f S hSU hS he hpair hdeg hJe
  have hq : CFSG.Assembly.IsQuasisimple ↥ι.range := by
    rw [hrange]
    exact hJe.2.2
  have hnorm : RCKNormalizedModel .PSL (k + 1) f :=
    ⟨by simp [GGPosTag], rckRP_admissible_PSL_of_quasisimple_range hf ι hq⟩
  refine rckRP_modelII_of_long (t := .PSL) (k := k + 1) (g := f) hnorm (by simp) ι hrange
    hcenter ?_ hlong ?_
  · intro R' y hR'
    exact rckRPRootSubOf_map_conj hR' (ι y)
  · exact rckRPRootSubOf_PSp_of_altSiegel h1 h2 h34 hflag

end CFSG.StandardType.RCKRP
