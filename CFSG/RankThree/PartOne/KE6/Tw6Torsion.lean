module

public import CFSG.RankThree.PartOne.KE6.Phi3Torsion
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.RankThree.PartOne.KE6.Tw6Torus

public noncomputable section

namespace CFSG.RankThree.PartOne.KE6

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.RankThree.E6
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.RankThree.Classical2
open CFSG.RankThree.Lattice (e6T3W)
open CFSG.RankThree.PartOne.KE (twistedTorusOf mem_twistedTorusOf)
open scoped Matrix

variable {L : Type} [Field L] {Fr : L →+* L}

theorem tw6Matrix_transpose_mulVec_eq_zero_iff {p : ℕ} (q : ℕ)
    (z : Fin Tag.E6.rank → ZMod p) :
    ((tw6Matrix q)ᵀ.map (Int.cast : ℤ → ZMod p)) *ᵥ z = 0 ↔
      (dualMatrix (ZMod p) e6T3W) *ᵥ z = (-(q : ZMod p)) • z := by
  have hM : (tw6Matrix q)ᵀ.map (Int.cast : ℤ → ZMod p) =
      Matrix.scalar (Fin Tag.E6.rank) (q : ZMod p) + dualMatrix (ZMod p) e6T3W := by
    rw [dualMatrix_e6T3W, tw6Matrix, Matrix.transpose_add, Matrix.map_add _ Int.cast_add,
      Matrix.transpose_map]
    congr 1
    rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_map Int.cast_zero,
      Matrix.diagonal_transpose]
    simp only [Int.cast_natCast]
  rw [hM, Matrix.add_mulVec, add_eq_zero_iff_eq_neg']
  have : Matrix.scalar (Fin Tag.E6.rank) (q : ZMod p) *ᵥ z = (q : ZMod p) • z := by
    ext i
    rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rw [this, neg_smul]

theorem exists_column_of_tw6Torus [IsAlgClosed L] {q p : ℕ} [NeZero p]
    (hFr : ∀ c, Fr c = c ^ q) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ p) {x : ModGL Tag.E6 L}
    (hx : x ∈ twistedTorusOf (tw6N L) (twistE6 L Fr)) (hxp : x ^ p = 1) :
    ∃ z : Fin Tag.E6.rank → ZMod p,
      x = rootDiagUnit Tag.E6 (fun i => ζ ^ (z i).val) ∧
      (dualMatrix (ZMod p) e6T3W) *ᵥ z = (-(q : ZMod p)) • z ∧
      torusRootKernel x = rootKernel z ∧ (x ≠ 1 → z ≠ 0) := by
  obtain ⟨b, hb⟩ := exists_rootDiagUnit_eq_of_mem_torusGroup (mem_twistedTorusOf.1 hx).1
  have hbker : b ∈ (monomialHom (G := Lˣ) (tw6Matrix q)ᵀ).ker :=
    (mem_twistedTorus_rootDiagUnit_iff6 hFr b).1 (by rw [← hb]; exact hx)
  obtain ⟨z, hz⟩ := exists_eq_rootDiagUnit_zetaPow hζ (mem_twistedTorusOf.1 hx).1 hxp
  have hbz : b = fun i => ζ ^ (z i).val := rootDiagUnit_injective (hb.symm.trans hz)
  have hzc : (dualMatrix (ZMod p) e6T3W) *ᵥ z = (-(q : ZMod p)) • z := by
    rw [← tw6Matrix_transpose_mulVec_eq_zero_iff q z, ← zetaPow_mem_ker_monomialHom_iff hζ,
      ← hbz]
    exact hbker
  refine ⟨z, hz, hzc, ?_, fun hx1 hz0 => hx1 ?_⟩
  · rw [hz, torusRootKernel_rootDiagUnit, rootCharKernel_zetaPow hζ]
  · rw [hz, hz0]
    have : (fun i => ζ ^ ((0 : Fin Tag.E6.rank → ZMod p) i).val) = 1 := by
      funext i
      simp
    rw [this, rootDiagUnit_one]

end CFSG.RankThree.PartOne.KE6
