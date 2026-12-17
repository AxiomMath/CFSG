module

public import CFSG.RankThree.PartTwo.Census.Spin.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.IntegralMatrix
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

namespace CFSG.RankThree.PartTwo.Census.Spin

/-- Relabelling the index set of an `IntRootData` along an equivalence. -/
theorem IntRootData.reindex {ι ι' N : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [Fintype N] [DecidableEq N] {CM : Matrix ι ι ℤ} {X Y : ι → Matrix N N ℤ}
    {wt : N → ι → ℤ} (hI : IntRootData CM X Y wt) (e : ι' ≃ ι) :
    IntRootData (CM.submatrix e e) (fun i => X (e i)) (fun i => Y (e i))
      (fun a i => wt a (e i)) where
  sqZero i := hI.sqZero (e i)
  commute_XY _ _ h := hI.commute_XY _ _ (e.injective.ne h)
  commute_XX _ _ h := hI.commute_XX _ _ h
  commute_YY _ _ h := hI.commute_YY _ _ h
  XY i := hI.XY (e i)
  YX i := hI.YX (e i)
  wt_cases a i := hI.wt_cases a (e i)
  wt_one i := hI.wt_one (e i)
  serre_XX _ _ h := hI.serre_XX _ _ h
  serre_YY _ _ h := hI.serre_YY _ _ h

end CFSG.RankThree.PartTwo.Census.Spin

namespace CFSG.RankThree.PartTwo.Census.Spin.CarrierD

open TauCeti TauCeti.TypeDSpinCarrier Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (hn : 4 ≤ n)

abbrev V : Type := ExteriorAlgebra ℚ (polarization n).W

@[expose] noncomputable def ρL : Matrix.ToLieAlgebra ℚ (CartanMatrix.D n) →ₗ⁅ℚ⁆
    Module.End ℚ (V n) :=
  (rep n hn).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℚ)

theorem ρL_apply (x : Matrix.ToLieAlgebra ℚ (CartanMatrix.D n)) :
    ρL n hn x = rep n hn (UniversalEnvelopingAlgebra.ι ℚ x) :=
  rfl

@[expose] noncomputable def E (i : Fin n) : Module.End ℚ (V n) :=
  ρL n hn (serreE ℚ (CartanMatrix.D n) i)

@[expose] noncomputable def F (i : Fin n) : Module.End ℚ (V n) :=
  ρL n hn (serreF ℚ (CartanMatrix.D n) i)

@[expose] noncomputable def H (i : Fin n) : Module.End ℚ (V n) :=
  ρL n hn (serreH ℚ (CartanMatrix.D n) i)

theorem serre : IsSerreSystem ℚ (CartanMatrix.D n) (H n hn) (E n hn) (F n hn) :=
  (isSerreSystem_serre ℚ (CartanMatrix.D n)).map (ρL n hn)

theorem E_eq (i : Fin n) :
    E n hn i = rep n hn (UniversalEnvelopingAlgebra.ι ℚ
      (serreRootGenerator (CartanMatrix.D n) (.inl i))) := by
  rw [E, ρL_apply, serreRootGenerator_inl]

theorem F_eq (i : Fin n) :
    F n hn i = rep n hn (UniversalEnvelopingAlgebra.ι ℚ
      (serreRootGenerator (CartanMatrix.D n) (.inr i))) := by
  rw [F, ρL_apply, serreRootGenerator_inr]

@[expose] noncomputable def wt (a : Fin (dimension n)) (i : Fin n) : ℤ := basisWeight n a i

theorem H_apply (i : Fin n) (a : Fin (dimension n)) :
    H n hn i (latticeBasis n a : V n) = ((wt n a i : ℤ) : ℚ) • (latticeBasis n a : V n) :=
  (UniversalEnvelopingAlgebra.isCartanWeightVector_iff _ _).1
    (isCartanWeightVector_latticeBasis n hn a) i

theorem exists_wt_eq_one (i : Fin n) : ∃ a : Fin (dimension n), wt n a i = 1 := by
  by_cases hi : 0 < (i : ℕ)
  · refine ⟨Fintype.equivFin (Finset (Fin n)) {i.rev}, ?_⟩
    rw [wt, basisWeight, signSet, Equiv.symm_apply_apply, DynkinType.typeDSpinWeight_apply,
      dite_eq_left hi]
    have hne : (⟨n - (i : ℕ), by omega⟩ : Fin n) ≠ i.rev := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_rev] at this
      omega
    simp [hne]
  · refine ⟨Fintype.equivFin (Finset (Fin n))
      {(⟨n - 2, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n)}, ?_⟩
    rw [wt, basisWeight, signSet, Equiv.symm_apply_apply, DynkinType.typeDSpinWeight_apply,
      dite_eq_right hi]
    simp

/-- The integral root data of the type `D` spin carrier in the numbering of `CartanMatrix.D n`
(Mathlib's numbering, used by TauCeti). -/
theorem intRootData' : IntRootData (CartanMatrix.D n)
    (fun i => rootIntMatrix n hn (.inl i)) (fun i => rootIntMatrix n hn (.inr i)) (wt n) :=
  IntRootData.ofRat (latticeBasis n) (serre n hn) (fun i => CartanMatrix.D_diag n i)
    (fun i => by
      rw [E_eq, ← pow_two]
      exact (polarization n).typeDSpinRep_rootGenerator_sq (polarizationBasis n) hn _)
    (fun i => by
      rw [F_eq, ← pow_two]
      exact (polarization n).typeDSpinRep_rootGenerator_sq (polarizationBasis n) hn _)
    (fun i s => by rw [E_eq]; exact rep_rootGenerator_latticeBasis_eq_sum n hn (.inl i) s)
    (fun i s => by rw [F_eq]; exact rep_rootGenerator_latticeBasis_eq_sum n hn (.inr i) s)
    (fun a i => H_apply n hn i a) (exists_wt_eq_one n)

/-- The integral root data of the type `D` spin carrier, in Bourbaki's numbering of the nodes:
node `i` is the node `i.rev` of `CartanMatrix.D n`. -/
theorem intRootData : IntRootData ((CartanMatrix.D n).submatrix Fin.rev Fin.rev)
    (fun i => rootIntMatrix n hn (.inl i.rev)) (fun i => rootIntMatrix n hn (.inr i.rev))
    (fun a i => wt n a i.rev) :=
  (intRootData' n hn).reindex Fin.revPerm

/-- The weight torus in Bourbaki's numbering: `s` at node `i` is `s` at node `i.rev` of
`CartanMatrix.D n`. -/
@[expose] noncomputable def torusB (K : Type) [Field K] : (Fin n → Kˣ) →* points n hn K :=
  (weightTorusPoints n hn K).comp
    { toFun := fun s j => s j.rev
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

theorem torusB_apply (K : Type) [Field K] (s : Fin n → Kˣ) :
    torusB n hn K s = weightTorusPoints n hn K (fun j => s j.rev) :=
  rfl

theorem prod_rev {M : Type*} [CommMonoid M] (f : Fin n → M) : ∏ j : Fin n, f j.rev = ∏ j, f j :=
  Equiv.prod_comp Fin.revPerm f

/-- The root datum of the type `D` spin carrier, in Bourbaki's numbering of the nodes (see
`intRootData`); its Cartan matrix is `(CartanMatrix.D n).submatrix Fin.rev Fin.rev`. -/
@[expose] noncomputable def rootData (K : Type) [Field K] :
    RootData K (Fin (dimension n)) (Fin n) :=
  RootData.ofInt (intRootData n hn) (points n hn K)
    (fun k => rootSubgroupPoints n hn (k.map Fin.rev Fin.rev) K) (torusB n hn K)
    (fun i u => coe_rootSubgroupPoints_eq_one_add_smul n hn (.inl i.rev) K u)
    (fun i u => coe_rootSubgroupPoints_eq_one_add_smul n hn (.inr i.rev) K u)
    (fun s => by
      rw [torusB_apply, coe_weightTorusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
        Matrix.GeneralLinearGroup.coe_diagonal_apply]
      simp only [torusCharacter_def]
      congr 1
      funext a
      rw [← prod_rev n (fun j => s j ^ wt n a j.rev)]
      simp only [Fin.rev_rev]
      rfl)
    (fun s i u => by
      rw [torusB_apply]
      change weightTorusPoints n hn K _ * rootSubgroupPoints n hn (.inl i.rev) K u *
        (weightTorusPoints n hn K _)⁻¹ = rootSubgroupPoints n hn (.inl i.rev) K _
      rw [weightTorusPoints_conj_rootSubgroupPoints, torusCharacter_def]
      congr 4
      rw [← prod_rev n (fun j => s j ^ (CartanMatrix.D n).submatrix Fin.rev Fin.rev j i)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [TypeDStd.rootGeneratorWeight_inl, D_symm, Matrix.submatrix_apply, Fin.rev_rev])
    (fun s i u => by
      rw [torusB_apply]
      change weightTorusPoints n hn K _ * rootSubgroupPoints n hn (.inr i.rev) K u *
        (weightTorusPoints n hn K _)⁻¹ = rootSubgroupPoints n hn (.inr i.rev) K _
      rw [weightTorusPoints_conj_rootSubgroupPoints, torusCharacter_def]
      congr 4
      rw [← Finset.prod_inv_distrib,
        ← prod_rev n (fun j => (s j ^ (CartanMatrix.D n).submatrix Fin.rev Fin.rev j i)⁻¹)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [TypeDStd.rootGeneratorWeight_inr, D_symm, Matrix.submatrix_apply, Fin.rev_rev,
        _root_.zpow_neg])

theorem rootData_G (K : Type) [Field K] : (rootData n hn K).G = points n hn K := rfl

theorem rootData_root (K : Type) [Field K] (k : Fin n ⊕ Fin n) :
    (rootData n hn K).root k = rootSubgroupPoints n hn (k.map Fin.rev Fin.rev) K := rfl

theorem rootData_torus (K : Type) [Field K] :
    (rootData n hn K).torus = torusB n hn K := rfl

theorem rootData_CM (K : Type) [Field K] :
    (rootData n hn K).CM = (CartanMatrix.D n).submatrix Fin.rev Fin.rev := rfl

end CFSG.RankThree.PartTwo.Census.Spin.CarrierD

end

namespace CFSG.LocalAnalysis.GLTheoremA.I167
open TauCeti

public theorem exc_component_shape_aux1 (t : DynkinType) (ht : t.Valid) (i : Fin t.rank)
    (j : Fin t.numRoots) :
    (t.simplyConnectedRootDatum ht).toLinearMap
        ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))
        ((t.simplyConnectedRootDatum ht).coroot j)
      = ∑ k, t.cartanMatrix i k * (t.simplyConnectedRootDatum ht).coroot j k := by
  have hx : (t.simplyConnectedRootDatum ht).coroot j =
      ∑ k, (t.simplyConnectedRootDatum ht).coroot j k •
        (t.simplyConnectedRootDatum ht).coroot (t.simpleIndex ht k) := by
    funext l
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, DynkinType.coroot_simpleIndex, Pi.single_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [show l ≠ b from fun h => hb h.symm]
    · intro h; simp at h
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, RootPairing.root_coroot_eq_pairing,
    DynkinType.pairing_simpleIndex]
  ring

end CFSG.LocalAnalysis.GLTheoremA.I167
