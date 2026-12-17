module

public import CFSG.LieType.Universal.SpinOmega.PlusIncl
import CFSG.LieType.Universal.Spin.Generation.Eichler
import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointIsometryBasic
import CFSG.RankThree.Classical.SteinbergBJOrthogonalDerivedCentralizer
import CFSG.LieType.Universal.SpinOmega.Kernel
import CFSG.RankThree.PartOne.KC.OrthogonalSupportedMaps
import CFSG.Shared.RankThree.Classical.SteinbergBJOrthogonalDerivedCentralizer

public section

namespace CFSG.LieType.Universal.Spin

open QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.RankThree.PartOne.KCOrthogonal

variable {m n : ℕ} {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

theorem coe_commutatorEquivSpinPlusOfIsometry_symm_apply (e : Q.IsometryEquiv (quadPlus n K))
    (hn : 3 ≤ n) (h2 : (2 : K) = 0) (x : spinGroup (quadPlus n K)) :
    ((commutatorEquivSpinPlusOfIsometry e hn h2).symm x : V ≃ₗ[K] V) =
      (LinearEquiv.autCongr e.toLinearEquiv).symm (spinAction (quadPlus n K) x) := by
  have h := spinAction_commutatorEquivSpinPlusOfIsometry_apply e hn h2
    ((commutatorEquivSpinPlusOfIsometry e hn h2).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, MulEquiv.symm_apply_apply]

private theorem isometryEquiv_polar_symm (e : Q.IsometryEquiv (quadPlus n K))
    (a b : Fin n ⊕ Fin n → K) :
    polar Q (e.symm a) (e.symm b) = polar (quadPlus n K) a b := by
  rw [← CFSG.ComponentClassification.CatalogueBOrthogonalPointIsometry.polar_isometry e
    (e.symm a) (e.symm b), e.apply_symm_apply, e.apply_symm_apply]

theorem coe_commutatorEquivSpinPlusOfIsometry_symm_longRoot
    (e : Q.IsometryEquiv (quadPlus n K)) (hn : 3 ≤ n) (h2 : (2 : K) = 0) {i j : Fin n}
    (hij : i ≠ j) (s t : Bool) (c : K) :
    ((commutatorEquivSpinPlusOfIsometry e hn h2).symm
        ((plusFrame n K hn).longRoot hij s t (Multiplicative.ofAdd c)) : V ≃ₗ[K] V) =
      eichler Q (e.symm (plusVec n K j t)) (c • e.symm (plusVec n K i s)) := by
  rw [coe_commutatorEquivSpinPlusOfIsometry_symm_apply e hn h2,
    HypFrame.spinAction_longRoot_eq_eichler,
    CFSG.ComponentClassification.CatalogueBOrthogonalPointIsometry.eichler_isometry_symm]
  simp

theorem map_longRoot_range_le_supportedDerived (hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1)
    (e : Q.IsometryEquiv (quadPlus n K)) (hn : 3 ≤ n) (h2 : (2 : K) = 0)
    {P : Submodule K V} (hP : (polarBilin (Q.comp P.subtype)).Nondegenerate) {i j : Fin n}
    (hij : i ≠ j) (s t : Bool) (hi : e.symm (plusVec n K i s) ∈ P)
    (hj : e.symm (plusVec n K j t) ∈ P) :
    ((plusFrame n K hn).longRoot hij s t).range.map
        (commutatorEquivSpinPlusOfIsometry e hn h2).symm.toMonoidHom ≤
      (supportedDerived Q P).subgroupOf
        ⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆ := by
  rintro y hy
  rw [Subgroup.mem_subgroupOf]
  rw [Subgroup.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
  obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective a
  change ((commutatorEquivSpinPlusOfIsometry e hn h2).symm
      ((plusFrame n K hn).longRoot hij s t (Multiplicative.ofAdd c)) : V ≃ₗ[K] V) ∈
    supportedDerived Q P
  rw [coe_commutatorEquivSpinPlusOfIsometry_symm_longRoot e hn h2 hij s t c]
  obtain ⟨c₀, hc0, hc1⟩ := hK
  refine eichler_mem_supportedDerived hj (P.smul_mem c hi) ?_ ?_ ?_
  · rw [← e.map_app (e.symm (plusVec n K j t)), e.apply_symm_apply, quadPlus_plusVec]
  · rw [polar_smul_right_eq, isometryEquiv_polar_symm e (plusVec n K j t) (plusVec n K i s),
      polar_quadPlus_plusVec, ite_eq_right (fun h => hij h.1.symm), mul_zero]
  · exact SeitzReduction.OmegaPilot.eichler_mem_orthDerived_of_ne_zero_ne_one hP hc0 hc1 _ _

private theorem autCongrLinear_symm_eq {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (LinearEquiv.autCongr e).symm = LinearEquiv.autCongr e.symm := by
  ext f
  rw [LinearEquiv.autCongr_symm_apply, LinearEquiv.autCongr_apply, LinearEquiv.symm_symm]

theorem map_range_spinGroupMap_plusIncl [Finite K] (e : Q.IsometryEquiv (quadPlus n K))
    (hn : 3 ≤ n) (h2 : (2 : K) = 0) (hm : 3 ≤ m) (σ : Fin m ↪ Fin n) :
    (plusIncl (K := K) σ).spinGroupMap.range.map
        (commutatorEquivSpinPlusOfIsometry e hn h2).symm.toMonoidHom =
      (supportedDerived Q
          ((plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap)).subgroupOf
        ⁅TauCeti.QuadraticMap.orthogonalGroup Q, TauCeti.QuadraticMap.orthogonalGroup Q⁆ := by
  have : Algebra.IsCentral K (CliffordAlgebra (quadPlus n K)) :=
    isCentral_cliffordAlgebra_quadPlus (K := K) (n := n)
  have hf : Function.Injective (spinAction (quadPlus n K)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (ker_spinAction_eq_bot_of_isCentral (quadPlus n K) h2)
  apply le_antisymm
  · rintro g ⟨x, hx, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    have hx' : spinAction (quadPlus n K) x ∈
        supportedDerived (quadPlus n K) (plusInclRange (K := K) σ) := by
      rw [← map_spinAction_range_spinGroupMap_plusIncl h2 hm σ]
      exact Subgroup.mem_map_of_mem _ hx
    have hx'' : LinearEquiv.autCongr e.symm.toLinearEquiv (spinAction (quadPlus n K) x) ∈
        supportedDerived Q
          ((plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap) := by
      rw [← map_supportedDerived_isometryEquiv (e := e.symm)
        (R := plusInclRange (K := K) σ)]
      exact Subgroup.mem_map_of_mem _ hx'
    change ((commutatorEquivSpinPlusOfIsometry e hn h2).symm x : V ≃ₗ[K] V) ∈
      supportedDerived Q ((plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap)
    rw [coe_commutatorEquivSpinPlusOfIsometry_symm_apply, autCongrLinear_symm_eq]
    exact hx''
  · intro g hg
    have hgS : (g : V ≃ₗ[K] V) ∈ supportedDerived Q
        ((plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap) := by
      rwa [Subgroup.mem_subgroupOf] at hg
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm]
    have hmap : ((plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap).map
        e.toLinearEquiv.toLinearMap = plusInclRange (K := K) σ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with ⟨w, hw, hzw⟩
        rw [← hzw]
        simpa using hw
      · intro hy
        refine ⟨e.symm y, ⟨y, hy, rfl⟩, ?_⟩
        exact e.apply_symm_apply y
    have hx'' : LinearEquiv.autCongr e.toLinearEquiv (g : V ≃ₗ[K] V) ∈
        supportedDerived (quadPlus n K) (plusInclRange (K := K) σ) := by
      rw [← hmap, ← map_supportedDerived_isometryEquiv (e := e)
        (R := (plusInclRange (K := K) σ).map e.symm.toLinearEquiv.toLinearMap)]
      exact Subgroup.mem_map_of_mem _ hgS
    have hxSd' : spinAction (quadPlus n K)
        (commutatorEquivSpinPlusOfIsometry e hn h2 g) ∈
        supportedDerived (quadPlus n K) (plusInclRange (K := K) σ) := by
      rw [spinAction_commutatorEquivSpinPlusOfIsometry_apply]
      exact hx''
    have hmemmap : spinAction (quadPlus n K)
        (commutatorEquivSpinPlusOfIsometry e hn h2 g) ∈
        (plusIncl (K := K) σ).spinGroupMap.range.map (spinAction (quadPlus n K)) := by
      rw [map_spinAction_range_spinGroupMap_plusIncl h2 hm σ]
      exact hxSd'
    obtain ⟨a, ha, haeq⟩ := Subgroup.mem_map.mp hmemmap
    rwa [hf haeq] at ha

end CFSG.LieType.Universal.Spin

end
