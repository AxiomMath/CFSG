module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.F151Defs

public section

namespace CFSG.LocalAnalysis.GLTheoremA.F151

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremB

private theorem shapeModelNormAt_of_shapeModelAt {R : Type} [Group R] [Finite R] (p : ℕ)
    (h : ShapeModelAt R p) : ShapeModelNormAt R p :=
  fun x y hx hxp hyp hcomm J hJ => (h x y hx hxp hyp hcomm J hJ).1

private noncomputable def quotEquivBarX' {p : ℕ} {G : Type} [Group G] [Finite G]
    {C L : Subgroup G} (hLC : L ≤ C) (hsn : IsSubnormal L C) :
    (↥L ⧸ GLAPPrimeCore p ↥L) ≃* ↥(barX p C L) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_barMap_eq' hLC hsn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (barMap p hLC) (barMap_surjective hLC))

private theorem commutator_pQuot_of_glaPComponent {p : ℕ} {G : Type} [Group G] [Finite G]
    {X J : Subgroup G} (hJ : GLAPComponent p X J) : commutator (PQuot p J) = ⊤ := by
  have hcomp : CFSG.Open.IsQuasisimple (barX p X J) := hJ.2.2.1.2.2
  let e : PQuot p J ≃* ↥(barX p X J) := quotEquivBarX' (p := p) hJ.1 hJ.2.1
  have htop : (⊤ : Subgroup (PQuot p J)).map e.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  have hm : (commutator (PQuot p J)).map e.toMonoidHom =
      (⊤ : Subgroup (PQuot p J)).map e.toMonoidHom := by
    rw [commutator_def, Subgroup.map_commutator, htop]
    exact hcomp.1
  exact Subgroup.map_injective e.injective hm

theorem shapeModelNormIso_holds : ShapeModelNormIso := by
  intro R R' _ _ _ _ e p h x' y' hx' hxp hyp hcomm J' hJ'
  let x : R := e.symm x'
  let y : R := e.symm y'
  have hx : x ≠ 1 := by
    intro hx1
    apply hx'
    calc x' = e x := (MulEquiv.apply_symm_apply e x').symm
      _ = e 1 := by rw [hx1]
      _ = 1 := map_one e
  have hxp' : x ^ p = 1 := by
    show (e.symm x') ^ p = 1
    rw [← map_pow, hxp, map_one]
  have hyp' : y ^ p = 1 := by
    show (e.symm y') ^ p = 1
    rw [← map_pow, hyp, map_one]
  have hcomm' : Commute x y := by
    show x * y = y * x
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hcomm
  let J : Subgroup R := J'.map e.symm.toMonoidHom
  have hJ : GLAPComponent p (Subgroup.centralizer ({x} : Set R)) J := by
    have h1 := glaPComponent_map_mulEquiv' (p := p) e.symm hJ'
    have h2 : (Subgroup.centralizer ({x'} : Set R')).map e.symm.toMonoidHom =
        Subgroup.centralizer ({x} : Set R) := by
      show (Subgroup.centralizer ({x'} : Set R')).map e.symm.toMonoidHom =
        Subgroup.centralizer ({e.symm x'} : Set R)
      exact map_centralizer_singleton_eq e.symm x'
    rwa [h2] at h1
  have hyN : y ∈ Subgroup.normalizer (J : Set R) :=
    h x y hx hxp' hyp' hcomm' J hJ
  have hJmap : J.map e.toMonoidHom = J' := by
    show (J'.map e.symm.toMonoidHom).map e.toMonoidHom = J'
    rw [Subgroup.map_map,
      show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id R' by ext x; simp,
      Subgroup.map_id]
  have hy'mem : y' ∈ (Subgroup.normalizer (J : Set R)).map e.toMonoidHom := by
    have h := Subgroup.mem_map_of_mem e.toMonoidHom hyN
    rwa [show e.toMonoidHom y = y' from MulEquiv.apply_symm_apply e y'] at h
  rwa [Subgroup.map_equiv_normalizer_eq J e, hJmap] at hy'mem

theorem shapeModelIso_holds : ShapeModelIso := by
  intro hMT R R' _ _ _ _ e p h x' y' hx' hxp hyp hcomm J' hJ'
  have hy'N : y' ∈ Subgroup.normalizer (J' : Set R') :=
    (shapeModelNormIso_holds R R' e p (shapeModelNormAt_of_shapeModelAt p h))
      x' y' hx' hxp hyp hcomm J' hJ'
  refine ⟨hy'N, ?_⟩
  let x : R := e.symm x'
  let y : R := e.symm y'
  have hx : x ≠ 1 := by
    intro hx1
    apply hx'
    calc x' = e x := (MulEquiv.apply_symm_apply e x').symm
      _ = e 1 := by rw [hx1]
      _ = 1 := map_one e
  have hxp' : x ^ p = 1 := by
    show (e.symm x') ^ p = 1
    rw [← map_pow, hxp, map_one]
  have hyp' : y ^ p = 1 := by
    show (e.symm y') ^ p = 1
    rw [← map_pow, hyp, map_one]
  have hcomm' : Commute x y := by
    show x * y = y * x
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hcomm
  let J : Subgroup R := J'.map e.symm.toMonoidHom
  have hJ : GLAPComponent p (Subgroup.centralizer ({x} : Set R)) J := by
    have h1 := glaPComponent_map_mulEquiv' (p := p) e.symm hJ'
    have h2 : (Subgroup.centralizer ({x'} : Set R')).map e.symm.toMonoidHom =
        Subgroup.centralizer ({x} : Set R) := by
      show (Subgroup.centralizer ({x'} : Set R')).map e.symm.toMonoidHom =
        Subgroup.centralizer ({e.symm x'} : Set R)
      exact map_centralizer_singleton_eq e.symm x'
    rwa [h2] at h1
  have hInn : InnDiagOn p (Subgroup.zpowers y) J :=
    (h x y hx hxp' hyp' hcomm' J hJ).2
  obtain ⟨ψ, hψ⟩ := exists_pSimple_equiv_map (p := p) e.symm J'
  have hperf : commutator (PQuot p J') = ⊤ := commutator_pQuot_of_glaPComponent hJ'
  have hind : ∀ s s' : PSimple p J', indRelS p J' y' s s' →
      indRelS p J y (ψ s) (ψ s') := fun s s' hs => hψ y' s s' hs
  exact hMT R' R p J' J y' y ψ hperf hy'N hind hInn

end CFSG.LocalAnalysis.GLTheoremA.F151

end
