module

public import CFSG.LocalAnalysis.StandardType.GGFieldTwoDefs
public import CFSG.LocalAnalysis.StandardType.GGFieldTwoCornerDefs
public import CFSG.LocalAnalysis.StandardType.GGD4OddCentKLocal
public import CFSG.LocalAnalysis.StandardType.GGUSixTwoLayer
public import CFSG.LocalAnalysis.StandardType.GGLabelRigid
public import CFSG.LocalAnalysis.StandardType.GGTPNThmRACoreUni
public import CFSG.LocalAnalysis.StandardType.GGD4OddCentJLevel
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

open CFSG.Open CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Solomon.Coordinator.LieComp
  CFSG.LieType.Universal.Unitary CFSG.RankThree.PartOne.KCPrimary
  CFSG.RankThree.PartOne.KCUnitary CFSG.ClassicalGroups.UnitaryFlag
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.LocalAnalysis.GLTheoremA.KD264Lie
  CFSG.LocalAnalysis.GLTheoremA.T263.SK
open TableBU TablePThreeKG CFSG.RankThree.PartOne.KCUnitaryModel
open Polynomial Module Matrix

private theorem ltrca_ca1
    {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hset : GGFieldTwoCornerSetting p B Bs x L D J y K) :
    ∃ (hN : Bs ≤ Subgroup.normalizer (K : Set G))
      (hx : x ∈ Subgroup.normalizer (K : Set G)),
      GGTPNLocalCore 3 (ggAutsOf K Bs hN) (K.normalizerMonoidHom ⟨x, hx⟩) (J.subgroupOf K) ∧
      GGTPNMarked 3 (fun _ lab => lab = (⟨.twA, 5, 1⟩ : LargeEvenLabel))
        (ggAutsOf K Bs hN) := by
  obtain ⟨hc, hL, hK, hn, hJK, hp3, hl, _hlabJ⟩ := hset
  subst hp3
  have hS : LargeEvenSStar 3 B x L := hc.1.2.2.2.2.2.2.1
  have hxB : x ∈ B := hS.2.1
  have hBBs : B ≤ Bs := hc.2.1.1
  have hN : Bs ≤ Subgroup.normalizer (K : Set G) := ggInnerDiagOn_le_normalizer hK
  have hx : x ∈ Subgroup.normalizer (K : Set G) := hN (hBBs hxB)
  have hloc : GGTPNLocalCore 3 (ggAutsOf K Bs hN) (K.normalizerMonoidHom ⟨x, hx⟩)
      (J.subgroupOf K) :=
    ggTPNTrLocalCore_holds G 3 B Bs x L D J y K hc hL hK hn hJK hN hx
  have hrig : GGLabelRigidInput := ggLabelRigidInput_holds
  have hΛ51 : LargeEvenInLambda2 (⟨.twA, 5, 1⟩ : LargeEvenLabel) := by
    norm_num [LargeEvenInLambda2]
  have hmark₁ := ggInnerDiagOn_relabel hrig hK hΛ51 hl
  have hhalf : LargeEvenHalfSplit 3 (⟨.twA, 5, 1⟩ : LargeEvenLabel)
      (Subgroup.center ↥K = ⊥) :=
    Or.inl (Or.inr (Or.inl ⟨by simp [LargeEvenUntwisted], by decide, by norm_num⟩))
  have hmark : GGTPNMarked 3 (fun _ lab => lab = (⟨.twA, 5, 1⟩ : LargeEvenLabel))
      (ggAutsOf K Bs hN) := by
    unfold GGTPNMarked
    refine largeEvenMarking_mono ?_ hmark₁
    rintro lab R _ I F θ ⟨hlab_eq, _hBs, h3⟩
    subst hlab_eq
    exact ⟨rfl, hhalf, ggInducedInn_of_clause3 hN θ h3⟩
  exact ⟨hN, hx, hloc, hmark⟩

private theorem ltrca_exists_unitary_lift {_p N n : ℕ} {K : Type} [Field K] [Finite K]
    {X : Type} [Group X] {A : Subgroup (MulAut X)} {σ : MulAut X}
    (hUF : UnitaryFieldData 2 n K)
    {θ : X ⧸ Subgroup.center X ≃*
      LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n))}
    (hind : GGInducedInn A θ (LargeEvenMatConjImage
      (LargeEvenProjMk (LargeEvenSUGroup (Fin N) K (2 ^ n)))
      (LargeEvenGUSet (Fin N) K (2 ^ n))))
    (hσA : σ ∈ A) :
    ∃ d ∈ primeFormUnitary hUF (idGram K N), IsConjBy d (ggInducedAut θ σ) := by
  classical
  have hS : LargeEvenGUSet (Fin N) K (2 ^ n) ⊆
      Subgroup.normalizer (LargeEvenSUGroup (Fin N) K (2 ^ n) : Set (GL (Fin N) K)) :=
    TableBUE.gu_subset_normalizer (d := N) hUF
  obtain ⟨M, hM, hMeq⟩ := TableB.exists_eq_projConj hS (hind σ hσA)
  obtain ⟨u, hu⟩ := TableBU63.exists_unitary_of_gu (n := n) (d := N) hUF hM
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin N) u * M, hu, ?_⟩
  intro g g' hgg'
  rw [hMeq]
  show (LargeEvenProjMk (LargeEvenSUGroup (Fin N) K (2 ^ n)))
      ((LargeEvenSUGroup (Fin N) K (2 ^ n)).normalizerMonoidHom ⟨M, hS hM⟩ g) =
    (LargeEvenProjMk (LargeEvenSUGroup (Fin N) K (2 ^ n))) g'
  congr 1
  apply Subtype.ext
  show M * (g : GL (Fin N) K) * M⁻¹ = (g' : GL (Fin N) K)
  rw [hgg', InndiagSU.scalar_mul_conj]

private theorem ltrca_component_primeForm {p N n : ℕ} {K : Type} [Field K] [Finite K]
    {X : Type} [Group X] [Finite X] {A : Subgroup (MulAut X)} {σ : MulAut X} {J : Subgroup X}
    (hX : commutator X = ⊤) (hN1 : 1 ≤ N)
    (hloc : GGTPNLocalCore p A σ J)
    (hUF : UnitaryFieldData 2 n K)
    {θ : X ⧸ Subgroup.center X ≃*
      LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n))}
    (_hind : GGInducedInn A θ (LargeEvenMatConjImage
      (LargeEvenProjMk (LargeEvenSUGroup (Fin N) K (2 ^ n)))
      (LargeEvenGUSet (Fin N) K (2 ^ n))))
    {d : GL (Fin N) K} (hd : d ∈ primeFormUnitary hUF (idGram K N))
    (hdconj : IsConjBy d (ggInducedAut θ σ)) :
    ∃ (Jbar : Subgroup (LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n))))
      (T : Subgroup (primeFormP hUF (idGram K N))),
      CFSG.Assembly.IsComponentOf Jbar (ggAutFixedSubgroup (ggInducedAut θ σ)) ∧
      T = Jbar.map (InndiagSU.projEquiv hUF hN1).toMonoidHom ∧
      CFSG.Open.IsComponentOf T
        (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
          (primeFormConjHom hUF (idGram K N) ⟨d, hd⟩)) ∧
      Nonempty (↥J ⧸ Subgroup.center ↥J ≃* ↥T ⧸ Subgroup.center ↥T) := by
  classical
  let e : LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n)) ≃*
      primeFormP hUF (idGram K N) := InndiagSU.projEquiv hUF hN1
  let δ' : MulAut (LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n))) := ggInducedAut θ σ
  let Jbar : Subgroup (LargeEvenProj (LargeEvenSUGroup (Fin N) K (2 ^ n))) :=
    J.map (TablePThreeKG.proj θ)
  let T : Subgroup (primeFormP hUF (idGram K N)) := Jbar.map e.toMonoidHom
  have hJ : CFSG.Assembly.IsComponentOf J (ggAutFixedSubgroup σ) := hloc.2.2.2.1
  obtain ⟨hJbar, hisoJ⟩ := ggTPNComponent_map_proj_congr hX hJ θ
  have hfix : Subgroup.map e.toMonoidHom (ggAutFixedSubgroup δ') =
      CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (primeFormConjHom hUF (idGram K N) ⟨d, hd⟩) := by
    ext y
    rw [Subgroup.mem_map_equiv]
    have h := TablePThreeKG.uni_cube_fixSubgroup_projEquiv hUF hN1 hdconj hd (e.symm y)
    simpa only [e, MulEquiv.apply_symm_apply] using h
  have hfixcongr : CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (MulAut.congr e δ') =
      CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (primeFormConjHom hUF (idGram K N) ⟨d, hd⟩) := by
    rw [LocalAnalysis.GLTheoremB.MovingAround.Inputs256k.fixSubgroup_congr_k]
    exact hfix
  have hcomp : CFSG.Assembly.IsComponentOf T
      (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup (MulAut.congr e δ')) := by
    rw [LocalAnalysis.GLTheoremB.MovingAround.Inputs256k.fixSubgroup_congr_k]
    refine ⟨Subgroup.map_mono hJbar.1, CFSG.Assembly.IsSubnormal.map e.toMonoidHom hJbar.2.1, ?_⟩
    exact CFSG.Assembly.IsQuasisimple.of_mulEquiv
      (Subgroup.equivMapOfInjective Jbar e.toMonoidHom e.injective).symm hJbar.2.2
  have hT : CFSG.Open.IsComponentOf T
      (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
        (primeFormConjHom hUF (idGram K N) ⟨d, hd⟩)) := by
    rw [← hfixcongr, ← CFSG.Assembly.isComponentOf_iff_open]
    exact hcomp
  let eJ : Jbar ≃* Jbar.map e.toMonoidHom :=
    Subgroup.equivMapOfInjective Jbar e.toMonoidHom e.injective
  have hcenter : (Subgroup.center Jbar).map eJ.toMonoidHom =
      Subgroup.center (Jbar.map e.toMonoidHom) := Subgroup.map_center_eq eJ
  exact ⟨Jbar, T, hJbar, rfl, hT, ⟨hisoJ.some.trans (QuotientGroup.congr _ _ eJ hcenter)⟩⟩

private theorem ltrca_ca2 {X : Type} [Group X] [Finite X]
    {A : Subgroup (MulAut X)} {σ : MulAut X} {J : Subgroup X}
    (hloc : GGTPNLocalCore 3 A σ J)
    (hmk : GGTPNMarked 3 (fun _ lab => lab = (⟨.twA, 5, 1⟩ : LargeEvenLabel)) A) :
    (∃ k : ℕ, 3 ≤ k ∧ GGHasLabel (⟨.twA, k, 1⟩ : LargeEvenLabel)
        (↥J ⧸ Subgroup.center ↥J)) ∨
      GGHasLabel (⟨.A, 1, 3⟩ : LargeEvenLabel) (↥J ⧸ Subgroup.center ↥J) := by
  obtain ⟨hcomm, hΛX⟩ := raUni_marking hmk
  obtain ⟨K, hFld, hFin, hcard, θ, hind⟩ :=
    raUni_exists_unitary_model (labX := (⟨.twA, 5, 1⟩ : LargeEvenLabel)) rfl hmk
  let : Field K := hFld
  let : Finite K := hFin
  have hcard' : Nat.card K = (2 ^ 1) ^ 2 := by simpa using hcard
  have hUF : UnitaryFieldData 2 1 K := unitaryFieldData_of_card hcard' (by norm_num)
  have hσA : σ ∈ A := hloc.2.1
  have hσ3 : σ ^ 3 = 1 := hloc.1.2 σ hσA
  have hδ3 : (ggInducedAut θ σ) ^ 3 = 1 := by rw [← map_pow, hσ3, map_one]
  obtain ⟨d, hd, hdconj⟩ :=
    ltrca_exists_unitary_lift (_p := 3) (N := 6) (n := 1) hUF hind hσA
  have hpq : 3 ∣ 2 ^ 1 + 1 := by norm_num
  have hN3 : 3 ≤ 6 := by norm_num
  have hNq : (6, 2 ^ 1) ≠ (3, 2) := by norm_num
  obtain ⟨c, hdp⟩ :=
    raUni_pow_scalar_of_isConjBy hUF hcard' hN3 hNq Nat.prime_three hpq hd hdconj hδ3
  obtain ⟨Jbar, T, hJbar, hTeq, hT, hequiv⟩ :=
    ltrca_component_primeForm (p := 3) (N := 6) (n := 1) hcomm (by norm_num) hloc hUF hind hd hdconj
  by_cases hsplit : ∃ b : K, b ^ 3 = (c : K)
  ·
    have hc_mem : Matrix.GeneralLinearGroup.scalar (Fin 6) c ∈
        primeFormUnitary hUF (idGram K 6) := by
      rw [← hdp]
      exact Subgroup.pow_mem _ hd 3
    have hcn : hUF.norm (c : K) = 1 :=
      norm_eq_one_of_scalar_mem_primeFormUnitary hUF (by norm_num) 1 hc_mem
    obtain ⟨d', hd', u, hd'p, hd'eq, hconj⟩ :=
      raUni_rescale (p := 3) (N := 6) (n := 1) hUF hcard' Nat.prime_three hpq hd hdp hcn hsplit
    have hδ' : IsConjBy d' (ggInducedAut θ σ) := by
      intro h h' hrel
      refine hdconj h h' ?_
      show (h' : GL (Fin 6) K) = d * (h : GL (Fin 6) K) * d⁻¹
      rw [hrel, hd'eq]
      exact InndiagSU.scalar_mul_conj u d (h : GL (Fin 6) K)
    have hT' : CFSG.Open.IsComponentOf T
        (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup
          (primeFormConjHom hUF (idGram K 6) ⟨d', hd'⟩)) := by
      rw [hconj]; exact hT
    have hq : 2 ≤ 2 ^ 1 := by norm_num
    have H : UnitaryPrimaryData hUF.bar (idForm hUF 6) (Matrix.GeneralLinearGroup.toLin d') :=
      CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433.UnitaryBlocks.primaryData_toLin'
        hUF hd' Nat.prime_three (by norm_num) (by rw [hd'p, map_one])
    obtain ⟨a₀, ha₀⟩ := exists_good_primaryFactor_of_component hq ⟨d', hd'⟩ rfl H T hT'
    rcases raUni_split_component (p := 3) (N := 6) (n := 1) hUF hcard'
        Nat.prime_three (by norm_num) hpq hd' hd'p a₀ ha₀ with
      ⟨hm2, F, hF, hFt, hFcard, h4, g, hg, hgk⟩ | ⟨h3m, hane, E, hE, hEt, hEcard, g, hg, hgk⟩
    · let : Field F := hF
      let : Fintype F := hFt
      exfalso
      have h2 : Fintype.card F = 2 := by simpa using hFcard
      omega
    · let : Field E := hE
      let : Fintype E := hEt
      have hane3 : primaryMultiplicity (Matrix.GeneralLinearGroup.toLin d' :
          Module.End K (Fin 6 → K)) (a₀.1 : K[X]) ≠ 3 := by
        intro h3
        exact hane (by rw [h3]; norm_num)
      have hlabT : GGHasLabel (⟨.twA,
          primaryMultiplicity (Matrix.GeneralLinearGroup.toLin d' : Module.End K (Fin 6 → K))
            (a₀.1 : K[X]) - 1, 1⟩ : LargeEvenLabel)
          (↥J ⧸ Subgroup.center ↥J) :=
        (raUni_split_label_twA (a := primaryMultiplicity
            (Matrix.GeneralLinearGroup.toLin d' : Module.End K (Fin 6 → K)) (a₀.1 : K[X]))
          (n := 1) (R := ↥J ⧸ Subgroup.center ↥J) (S := ↥T)
          (by simpa using hEcard) (by norm_num) h3m hane hg hgk hequiv.some).2
      exact Or.inl ⟨primaryMultiplicity (Matrix.GeneralLinearGroup.toLin d' :
        Module.End K (Fin 6 → K)) (a₀.1 : K[X]) - 1, by omega, hlabT⟩
  ·
    have hc : ∀ b : K, b ^ 3 ≠ (c : K) := fun b hb => hsplit ⟨b, hb⟩
    obtain ⟨-, -, -, hcases⟩ :=
      unitary_fieldType_component (p := 3) (ℓ := 2) (f := 1) (n := 6)
        Nat.prime_three hUF (by norm_num) ⟨d, hd⟩ hdp hc hT
    rcases hcases with ⟨-, F, hF, hFt, hFcard, g, hg, hgk⟩ | ⟨h3Np, -⟩
    · let : Field F := hF
      let : Fintype F := hFt
      have hlabT : GGHasLabel (⟨.A, 1, 3⟩ : LargeEvenLabel) (↥T ⧸ Subgroup.center ↥T) :=
        (raUni_nonSplit_label_A (hUF := hUF) (p := 3) (N := 6) (n := 1) (F := F)
          (by norm_num) (by simpa using hFcard) hg hgk).2
      exact Or.inr (ggTP_hasLabel_of_mulEquiv hequiv.some.symm hlabT)
    · omega

private theorem ltrca_not_iso_twA {k : ℕ} (_hk : 3 ≤ k) {lab : LargeEvenLabel}
    (h : GGTPNRankOne lab) : ¬ GGLabelIso lab (⟨.twA, k, 1⟩ : LargeEvenLabel) := by
  intro hiso
  unfold GGLabelIso at hiso
  rcases hiso with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rw [h1] at h
    simp [GGTPNRankOne] at h
  · obtain ⟨-, ht, -⟩ := h1
    exact absurd ht (by simp)
  · obtain ⟨-, h2⟩ := h1
    exact absurd h2 (by simp)
  · obtain ⟨-, h2⟩ := h1
    exact absurd h2 (by simp)
  · obtain ⟨h1a, h2⟩ := h1
    have hn : lab.n = 1 := by
      simpa using (congrArg (fun l : LargeEvenLabel => l.n) h2).symm
    rw [hn] at h1a
    rw [h1a] at h
    simp [GGTPNRankOne] at h
  · obtain ⟨-, h2⟩ := h1
    exact absurd h2 (by simp)
  · obtain ⟨-, h2⟩ := h1
    exact absurd h2 (by simp)
  · obtain ⟨h1a, -⟩ := h1
    exact absurd h1a (by simp)

private theorem ltrca_ca3
    {Q : Type} [Group Q]
    (hclass : (∃ k : ℕ, 3 ≤ k ∧ GGHasLabel (⟨.twA, k, 1⟩ : LargeEvenLabel) Q) ∨
      GGHasLabel (⟨.A, 1, 3⟩ : LargeEvenLabel) Q)
    (hlab : ∃ lab : LargeEvenLabel, LargeEvenInLambda2 lab ∧ GGTPNRankOne lab ∧
      GGHasLabel lab Q) :
    GGHasLabel (⟨.A, 1, 3⟩ : LargeEvenLabel) Q := by
  rcases hclass with ⟨k, hk, hkQ⟩ | h13
  · obtain ⟨lab, hΛ, hrk, hlabQ⟩ := hlab
    have hΛk : LargeEvenInLambda2 (⟨.twA, k, 1⟩ : LargeEvenLabel) := by
      simp only [LargeEvenInLambda2]
      omega
    exact absurd (ggLabelRigidInput_holds lab (⟨.twA, k, 1⟩ : LargeEvenLabel) Q hΛ hΛk
      hlabQ hkQ) (ltrca_not_iso_twA hk hrk)
  · exact h13

theorem ggFieldTwoCorner_rankOne :
    GGFieldTwoCornerRankOne := by
  intro G _ _ p B Bs x L D J y K hset hlab
  obtain ⟨hN, hx, hloc, hmk⟩ := ltrca_ca1 hset
  exact ltrca_ca3 (ltrca_ca2 hloc hmk) hlab

theorem ggFieldTwoCorner_of_split (ha : GGFieldTwoCornerRankOne) (hb : GGFieldTwoCornerNoSL28) :
    GGFieldTwoCorner := by
  intro G _ _ p B Bs x L D J y K hc hL hK hn hJK hp3 hl hlab lab hΛ hhas hrk
  have hset : GGFieldTwoCornerSetting p B Bs x L D J y K :=
    ⟨hc, hL, hK, hn, hJK, hp3, hl, hlab⟩
  exact hb G p B Bs x L D J y K hset (ha G p B Bs x L D J y K hset ⟨lab, hΛ, hrk, hhas⟩)

end CFSG.StandardType

end
