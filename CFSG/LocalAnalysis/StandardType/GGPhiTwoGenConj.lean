module

public import CFSG.LocalAnalysis.StandardType.GGPhiTwoRootGenDefs
public import CFSG.RankThree.Chevalley.SteinbergCEF4EvenQPlusWeyl
public import CFSG.RankThree.PartOne.KE.ConjRootSpan
public import CFSG.RankThree.PartOne.KLCE.A2Sector

public section

namespace CFSG.StandardType.PhiTwoRootGen

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

private theorem ggPhiTwoConj_entrywiseHom_canonicalRep
    {τ : Tag} {M : Type} [Field M] [CharP M 2] (σ : M →+* M) (v : WeylGroup τ) :
    Units.map (entrywiseHom σ) (canonicalRep (coxeterSystem τ) M v) =
      canonicalRep (coxeterSystem τ) M v := by
  obtain ⟨ω, -, rfl⟩ := (coxeterSystem τ).exists_isReduced v
  rw [RankThree.PartOne.KE.qplus_canonicalRep_wordProd (K := M) (ω := ω)]
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih,
      ggPhiTwoConj_entrywise_weylElt_one σ i]

theorem isLang_mul_canonicalRep
    {τ : Tag} {L : Type} [Field L] [CharP L 2] {Fr : L →+* L}
    {w v : WeylGroup τ} (hwv : v * w = w * v) {g0 : ModGL τ L}
    (hg0 : Units.map (entrywiseHom Fr) g0 = g0 * canonicalRep (coxeterSystem τ) L w) :
    Units.map (entrywiseHom Fr) (g0 * canonicalRep (coxeterSystem τ) L v) =
      (g0 * canonicalRep (coxeterSystem τ) L v) * canonicalRep (coxeterSystem τ) L w := by
  have hcomm :
      canonicalRep (coxeterSystem τ) L w * canonicalRep (coxeterSystem τ) L v =
        canonicalRep (coxeterSystem τ) L v * canonicalRep (coxeterSystem τ) L w := by
    rw [← KG87B.canonicalRep_mul_two
          (K := L) (w := w) (v := v),
      ← KG87B.canonicalRep_mul_two
          (K := L) (w := v) (v := w), hwv]
  rw [map_mul, hg0, ggPhiTwoConj_entrywiseHom_canonicalRep Fr v,
    mul_assoc, hcomm, ← mul_assoc]

theorem phiTwoComp_mul_canonicalRep
    {τ : Tag} {K : Type} [Field K] (g0 : ModGL τ (AlgebraicClosure K))
    (v : WeylGroup τ) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) :
    phiTwoComp (g0 * canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v) γ =
      phiTwoComp g0 (v • γ) := by
  have hS : ∀ δ ∈ ({γ, -γ} : Set (Fin τ.rank → ℤ)), IsRoot τ δ := by
    intro δ hδ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
    rcases hδ with rfl | rfl
    · exact hγ
    · exact IsRoot.neg hγ
  have hmap :
      (rootSpan τ (AlgebraicClosure K) ({γ, -γ} : Set (Fin τ.rank → ℤ))).map
          (MulAut.conj (canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v)).toMonoidHom =
        rootSpan τ (AlgebraicClosure K) ({v • γ, -(v • γ)} : Set (Fin τ.rank → ℤ)) := by
    have h := CFSG.RankThree.PartOne.KE.map_conj_rootSpan (L := AlgebraicClosure K)
      (v := v) (S := ({γ, -γ} : Set (Fin τ.rank → ℤ))) hS
    rw [Set.image_pair, smul_neg] at h
    simpa using h
  ext x
  rw [mem_phiTwoComp_iff, mem_phiTwoComp_iff]
  rw [show (g0 * canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v)⁻¹ *
          baseChangeGL (algebraMap K (AlgebraicClosure K)) (x : ModGL τ K) *
          (g0 * canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v) =
        (MulAut.conj (canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v)).symm
          (g0⁻¹ * baseChangeGL (algebraMap K (AlgebraicClosure K)) (x : ModGL τ K) * g0) from by
      rw [MulAut.conj_symm_apply]; group]
  rw [← hmap, Subgroup.mem_map_equiv]

theorem iSup_phiTwoComp_mul_canonicalRep
    {τ : Tag} {K : Type} [Field K] (g0 : ModGL τ (AlgebraicClosure K))
    (v : WeylGroup τ) :
    (⨆ γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ},
        phiTwoComp (g0 * canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v) γ.1) =
      ⨆ γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ}, phiTwoComp g0 γ.1 := by
  have hstep : ∀ γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ},
      phiTwoComp (g0 * canonicalRep (coxeterSystem τ) (AlgebraicClosure K) v) γ.1 =
        phiTwoComp g0 (v • γ.1) :=
    fun γ => phiTwoComp_mul_canonicalRep g0 v γ.2
  simp_rw [hstep]
  let e : {γ : Fin τ.rank → ℤ // IsRoot τ γ} ≃ {γ : Fin τ.rank → ℤ // IsRoot τ γ} :=
    MulAction.toPerm v
  have hfun : (fun γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ} => phiTwoComp g0 (v • γ.1)) =
      fun γ => phiTwoComp g0 (e γ).1 := by
    funext γ
    simp [e]
  rw [hfun]
  exact Equiv.iSup_comp
    (g := fun y : {γ : Fin τ.rank → ℤ // IsRoot τ γ} => phiTwoComp g0 y.1) e

theorem phiTwoComp_baseChange_mul
    {τ : Tag} {K : Type} [Field K] (h : adjointGroup τ K) (g0 : ModGL τ (AlgebraicClosure K))
    (γ : Fin τ.rank → ℤ) :
    phiTwoComp (baseChangeGL (algebraMap K (AlgebraicClosure K)) (h : ModGL τ K) * g0) γ =
      (phiTwoComp g0 γ).map (MulAut.conj h).toMonoidHom := by
  ext x
  rw [mem_phiTwoComp_iff]
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_phiTwoComp_iff]
  rw [show (baseChangeGL (algebraMap K (AlgebraicClosure K)) (h : ModGL τ K) * g0)⁻¹ *
          baseChangeGL (algebraMap K (AlgebraicClosure K)) (x : ModGL τ K) *
          (baseChangeGL (algebraMap K (AlgebraicClosure K)) (h : ModGL τ K) * g0) =
        g0⁻¹ * baseChangeGL (algebraMap K (AlgebraicClosure K))
          (↑(h⁻¹ * x * h) : ModGL τ K) * g0 from by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
      group]

theorem iSup_phiTwoComp_baseChange_mul
    {τ : Tag} {K : Type} [Field K] (h : adjointGroup τ K) (g0 : ModGL τ (AlgebraicClosure K)) :
    (⨆ γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ},
        phiTwoComp (baseChangeGL (algebraMap K (AlgebraicClosure K)) (h : ModGL τ K) * g0) γ.1) =
      (⨆ γ : {γ : Fin τ.rank → ℤ // IsRoot τ γ}, phiTwoComp g0 γ.1).map
        (MulAut.conj h).toMonoidHom := by
  rw [Subgroup.map_iSup]
  exact iSup_congr fun γ => phiTwoComp_baseChange_mul h g0 γ.1

end CFSG.StandardType.PhiTwoRootGen

end
