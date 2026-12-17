module

public import CFSG.LocalAnalysis.StandardType.PhanEResSeamProdAux

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE.Res

open Matrix CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.RootSystem
  CFSG.LieType.Steinberg CFSG.LieType.Chevalley.CosetBuilding CFSG.Monster.B.Geometry
  CFSG.ClassicalInvolution.Phan.PhanE CFSG.ClassicalInvolution.Phan.PhanE.Flag
  CFSG.LieType.Steinberg.CentralExt.SLClosed CFSG.AGLEmbeddingD2.ParabLevi

variable {K : Type} [Group K] {D : UniversalRootDatum K} {n : Fin D.rank → K}
  {H : Fin D.rank → Subgroup K} {Fld : Type} [Field Fld]

set_option hygiene false in
local notation "W" => (coxeterMatrix D.isFiniteType).Group
set_option hygiene false in
local notation "cs" => (coxeterMatrix D.isFiniteType).toCoxeterSystem

variable {M : ChevModel2 D n H Fld}
  (hct : IsCTGroupDatum (coxeterMatrix D.isFiniteType).toCoxeterSystem
    (weylAction D.isFiniteType) D.roots D.rootGroup n H) (hext : SteinbergExtras D n H)
  {w₀ : W} (F : FrobData D n H w₀)
  (hw₀ : IsLongest (coxeterMatrix D.isFiniteType).toCoxeterSystem Set.univ w₀)
  (hsq : ∀ i, n i * n i = 1)

section ProdResidue

variable {ι₁ ι₂ C₁ C₂ : Type}

private theorem hmbSP_prod_gallery_fst (X : ChamberSystem ι₁ C₁) (Y : ChamberSystem ι₂ C₂)
    {S₁ : Set ι₁} {S₂ : Set ι₂} {x : C₁} {y : C₂} {γ : List ((ι₁ ⊕ ι₂) × (C₁ × C₂))}
    (hγ : (X.prod Y).IsGallery (x, y) γ)
    (hJ : ∀ i ∈ galleryType γ, i ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂) :
    (galleryEnd (x, y) γ).1 ∈ X.residue S₁ x := by
  induction γ generalizing x y with
  | nil => exact X.self_mem_residue S₁ x
  | cons p γ ih =>
    obtain ⟨h1, h2⟩ := hγ
    obtain ⟨i, c, d⟩ := p
    have htail : (galleryEnd (c, d) γ).1 ∈ X.residue S₁ c :=
      ih h2 (fun k hk => hJ k (by simp [hk]))
    have hp := hJ i (by simp)
    rw [galleryEnd_cons]
    cases i with
    | inl i₁ =>
      have hx : X.adj i₁ x c := h1.1
      have hi₁ : i₁ ∈ S₁ := by
        rcases hp with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
        · exact (Sum.inl.inj hk') ▸ hk
        · exact absurd hk' (by simp)
      exact X.mem_residue_trans (X.residue_mono (Set.singleton_subset_iff.mpr hi₁) x
        (X.mem_residue_singleton.mpr hx)) htail
    | inr i₂ =>
      have hx : x = c := h1.1
      rw [hx]
      exact htail

private theorem hmbSP_prod_gallery_snd (X : ChamberSystem ι₁ C₁) (Y : ChamberSystem ι₂ C₂)
    {S₁ : Set ι₁} {S₂ : Set ι₂} {x : C₁} {y : C₂} {γ : List ((ι₁ ⊕ ι₂) × (C₁ × C₂))}
    (hγ : (X.prod Y).IsGallery (x, y) γ)
    (hJ : ∀ i ∈ galleryType γ, i ∈ Sum.inl '' S₁ ∪ Sum.inr '' S₂) :
    (galleryEnd (x, y) γ).2 ∈ Y.residue S₂ y := by
  induction γ generalizing x y with
  | nil => exact Y.self_mem_residue S₂ y
  | cons p γ ih =>
    obtain ⟨h1, h2⟩ := hγ
    obtain ⟨i, c, d⟩ := p
    have htail : (galleryEnd (c, d) γ).2 ∈ Y.residue S₂ d :=
      ih h2 (fun k hk => hJ k (by simp [hk]))
    have hp := hJ i (by simp)
    rw [galleryEnd_cons]
    cases i with
    | inl i₁ =>
      have hy : y = d := h1.2
      rw [hy]
      exact htail
    | inr i₂ =>
      have hy : Y.adj i₂ y d := h1.2
      have hi₂ : i₂ ∈ S₂ := by
        rcases hp with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
        · exact absurd hk' (by simp)
        · exact (Sum.inr.inj hk') ▸ hk
      exact Y.mem_residue_trans (Y.residue_mono (Set.singleton_subset_iff.mpr hi₂) y
        (Y.mem_residue_singleton.mpr hy)) htail

private theorem hmbSP_prod_gallery_inl (X : ChamberSystem ι₁ C₁) (Y : ChamberSystem ι₂ C₂)
    {x : C₁} {y : C₂} {γ₁ : List (ι₁ × C₁)} (hγ₁ : X.IsGallery x γ₁) :
    (X.prod Y).IsGallery (x, y)
        (γ₁.map (fun p => ((Sum.inl p.1 : ι₁ ⊕ ι₂), (p.2, y)))) ∧
      galleryEnd (x, y) (γ₁.map (fun p => ((Sum.inl p.1 : ι₁ ⊕ ι₂), (p.2, y)))) =
        (galleryEnd x γ₁, y) := by
  induction γ₁ generalizing x with
  | nil => exact ⟨trivial, rfl⟩
  | cons p γ₁ ih =>
    obtain ⟨h1, h2⟩ := hγ₁
    obtain ⟨h1', h2'⟩ := ih h2
    exact ⟨⟨⟨h1, rfl⟩, h1'⟩, by simpa using h2'⟩

private theorem hmbSP_prod_gallery_inr (X : ChamberSystem ι₁ C₁) (Y : ChamberSystem ι₂ C₂)
    {x : C₁} {y : C₂} {γ₂ : List (ι₂ × C₂)} (hγ₂ : Y.IsGallery y γ₂) :
    (X.prod Y).IsGallery (x, y)
        (γ₂.map (fun p => ((Sum.inr p.1 : ι₁ ⊕ ι₂), (x, p.2)))) ∧
      galleryEnd (x, y) (γ₂.map (fun p => ((Sum.inr p.1 : ι₁ ⊕ ι₂), (x, p.2)))) =
        (x, galleryEnd y γ₂) := by
  induction γ₂ generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons p γ₂ ih =>
    obtain ⟨h1, h2⟩ := hγ₂
    obtain ⟨h1', h2'⟩ := ih h2
    exact ⟨⟨⟨rfl, h1⟩, h1'⟩, by simpa using h2'⟩

theorem hmbSP_prod_residue (X : ChamberSystem ι₁ C₁) (Y : ChamberSystem ι₂ C₂)
    (S₁ : Set ι₁) (S₂ : Set ι₂) (x : C₁) (y : C₂) :
    (X.prod Y).residue (Sum.inl '' S₁ ∪ Sum.inr '' S₂) (x, y) =
      X.residue S₁ x ×ˢ Y.residue S₂ y := by
  ext p
  obtain ⟨a, b⟩ := p
  constructor
  · rintro ⟨γ, hγ, hJ, hend⟩
    refine ⟨?_, ?_⟩
    · have h := hmbSP_prod_gallery_fst X Y hγ hJ
      rwa [hend] at h
    · have h := hmbSP_prod_gallery_snd X Y hγ hJ
      rwa [hend] at h
  · rintro ⟨ha, hb⟩
    obtain ⟨γ₁, hγ₁, hJ₁, hend₁⟩ := ha
    obtain ⟨γ₂, hγ₂, hJ₂, hend₂⟩ := hb
    refine ⟨(γ₁.map fun p => ((Sum.inl p.1 : ι₁ ⊕ ι₂), (p.2, y))) ++
      (γ₂.map fun p => ((Sum.inr p.1 : ι₁ ⊕ ι₂), (a, p.2))), ?_, ?_, ?_⟩
    · rw [ChamberSystem.isGallery_append]
      obtain ⟨h1a, h1b⟩ := hmbSP_prod_gallery_inl X Y hγ₁
      obtain ⟨h2a, h2b⟩ := hmbSP_prod_gallery_inr X Y (x := a) hγ₂
      rw [h1b, hend₁]
      exact ⟨h1a, h2a⟩
    · intro i hi
      rw [galleryType_append, List.mem_append] at hi
      rcases hi with hi | hi
      · rw [galleryType, List.map_map, List.mem_map] at hi
        obtain ⟨q, hq, hq'⟩ := hi
        exact Or.inl ⟨q.1, hJ₁ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩), hq'⟩
      · rw [galleryType, List.map_map, List.mem_map] at hi
        obtain ⟨q, hq, hq'⟩ := hi
        exact Or.inr ⟨q.1, hJ₂ q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩), hq'⟩
    · obtain ⟨h1a, h1b⟩ := hmbSP_prod_gallery_inl X Y hγ₁
      obtain ⟨h2a, h2b⟩ := hmbSP_prod_gallery_inr X Y (x := a) hγ₂
      rw [galleryEnd_append, h1b, hend₁, h2b, hend₂]

end ProdResidue

section StabV

private theorem hmbSP_stabV_one {n : ℕ} (e : ℕ) :
    (Vsub n e).map (glLin (1 : GL (Fin n) Fld)).toLinearMap = Vsub n e := by
  rw [Flag.q2cFAc_glLin_one]
  simp

private theorem hmbSP_stabV_inv {n : ℕ} {g : GL (Fin n) Fld} {e : ℕ}
    (hg : (Vsub n e).map (glLin g).toLinearMap = Vsub n e) :
    (Vsub n e).map (glLin g⁻¹).toLinearMap = Vsub n e := by
  rw [hmbSM_glLin_inv]
  have h := congrArg (Submodule.map (glLin g).symm.toLinearMap) hg
  rw [← Submodule.map_comp] at h
  have hcomp : ((glLin g).symm.toLinearMap.comp (glLin g).toLinearMap :
      (Fin n → Fld) →ₗ[Fld] (Fin n → Fld)) = LinearMap.id := by
    ext v; simp
  rw [hcomp, Submodule.map_id] at h
  exact h.symm

private theorem hmbSP_transvection_stabV {n : ℕ} (p q : Fin n) (c : Fld) (e : ℕ)
    (hpq : p ≠ q) (hcond : ¬ (q.val < e ∧ e ≤ p.val)) :
    (Vsub n e).map (Matrix.mulVecLin (Matrix.transvection p q c)) = Vsub n e := by
  have hle : ∀ c' : Fld,
      (Vsub n e).map (Matrix.mulVecLin (Matrix.transvection p q c')) ≤ Vsub n e := by
    intro c' w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    intro j hj
    rw [Matrix.mulVecLin_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.single_mulVec_eq, Pi.add_apply, hv j hj]
    by_cases hjp : j = p
    · subst hjp
      have hqe : e ≤ q.val := by
        by_contra hlt
        rw [not_le] at hlt
        exact hcond ⟨hlt, hj⟩
      simp [Pi.smul_apply, Pi.single_eq_same, hv q hqe]
    · simp [Pi.smul_apply, Pi.single_eq_of_ne, hjp]
  apply le_antisymm (hle c)
  intro v hv
  refine ⟨Matrix.mulVecLin (Matrix.transvection p q (-c)) v,
    hle (-c) (Submodule.mem_map_of_mem hv), ?_⟩
  have hcomp : (Matrix.mulVecLin (Matrix.transvection p q c)).comp
      (Matrix.mulVecLin (Matrix.transvection p q (-c))) = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, Matrix.transvection_mul_transvection_same p q hpq c (-c),
      add_neg_cancel, Matrix.transvection_zero, Matrix.mulVecLin_one]
  exact congrFun (congrArg DFunLike.coe hcomp) v

end StabV

end CFSG.ClassicalInvolution.Phan.PhanE.Res

end
