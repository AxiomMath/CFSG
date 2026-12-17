module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType.ClassicalPosition.Geo

private lemma gDP_conj_mul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G B A : Matrix ι ι F) (hGG : G * G⁻¹ = 1) :
    G⁻¹ * (B * A) * G = (G⁻¹ * B * G) * (G⁻¹ * A * G) := by
  rw [Matrix.mul_assoc (G⁻¹ * B) G ((G⁻¹ * A) * G),
      ← Matrix.mul_assoc G (G⁻¹ * A) G, ← Matrix.mul_assoc G G⁻¹ A,
      hGG, Matrix.one_mul, ← Matrix.mul_assoc (G⁻¹ * B) A G, ← Matrix.mul_assoc G⁻¹ B A]

private lemma gDP_conj_self {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G a N : Matrix ι ι F) (hGG : G⁻¹ * G = 1) (hN : N * G = 1) :
    G⁻¹ * (G * (a * N)) * G = a := by
  rw [← Matrix.mul_assoc G a N, ← Matrix.mul_assoc G⁻¹ (G * a) N,
      ← Matrix.mul_assoc G⁻¹ G a, hGG, Matrix.one_mul, Matrix.mul_assoc a N G, hN,
      Matrix.mul_one]

theorem formAdj_add {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G a b : Matrix ι ι F) : formAdj σ G (a + b) = formAdj σ G a + formAdj σ G b := by
  unfold formAdj
  rw [Matrix.map_add σ (map_add σ), Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

theorem formAdj_smul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G : Matrix ι ι F) (c : F) (a : Matrix ι ι F) :
    formAdj σ G (c • a) = σ c • formAdj σ G a := by
  unfold formAdj
  rw [Matrix.map_smul' σ c a (map_mul σ), Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul]

theorem formAdj_mul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    {G : Matrix ι ι F} (hG : IsUnit G.det) (a b : Matrix ι ι F) :
    formAdj σ G (a * b) = formAdj σ G b * formAdj σ G a := by
  unfold formAdj
  rw [Matrix.map_mul, Matrix.transpose_mul]
  exact gDP_conj_mul G (Matrix.transpose (b.map σ)) (Matrix.transpose (a.map σ))
    (Matrix.mul_nonsing_inv G hG)

theorem formAdj_one {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    {G : Matrix ι ι F} (hG : IsUnit G.det) : formAdj σ G (1 : Matrix ι ι F) = 1 := by
  unfold formAdj
  rw [Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one, Matrix.mul_one,
      Matrix.nonsing_inv_mul G hG]

theorem formAdj_formAdj {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (hσ : ∀ x, σ (σ x) = x) {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map σ) = G) (a : Matrix ι ι F) :
    formAdj σ G (formAdj σ G a) = a := by
  have hGG' : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  have hA : (a.map σ).map σ = a := by
    rw [Matrix.map_map]
    have hcomp : σ ∘ σ = id := by
      funext x
      exact hσ x
    rw [hcomp, Matrix.map_id]
  have hN : Matrix.transpose ((G⁻¹).map σ) * G = 1 := by
    calc Matrix.transpose ((G⁻¹).map σ) * G
        = Matrix.transpose ((G⁻¹).map σ) * Matrix.transpose (G.map σ) := by rw [hGh]
      _ = Matrix.transpose (G.map σ * (G⁻¹).map σ) := by rw [← Matrix.transpose_mul]
      _ = Matrix.transpose ((G * G⁻¹).map σ) := by rw [← Matrix.map_mul]
      _ = Matrix.transpose ((1 : Matrix ι ι F).map σ) := by
            rw [Matrix.mul_nonsing_inv G hG]
      _ = 1 := by rw [Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
  unfold formAdj
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hA, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hGh]
  exact gDP_conj_self G a (Matrix.transpose ((G⁻¹).map σ)) hGG' hN

theorem formAdj_eq_inv_of_isometry {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (σ : F →+* F) {G : Matrix ι ι F} (hG : IsUnit G.det) (s : GL ι F)
    (hs : Matrix.transpose ((s : Matrix ι ι F).map σ) * G * (s : Matrix ι ι F) = G) :
    formAdj σ G (s : Matrix ι ι F) = ((s⁻¹ : GL ι F) : Matrix ι ι F) := by
  have hss : (s : Matrix ι ι F) * ((s⁻¹ : GL ι F) : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : Matrix.transpose ((s : Matrix ι ι F).map σ) * G =
      G * ((s⁻¹ : GL ι F) : Matrix ι ι F) := by
    calc Matrix.transpose ((s : Matrix ι ι F).map σ) * G
        = Matrix.transpose ((s : Matrix ι ι F).map σ) * G * 1 := (Matrix.mul_one _).symm
      _ = Matrix.transpose ((s : Matrix ι ι F).map σ) * G * ((s : Matrix ι ι F) *
            ((s⁻¹ : GL ι F) : Matrix ι ι F)) := by rw [hss]
      _ = (Matrix.transpose ((s : Matrix ι ι F).map σ) * G * (s : Matrix ι ι F)) *
            ((s⁻¹ : GL ι F) : Matrix ι ι F) := by rw [← Matrix.mul_assoc]
      _ = G * ((s⁻¹ : GL ι F) : Matrix ι ι F) := by rw [hs]
  unfold formAdj
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]

theorem formAdj_mem_adjoin {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]
    (σ : F →+* F) {G : Matrix ι ι F} (hG : IsUnit G.det) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map σ) * G * (s : Matrix ι ι F) = G)
    {a : Matrix ι ι F} (ha : a ∈ Algebra.adjoin F (Units.val '' S)) :
    formAdj σ G a ∈ Algebra.adjoin F (Units.val '' S) := by
  refine Algebra.adjoin_induction
    (p := fun x _ => formAdj σ G x ∈ Algebra.adjoin F (Units.val '' S)) ?_ ?_ ?_ ?_ ha
  · rintro x ⟨s, hs, rfl⟩
    rw [formAdj_eq_inv_of_isometry σ hG s (hSU s hs)]
    exact gDP_inv_mem_adjoin s hs
  · intro r
    rw [Algebra.algebraMap_eq_smul_one, formAdj_smul, formAdj_one σ hG,
        ← Algebra.algebraMap_eq_smul_one]
    exact Subalgebra.algebraMap_mem _ (σ r)
  · intro x y hx hy hpx hpy
    rw [formAdj_add]
    exact Subalgebra.add_mem _ hpx hpy
  · intro x y hx hy hpx hpy
    rw [formAdj_mul σ hG]
    exact Subalgebra.mul_mem _ hpy hpx

end CFSG.StandardType.ClassicalPosition.Geo

end

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_blockDegree_pos {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {A : Subalgebra F (Matrix ι ι F)} {e : Matrix ι ι F} (he : IsPrimIdemIn A e) :
    0 < blockDegree A e := by
  let M : Submodule F (Matrix ι ι F) :=
    (Subalgebra.toSubmodule A).map (LinearMap.mulRight F e)
  have heM : e ∈ M := ⟨e, he.1, by rw [LinearMap.mulRight_apply, he.2.1.eq]⟩
  have hne : (⟨e, heM⟩ : M) ≠ 0 := by
    intro h
    exact he.2.2.1 (by simpa using congrArg Subtype.val h)
  have : Nontrivial M := ⟨⟨⟨e, heM⟩, 0, hne⟩⟩
  change 0 < Module.finrank F M
  exact Module.finrank_pos_iff.mpr inferInstance

end CFSG.StandardType.TableC

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_blockDegree_eq_one_of_forall_zeta_eq_one {ι F K : Type}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [Algebra F K] [Finite K]
    {S : Set (GL ι F)} {e : Matrix ι ι F}
    (π : Algebra.adjoin F (Units.val '' S) →ₐ[F] K)
    (hπsurj : Function.Surjective π)
    (hπdeg : Module.finrank F K =
      blockDegree (Algebra.adjoin F (Units.val '' S)) e)
    (hζ : ∀ (s : GL ι F) (hs : s ∈ S),
      π ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ = 1) :
    blockDegree (Algebra.adjoin F (Units.val '' S)) e = 1 := by
  classical
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  let π' : A →ₐ[F] K := π
  have hspan : Submodule.span F ({1} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := hπsurj x
    have hmem : ∀ b : A, π' b ∈ (⊥ : Subalgebra F K) := by
      intro b
      refine Algebra.adjoin_induction
        (p := fun z hz => π' ⟨z, hz⟩ ∈ (⊥ : Subalgebra F K)) ?_ ?_ ?_ ?_ b.2
      · rintro z ⟨s, hs, rfl⟩
        rw [hζ s hs]
        exact Subalgebra.one_mem (⊥ : Subalgebra F K)
      · intro r
        have hz : (algebraMap F (Matrix ι ι F)) r ∈ A := Subalgebra.algebraMap_mem A r
        have heq : (⟨(algebraMap F (Matrix ι ι F)) r, hz⟩ : A) = algebraMap F A r :=
          Subtype.ext rfl
        rw [heq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem (⊥ : Subalgebra F K) r
      · intro y z hy hz ihy ihz
        have hyz : y + z ∈ A := Subalgebra.add_mem A hy hz
        have heq : (⟨y + z, hyz⟩ : A) = ⟨y, hy⟩ + ⟨z, hz⟩ := Subtype.ext rfl
        rw [heq, map_add]
        exact Subalgebra.add_mem _ ihy ihz
      · intro y z hy hz ihy ihz
        have hyz : y * z ∈ A := Subalgebra.mul_mem A hy hz
        have heq : (⟨y * z, hyz⟩ : A) = ⟨y, hy⟩ * ⟨z, hz⟩ := Subtype.ext rfl
        rw [heq, map_mul]
        exact Subalgebra.mul_mem _ ihy ihz
    have hxbot : π' a ∈ (⊥ : Subalgebra F K) := hmem a
    rw [Algebra.mem_bot] at hxbot
    obtain ⟨c, hc⟩ := hxbot
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact (Submodule.mem_span_singleton).mpr ⟨c, rfl⟩
  have hfin : Module.finrank F K = 1 :=
    (finrank_eq_one_iff_of_ne_zero (1 : K) one_ne_zero).mpr hspan
  rw [← hπdeg, hfin]

end CFSG.StandardType.TableC

namespace CFSG.StandardType.ClassicalPosition.Geo

public lemma gDP_formAdj_idem {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (σ : F →+* F) {G : Matrix ι ι F} (hG : IsUnit G.det) {e : Matrix ι ι F}
    (he : IsIdempotentElem e) : IsIdempotentElem (formAdj σ G e) := by
  rw [isIdempotentElem_iff] at he ⊢
  rw [← formAdj_mul σ hG, he]

end CFSG.StandardType.ClassicalPosition.Geo

namespace CFSG.StandardType.ClassicalPosition.NbrLeaf

public lemma mul_formAdj_eq_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Matrix ι ι F) (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G)
    {A : Subalgebra F (Matrix ι ι F)}
    (hcomm : ∀ a b : Matrix ι ι F, a ∈ A → b ∈ A → a * b = b * a)
    {e : Matrix ι ι F} (he : IsPrimIdemIn A e)
    (hestarA : formAdj (RingHom.id F) G e ∈ A)
    (hfix : formAdj (RingHom.id F) G e ≠ e) :
    e * formAdj (RingHom.id F) G e = 0 := by
  by_contra hne0
  have hstar_idem : IsIdempotentElem (formAdj (RingHom.id F) G e) := by
    rw [IsIdempotentElem, ← Geo.formAdj_mul (RingHom.id F) hG e e, he.2.1.eq]
  have hidem : IsIdempotentElem (e * formAdj (RingHom.id F) G e) :=
    IsIdempotentElem.mul_of_commute (hcomm e (formAdj (RingHom.id F) G e) he.1 hestarA)
      he.2.1 hstar_idem
  have hee : (e * formAdj (RingHom.id F) G e) * e = e * formAdj (RingHom.id F) G e := by
    rw [Matrix.mul_assoc, ← hcomm e (formAdj (RingHom.id F) G e) he.1 hestarA, ← Matrix.mul_assoc,
      he.2.1.eq]
  rcases he.2.2.2 (e * formAdj (RingHom.id F) G e) (Subalgebra.mul_mem _ he.1 hestarA) hidem hee
    with h0 | heq
  · exact hne0 h0
  · apply hfix
    calc formAdj (RingHom.id F) G e =
          formAdj (RingHom.id F) G (e * formAdj (RingHom.id F) G e) := by
          rw [heq]
      _ = formAdj (RingHom.id F) G (formAdj (RingHom.id F) G e) * formAdj (RingHom.id F) G e :=
          Geo.formAdj_mul (RingHom.id F) hG e (formAdj (RingHom.id F) G e)
      _ = e * formAdj (RingHom.id F) G e := by
          rw [Geo.formAdj_formAdj (RingHom.id F) (fun x => rfl) hG hGh e]
      _ = e := heq

end CFSG.StandardType.ClassicalPosition.NbrLeaf

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_isPrimIdemIn_formAdj {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [Finite F] {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map (RingHom.id F)) * G *
      (s : Matrix ι ι F) = G)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e) :
    IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) (formAdj (RingHom.id F) G e) := by
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  have hmem : formAdj (RingHom.id F) G e ∈ A :=
    Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU he.1
  refine ⟨hmem, ?_, ?_, ?_⟩
  · refine isIdempotentElem_iff.mpr ?_
    rw [← Geo.formAdj_mul (RingHom.id F) hG, he.2.1.eq]
  · intro h0
    have h : e = 0 := by
      calc e = formAdj (RingHom.id F) G (formAdj (RingHom.id F) G e) :=
            (Geo.formAdj_formAdj (RingHom.id F) (fun _ => rfl) hG hGh e).symm
        _ = formAdj (RingHom.id F) G 0 := by rw [h0]
        _ = 0 := gbd_formAdj_zero G
    exact he.2.2.1 h
  · intro f hfA hfid hfe
    have hfmem : formAdj (RingHom.id F) G f ∈ A :=
      Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU hfA
    have hfid' : IsIdempotentElem (formAdj (RingHom.id F) G f) :=
      isIdempotentElem_iff.mpr (by
        rw [← Geo.formAdj_mul (RingHom.id F) hG, hfid.eq])
    have hfe' : formAdj (RingHom.id F) G f * e = formAdj (RingHom.id F) G f := by
      have h := congrArg (formAdj (RingHom.id F) G) hfe
      rw [Geo.formAdj_mul (RingHom.id F) hG,
        Geo.formAdj_formAdj (RingHom.id F) (fun _ => rfl) hG hGh e] at h
      exact (adjoin_comm hS (formAdj (RingHom.id F) G f) hfmem e he.1).eq.trans h
    rcases he.2.2.2 (formAdj (RingHom.id F) G f) hfmem hfid' hfe' with h0 | heq
    · left
      have h := congrArg (formAdj (RingHom.id F) G) h0
      rw [Geo.formAdj_formAdj (RingHom.id F) (fun _ => rfl) hG hGh f,
        gbd_formAdj_zero G] at h
      exact h
    · right
      have h := congrArg (formAdj (RingHom.id F) G) heq
      rwa [Geo.formAdj_formAdj (RingHom.id F) (fun _ => rfl) hG hGh f] at h

end CFSG.StandardType.TableC

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_act_eq_of_formAdj_eq_of_blockDegree_one {ι F : Type} [Fintype ι]
    [DecidableEq ι] [Field F] [Finite F] {G : Matrix ι ι F} (hG : IsUnit G.det)
    (_hGh : Matrix.transpose (G.map (RingHom.id F)) = G) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map (RingHom.id F)) * G *
      (s : Matrix ι ι F) = G)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hSp : ∀ s ∈ S, s ^ p = 1)
    (hdeg : blockDegree (Algebra.adjoin F (Units.val '' S)) e = 1)
    (hadj : formAdj (RingHom.id F) G e = e) :
    ∀ s ∈ S, (s : Matrix ι ι F) * e = e := by
  intro s hs
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  obtain ⟨c, hce⟩ :=
    Geo.gDP_block_scalar he hdeg (Algebra.subset_adjoin ⟨s, hs, rfl⟩)
  have hsinv_mul : ((s⁻¹ : GL ι F) : Matrix ι ι F) * (s : Matrix ι ι F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcne : c ≠ 0 := by
    intro hc0
    have he0 : e = 0 := by
      calc e = 1 * e := (Matrix.one_mul e).symm
        _ = (((s⁻¹ : GL ι F) : Matrix ι ι F) * (s : Matrix ι ι F)) * e := by
              rw [hsinv_mul]
        _ = ((s⁻¹ : GL ι F) : Matrix ι ι F) * ((s : Matrix ι ι F) * e) := by
              rw [Matrix.mul_assoc]
        _ = ((s⁻¹ : GL ι F) : Matrix ι ι F) * (c • e) := by rw [hce]
        _ = c • (((s⁻¹ : GL ι F) : Matrix ι ι F) * e) := by rw [Matrix.mul_smul]
        _ = 0 := by rw [hc0, zero_smul F]
    exact he.2.2.1 he0
  have hs_inv_A : ((s⁻¹ : GL ι F) : Matrix ι ι F) ∈ A := by
    rw [← Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)]
    exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU
      (Algebra.subset_adjoin ⟨s, hs, rfl⟩)
  have hright : ((s⁻¹ : GL ι F) : Matrix ι ι F) * e = c⁻¹ • e := by
    have h1 : e = c • (((s⁻¹ : GL ι F) : Matrix ι ι F) * e) := by
      calc e = ((s⁻¹ : GL ι F) : Matrix ι ι F) * ((s : Matrix ι ι F) * e) := by
              rw [← Matrix.mul_assoc, hsinv_mul, Matrix.one_mul]
        _ = ((s⁻¹ : GL ι F) : Matrix ι ι F) * (c • e) := by rw [hce]
        _ = c • (((s⁻¹ : GL ι F) : Matrix ι ι F) * e) := by rw [Matrix.mul_smul]
    calc ((s⁻¹ : GL ι F) : Matrix ι ι F) * e
        = c⁻¹ • (c • (((s⁻¹ : GL ι F) : Matrix ι ι F) * e)) := by
            rw [inv_smul_smul₀ hcne]
      _ = c⁻¹ • e := by rw [← h1]
  have hleft : e * ((s⁻¹ : GL ι F) : Matrix ι ι F) = c • e := by
    have h := congrArg (formAdj (RingHom.id F) G) hce
    rw [Geo.formAdj_mul (RingHom.id F) hG,
      Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs),
      Geo.formAdj_smul, hadj] at h
    simpa using h
  have hcomm : Commute e ((s⁻¹ : GL ι F) : Matrix ι ι F) :=
    adjoin_comm hS e he.1 ((s⁻¹ : GL ι F) : Matrix ι ι F) hs_inv_A
  have hcc : c = c⁻¹ := by
    apply smul_left_injective F he.2.2.1
    change c • e = c⁻¹ • e
    rw [← hleft, hcomm.eq, hright]
  have hc2 : c ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [hcc]
    exact inv_mul_cancel₀ hcne
  have hpow : ∀ k : ℕ, (s : Matrix ι ι F) ^ k * e = c ^ k • e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Matrix.mul_assoc, hce, Matrix.mul_smul, ih, smul_smul, pow_succ,
          mul_comm]
  have hsp : (s : Matrix ι ι F) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, hSp s hs, Units.val_one]
  have hcp : c ^ p = 1 := by
    have h := hpow p
    rw [hsp, Matrix.one_mul] at h
    exact smul_left_injective F he.2.2.1 (by simpa using h.symm)
  have hord2 : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hc2
  have hordp : orderOf c ∣ p := orderOf_dvd_of_pow_eq_one hcp
  have hcop : Nat.Coprime 2 p := (hp.odd_of_ne_two hp2).coprime_two_left
  have hgcd : Nat.gcd 2 p = 1 := hcop
  have hord1 : orderOf c = 1 := by
    exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hord2 hordp)
  have hc1 : c = 1 := orderOf_eq_one_iff.mp hord1
  rw [hce, hc1, one_smul]

end CFSG.StandardType.TableC

namespace CFSG.StandardType.ClassicalPosition

public lemma brd_formAdj_sub {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : F →+* F)
    (G a b : Matrix ι ι F) : formAdj σ G (a - b) = formAdj σ G a - formAdj σ G b := by
  rw [sub_eq_add_neg, Geo.formAdj_add, RCKRP.rckRPdp_formAdj_neg, sub_eq_add_neg]

end CFSG.StandardType.ClassicalPosition
