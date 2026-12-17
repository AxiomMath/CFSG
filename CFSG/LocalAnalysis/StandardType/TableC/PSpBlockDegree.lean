module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.BlockDegreeParity
public import CFSG.Open.StatedDefs
public import CFSG.Open.StatedAPI
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.Mathlib.LinearAlgebra.SymplecticGroup
import CFSG.Shared.Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.StandardType.TableC

open CFSG.Open (StatedSp)
open CFSG.StandardType.ClassicalPosition

private lemma psp_Jm_transpose (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    Matrix.transpose (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) F)
      (1 : Matrix (Fin n) (Fin n) F) (-1 : Matrix (Fin n) (Fin n) F) 0) =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) F)
        (1 : Matrix (Fin n) (Fin n) F) (-1 : Matrix (Fin n) (Fin n) F) 0 := by
  have hneg : (-1 : Matrix (Fin n) (Fin n) F) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [CharTwo.neg_eq]
    · simp [h]
  rw [Matrix.fromBlocks_transpose, hneg, Matrix.transpose_one, Matrix.transpose_zero]

private lemma psp_Jm_isUnit (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    IsUnit (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) F) (1 : Matrix (Fin n) (Fin n) F)
      (-1 : Matrix (Fin n) (Fin n) F) 0).det := by
  rw [psp_Jm_eq_J]
  exact Matrix.isUnit_det_J (Fin n) F

private noncomputable def psp_adjointAlgEquiv {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map (RingHom.id F)) * G *
      (s : Matrix ι ι F) = G)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') :
    Algebra.adjoin F (Units.val '' S) ≃ₐ[F] Algebra.adjoin F (Units.val '' S) := by
  classical
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  have hcommP : (Units.val '' S : Set (Matrix ι ι F)).Pairwise Commute :=
    gbd_pairwise_commute hS
  haveI : IsMulCommutative A := Algebra.isMulCommutative_adjoin F hcommP
  have hmem : ∀ a : A, formAdj (RingHom.id F) G (a : Matrix ι ι F) ∈ A := by
    intro a
    exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU a.2
  let gfun : A → A := fun a => ⟨formAdj (RingHom.id F) G (a : Matrix ι ι F), hmem a⟩
  let f : A →ₐ[F] A :=
    { toFun := gfun
      map_one' := Subtype.ext (Geo.formAdj_one (RingHom.id F) hG)
      map_mul' := by
        intro a b
        apply Subtype.ext
        change formAdj (RingHom.id F) G ((a : Matrix ι ι F) * (b : Matrix ι ι F)) =
          formAdj (RingHom.id F) G (a : Matrix ι ι F) *
            formAdj (RingHom.id F) G (b : Matrix ι ι F)
        rw [Geo.formAdj_mul (RingHom.id F) hG]
        exact congrArg Subtype.val (mul_comm' (gfun b) (gfun a))
      map_zero' := Subtype.ext (by
        change formAdj (RingHom.id F) G (0 : Matrix ι ι F) = 0
        unfold formAdj
        rw [Matrix.map_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
        rfl)
      map_add' := by
        intro a b
        apply Subtype.ext
        change formAdj (RingHom.id F) G ((a : Matrix ι ι F) + (b : Matrix ι ι F)) =
          formAdj (RingHom.id F) G (a : Matrix ι ι F) +
            formAdj (RingHom.id F) G (b : Matrix ι ι F)
        rw [Geo.formAdj_add]
      commutes' := by
        intro r
        apply Subtype.ext
        have h1 : ((algebraMap F A) r : Matrix ι ι F) = r • (1 : Matrix ι ι F) := by
          change (algebraMap F (Matrix ι ι F)) r = r • (1 : Matrix ι ι F)
          rw [Algebra.algebraMap_eq_smul_one]
        show formAdj (RingHom.id F) G (((algebraMap F A) r) : Matrix ι ι F) =
          ((algebraMap F A) r : Matrix ι ι F)
        rw [h1, Geo.formAdj_smul, Geo.formAdj_one (RingHom.id F) hG]
        rfl }
  have hff : f.comp f = AlgHom.id F A :=
    AlgHom.ext fun a => by
      apply Subtype.ext
      show formAdj (RingHom.id F) G (formAdj (RingHom.id F) G (a : Matrix ι ι F)) =
        (a : Matrix ι ι F)
      exact Geo.formAdj_formAdj (RingHom.id F) (fun _ => rfl) hG hGh (a : Matrix ι ι F)
  exact AlgEquiv.ofAlgHom f f hff hff

private lemma psp_adjointAlgEquiv_apply_generator {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map (RingHom.id F)) * G *
      (s : Matrix ι ι F) = G)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') (s : GL ι F) (hs : s ∈ S) :
    (psp_adjointAlgEquiv hG hGh hSU hS
        ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ :
      Algebra.adjoin F (Units.val '' S)) =
      ⟨((s⁻¹ : GL ι F) : Matrix ι ι F), by
        rw [← Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)]
        exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU
          (Algebra.subset_adjoin ⟨s, hs, rfl⟩)⟩ := by
  apply Subtype.ext
  change formAdj (RingHom.id F) G (s : Matrix ι ι F) = ((s⁻¹ : GL ι F) : Matrix ι ι F)
  exact Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)

private lemma psp_formAdj_eq_self_of_exists_algEquiv {ι F K : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Finite F] [Field K] [Algebra F K] [Finite K]
    {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G) {S : Set (GL ι F)}
    (hSU : ∀ s ∈ S, Matrix.transpose ((s : Matrix ι ι F).map (RingHom.id F)) * G *
      (s : Matrix ι ι F) = G)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    (π : Algebra.adjoin F (Units.val '' S) →ₐ[F] K) (_hπsurj : Function.Surjective π)
    (hπker : ∀ a, π a = 0 ↔ (a : Matrix ι ι F) * e = 0)
    (τ : K ≃ₐ[F] K)
    (hτ : ∀ (s : GL ι F) (hs : s ∈ S),
      τ (π ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩) =
        (π ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩)⁻¹) :
    formAdj (RingHom.id F) G e = e := by
  classical
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  let π' : A →ₐ[F] K := π
  let ιa : A ≃ₐ[F] A := psp_adjointAlgEquiv hG hGh hSU hS
  have hgen : ∀ (s : GL ι F) (hs : s ∈ S),
      ιa ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ =
        ⟨((s⁻¹ : GL ι F) : Matrix ι ι F), by
          rw [← Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)]
          exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU
            (Algebra.subset_adjoin ⟨s, hs, rfl⟩)⟩ :=
    fun s hs => psp_adjointAlgEquiv_apply_generator hG hGh hSU hS s hs
  have hcomp : π'.comp ιa.toAlgHom = τ.toAlgHom.comp π' := by
    apply AlgHom.adjoin_ext
    intro x hx
    rcases hx with ⟨s, hs, rfl⟩
    have hsinv : (⟨((s⁻¹ : GL ι F) : Matrix ι ι F), by
          rw [← Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)]
          exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU
            (Algebra.subset_adjoin ⟨s, hs, rfl⟩)⟩ : A) *
        (⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : A) = 1 := by
      apply Subtype.ext
      change ((s⁻¹ : GL ι F) : Matrix ι ι F) * (s : Matrix ι ι F) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hπinv : π' ⟨((s⁻¹ : GL ι F) : Matrix ι ι F), by
          rw [← Geo.formAdj_eq_inv_of_isometry (RingHom.id F) hG s (by simpa using hSU s hs)]
          exact Geo.formAdj_mem_adjoin (RingHom.id F) hG hSU
            (Algebra.subset_adjoin ⟨s, hs, rfl⟩)⟩ =
        (π' ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩)⁻¹ := by
      have h := congrArg π' hsinv
      rw [map_mul, map_one] at h
      exact eq_inv_of_mul_eq_one_left h
    change π' (ιa ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩) =
      τ (π' ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩)
    rw [hgen s hs]
    rw [hπinv]
    exact (hτ s hs).symm
  have hkerAdj : ∀ a : A, π' (ιa a) = 0 ↔ π' a = 0 := by
    intro a
    have h1 : π' (ιa a) = τ (π' a) := by
      have := AlgHom.congr_fun hcomp a
      simpa [AlgHom.comp_apply] using this
    rw [h1]
    constructor
    · intro h
      exact τ.injective (h.trans (map_zero τ).symm)
    · intro h
      rw [h, map_zero]
  let eA : A := ⟨e, he.1⟩
  have heStarPrim : IsPrimIdemIn A (formAdj (RingHom.id F) G e) :=
    gbd_isPrimIdemIn_formAdj hG hGh hSU hS he
  let eStarA : A := ⟨formAdj (RingHom.id F) G e, heStarPrim.1⟩
  have hπ_one_sub : π' (1 - eA) = 0 := by
    rw [hπker]
    change ((1 : Matrix ι ι F) - e) * e = 0
    rw [Matrix.sub_mul, Matrix.one_mul, he.2.1.eq, sub_self]
  have hπ_adj : π' (ιa (1 - eA)) = 0 := (hkerAdj (1 - eA)).mpr hπ_one_sub
  have hzero : (((ιa (1 - eA) : A) : Matrix ι ι F)) * e = 0 := (hπker _).mp hπ_adj
  have hι_sub : ιa (1 - eA) = 1 - ιa eA := by rw [map_sub, map_one]
  have hι_e : ιa eA = eStarA := by
    apply Subtype.ext
    change formAdj (RingHom.id F) G e = formAdj (RingHom.id F) G e
    rfl
  have hzero' : (1 - formAdj (RingHom.id F) G e) * e = 0 := by
    simpa [hι_sub, hι_e] using hzero
  have hfix : formAdj (RingHom.id F) G e * e = e := by
    have h := sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.one_mul] using hzero')
    exact h.symm
  have hcomm : Commute e (formAdj (RingHom.id F) G e) :=
    adjoin_comm hS e he.1 (formAdj (RingHom.id F) G e) heStarPrim.1
  have he_eStar : eA * eStarA = eA := by
    apply Subtype.ext
    change e * formAdj (RingHom.id F) G e = e
    rw [hcomm.eq, hfix]
  have he_eStar' : (eA : Matrix ι ι F) * formAdj (RingHom.id F) G e =
      (eA : Matrix ι ι F) := by
    simpa [eA, eStarA] using congrArg Subtype.val he_eStar
  rcases heStarPrim.2.2.2 (eA : Matrix ι ι F) he.1 he.2.1 he_eStar' with h0 | heq
  · exfalso
    have h : e = 0 := by simpa [eA] using h0
    exact he.2.2.1 h
  · have h : e = formAdj (RingHom.id F) G e := by simpa [eA] using heq
    exact h.symm

theorem blockDegree_trivial_or_eq_orderOf (n : ℕ) (F : Type) [Field F] [Finite F] [CharP F 2]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {S : Set (GL (Fin n ⊕ Fin n) F)}
    (hSU : ∀ s ∈ S, s ∈ StatedSp n F) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hSp : ∀ s ∈ S, s ^ p = 1) {e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e) :
    ((∀ s ∈ S, (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = e) ∧
        blockDegree (Algebra.adjoin F (Units.val '' S)) e = 1 ∧
        formAdj (RingHom.id F)
          (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) e = e) ∨
      ((∃ s ∈ S, (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e ≠ e) ∧
        blockDegree (Algebra.adjoin F (Units.val '' S)) e = orderOf ((Nat.card F : ℕ) : ZMod p) ∧
        (formAdj (RingHom.id F)
          (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) e = e ↔
            Even (orderOf ((Nat.card F : ℕ) : ZMod p)))) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let Jm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 1 (-1) 0
  have hG : IsUnit Jm.det := psp_Jm_isUnit n F
  have hGh : Matrix.transpose (Jm.map (RingHom.id F)) = Jm := by
    simpa [Jm, Matrix.map_id] using psp_Jm_transpose n F
  have hSUgeo : ∀ s ∈ S, Matrix.transpose ((s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).map
      (RingHom.id F)) * Jm * (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = Jm := by
    intro s hs
    have h := (CFSG.Open.StatedAPI.mem_statedSp_iff.mp (hSU s hs))
    simpa [Jm, Matrix.map_id] using h
  have hodd : ∀ s ∈ S, Odd (orderOf s) := fun s hs =>
    o5a_odd_orderOf_of_pow_prime hp hp2 (hSp s hs)
  obtain ⟨K, fieldK, algK, finiteK, π, hπsurj, hπker, hπdeg⟩ :=
    exists_blockField hS hodd he
  let : Field K := fieldK
  let : Algebra F K := algK
  let : Finite K := finiteK
  let : Fintype K := Fintype.ofFinite K
  have : Module.Finite F K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  let q : ℕ := Nat.card F
  let c : ℕ := orderOf ((q : ℕ) : ZMod p)
  let ζ : (s : GL (Fin n ⊕ Fin n) F) → s ∈ S → K := fun s hs =>
    π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
      Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hζpow : ∀ (s : GL (Fin n ⊕ Fin n) F) (hs : s ∈ S), ζ s hs ^ p = 1 := by
    intro s hs
    have hs_pow : (⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
        Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin F (Units.val '' S)) ^ p = 1 := by
      apply Subtype.ext
      change (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ^ p = 1
      rw [← Units.val_pow_eq_pow_val, hSp s hs, Units.val_one]
    change (π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
      Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩) ^ p = 1
    rw [← map_pow, hs_pow, map_one]
  have hζone_iff : ∀ (s : GL (Fin n ⊕ Fin n) F) (hs : s ∈ S),
      (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = e ↔ ζ s hs = 1 := by
    intro s hs
    constructor
    · intro hse
      have hmat : (((⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin F (Units.val '' S)) - 1 :
          Algebra.adjoin F (Units.val '' S)) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = 0 := by
        change ((s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) - 1) * e = 0
        rw [Matrix.sub_mul, Matrix.one_mul, hse, sub_self]
      have hπzero : π ((⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin F (Units.val '' S)) - 1) = 0 :=
        (hπker _).mpr hmat
      have hsub : π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ - 1 = 0 := by simpa using hπzero
      simpa [ζ] using sub_eq_zero.mp hsub
    · intro hζ
      have hπa : π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ = 1 := by simpa [ζ] using hζ
      have hπzero : π ((⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin F (Units.val '' S)) - 1) = 0 := by
        rw [map_sub, hπa, map_one, sub_self]
      have hmat : (((⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : Algebra.adjoin F (Units.val '' S)) - 1 :
          Algebra.adjoin F (Units.val '' S)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = 0 :=
        (hπker _).mp hπzero
      change ((s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) - 1) * e = 0 at hmat
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hmat
      exact hmat
  by_cases htriv : ∀ (s : GL (Fin n ⊕ Fin n) F) (hs : s ∈ S), ζ s hs = 1
  · left
    have hact : ∀ s ∈ S,
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = e :=
      fun s hs => (hζone_iff s hs).mpr (htriv s hs)
    refine ⟨hact, ?_, ?_⟩
    · exact gbd_blockDegree_eq_one_of_forall_zeta_eq_one π hπsurj hπdeg
        (fun s hs => by simpa [ζ] using htriv s hs)
    · apply psp_formAdj_eq_self_of_exists_algEquiv hG hGh hSUgeo hS he π hπsurj hπker
        (AlgEquiv.refl) ?_
      intro s hs
      change π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
        Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ =
        (π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩)⁻¹
      rw [show π ⟨(s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F),
          Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ = 1 from by simpa [ζ] using htriv s hs]
      simp
  · right
    have hnt : ∃ (s : GL (Fin n ⊕ Fin n) F) (hs : s ∈ S), ζ s hs ≠ 1 := by
      by_contra h
      apply htriv
      intro s hs
      by_contra hne
      exact h ⟨s, hs, hne⟩
    obtain ⟨snt, hsnt, hneζ⟩ := hnt
    have hnt_act : ∃ s ∈ S,
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e ≠ e :=
      ⟨snt, hsnt, fun h => hneζ ((hζone_iff snt hsnt).mp h)⟩
    have hdeg : blockDegree (Algebra.adjoin F (Units.val '' S)) e = c := by
      simpa [c, q] using
        gbd_blockDegree_eq_orderOf_of_exists_zeta_ne_one hp hSp π hπsurj hπdeg
          ⟨snt, hsnt, by simpa [ζ] using hneζ⟩
    refine ⟨hnt_act, hdeg, ?_⟩
    constructor
    · intro hadj
      have hgeom := blockDegree_eq_one_or_even_of_formAdj_eq hG hS hodd hSUgeo he hadj
      rcases hgeom with h1 | hev
      · exfalso
        have hact := gbd_act_eq_of_formAdj_eq_of_blockDegree_one hG hGh hSUgeo hS he hp hp2
          hSp h1 hadj
        obtain ⟨s, hs, hne⟩ := hnt_act
        exact hne (hact s hs)
      · rwa [hdeg] at hev
    · intro heven
      have hcpos : 0 < c := by
        rw [← hdeg]
        exact gbd_blockDegree_pos he
      obtain ⟨k, hk⟩ := heven
      have hc : c = k + k := hk
      have hqc : ((q : ZMod p) ^ c) = 1 := by
        simp [c]
      have hqk_sq : (((q : ZMod p) ^ k) ^ 2) = 1 := by
        have h := hqc
        rw [hc, pow_add] at h
        simpa [pow_two] using h
      have hkpos : 0 < k := by omega
      have hk_lt_c : k < c := by omega
      have hqk_ne_one : ((q : ZMod p) ^ k) ≠ 1 := by
        intro hx
        have hdvd : c ∣ k := by
          dsimp [c]
          exact orderOf_dvd_of_pow_eq_one hx
        have hc_le_k : c ≤ k := Nat.le_of_dvd hkpos hdvd
        omega
      have hqk_neg : ((q : ZMod p) ^ k) = -1 := by
        rcases sq_eq_one_iff.mp hqk_sq with h1 | hneg
        · exact absurd h1 hqk_ne_one
        · exact hneg
      have hzero : ((q ^ k + 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hqk_neg]
        exact neg_add_cancel (1 : ZMod p)
      have hp_dvd_qk1 : p ∣ q ^ k + 1 :=
        (ZMod.natCast_eq_zero_iff (q ^ k + 1) p).mp hzero
      have hmod0 : q ^ k + 1 ≡ 0 [MOD p] := by
        apply Nat.modEq_of_dvd
        have hInt : (p : ℤ) ∣ (q ^ k : ℕ) + 1 := by exact_mod_cast hp_dvd_qk1
        simpa using dvd_neg.mpr hInt
      have hfixinv : ∀ (s : GL (Fin n ⊕ Fin n) F) (hs : s ∈ S),
          (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k) (ζ s hs) = (ζ s hs)⁻¹ := by
        intro s hs
        rw [gbd_frobenius_pow_apply (F := F) (K := K) k (ζ s hs)]
        have hpow1 : ζ s hs ^ (q ^ k + 1) = 1 := by
          simpa using pow_eq_pow_of_modEq hmod0 (hζpow s hs)
        have hpow1' : ζ s hs ^ (Fintype.card F ^ k + 1) = 1 := by
          simpa [q, Nat.card_eq_fintype_card] using hpow1
        rw [pow_add, pow_one] at hpow1'
        exact eq_inv_of_mul_eq_one_left hpow1'
      apply psp_formAdj_eq_self_of_exists_algEquiv hG hGh hSUgeo hS he π hπsurj hπker
        (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ k) ?_
      intro s hs
      exact hfixinv s hs

theorem exists_ne_one_fix_blockIdem_PSp (n : ℕ) (F : Type) [Field F] [Finite F] [CharP F 2]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {D : Type} [Group D] (hD : Nat.card D = p ^ 2)
    (ℓ : D →* ↥(StatedSp n F)) (hℓp : ∀ d, (ℓ d : GL (Fin n ⊕ Fin n) F) ^ p = 1)
    (hcomm : ∀ d d' : D, Commute d d')
    {e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' Set.range fun d : D =>
      (ℓ d : GL (Fin n ⊕ Fin n) F))) e) :
    ∃ d : D, d ≠ 1 ∧
      ((ℓ d : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * e = e := by
  classical
  let S : Set (GL (Fin n ⊕ Fin n) F) :=
    Set.range fun d : D => (ℓ d : GL (Fin n ⊕ Fin n) F)
  have hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s' := by
    rintro s ⟨d, rfl⟩ s' ⟨d', rfl⟩
    exact ((hcomm d d').map ℓ).map (Subgroup.subtype (StatedSp n F))
  have hodd : ∀ s ∈ S, Odd (orderOf s) := by
    rintro s ⟨d, rfl⟩
    exact o5a_odd_orderOf_of_pow_prime hp hp2 (hℓp d)
  obtain ⟨K, fieldK, algK, finiteK, π, hπsurj, hπker, hπdeg⟩ :=
    exists_blockField hS hodd he
  let : Field K := fieldK
  let : Algebra F K := algK
  let : Finite K := finiteK
  let A : Subalgebra F (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :=
    Algebra.adjoin F (Units.val '' S)
  let a : D → A := fun d =>
    ⟨((ℓ d : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F), by
      exact Algebra.subset_adjoin ⟨(ℓ d : GL (Fin n ⊕ Fin n) F), ⟨d, rfl⟩, rfl⟩⟩
  have ha_one : a 1 = 1 := by
    apply Subtype.ext
    change (((ℓ 1 : ↥(StatedSp n F)) : GL (Fin n ⊕ Fin n) F) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = 1
    rw [map_one]
    rfl
  have ha_mul : ∀ d d' : D, a (d * d') = a d * a d' := by
    intro d d'
    apply Subtype.ext
    change (((ℓ (d * d') : ↥(StatedSp n F)) : GL (Fin n ⊕ Fin n) F) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
      (((ℓ d : ↥(StatedSp n F)) : GL (Fin n ⊕ Fin n) F) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) *
      (((ℓ d' : ↥(StatedSp n F)) : GL (Fin n ⊕ Fin n) F) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
    rw [map_mul]
    rfl
  have hζp : ∀ d : D, (π (a d)) ^ p = 1 := by
    intro d
    have ha_pow : a d ^ p = 1 := by
      apply Subtype.ext
      change ((((ℓ d : ↥(StatedSp n F)) : GL (Fin n ⊕ Fin n) F) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ^ p) = 1
      rw [← Units.val_pow_eq_pow_val, hℓp d, Units.val_one]
    rw [← map_pow, ha_pow, map_one]
  have hζne : ∀ d : D, π (a d) ≠ 0 := by
    intro d h0
    have h := hζp d
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hp.pos)] at h
    exact zero_ne_one h
  let φ : D →* Kˣ :=
    { toFun := fun d => Units.mk0 (π (a d)) (hζne d)
      map_one' := by
        apply Units.ext
        change π (a 1) = 1
        rw [ha_one, map_one]
      map_mul' := by
        intro d d'
        apply Units.ext
        change π (a (d * d')) = π (a d) * π (a d')
        rw [ha_mul, map_mul] }
  have hφpow : ∀ d : D, φ d ^ p = 1 := by
    intro d
    apply Units.ext
    simpa [φ, Units.val_pow_eq_pow_val] using hζp d
  have hcardD : p < Nat.card D := by
    rw [hD]
    have hlt : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    simpa [pow_two] using hlt
  obtain ⟨d, hdne, hd1⟩ := gbd_exists_ne_one_of_pow_prime hp hcardD φ hφpow
  refine ⟨d, hdne, ?_⟩
  have hζ1 : π (a d) = 1 := by
    have h := congrArg Units.val hd1
    simpa [φ] using h
  have hsub : π (a d - 1) = 0 := by
    rw [map_sub, hζ1, map_one, sub_self]
  have hzero : (((a d - 1 : A) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) * e = 0 :=
    (hπker (a d - 1)).mp hsub
  have hzero' : (((ℓ d : GL (Fin n ⊕ Fin n) F) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) - 1) * e = 0 := by
    simpa [a] using hzero
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero'
  simpa using hzero'

end CFSG.StandardType.TableC

end
