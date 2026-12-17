module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.BlockDegreeParity
public import CFSG.LocalAnalysis.StandardType.TableC.GramBlockRank
public import CFSG.Open.StatedDefs
public import CFSG.Open.StatedAPI
public import CFSG.Assembly.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType.TableC

open CFSG.Assembly
open CFSG.Open (StatedSp)
open CFSG.StandardType.ClassicalPosition

private noncomputable def pbr_mulRight {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (e : Matrix ι ι F) : A →ₗ[F] Matrix ι ι F where
  toFun a := (a : Matrix ι ι F) * e
  map_add' a b := by
    change ((a : Matrix ι ι F) + (b : Matrix ι ι F)) * e =
      (a : Matrix ι ι F) * e + (b : Matrix ι ι F) * e
    rw [Matrix.add_mul]
  map_smul' c a := by
    change (c • (a : Matrix ι ι F)) * e = c • ((a : Matrix ι ι F) * e)
    rw [Matrix.smul_mul]

private noncomputable def pbr_mulVecMap {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (w : ι → F) : A →ₗ[F] (ι → F) where
  toFun a := (a : Matrix ι ι F).mulVec w
  map_add' a b := by
    change ((a : Matrix ι ι F) + (b : Matrix ι ι F)).mulVec w =
      (a : Matrix ι ι F).mulVec w + (b : Matrix ι ι F).mulVec w
    rw [Matrix.add_mulVec]
  map_smul' c a := by
    change (c • (a : Matrix ι ι F)).mulVec w = c • ((a : Matrix ι ι F).mulVec w)
    rw [Matrix.smul_mulVec]

private lemma pbr_range_mulRight {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (A : Subalgebra F (Matrix ι ι F)) (e : Matrix ι ι F) :
    (Subalgebra.toSubmodule A).map (LinearMap.mulRight F e) =
      LinearMap.range (pbr_mulRight A e) := by
  ext x
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨⟨a, ha⟩, by simpa [pbr_mulRight, LinearMap.mulRight_apply] using hx⟩
  · rintro ⟨a, hx⟩
    exact ⟨a, a.2, by simpa [pbr_mulRight, LinearMap.mulRight_apply] using hx⟩

private lemma pbr_blockDegree_eq_finrank_range {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] (A : Subalgebra F (Matrix ι ι F)) (e : Matrix ι ι F) :
    blockDegree A e = Module.finrank F (LinearMap.range (pbr_mulRight A e)) := by
  unfold blockDegree
  rw [pbr_range_mulRight]

private lemma pbr_range_le {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    {w : ι → F} (hw : w ∈ LinearMap.range e.mulVecLin) :
    LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ≤
      LinearMap.range e.mulVecLin := by
  rintro x ⟨a, rfl⟩
  obtain ⟨v, hv⟩ := hw
  have hv' : e.mulVec v = w := by simpa [Matrix.mulVecLin_apply] using hv
  have hcomm : (a : Matrix ι ι F) * e = e * (a : Matrix ι ι F) :=
    gbr_adjoin_comm hS (a : Matrix ι ι F) a.2 e he.1
  refine LinearMap.mem_range.mpr ⟨(a : Matrix ι ι F).mulVec v, ?_⟩
  calc e.mulVec ((a : Matrix ι ι F).mulVec v)
      = (e * (a : Matrix ι ι F)).mulVec v := by rw [Matrix.mulVec_mulVec]
    _ = ((a : Matrix ι ι F) * e).mulVec v := by rw [hcomm]
    _ = (a : Matrix ι ι F).mulVec (e.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = (a : Matrix ι ι F).mulVec w := by rw [hv']

private lemma pbr_ker_eq {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]
    [CharP F 2] {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hodd : ∀ s ∈ S, Odd (orderOf s)) {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    {w : ι → F} (hw : w ∈ LinearMap.range e.mulVecLin) (hw0 : w ≠ 0) :
    LinearMap.ker (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) =
      LinearMap.ker (pbr_mulRight (Algebra.adjoin F (Units.val '' S)) e) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have ha0 : (a : Matrix ι ι F).mulVec w = 0 := h
    by_contra hne
    obtain ⟨b, _hb, hbae⟩ := gbr_exists_mul_sub_one hS hodd he a.2 hne
    obtain ⟨v, hv⟩ := hw
    have hv' : e.mulVec v = w := by simpa [Matrix.mulVecLin_apply] using hv
    have hw' : e.mulVec w = w := by
      rw [← hv', Matrix.mulVec_mulVec, he.2.1.eq]
    have hbae' : (b * (a : Matrix ι ι F)) * e = e := by
      have hh : (b * (a : Matrix ι ι F)) * e - e = 0 := by
        simpa [Matrix.sub_mul] using hbae
      exact sub_eq_zero.mp hh
    have hzero : w = 0 := by
      calc w = e.mulVec w := hw'.symm
        _ = ((b * (a : Matrix ι ι F)) * e).mulVec w := by rw [hbae']
        _ = (b * (a : Matrix ι ι F)).mulVec (e.mulVec w) := by rw [Matrix.mulVec_mulVec]
        _ = (b * (a : Matrix ι ι F)).mulVec w := by rw [hw']
        _ = b.mulVec ((a : Matrix ι ι F).mulVec w) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [ha0]; simp
    exact hw0 hzero
  · intro h
    have hae0 : (a : Matrix ι ι F) * e = 0 := h
    obtain ⟨v, hv⟩ := hw
    have hv' : e.mulVec v = w := by simpa [Matrix.mulVecLin_apply] using hv
    have hw' : e.mulVec w = w := by
      rw [← hv', Matrix.mulVec_mulVec, he.2.1.eq]
    calc (a : Matrix ι ι F).mulVec w
        = (a : Matrix ι ι F).mulVec (e.mulVec w) := by rw [hw']
      _ = ((a : Matrix ι ι F) * e).mulVec w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hae0]; simp

private lemma pbr_finrank_range {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Finite F]
    [CharP F 2] {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hodd : ∀ s ∈ S, Odd (orderOf s)) {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    {w : ι → F} (hw : w ∈ LinearMap.range e.mulVecLin) (hw0 : w ≠ 0) :
    Module.finrank F
        (LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w)) =
      blockDegree (Algebra.adjoin F (Units.val '' S)) e := by
  have hker := pbr_ker_eq hS hodd he hw hw0
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w)
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (pbr_mulRight (Algebra.adjoin F (Units.val '' S)) e)
  rw [hker] at h1
  have hEq : Module.finrank F
        (LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w)) =
      Module.finrank F
        (LinearMap.range (pbr_mulRight (Algebra.adjoin F (Units.val '' S)) e)) := by
    omega
  rwa [← pbr_blockDegree_eq_finrank_range] at hEq

private lemma pbr_range_eq_of_lt_of_ne {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    [Finite F] [CharP F 2] {S : Set (GL ι F)} (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hodd : ∀ s ∈ S, Odd (orderOf s)) {e : Matrix ι ι F}
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e)
    (hlt : Matrix.rank e < 2 * blockDegree (Algebra.adjoin F (Units.val '' S)) e)
    {w : ι → F} (hw : w ∈ LinearMap.range e.mulVecLin) (hw0 : w ≠ 0) :
    LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) =
      LinearMap.range e.mulVecLin := by
  have hlt' : Module.finrank F (LinearMap.range e.mulVecLin) <
      2 * blockDegree (Algebra.adjoin F (Units.val '' S)) e := by
    rw [Matrix.finrank_range_mulVecLin]; exact hlt
  by_contra hne
  have hle : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ≤
      LinearMap.range e.mulVecLin := pbr_range_le hS he hw
  have hlt_sub : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) <
      LinearMap.range e.mulVecLin := lt_of_le_of_ne hle hne
  obtain ⟨w', hw'mem, hw'not⟩ : ∃ w' ∈ LinearMap.range e.mulVecLin,
      w' ∉ LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle h)
  have hw'0 : w' ≠ 0 := fun h0 => hw'not (by rw [h0]; exact Submodule.zero_mem _)
  have hdisj : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ⊓
      LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w') = ⊥ := by
    apply le_antisymm
    · rintro u ⟨hu, hu'⟩
      rw [Submodule.mem_bot]
      by_contra hu0
      have huWe : u ∈ LinearMap.range e.mulVecLin := hle hu
      have hleu : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) u) ≤
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) := by
        rintro x ⟨c, rfl⟩
        obtain ⟨a1, ha1⟩ := hu
        have ha1' : (a1 : Matrix ι ι F).mulVec w = u := ha1
        refine ⟨c * a1, ?_⟩
        change ((c * a1 : Algebra.adjoin F (Units.val '' S)) : Matrix ι ι F).mulVec w =
          (c : Matrix ι ι F).mulVec u
        rw [← ha1', Subalgebra.coe_mul, ← Matrix.mulVec_mulVec]
      have hleu' : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) u) ≤
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w') := by
        rintro x ⟨c, rfl⟩
        obtain ⟨a1, ha1⟩ := hu'
        have ha1' : (a1 : Matrix ι ι F).mulVec w' = u := ha1
        refine ⟨c * a1, ?_⟩
        change ((c * a1 : Algebra.adjoin F (Units.val '' S)) : Matrix ι ι F).mulVec w' =
          (c : Matrix ι ι F).mulVec u
        rw [← ha1', Subalgebra.coe_mul, ← Matrix.mulVec_mulVec]
      have heq_u : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) u) =
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) :=
        Submodule.eq_of_le_of_finrank_eq hleu (by
          rw [pbr_finrank_range hS hodd he huWe hu0,
            pbr_finrank_range hS hodd he hw hw0])
      have heq_u' : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) u) =
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w') :=
        Submodule.eq_of_le_of_finrank_eq hleu' (by
          rw [pbr_finrank_range hS hodd he huWe hu0,
            pbr_finrank_range hS hodd he hw'mem hw'0])
      have hw'in : w' ∈
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w') :=
        ⟨1, by simp [pbr_mulVecMap]⟩
      exact hw'not ((heq_u.symm.trans heq_u') ▸ hw'in)
    · exact bot_le
  have hsup : Module.finrank F
        ↥(LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ⊔
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w')) =
      2 * blockDegree (Algebra.adjoin F (Units.val '' S)) e := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w))
      (LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w'))
    rw [hdisj] at h
    simp only [finrank_bot, add_zero] at h
    rw [h, pbr_finrank_range hS hodd he hw hw0,
      pbr_finrank_range hS hodd he hw'mem hw'0]
    ring
  have hsup_le : LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ⊔
      LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w') ≤
      LinearMap.range e.mulVecLin :=
    sup_le (pbr_range_le hS he hw) (pbr_range_le hS he hw'mem)
  have hfin_le : Module.finrank F
        ↥(LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w) ⊔
          LinearMap.range (pbr_mulVecMap (Algebra.adjoin F (Units.val '' S)) w')) ≤
      Module.finrank F (LinearMap.range e.mulVecLin) :=
    Submodule.finrank_mono hsup_le
  rw [hsup] at hfin_le
  omega

private abbrev pbr_J (n : ℕ) (F : Type) [Field F] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  Matrix.fromBlocks 0 1 (-1) 0

private lemma pbr_J_transpose (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    Matrix.transpose (pbr_J n F) = pbr_J n F := by
  rw [pbr_J, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, pbr_neg_one_matrix_eq_one]

private lemma pbr_J_mul_self (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    pbr_J n F * pbr_J n F = 1 := by
  rw [pbr_J, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add,
    add_zero, Matrix.mul_neg, neg_zero]
  rw [pbr_neg_one_matrix_eq_one, Matrix.fromBlocks_one]

private lemma pbr_J_det (n : ℕ) (F : Type) [Field F] [CharP F 2] :
    IsUnit (pbr_J n F).det :=
  Matrix.isUnit_det_of_right_inverse (pbr_J_mul_self n F)

private noncomputable def pbr_formAdjEquiv {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {G : Matrix ι ι F} (hG : IsUnit G.det)
    (hGh : Matrix.transpose (G.map (RingHom.id F)) = G) :
    Matrix ι ι F ≃ₗ[F] Matrix ι ι F where
  toFun := formAdj (RingHom.id F) G
  invFun := formAdj (RingHom.id F) G
  map_add' a b := Geo.formAdj_add (RingHom.id F) G a b
  map_smul' c a := by
    rw [Geo.formAdj_smul]
  left_inv a := Geo.formAdj_formAdj (RingHom.id F) (fun x => rfl) hG hGh a
  right_inv a := Geo.formAdj_formAdj (RingHom.id F) (fun x => rfl) hG hGh a

theorem isPrimIdemIn_eq_or_add_formAdj_statedSp (n : ℕ) (F : Type)
    [Field F] [Finite F] [CharP F 2]
    {S : Set (GL (Fin n ⊕ Fin n) F)}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hSU : ∀ s ∈ S, s ∈ StatedSp n F)
    {ε e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (hε : IsPrimAdjIdemIn (RingHom.id F)
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
      (Algebra.adjoin F (Units.val '' S)) ε)
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e) (heε : e * ε = e) :
    ε = e ∨ (ε = e + formAdj (RingHom.id F)
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) e ∧
      e * formAdj (RingHom.id F)
        (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) e = 0) := by
  let Jm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 1 (-1) 0
  have hG : IsUnit Jm.det := by simpa [Jm, pbr_J] using pbr_J_det n F
  have hGh : Matrix.transpose (Jm.map (RingHom.id F)) = Jm := by
    simpa [Jm, pbr_J] using pbr_J_transpose n F
  have hSU' : ∀ s ∈ S,
      Matrix.transpose ((s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).map (RingHom.id F)) *
        Jm * (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = Jm := by
    intro s hs
    have hmap : (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).map (RingHom.id F) =
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := Matrix.map_id _
    rw [hmap]
    simpa [Jm] using CFSG.Open.StatedAPI.mem_statedSp_iff.mp (hSU s hs)
  exact isPrimIdemIn_eq_or_add_formAdj hG hGh hS hSU' hε he heε

theorem two_mul_blockDegree_le_rank_PSp (n : ℕ) (F : Type) [Field F] [Finite F] [CharP F 2]
    (S : Set (GL (Fin n ⊕ Fin n) F))
    (hSU : ∀ s ∈ S, s ∈ StatedSp n F) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    (hodd : ∀ s ∈ S, Odd (orderOf s)) {J' : Subgroup ↥(StatedSp n F)}
    {ε e : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (hε : IsPrimAdjIdemIn (RingHom.id F)
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
      (Algebra.adjoin F (Units.val '' S)) ε)
    (hJε : IsComponentOf J'
      ⁅glBlockCentralizer (StatedSp n F).subtype S ε, glBlockCentralizer
      (StatedSp n F).subtype S ε⁆)
    (he : IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e) (heε : e * ε = e) :
    2 * blockDegree (Algebra.adjoin F (Units.val '' S)) e ≤ Matrix.rank e := by
  classical
  let Jm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 1 (-1) 0
  let A : Subalgebra F (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :=
    Algebra.adjoin F (Units.val '' S)
  have hG : IsUnit Jm.det := by simpa [Jm, pbr_J] using pbr_J_det n F
  have hGh : Matrix.transpose (Jm.map (RingHom.id F)) = Jm := by
    simpa [Jm, pbr_J] using pbr_J_transpose n F
  have hSU' : ∀ s ∈ S,
      Matrix.transpose ((s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).map (RingHom.id F)) *
        Jm * (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) = Jm := by
    intro s hs
    have h := CFSG.Open.StatedAPI.mem_statedSp_iff.mp (hSU s hs)
    have hmap : (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).map (RingHom.id F) =
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := Matrix.map_id _
    rw [hmap]
    simpa [Jm] using h
  by_contra hle
  have hlt : Matrix.rank e < 2 * blockDegree A e := by
    simpa [A] using Nat.lt_of_not_le hle
  have he_thin : Matrix.rank e = blockDegree A e := by
    simpa [A] using gbr_thin_of_lt hS hodd he hlt
  have hAdj_prim : IsPrimIdemIn A (formAdj (RingHom.id F) Jm e) := by
    simpa [A] using gbr_isPrim_formAdj (G := Jm) hG hGh hS hSU' he
  have hrank_adj : Matrix.rank (formAdj (RingHom.id F) Jm e) = Matrix.rank e :=
    NbrLeaf.rank_formAdj (G := Jm) (M := e) hG
  have hdeg_adj : blockDegree A (formAdj (RingHom.id F) Jm e) = blockDegree A e := by
    simpa [A] using gbr_blockDegree_formAdj (G := Jm) hG hGh hS hSU' he.1
  have hAdj_thin : Matrix.rank (formAdj (RingHom.id F) Jm e) =
      blockDegree A (formAdj (RingHom.id F) Jm e) := by
    rw [hrank_adj, hdeg_adj, he_thin]
  have hdich : ε = e ∨ (ε = e + formAdj (RingHom.id F) Jm e ∧
      e * formAdj (RingHom.id F) Jm e = 0) :=
    isPrimIdemIn_eq_or_add_formAdj (G := Jm) hG hGh hS hSU' hε he heε
  let Gε : Subgroup ↥(StatedSp n F) := glBlockCentralizer (StatedSp n F).subtype S ε
  have hab : ∀ g ∈ Gε, ∀ g' ∈ Gε, g * g' = g' * g := by
    intro g hg g' hg'
    let gM : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
      ((g : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
    let g'M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
      ((g' : GL (Fin n ⊕ Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)
    apply Subtype.ext
    apply Units.ext
    change gM * g'M = g'M * gM
    have hgmem : (g : GL (Fin n ⊕ Fin n) F) ∈
        Subgroup.centralizer S ⊓ glFixing (1 - ε) := Subgroup.mem_comap.mp hg
    have hgmem' : (g' : GL (Fin n ⊕ Fin n) F) ∈
        Subgroup.centralizer S ⊓ glFixing (1 - ε) := Subgroup.mem_comap.mp hg'
    have hgc : (g : GL (Fin n ⊕ Fin n) F) ∈ Subgroup.centralizer S :=
      (Subgroup.mem_inf.mp hgmem).1
    have hgf : gM * (1 - ε) = 1 - ε := (Subgroup.mem_inf.mp hgmem).2
    have hgc' : (g' : GL (Fin n ⊕ Fin n) F) ∈ Subgroup.centralizer S :=
      (Subgroup.mem_inf.mp hgmem').1
    have hgf' : g'M * (1 - ε) = 1 - ε := (Subgroup.mem_inf.mp hgmem').2
    have hgcomm : ∀ s ∈ S, gM * (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * gM := by
      intro s hs
      have h := congrArg
        (fun u : GL (Fin n ⊕ Fin n) F => (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
        (Subgroup.mem_centralizer_iff.mp hgc s hs)
      simpa [gM, Units.val_mul] using h.symm
    have hgcomm' : ∀ s ∈ S, g'M * (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) =
        (s : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) * g'M := by
      intro s hs
      have h := congrArg
        (fun u : GL (Fin n ⊕ Fin n) F => (u : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
        (Subgroup.mem_centralizer_iff.mp hgc' s hs)
      simpa [g'M, Units.val_mul] using h.symm
    have hgA : ∀ a ∈ A, gM * a = a * gM := by
      intro a ha
      exact gbr_commute_adjoin hgcomm a (by simpa [A] using ha)
    have hgA' : ∀ a ∈ A, g'M * a = a * g'M := by
      intro a ha
      exact gbr_commute_adjoin hgcomm' a (by simpa [A] using ha)
    have hce := gbr_commutator_kills hS hodd he (by simpa [A] using he_thin) hgA hgA'
    have hce' := gbr_commutator_kills hS hodd (by simpa [A] using hAdj_prim)
      (by simpa [A] using hAdj_thin) hgA hgA'
    have hcε : (gM * g'M - g'M * gM) * ε = 0 := by
      rcases hdich with hee | ⟨hεeq, _hprod⟩
      · rw [hee, hce]
      · rw [hεeq, Matrix.mul_add, hce, hce', add_zero]
    have hc1 : (gM * g'M - g'M * gM) * (1 - ε) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hgf', hgf, Matrix.mul_assoc, hgf, hgf', sub_self]
    have hc : gM * g'M - g'M * gM = 0 := by
      have h1 : (gM * g'M - g'M * gM) * ((1 - ε) + ε) = 0 := by
        rw [Matrix.mul_add, hc1, hcε, add_zero]
      have h2 : (1 - ε) + ε = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) := by abel
      rwa [h2, Matrix.mul_one] at h1
    exact sub_eq_zero.mp hc
  have hcen : Gε ≤ Subgroup.centralizer (Gε : Set ↥(StatedSp n F)) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro g' hg'
    exact (hab g hg g' hg').symm
  have hbot : ⁅Gε, Gε⁆ = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hcen
  have hJε_le : J' ≤ ⁅Gε, Gε⁆ := hJε.1
  have hJ'bot : J' = ⊥ := le_bot_iff.mp (hbot ▸ hJε_le)
  exact gbr_not_isQuasisimple_bot (hJ'bot ▸ hJε.2.2)

end CFSG.StandardType.TableC

end
