module

public import CFSG.LocalAnalysis.UniquenessCase.UC22FunSplitLinearGeometry
import CFSG.LocalAnalysis.ComponentClassification.HarrisLit82T1Spin410RS
import CFSG.Mathlib.Algebra.Field.MinimalAxioms
import CFSG.Mathlib.Data.Fin.Basic
import CFSG.Mathlib.Data.Nat.Factorial.NatCast

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven

open Subgroup Matrix
open CFSG.LocalAnalysis.UniquenessCase.UC22 (linearFrameBlock linearFrameInvolution)
open CFSG.ClassicalInvolution.WeakCT (blockSL)
open CFSG.ClassicalInvolution.Phan (blockSel blockIdx blockMat blockIdx_val blockMat_apply
  blockMat_apply_blockIdx blockSel_apply blockSel_transpose_mul_self)
open scoped MatrixGroups commutatorElement

private theorem coe_linearFrameInvolution_diagonal {F : Type} [Field F] {m tail : ℕ}
    (k : Fin (m + 1)) :
    (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) =
      Matrix.diagonal (fun a : Fin (2 * m + 1 + 1 + tail) =>
        if 2 * k.val ≤ a.val ∧ a.val < 2 * k.val + 2 then (-1 : F) else 1) := by
  rw [linearFrameInvolution, CFSG.ClassicalInvolution.Models.coe_blockSL_neg_one (by omega)]
  exact CFSG.ClassicalInvolution.Models.negBlock_eq_diagonal _ _

private theorem eq_zero_of_commute_frameInvolution {F : Type} [Field F]
    (h2 : (2 : F) ≠ 0) {m tail : ℕ} (htail : tail ≤ 1)
    {u : Matrix (Fin (2 * m + 1 + 1 + tail)) (Fin (2 * m + 1 + 1 + tail)) F}
    (hu : ∀ k : Fin (m + 1),
      u * (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) =
      (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) * u)
    {a b : Fin (2 * m + 1 + 1 + tail)} (hab : a.val / 2 ≠ b.val / 2) :
    u a b = 0 := by
  have hhalf : ∀ x : Fin (2 * m + 1 + 1 + tail), x.val / 2 ≤ m + 1 := by
    intro x
    have hx := x.isLt
    exact Nat.div_le_of_le_mul (k := 2) (n := m + 1) (by omega)
  rcases lt_or_gt_of_ne hab with h | h
  ·
    set k : Fin (m + 1) := ⟨a.val / 2, by have := hhalf a; omega⟩ with hk
    have hka : a.val / 2 = k.val := rfl
    have hkb : b.val / 2 ≠ k.val := by
      simp only [hk, Fin.val_mk]
      omega
    have hmem_a : 2 * k.val ≤ a.val ∧ a.val < 2 * k.val + 2 := (mem_pair_iff k a).mpr hka
    have hmem_b : ¬ (2 * k.val ≤ b.val ∧ b.val < 2 * k.val + 2) :=
      fun hc => hkb ((mem_pair_iff k b).mp hc)
    have hentry := congrFun (congrFun (hu k) a) b
    rw [coe_linearFrameInvolution_diagonal] at hentry
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    rw [ite_eq_right hmem_b, ite_eq_left hmem_a, mul_one, neg_one_mul] at hentry
    exact s4_eq_zero_of_neg_eq_self h2 hentry.symm
  ·
    set k : Fin (m + 1) := ⟨b.val / 2, by have := hhalf b; omega⟩ with hk
    have hkb : b.val / 2 = k.val := rfl
    have hka : a.val / 2 ≠ k.val := by
      simp only [hk, Fin.val_mk]
      omega
    have hmem_b : 2 * k.val ≤ b.val ∧ b.val < 2 * k.val + 2 := (mem_pair_iff k b).mpr hkb
    have hmem_a : ¬ (2 * k.val ≤ a.val ∧ a.val < 2 * k.val + 2) :=
      fun hc => hka ((mem_pair_iff k a).mp hc)
    have hentry := congrFun (congrFun (hu k) a) b
    rw [coe_linearFrameInvolution_diagonal] at hentry
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    rw [ite_eq_left hmem_b, ite_eq_right hmem_a, mul_neg, mul_one, one_mul] at hentry
    exact s4_eq_zero_of_neg_eq_self h2 hentry



private theorem conj_commutator_mem_of_conj_mem_mul_center
    {G : Type} [Group G] {H Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    {u : G} (hkey : ∀ x ∈ H, ∃ j ∈ H, ∃ z ∈ Z, u * x * u⁻¹ = j * z)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    u * ⁅x, y⁆ * u⁻¹ ∈ H := by
  obtain ⟨j1, hj1, z1, hz1, hx1⟩ := hkey x hx
  obtain ⟨j2, hj2, z2, hz2, hy2⟩ := hkey y hy
  rw [conjugate_commutatorElement, hx1, hy2]
  rw [uct_commutator_mul_central (hZ hz1) (hZ hz2)]
  exact Subgroup.commutator_le_self H (Subgroup.commutator_mem_commutator hj1 hj2)

theorem exists_blockScalar_of_commute_frame_sylow {F : Type} [Field F] [Finite F]
    (hF : Odd (Nat.card F)) {m tail : ℕ} (htail : tail ≤ 1) (Q : Fin (m + 1) → Sylow 2 SL(2, F))
    {A : Matrix (Fin (2 * m + 1 + 1 + tail)) (Fin (2 * m + 1 + 1 + tail)) F}
    (hA : ∀ k : Fin (m + 1), ∀ B ∈ (Q k : Subgroup SL(2, F)),
      A * ((blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val) (by omega) B :
        SL(2 * m + 1 + 1 + tail, F)) : Matrix (Fin (2 * m + 1 + 1 + tail))
          (Fin (2 * m + 1 + 1 + tail)) F) =
      ((blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val) (by omega) B :
        SL(2 * m + 1 + 1 + tail, F)) : Matrix (Fin (2 * m + 1 + 1 + tail))
          (Fin (2 * m + 1 + 1 + tail)) F) * A) :
    ∃ c : Fin (2 * m + 1 + 1 + tail) → F, A = Matrix.diagonal c ∧
      ∀ a b : Fin (2 * m + 1 + 1 + tail), a.val / 2 = b.val / 2 → c a = c b := by
  have h2 : (2 : F) ≠ 0 := CFSG.ClassicalInvolution.Models.two_ne_zero_of_odd_natCard hF
  have hcomm : ∀ k : Fin (m + 1),
      A * (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) =
      (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) * A := by
    intro k
    have h := hA k (-1) (neg_one_mem_sylow hF (Q k))
    simpa only [linearFrameInvolution] using h
  have hoff : ∀ a b : Fin (2 * m + 1 + 1 + tail), a.val / 2 ≠ b.val / 2 → A a b = 0 :=
    fun a b hab => eq_zero_of_commute_frameInvolution h2 htail hcomm hab
  have hblock : ∀ k : Fin (m + 1), ∃ ck : F,
      ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
        blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) = ck • 1 := by
    intro k
    have hM : ∀ g ∈ (Q k : Subgroup SL(2, F)),
        ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
          blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) *
            (g : Matrix (Fin 2) (Fin 2) F) =
        (g : Matrix (Fin 2) (Fin 2) F) *
          ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
            blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) := by
      intro g hg
      have h := hA k g hg
      rw [CFSG.ClassicalInvolution.WeakCT.coe_blockSL] at h
      exact block_commute_of_mul_blockMat (by omega) h
    exact CFSG.ComponentClassification.HarrisLit.T1.eq_smul_one_of_commute_sylow_sl2
      hF (Q k) hM
  choose ck hck using hblock
  refine ⟨fun a => A a a, ?_, ?_⟩
  · ext a b
    rw [Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · have hzero : A a b = 0 := by
        by_cases hclass : a.val / 2 = b.val / 2
        · obtain ⟨k, hk2, x, y, hxy, hbx, hby⟩ :=
            exists_blockIdx_of_ne_of_div_two_eq htail hab hclass
          have hMxy : ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
              blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) x y = 0 := by
            rw [hck k]
            simp [hxy]
          rw [blockSel_conj_apply (i := 2 * k.val) hk2, hbx, hby] at hMxy
          exact hMxy
        · exact hoff a b hclass
      rw [ite_eq_right hab, hzero]
  · intro a b hclass
    change A a a = A b b
    by_cases hab : a = b
    · subst hab
      rfl
    · obtain ⟨k, hk2, x, y, hxy, hbx, hby⟩ :=
        exists_blockIdx_of_ne_of_div_two_eq htail hab hclass
      have hMxx : ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
          blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) x x = ck k := by
        rw [hck k]
        simp
      have hMyy : ((blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val))ᵀ * A *
          blockSel F (2 * m + 1 + 1 + tail) 2 (2 * k.val)) y y = ck k := by
        rw [hck k]
        simp
      rw [blockSel_conj_apply (i := 2 * k.val) hk2, hbx] at hMxx
      rw [blockSel_conj_apply (i := 2 * k.val) hk2, hby] at hMyy
      rw [hMxx, hMyy]

theorem commute_diagonal_of_commute_frameInvolution {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m tail : ℕ} (htail : tail ≤ 1)
    {u : Matrix (Fin (2 * m + 1 + 1 + tail)) (Fin (2 * m + 1 + 1 + tail)) F}
    (hu : ∀ k : Fin (m + 1),
      u * (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) =
      (linearFrameInvolution F m k tail : Matrix (Fin (2 * m + 1 + 1 + tail))
        (Fin (2 * m + 1 + 1 + tail)) F) * u)
    {c : Fin (2 * m + 1 + 1 + tail) → F} (hc : ∀ a b, a.val / 2 = b.val / 2 → c a = c b) :
    u * Matrix.diagonal c = Matrix.diagonal c * u := by

  ext a b
  by_cases hab : a.val / 2 = b.val / 2
  · rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ← hc a b hab]
    ring
  · have h0 := eq_zero_of_commute_frameInvolution h2 htail hu hab
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h0, zero_mul, mul_zero]

theorem commute_frameInvolution_of_map_eq {F : Type} [Field F] [Finite F]
    (hF : Odd (Nat.card F)) {m tail : ℕ} (k : Fin (m + 1)) (u : SL(2 * m + 1 + 1 + tail, F))
    (hu : ((linearFrameBlock F m k tail).map
        (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj (2 * m + 1 + 1 + tail) F)).map
          (MulAut.conj (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj
            (2 * m + 1 + 1 + tail) F u)).toMonoidHom =
      (linearFrameBlock F m k tail).map
        (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj (2 * m + 1 + 1 + tail) F)) :
    u * linearFrameInvolution F m k tail = linearFrameInvolution F m k tail * u := by

  set pi := CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj (2 * m + 1 + 1 + tail) F with hpi
  set Z := CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars (2 * m + 1 + 1 + tail) F
    with hZdef
  set J := linearFrameBlock F m k tail with hJ
  set t := linearFrameInvolution F m k tail with ht
  have hZc : Z ≤ Subgroup.center (SL(2 * m + 1 + 1 + tail, F)) :=
    CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars_le_center _ _
  have hu' : (J.map pi).map (MulAut.conj (pi u)).toMonoidHom = J.map pi := by
    rw [hJ, hpi]
    exact hu
  have hkey : ∀ x ∈ J, ∃ j ∈ J, ∃ z ∈ Z, u * x * u⁻¹ = j * z := by
    intro x hx
    have hmem : MulAut.conj (pi u) (pi x) ∈ J.map pi := by
      have h1 : MulAut.conj (pi u) (pi x) ∈ (J.map pi).map (MulAut.conj (pi u)).toMonoidHom :=
        ⟨pi x, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hu'] at h1
    rw [Subgroup.mem_map] at hmem
    obtain ⟨j, hj, hjx⟩ := hmem
    have hjx' : pi j = pi (u * x * u⁻¹) := by
      rw [hjx, MulAut.conj_apply]
      simp only [map_mul, map_inv]
    refine ⟨j, hj, j⁻¹ * (u * x * u⁻¹),
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj_eq_proj_iff.mp hjx', by group⟩
  obtain ⟨I, Jm, hIJ⟩ := exists_neg_one_eq_commutator_sl2 hF
  set x0 : SL(2 * m + 1 + 1 + tail, F) := blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val)
    (by omega) I with hx0
  set y0 : SL(2 * m + 1 + 1 + tail, F) := blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val)
    (by omega) Jm with hy0
  have hx0mem : x0 ∈ J := by
    rw [hJ, linearFrameBlock, hx0]
    exact ⟨I, rfl⟩
  have hy0mem : y0 ∈ J := by
    rw [hJ, linearFrameBlock, hy0]
    exact ⟨Jm, rfl⟩
  have ht_eq : t = ⁅x0, y0⁆ := by
    rw [ht, hx0, hy0, linearFrameInvolution, ← hIJ]
    exact map_commutatorElement (blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val) (by omega)) I Jm
  have hJfin : J = (blockSL F (2 * m + 1 + 1 + tail) 2 (2 * k.val) (by omega)).range := by
    rw [hJ, linearFrameBlock]
  have ht2 : t * t = 1 := by
    rw [ht, linearFrameInvolution, ← map_mul]
    simp
  have hconj_sq : (u * t * u⁻¹) * (u * t * u⁻¹) = 1 := by
    calc (u * t * u⁻¹) * (u * t * u⁻¹) = u * (t * t) * u⁻¹ := by group
      _ = 1 := by rw [ht2]; group
  have ht_ne_one : t ≠ 1 := by
    intro h
    rw [ht, linearFrameInvolution] at h
    exact CFSG.ClassicalInvolution.sl2_neg_one_ne_one hF
      (CFSG.ClassicalInvolution.WeakCT.blockSL_injective (K := F)
        (m := 2 * m + 1 + 1 + tail) (k := 2) (i := 2 * k.val) (by omega)
        (by simpa using h))
  have hne : u * t * u⁻¹ ≠ 1 := by
    intro h1
    apply ht_ne_one
    calc t = u⁻¹ * (u * t * u⁻¹) * u := by group
      _ = 1 := by rw [h1]; group
  have ht_mem : u * t * u⁻¹ ∈ J := by
    rw [ht_eq]
    exact conj_commutator_mem_of_conj_mem_mul_center hZc hkey hx0mem hy0mem
  rw [hJfin] at ht_mem
  obtain ⟨j, hjeq⟩ := ht_mem
  have hjsq : j * j = 1 := by
    apply CFSG.ClassicalInvolution.WeakCT.blockSL_injective (K := F)
      (m := 2 * m + 1 + 1 + tail) (k := 2) (i := 2 * k.val) (by omega)
    rw [map_mul, hjeq, hconj_sq, map_one]
  have hjne : j ≠ 1 := by
    intro h
    apply hne
    rw [← hjeq, h, map_one]
  have hord : orderOf j = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact hjsq) hjne
  have hjneg : j = -1 := (CFSG.ClassicalInvolution.sl2_orderOf_eq_two_iff hF j).mp hord
  have hfinal : u * t * u⁻¹ = t := by
    rw [← hjeq, hjneg, ht, linearFrameInvolution]
  calc u * t = (u * t * u⁻¹) * u := by group
    _ = t * u := by rw [hfinal]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven
