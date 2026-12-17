module

public import CFSG.LocalAnalysis.StandardType.GGE6DepModelDefs
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

namespace CFSG.StandardType.E6Dep

public lemma exists_vecMulVec_of_idem (N : Mat6) (hNN : N * N = N)
    (hker : Fintype.card {v : Vec6 // N.mulVec v = 0} = 243) :
    ∃ c l : Vec6, c ≠ 0 ∧ N.mulVec c = c ∧ N = Matrix.vecMulVec c l := by
  classical
  let φ : Vec6 →ₗ[ZMod 3] Vec6 := N.mulVecLin
  have hφ : ∀ v : Vec6, φ v = N.mulVec v := fun v => Matrix.mulVecLin_apply N v
  have hkerφ : Fintype.card (LinearMap.ker φ) = 243 := by
    rw [show Fintype.card (LinearMap.ker φ)
        = Fintype.card {v : Vec6 // N.mulVec v = 0} from
      Fintype.card_congr (Equiv.subtypeEquivRight fun v => by
        rw [LinearMap.mem_ker, hφ])]
    exact hker
  have hfrV : Module.finrank (ZMod 3) Vec6 = 6 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := Vec6)
    rw [ZMod.card, show Fintype.card Vec6 = 729 from by decide +kernel] at h
    have h' : (3 : ℕ) ^ 6 = 3 ^ Module.finrank (ZMod 3) Vec6 := by
      rw [← h]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3 : ℕ)) h'.symm
  have hfrK : Module.finrank (ZMod 3) (LinearMap.ker φ) = 5 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker φ)
    rw [ZMod.card, hkerφ] at h
    have h' : (3 : ℕ) ^ 5 = 3 ^ Module.finrank (ZMod 3) (LinearMap.ker φ) := by
      rw [← h]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (3 : ℕ)) h'.symm
  have hfrR : Module.finrank (ZMod 3) (LinearMap.range φ) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hfrV, hfrK] at h
    omega
  have hex : ∃ u : Vec6, N.mulVec u ≠ 0 := by
    by_contra h
    push Not at h
    have hbig : Fintype.card (LinearMap.ker φ) = Fintype.card Vec6 :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun v => by
        rw [LinearMap.mem_ker, hφ]; exact h v)
    rw [hkerφ, show Fintype.card Vec6 = 729 from by decide +kernel] at hbig
    norm_num at hbig
  obtain ⟨u₀, hu₀⟩ := hex
  set c : Vec6 := N.mulVec u₀ with hcdef
  have hc0 : c ≠ 0 := by rw [hcdef]; exact hu₀
  have hcmem : c ∈ LinearMap.range φ := ⟨u₀, by rw [hφ, hcdef]⟩
  have hspan : LinearMap.range φ = ZMod 3 ∙ c :=
    eq_span_singleton_of_mem_of_finrank_eq_one hfrR hcmem hc0
  have hmem : ∀ j : Fin 6, φ (Pi.single j 1) ∈ ZMod 3 ∙ c := by
    intro j
    rw [← hspan]
    exact ⟨Pi.single j 1, rfl⟩
  choose l hl using fun j : Fin 6 => Submodule.mem_span_singleton.mp (hmem j)
  have hl' : ∀ j : Fin 6, N.mulVec (Pi.single j 1) = l j • c := by
    intro j
    rw [hl j, hφ]
  have hNl : N = Matrix.vecMulVec c l := by
    ext i j
    have hj := congrFun (hl' j) i
    rw [Matrix.mulVec_single_one] at hj
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.vecMulVec_apply, hj, mul_comm]
  have hNc : N.mulVec c = c := by
    rw [hcdef, Matrix.mulVec_mulVec, hNN]
  exact ⟨c, l, hc0, hNc, hNl⟩

end CFSG.StandardType.E6Dep
