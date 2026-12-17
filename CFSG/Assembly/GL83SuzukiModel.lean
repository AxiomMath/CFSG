module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.Blueprint.Catalog

public section

namespace CFSG.Assembly

open CFSG.Blueprint

theorem largeEvenSzD_eq (a : ℕ) {K : Type} [Field K] (l : Kˣ) :
    Matrix.diagonal ![(l : K) ^ (1 + 2 ^ a), (l : K) ^ 2 ^ a, ((l⁻¹ : Kˣ) : K) ^ 2 ^ a,
      ((l⁻¹ : Kˣ) : K) ^ (1 + 2 ^ a)] = suzukiD a l := by
  have e1 : l ^ (1 + (2 ^ a : ℤ)) = l ^ (1 + 2 ^ a) := by
    rw [show (1 + (2 ^ a : ℤ)) = ((1 + 2 ^ a : ℕ) : ℤ) by simp]
    exact zpow_natCast l _
  have e2 : l ^ (2 ^ a : ℤ) = l ^ (2 ^ a) := by
    rw [show (2 ^ a : ℤ) = ((2 ^ a : ℕ) : ℤ) by simp]
    exact zpow_natCast l _
  have e3 : l ^ (-(2 ^ a : ℤ)) = l⁻¹ ^ (2 ^ a) := by
    rw [show (-(2 ^ a : ℤ)) = -((2 ^ a : ℕ) : ℤ) by simp, zpow_neg, zpow_natCast, inv_pow]
  have e4 : l ^ (-1 - (2 ^ a : ℤ)) = l⁻¹ ^ (1 + 2 ^ a) := by
    rw [show (-1 - (2 ^ a : ℤ)) = -((1 + 2 ^ a : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, inv_pow]
  unfold suzukiD
  rw [e1, e2, e3, e4]
  simp only [Units.val_pow_eq_pow_val]

theorem largeEvenSzW_eq {K : Type} [Field K] :
    (!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) K) =
      suzukiW K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suzukiW]

theorem largeEvenSzGroup_eq_suzukiGroup (a : ℕ) (K : Type) [Field K] :
    LargeEvenSzGroup a K = suzukiGroup a K := by
  unfold LargeEvenSzGroup suzukiGroup LargeEvenSzGens
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, largeEvenSzD_eq, largeEvenSzW_eq]
  rfl

end CFSG.Assembly

end

namespace CFSG.StandardType.QTwo
open CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint

public theorem qTwoNbrLabel_lieModel_of_su {H : Type} [Group H] [Finite H] {m f : ℕ}
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = (2 ^ f) ^ 2) (hm : 4 ≤ m) (hf : 1 ≤ f)
    (e : H ⧸ Subgroup.center H ≃* LargeEvenProj (LargeEvenSUGroup (Fin m) K (2 ^ f))) :
    LieModel (H ⧸ Subgroup.center H) .PSU m 2 f := by
  refine Or.inl ⟨by decide, ⟨Nat.prime_two, hf, by omega, ?_⟩, K, inferInstance, inferInstance,
    hK, ?_⟩
  · intro h
    exact absurd (congrArg Prod.fst h) (by omega)
  · exact ⟨show H ⧸ Subgroup.center H ≃*
        CFSG.Open.StatedProj (CFSG.Open.StatedSU m (2 ^ f) K) from e⟩

end CFSG.StandardType.QTwo
