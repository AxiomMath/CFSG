module

public import CFSG.Timmesfeld.Orders.ClassicalLinear
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2Center
public import CFSG.CharacterTheory.Semidihedral.GL2Recognition.M11Order
import CFSG.Adapters.StatedClassicalSmallOrders
import CFSG.Adapters.StatedClassicalUnitaryOrders
import CFSG.Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.LinearAlgebra.LinearGroups.ProjectiveSimple_3
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.Quasithin.F420

open CFSG.Assembly.LowTwoRank CFSG.Timmesfeld.ClassicalOrders Matrix
open scoped LinearAlgebra.Projectivization

theorem card_of_statedPSL_two_two {X : Type} [Group X] {n : ℕ}
    (h : StatedClassicalModel X .PSL 2 2 n) : Nat.card X = 2 ^ n * (4 ^ n - 1) := by
  obtain ⟨⟨-, hf, -, -, -⟩, K, _, _, hK, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, card_statedProj_statedSL (by norm_num : 1 ≤ 2), hK]
  have hgcd : Nat.gcd 2 (2 ^ n - 1) = 1 := by
    have hodd : Odd (2 ^ n - 1) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : Even (2 ^ n) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      obtain ⟨m, hm⟩ := h2
      exact ⟨m - 1, by omega⟩
    exact (Nat.coprime_two_left.mpr hodd)
  have h4 : (2 ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hgcd, Nat.div_one]
  simp [h4]

theorem card_of_l33 {X : Type} [Group X]
    (h : StatedClassicalModel X .PSL 3 3 1 ∨ Nonempty (X ≃* ↥(StatedSL 3 (ZMod 3)))) :
    Nat.card X = 5616 := by
  rcases h with ⟨-, K, _, _, hK, ⟨e⟩⟩ | h
  · rw [Nat.card_congr e.toEquiv, card_statedProj_statedSL (by norm_num : 1 ≤ 3), hK]
    decide
  · obtain ⟨e⟩ := h
    rw [Nat.card_congr e.toEquiv, H13.card_statedSL_three_zmod_three_kz3]

theorem card_of_m11 {X : Type} [Group X]
    (h : Nonempty (X ≃* CFSG.Blueprint.NativeSporadic.Carrier .M11)) : Nat.card X = 7920 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv]
  exact CFSG.Semidihedral.GL2Recognition.card_nativeM11

theorem center_eq_bot_of_statedPSL {X : Type} [Group X] {n p f : ℕ}
    (h : StatedClassicalModel X .PSL n p f) : Subgroup.center X = ⊥ := by
  obtain ⟨⟨-, -, hn, -, -⟩, K, _, _, -, ⟨e⟩⟩ := h
  exact GorensteinWalter.center_eq_bot_of_mulEquiv (e.trans (projectiveSpecialLinearGroupEquivStatedProj n K).symm)
    (HardMathSupport.Solomon.LocalBalance.Lemma513Ns.center_psl_eq_bot hn)

theorem center_statedSL_three_three : Subgroup.center (StatedSL 3 (ZMod 3)) = ⊥ := by
  refine GorensteinWalter.center_eq_bot_of_mulEquiv (specialLinearGroupEquivStatedSL 3 (ZMod 3)).symm ?_
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr1 : r = 1 := by
    rw [Fintype.card_fin] at hr
    have key : ∀ c : ZMod 3, c ^ 3 = 1 → c = 1 := by decide
    exact key r hr
  rw [Subgroup.mem_bot]
  ext i j
  rw [← hA, hr1]
  simp [Matrix.one_apply]

end CFSG.Quasithin.F420
