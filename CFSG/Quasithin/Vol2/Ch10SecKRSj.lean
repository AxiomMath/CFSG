module

public import CFSG.Quasithin.Vol2.Ch10SecKIK4f
public import CFSG.Quasithin.Vol2.Ch10SecKRSh
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecC.KRS

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.H13 CFSG.QuasithinUnique
open scoped IsMulCommutative

variable {G : Type} [Group G] [Finite G] {T L I J : Subgroup G} {t w : G}

omit [Finite G] in
theorem coords_of_altL5 {W : Subgroup G} [IsMulCommutative ↥W]
    (hJN : J ≤ Subgroup.normalizer (W : Set G)) (hcomm : ⁅W, J⁆ = W)
    (h : AltL5 (autOn J W) (commV (autOn J W))) :
    Nonempty (KGH91.NatCoord J W 5) ∨ Nonempty (AltCoord J W) ∨
      SumNatDual (autOn J W) ⊤ 5 ∨
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ DirectSumOfCopies (autOn J W) ⊤ ⊥
        (FFModel.nat (Assembly.LowTwoRank.StatedSL 5 (ZMod 2))) k := by
  rw [Ch11.SecB.BK4.commV_autOn_top hJN hcomm] at h
  rcases h with h | ⟨π, hπ⟩ | h | ⟨k, hk1, hk4, hds⟩
  · exact Or.inr (Or.inl (exists_altCoord hJN ⟨inferInstance, h⟩))
  · exact Or.inl (KGH91.exists_natCoord hJN ⟨inferInstance, ZMod 2, inferInstance, inferInstance,
      by simp, π, hπ⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1' : k = 1 := by omega
      subst hk1'
      obtain ⟨I, π, -, -, hsup, hreal⟩ := hds
      have hI : I 0 = ⊤ := by
        rw [← hsup, bot_sup_eq]
        exact le_antisymm (le_iSup I 0) (iSup_le fun i => by rw [Subsingleton.elim i 0])
      have h0 := hreal 0
      rw [hI] at h0
      exact Or.inl (KGH91.exists_natCoord hJN ⟨inferInstance, ZMod 2, inferInstance, inferInstance,
        by simp, π, h0⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, hk4, hds⟩))

end CFSG.Quasithin.Vol2.Ch10.SecC.KRS
