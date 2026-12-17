module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import Mathlib.GroupTheory.GroupAction.CardCommute
import CFSG.Mathlib.GroupTheory.Index

namespace CFSG
end CFSG
open CFSG

/-!
# Counting a single involution conjugacy class
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

/-- If every involution of a finite group is conjugate to `t`, then the
involution set has cardinality equal to the index of `C_G(t)`. -/
public theorem involutions_card_eq_centralizer_index_of_fusion
    {G : Type u} [Group G] [Finite G]
    (t : G) (ht : IsInvolution t)
    (hfuse : ∀ x : G, IsInvolution x →
      ∃ g : G, g * x * g⁻¹ = t) :
    Nat.card {x : G // IsInvolution x} =
      (Subgroup.centralizer ({t} : Set G)).index := by
  classical
  let I : Type u := {x : G // IsInvolution x}
  let O : Type u := MulAction.orbit (ConjAct G) t
  let eIO : I ≃ O :=
    { toFun := fun x =>
        ⟨x.1, by
          rcases hfuse x.1 x.2 with ⟨g, hg⟩
          refine MulAction.mem_orbit_iff.mpr ⟨ConjAct.toConjAct g⁻¹, ?_⟩
          rw [ConjAct.smul_def]
          simp only [ConjAct.ofConjAct_toConjAct]
          simp only [inv_inv]
          rw [← hg]
          group⟩
      invFun := fun y =>
        ⟨y.1, by
          rcases MulAction.mem_orbit_iff.mp y.2 with ⟨g, hg⟩
          rw [ConjAct.smul_def] at hg
          constructor
          · intro h1
            apply ht.1
            have hy1 : (ConjAct.ofConjAct g) * t *
                (ConjAct.ofConjAct g)⁻¹ = 1 := by
              simpa [h1] using hg
            calc
              t = (ConjAct.ofConjAct g)⁻¹ *
                  ((ConjAct.ofConjAct g) * t *
                    (ConjAct.ofConjAct g)⁻¹) * (ConjAct.ofConjAct g) := by group
              _ = 1 := by rw [hy1]; simp
          · rw [← hg]
            calc
              ((ConjAct.ofConjAct g) * t *
                  (ConjAct.ofConjAct g)⁻¹) ^ 2 =
                (ConjAct.ofConjAct g) * t ^ 2 *
                  (ConjAct.ofConjAct g)⁻¹ := by
                    simp only [pow_two]
                    group
              _ = 1 := by rw [ht.2]; simp⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  have hIO : Nat.card I = Nat.card O := Nat.card_congr eIO
  have hO : Nat.card O =
      (Subgroup.centralizer ({t} : Set G)).index := by
    change Nat.card (MulAction.orbit (ConjAct G) t) = _
    rw [ConjAct.orbit_eq_carrier_conjClasses]
    rw [card_conjClass_eq_index]
  simpa [I] using hIO.trans hO

end CFSG.GorensteinWalter

end

namespace CFSG.ComponentClassification.Asc75T4
open Subgroup
variable {X : Type*} [Group X]

public theorem _root_.CFSG.Quasithin.I4.le_of_odd_index {N P : Subgroup X} [N.Normal] (hN : Odd N.index) (hP : IsPGroup 2 P) :
    P ≤ N := by
  intro x hx
  obtain ⟨k, hk⟩ := hP ⟨x, hx⟩
  exact mem_of_pow_two_pow_eq_one hN (k := k) (by simpa using congrArg Subtype.val hk)

end CFSG.ComponentClassification.Asc75T4
