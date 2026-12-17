module

public import CFSG.Quasithin.Background.SmithB45M22HatModel
public import CFSG.Quasithin.Background.A1cModuleDefs
public import CFSG.Quasithin.Background.B4Models

public section

namespace CFSG.Quasithin

open HatM22

@[expose] def HatM22SmallModules : Prop :=
  ∀ (V : Type) [CommGroup V] [Finite V], (∀ v : V, v ^ 2 = 1) →
    ∀ L : Subgroup (MulAut V), IsHat ↥L (CFSG.Blueprint.NativeSporadic.Carrier .M22) →
      XMod.IsIrrSec ↥L (⊥ : Subgroup V) ⊤ → Nat.card V < 2 ^ 30 →
        (FFModel.nat hatM22Γ₀).Realizes L ⊤ ⊥

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13.Prop711
open CFSG.Blueprint
open scoped IsMulCommutative

public theorem isQuasisimple_of_hatM22 {X : Type} [Group X]
    (hP : Group.IsPerfect X) (e : X ⧸ Subgroup.center X ≃* NativeSporadic.M22) :
    CFSG.IsQuasisimple X := by
  obtain ⟨-, hnt, hsimp⟩ := CFSG.Sporadic.Mathieu.fam_m22_simplicity
  have : Nontrivial NativeSporadic.M22 := hnt
  have hS : IsSimpleGroup (X ⧸ Subgroup.center X) := e.isSimpleGroup
  refine ⟨hP, hS, ?_⟩
  by_contra h
  push Not at h
  have hPQ : Group.IsPerfect (X ⧸ Subgroup.center X) :=
    Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective (Subgroup.center X))
  have hcomm : commutator (X ⧸ Subgroup.center X) = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, h a b, mul_inv_cancel_right, mul_inv_cancel]
  rw [hPQ.commutator_eq_top] at hcomm
  have : Nontrivial (X ⧸ Subgroup.center X) := e.toEquiv.nontrivial
  exact top_ne_bot hcomm

end CFSG.Quasithin.H13.Prop711
