module

public import Certificates.Data.DcRank
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.H13.LocDblDcos

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique
open CFSG.QuasithinUnique.K1.SporadicPerm hiding img keyNat
open CFSG.Quasithin.H13.LocDbl.DcNative CFSG.Quasithin.H13.LocDbl.Dc
open CFSG.Quasithin.H13.LocDbl.DcRank

variable {Γ : Type} [Group Γ]

@[expose] def ElemAbelianBound (A : Type*) [Group A] (m : ℕ) : Prop :=
  ∀ E : Subgroup A, IsElemAbelian 2 E → Nat.card E ≤ m

theorem ElemAbelianBound.of_mulEquiv {A A' : Type*} [Group A] [Group A'] [Finite A] {m : ℕ}
    (e : A ≃* A') (h : ElemAbelianBound A m) : ElemAbelianBound A' m := by
  intro E' hE'
  have := h (E'.map e.symm.toMonoidHom) (isElemAbelian_map_mulEquiv e.symm hE')
  rwa [Subgroup.card_map_of_injective e.symm.injective] at this

end CFSG.Quasithin.H13.LocDbl
