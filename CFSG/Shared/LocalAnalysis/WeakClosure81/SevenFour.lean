module

public import CFSG.LocalAnalysis.WeakClosure81.SevenKDefs
import CFSG.LocalAnalysis.WeakClosure81.SevenFour

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.WeakClosure81.SevenK
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} {H : Subgroup G} {E : Subgroup G}

omit [Finite G] in
public theorem centralizer_iSub_le_pCoreOf [Finite G] {V H E : Subgroup G} (h : Hyp711 V H E) :
    kSub V H E ⊓ Subgroup.centralizer (iSub V H E : Set G) ≤ pCoreOf 2 (kSub V H E) := by
  have h4 := seven_four h.elemAbelian h.ti h.abelian h.le h.normal h.omega_le
  have hodd : CFSG.QuasithinUnique.oddCoreIn (kSub V H E) = ⊥ := h.oddCore
  rwa [hodd, sup_bot_eq] at h4

end CFSG.LocalAnalysis.WeakClosure81
