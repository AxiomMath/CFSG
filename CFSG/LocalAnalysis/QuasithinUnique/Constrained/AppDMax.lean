module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.AppDD0
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Basic245C61Base
import CFSG.Shared.Mathlib.GroupTheory.Index_4

public section

namespace CFSG.QuasithinUnique.AppD

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.QuasithinUnique.A5.Delta5 Equiv

variable {G : Type} [Group G] [Finite G]

namespace GCfg

variable {T M H S L : Subgroup G} (C : GCfg T M H S L)
include C

theorem card_Q : Nat.card ↥(pCoreOf 2 H) = 16 * Nat.card ↥(blockD S L) := by
  have h := card_sup_mul_card_inf_of_comm
    (fun u hu d hd => C.U_comm_D hu hd : ∀ u ∈ C.U, ∀ d ∈ blockD S L, u * d = d * u)
  rw [C.U_inf_D, Subgroup.card_bot, C.card_U] at h
  rw [C.Q_eq]
  omega

end GCfg

namespace GMate

variable {T M H S L M₀ : Subgroup G} {x : G} (C : GCfg T M H S L) (m : GMate S T M₀ x)
include C m

theorem Q_isMax : IsMaxElemAbelian S (pCoreOf 2 H) :=
  ⟨C.hQS, m.Q_elem C, fun B hBS hBe => by
    obtain ⟨-, hcard, hle, -⟩ := C.aU_spec hBe hBS
    exact hcard.trans (Subgroup.card_le_of_le hle)⟩

theorem card_eq_Q {A : Subgroup G} (hA : IsMaxElemAbelian S A) :
    Nat.card ↥A = Nat.card ↥(pCoreOf 2 H) :=
  le_antisymm ((m.Q_isMax C).2.2 A hA.1 hA.2.1) (hA.2.2 _ C.hQS (m.Q_elem C))

theorem Qx_isMax : IsMaxElemAbelian S (conjR (pCoreOf 2 H) x) :=
  C56.isMaxElemAbelian_conjSubgroup (m.Q_isMax C) m.xN

theorem J_eq_B : thompsonJ S = baum S := by
  refine le_antisymm (C5.thompsonJ_le_baum' S) ?_
  rw [m.B_eq_sup C]
  refine sup_le ?_ (B6.le_thompsonJ (m.Q_isMax C))
  exact (C5.conjSubgroup_mono C.hUQ x).trans (B6.le_thompsonJ (m.Qx_isMax C))

end GMate

end CFSG.QuasithinUnique.AppD
