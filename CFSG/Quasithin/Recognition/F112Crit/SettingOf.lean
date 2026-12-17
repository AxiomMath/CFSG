module

public import CFSG.Quasithin.Recognition.F112Crit.Setting
public import CFSG.Quasithin.Recognition.F112Crit.SmallVertex
public import CFSG.Quasithin.Background.GoldschmidtRankOneFacts

public section

namespace CFSG.Quasithin.F112Crit

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique CFSG.Quasithin.F7

variable {G : Type} [Group G] [Finite G] {L1 L2 S : Subgroup G}

omit [Finite G] in
theorem centerOf_le_pCoreOf_of_charTwo {X : Subgroup G} (hX : CharTwo X) :
    centerOf X ≤ pCoreOf 2 X := fun _ hz =>
  hX ⟨hz.1, Subgroup.centralizer_le (Subgroup.map_subtype_le _) hz.2⟩

omit [Finite G] in
theorem P₂_swap_eq (L1 L2 S : Subgroup G) : P₂ L2 L1 S = L1 ⊔ S ⊔ borelOf L2 S := by
  simp only [P₂, bigB]
  apply le_antisymm
  · exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le le_sup_right
      ((F1.borelOf_le L1 S).trans (le_sup_left.trans le_sup_left))) (le_sup_right.trans le_sup_left))
  · exact sup_le (sup_le le_sup_left (le_sup_right.trans le_sup_right))
      (le_sup_left.trans (le_sup_left.trans le_sup_right))

theorem setting_of_fdBig (hH : F112Hyp L1 L2 S) (hFD : VFD L2)
    (hc : centerOf (L1 ⊔ S ⊔ borelOf L2 S) ≠ ⊥) (hS : S ≤ L2) :
    Setting L2 L1 S (omegaOneCenterOf (L1 ⊔ S ⊔ borelOf L2 S)) := by
  have hR : Hyp111R L2 L1 S := Hyp111R.of_hyp111 rankOneListedFacts hH.1.symm
  have hP : P₂ L2 L1 S = L1 ⊔ S ⊔ borelOf L2 S := P₂_swap_eq L1 L2 S
  have hSyl : IsSylowTwoOf S (L1 ⊔ S ⊔ borelOf L2 S) := by
    rw [← hP]
    exact F112W.isSylowTwoOf_parabolic' hR
  have hZS : centerOf (L1 ⊔ S ⊔ borelOf L2 S) ≤ S :=
    (centerOf_le_pCoreOf_of_charTwo hH.1.h1.charTwo).trans
      (F53Push.pCoreOf_le_of_sylow hSyl)
  have hcard := card_oTwoQuot_of_vFD hFD
  exact
    { hyp := hR
      S_le := hS
      ne_bot := omegaOneOf_ne_bot_of_isPGroup (hH.1.h1.pgroup.to_le hZS) hc
      isElemAbelian := ⟨⟨⟨fun x y => Subtype.ext (A4.mul_comm_of_mem_omegaOneCenterOf x.2 y.2)⟩⟩,
        fun _ hx => A4.sq_eq_one_of_mem_omegaOneCenterOf hx⟩
      le_S := (RankThree.PartTwo.Sec15.SimsBaumann.sbred_omegaOneCenterOf_le _).trans hZS
      centralizes := hP ▸ AGLEmbedding.AscTenThree.le_centralizer_omegaOneCenterOf_self _
      prime := by rw [relIndex_borelOf_eq_five hR hcard]; norm_num
      cyclic := isCyclic_of_vFD hFD }

end CFSG.Quasithin.F112Crit

end
