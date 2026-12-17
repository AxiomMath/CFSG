module

import CFSG.Quasithin.Background.GoldschmidtListedSolv
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.HardMathSupport.Solomon.Coordinator.L3AGap510
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510Ns
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns
  CFSG.RankThree.PartTwo.KFacts CFSG.RankThree.PartTwo.Sec4

theorem glaPPrimeCore_top_eq_bot {Y : Type} [Group Y] (hO : GLAPPrimeCore 3 Y = ⊥) :
    GLAPPrimeCore 3 ↥(⊤ : Subgroup Y) = ⊥ := by
  refine le_bot_iff.1 (sSup_le ?_)
  rintro N ⟨hN, hcop⟩
  have hN' : (N.map (Subgroup.topEquiv (G := Y)).toMonoidHom).Normal :=
    Subgroup.Normal.map hN _ (Subgroup.topEquiv (G := Y)).surjective
  have hc : Nat.Coprime 3 (Nat.card (N.map (Subgroup.topEquiv (G := Y)).toMonoidHom)) := by
    rw [Subgroup.card_map_of_injective (Subgroup.topEquiv (G := Y)).injective]
    exact hcop
  have hle : N.map (Subgroup.topEquiv (G := Y)).toMonoidHom ≤ GLAPPrimeCore 3 Y :=
    le_sSup ⟨hN', hc⟩
  rw [hO] at hle
  intro n hn
  have h1 := hle ⟨n, hn, rfl⟩
  rw [Subgroup.mem_bot] at h1 ⊢
  exact (Subgroup.topEquiv (G := Y)).injective (by simpa using h1)

theorem center_ne_bot_of_comp_top {Y : Type} [Group Y] [Finite Y]
    (hY : CFSG.Open.IsQuasisimple Y) (hO : GLAPPrimeCore 3 Y = ⊥)
    (hZ : Subgroup.center Y ≠ ⊥) {S : Subgroup Y} (hS : GLAPComponent 3 (⊤ : Subgroup Y) S) :
    Subgroup.center (barOf 3 S) ≠ ⊥ := by
  have hOt := glaPPrimeCore_top_eq_bot hO
  have hq : CFSG.Open.IsQuasisimple ↥(⊤ : Subgroup Y) :=
    Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv hY
  obtain ⟨-, comp, -⟩ := layer_of_normal_quasisimple (F := (⊤ : Subgroup Y))
    (S := (⊤ : Subgroup Y)) le_rfl (Subgroup.commutator_le_self _) (fun a _ => ⟨0, by simp⟩) hq hOt
  have hST : S = ⊤ := (comp S).1 hS
  subst hST
  intro hc
  apply hZ
  have e : barOf 3 (⊤ : Subgroup Y) ≃* Y := (barEquivOfCore hOt).symm.trans Subgroup.topEquiv
  exact GorensteinWalter.center_eq_bot_of_mulEquiv e.symm hc

theorem false_of_comp_of_solvable {Y : Type} [Group Y] [Finite Y] {X S : Subgroup Y}
    (hX : Group.IsSolvable ↥X) (hS : GLAPComponent 3 X S) : False := by
  have hSX : Group.IsSolvable ↥S :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hS.1)
      (Subgroup.inclusion_injective hS.1)
  have hQ : Group.IsSolvable (barOf 3 S) := inferInstanceAs (Group.IsSolvable (↥S ⧸ _))
  exact false_of_quasisimple_of_solvable (isQuasisimple_quotient_of_glaPComponent hS) hQ

theorem isSolvable_fixSub_of_descend {Y : Type} [Group Y] (α : MulAut Y)
    (h : Group.IsSolvable ↥(fixSub (centerDescend Y α))) : Group.IsSolvable ↥(fixSub α) := by
  let φ : ↥(fixSub α) →* ↥(fixSub (centerDescend Y α)) :=
    { toFun := fun y => ⟨(y : Y), by
        rw [mem_fixSub, centerDescend_mk, mem_fixSub.1 y.2]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine isSolvable_of_ker_le_center φ ?_
  intro y hy
  rw [MonoidHom.mem_ker] at hy
  have h1 : (QuotientGroup.mk (y : Y) : Y ⧸ Subgroup.center Y) = 1 :=
    congrArg Subtype.val hy
  have h2 : (y : Y) ∈ Subgroup.center Y := (QuotientGroup.eq_one_iff _).1 h1
  rw [Subgroup.mem_center_iff] at h2 ⊢
  intro g
  exact Subtype.ext (h2 g)

end CFSG.HardMathSupport.Solomon.Coordinator
