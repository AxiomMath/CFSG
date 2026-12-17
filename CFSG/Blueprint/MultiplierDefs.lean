module

public import CFSG.Assembly.LowTwoRankDefs

public noncomputable section

namespace CFSG.Blueprint.Multiplier

open Assembly.LowTwoRank

@[expose] def genericOrders (t : StatedLieTag) (n p f : ℕ) : ℕ × ℕ := by
  classical
  let q := p ^ f
  exact match t with
  | .PSL => (Nat.gcd n (q - 1), 1)
  | .PSU => (Nat.gcd n (q + 1), 1)
  | .PSp => (Nat.gcd 2 (q - 1), 1)
  | .POmegaOdd => (2, 1)
  | .POmegaPlus => if Even q then (1, 1) else
      if Even n then (2, 2) else (Nat.gcd 4 (q ^ n - 1), 1)
  | .POmegaMinus => (Nat.gcd 4 (q ^ n + 1), 1)
  | .E6 => (Nat.gcd 3 (q - 1), 1)
  | .twistedE6 => (Nat.gcd 3 (q + 1), 1)
  | .E7 => (Nat.gcd 2 (q - 1), 1)
  | _ => (1, 1)

abbrev generic (t : StatedLieTag) (n p f : ℕ) : Type :=
  Multiplicative (ZMod (genericOrders t n p f).1) ×
    Multiplicative (ZMod (genericOrders t n p f).2)

@[expose] def exceptionalOrders (t : StatedLieTag) (n p f : ℕ) : ℕ × ℕ :=
  match t, n, p, f with
  | .PSL, 2, 2, 2 | .PSL, 3, 2, 1 | .PSL, 4, 2, 1 | .PSU, 4, 2, 1
  | .PSp, 3, 2, 1 | .G2, 0, 2, 2 | .F4, 0, 2, 1 => (2, 1)
  | .PSL, 2, 3, 2 | .POmegaOdd, 3, 3, 1 | .G2, 0, 3, 1 => (3, 1)
  | .POmegaPlus, 4, 2, 1 | .PSU, 6, 2, 1 | .twistedB2, 0, 2, 3
  | .twistedE6, 0, 2, 1 => (2, 2)
  | .PSL, 3, 2, 2 => (4, 4)
  | .PSU, 4, 3, 1 => (3, 3)
  | _, _, _, _ => (1, 1)

abbrev exceptional (t : StatedLieTag) (n p f : ℕ) : Type :=
  Multiplicative (ZMod (exceptionalOrders t n p f).1) ×
    Multiplicative (ZMod (exceptionalOrders t n p f).2)

end CFSG.Blueprint.Multiplier

end

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo

public theorem card_multiplier_psl_four_four :
    Nat.card (CFSG.Blueprint.Multiplier.generic .PSL 4 2 2 ×
      CFSG.Blueprint.Multiplier.exceptional .PSL 4 2 2) = 1 := by
  have hgen : CFSG.Blueprint.Multiplier.genericOrders .PSL 4 2 2 = (1, 1) := by
    change (Nat.gcd 4 (2 ^ 2 - 1), 1) = (1, 1)
    norm_num
  have hexc : CFSG.Blueprint.Multiplier.exceptionalOrders .PSL 4 2 2 = (1, 1) := rfl
  unfold CFSG.Blueprint.Multiplier.generic CFSG.Blueprint.Multiplier.exceptional
  rw [hgen, hexc]
  simp only [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd : _ ≃ _), Nat.card_zmod]

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open CFSG.Blueprint.Multiplier
open scoped commutatorElement

public theorem lbi_card_gen_exc (t : CFSG.Assembly.LowTwoRank.StatedLieTag) (n p f : ℕ)
    (h1 : (genericOrders t n p f).1 ≠ 0) (h2 : (genericOrders t n p f).2 ≠ 0)
    (h3 : (exceptionalOrders t n p f).1 ≠ 0) (h4 : (exceptionalOrders t n p f).2 ≠ 0) :
    Nat.card (generic t n p f × exceptional t n p f) =
      (genericOrders t n p f).1 * (genericOrders t n p f).2 *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  have a1 : NeZero (genericOrders t n p f).1 := ⟨h1⟩
  have a2 : NeZero (genericOrders t n p f).2 := ⟨h2⟩
  have a3 : NeZero (exceptionalOrders t n p f).1 := ⟨h3⟩
  have a4 : NeZero (exceptionalOrders t n p f).2 := ⟨h4⟩
  simp [generic, exceptional, mul_assoc]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.SectionRank.QTK.CoverB
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.Multiplier
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.card_generic_exceptional' (t : StatedLieTag) (n p f : ℕ) :
    Nat.card (generic t n p f × exceptional t n p f) =
      ((genericOrders t n p f).1 * (genericOrders t n p f).2) *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  simp only [generic, exceptional, Nat.card_prod,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod _) ≃ _), Nat.card_zmod]

end CFSG.SectionRank.QTK.CoverB

namespace CFSG.RankThree.GF2n.Tim79a

public theorem genericOrders_psp_two_pow_eq_one {m f : ℕ} (hf : 1 ≤ f) :
    CFSG.Blueprint.Multiplier.genericOrders .PSp m 2 f = (1, 1) := by
  have h : Nat.gcd 2 (2 ^ f - 1) = 1 := by
    have h1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    have hodd : Odd (2 ^ f - 1) :=
      Nat.Even.sub_odd h1 (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
    exact Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.mpr hodd)
  simp [CFSG.Blueprint.Multiplier.genericOrders, h]

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.HardMathSupport.Cooperstein.StructureLie
open CFSG.Blueprint.Multiplier

public theorem genericOrders_PSU_four_two : genericOrders .PSU 4 2 1 = (1, 1) := by
  simp [genericOrders]

end CFSG.HardMathSupport.Cooperstein.StructureLie

namespace CFSG.HardMathSupport.Cooperstein.StructureLie
open CFSG.Blueprint.Multiplier

public theorem genericOrders_POmegaPlus_two (n : ℕ) : genericOrders .POmegaPlus n 2 1 = (1, 1) := by
  simp [genericOrders]

end CFSG.HardMathSupport.Cooperstein.StructureLie

namespace CFSG.LocalAnalysis.WeakClosure81.W183K3
open CFSG.Open
open CFSG.Blueprint.Multiplier (genericOrders exceptionalOrders)

public lemma w183K3Shape_exc_psp2 {s f : ℕ} :
    exceptionalOrders .PSp 2 s f = (1, 1) := rfl

end CFSG.LocalAnalysis.WeakClosure81.W183K3

namespace CFSG.RankThree.PartOne.FLM

public theorem card_multiplier_psl_three_two :
    Nat.card (Blueprint.Multiplier.generic .PSL 3 2 2 ×
      Blueprint.Multiplier.exceptional .PSL 3 2 2) = 48 := by
  have hgen : Blueprint.Multiplier.genericOrders .PSL 3 2 2 = (3, 1) := by
    change (Nat.gcd 3 (2 ^ 2 - 1), 1) = (3, 1)
    decide
  have hexc : Blueprint.Multiplier.exceptionalOrders .PSL 3 2 2 = (4, 4) := rfl
  unfold Blueprint.Multiplier.generic Blueprint.Multiplier.exceptional
  rw [hgen, hexc]
  simp

end CFSG.RankThree.PartOne.FLM

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo

public theorem card_multiplier_psu_four_two :
    Nat.card (CFSG.Blueprint.Multiplier.generic .PSU 4 2 1 ×
      CFSG.Blueprint.Multiplier.exceptional .PSU 4 2 1) = 2 := by
  have hgen : CFSG.Blueprint.Multiplier.genericOrders .PSU 4 2 1 = (1, 1) := by
    change (Nat.gcd 4 (2 ^ 1 + 1), 1) = (1, 1)
    norm_num
  have hexc : CFSG.Blueprint.Multiplier.exceptionalOrders .PSU 4 2 1 = (2, 1) := rfl
  unfold CFSG.Blueprint.Multiplier.generic CFSG.Blueprint.Multiplier.exceptional
  rw [hgen, hexc]
  simp only [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd : _ ≃ _), Nat.card_zmod]

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Blueprint.Multiplier

public theorem i1021_card_table_D4 :
    Nat.card (generic .POmegaPlus 4 2 1 × exceptional .POmegaPlus 4 2 1) = 4 := by
  have hg : genericOrders .POmegaPlus 4 2 1 = (1, 1) := by simp [genericOrders]
  have he : exceptionalOrders .POmegaPlus 4 2 1 = (2, 2) := rfl
  unfold generic exceptional
  rw [hg, he]
  simp

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.ComponentInitial.EvenTwoMultiplier
open Subgroup
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.Blueprint.Multiplier

public theorem card_exceptional (t : StatedLieTag) (n p f : ℕ) :
    Nat.card (exceptional t n p f) =
      (exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2 := by
  simp only [exceptional, Nat.card_prod]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_zmod]

end CFSG.LocalAnalysis.ComponentInitial.EvenTwoMultiplier

namespace CFSG.LocalAnalysis.ComponentInitial.EvenTwoMultiplier
open Subgroup
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.Blueprint.Multiplier

public theorem card_generic (t : StatedLieTag) (n p f : ℕ) :
    Nat.card (generic t n p f) = (genericOrders t n p f).1 * (genericOrders t n p f).2 := by
  simp only [generic, Nat.card_prod]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_zmod]

end CFSG.LocalAnalysis.ComponentInitial.EvenTwoMultiplier
