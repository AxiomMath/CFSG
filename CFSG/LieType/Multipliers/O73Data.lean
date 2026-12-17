module

public import CFSG.YGroups.Exact.Y322
public import CFSG.YGroups.Y322Central
public import Certificates.Data.CFSGNative.YGroups.ExactCheck
public import CFSG.LieType.Multipliers.O73DataInputs
public import Certificates.Certificate10006
public meta import CFSG.YGroups.Defs
public meta import CFSG.YGroups.Exact.Y322
public meta import CFSG.YGroups.Y322Central
public meta import Certificates.Data.CFSGNative.YGroups.ExactCheck
public meta import Certificates.Data.CFSGNative.YGroups.ExactData

public section

namespace CFSG.LieType.Multipliers.O73

open CFSG.YGroups CFSG.YGroups.ModelNative CFSG.Monster.B.Co2.Native Matrix

theorem code_dec_check : ∀ x : Fin 2187, code (dec x) = x :=
  Certificates.certificate10006.1

theorem vecs_check :
    (∀ i : Fin 8, q3 (vecs i) = 2) ∧ tTabs.size = 8 ∧ rTabs.size = 8 ∧
      (∀ i : Fin 8, tMat (vecs i) * tMat (vecs i) = 1 ∧ rMat (vecs i) * rMat (vecs i) = 1) ∧
      permsOK 2187 tTabs = true ∧ permsOK 2187 rTabs = true ∧
      (∀ i : Fin 8, ∀ x : Fin 2187, q3 (tMat (vecs i) *ᵥ dec x) = q3 (dec x)) :=
  Certificates.certificate10006.2.1

theorem relators_check :
    relatorsOK 2187 tTabs (yRels 3 2 2 ++ eWords) = true ∧
      relatorsOK 2187 rTabs (yRels 3 2 2) = true ∧
      liftArrs.size = 8 ∧ permsOK 1134 liftArrs = true ∧
      relatorsOK 1134 liftArrs eWords = true ∧
      eqA 1134 (evalW 1134 liftArrs spW) (idA 1134) = false :=
  Certificates.certificate10006.2.2.1

theorem beta_check :
    betaArr.size = 728 ∧ (∀ x : Fin 728, betaArr[x.val]! < 2187) ∧
      (∀ x y : Fin 728, betaArr[x.val]! = betaArr[y.val]! → x = y) ∧
      ∀ i : Fin 8, ∀ x : Fin 728,
        (rTabs[i.val]!)[betaArr[x.val]!]! = betaArr[(y322Arrays[i.val]!)[x.val]!]! :=
  Certificates.certificate10006.2.2.2

end CFSG.LieType.Multipliers.O73

end

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7
open CFSG.LieType.Multipliers.O73

public theorem dec_injective
    : Function.Injective fun x : Fin 2187 => dec x := by
  intro x y h
  have hx := code_dec_check x
  have hy := code_dec_check y
  simp only at h
  rw [h] at hx
  exact Fin.ext (hx.symm.trans hy)

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7
open CFSG.YGroups
open CFSG.YGroups.ModelNative
open CFSG.LieType.Multipliers.O73
open Matrix

public theorem rMat_mul_self
    (i : Fin 8) : rMat (vecs i) * rMat (vecs i) = 1 :=
  (vecs_check.2.2.2.1 i).2

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7
open CFSG.YGroups
open CFSG.YGroups.ModelNative
open CFSG.LieType.Multipliers.O73
open Matrix

public theorem tMat_mul_self
    (i : Fin 8) : tMat (vecs i) * tMat (vecs i) = 1 :=
  (vecs_check.2.2.2.1 i).1

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.LieType.Multipliers.O73

public theorem dec_surjective
    : Function.Surjective fun x : Fin 2187 => dec x := by
  have hcard : Nat.card (Idx → ZMod 3) ≤ Nat.card (Fin 2187) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun]
    simp
  exact (HardMathSupport.Dickson.I271.TabFi23O7.dec_injective.bijective_of_nat_card_le hcard).2

end CFSG.LieType.Multipliers.O73

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7
open CFSG.LieType.Multipliers.O73

public theorem dec_code (v : Idx → ZMod 3) :
    dec (code v) = v := by
  obtain ⟨x, rfl⟩ := LieType.Multipliers.O73.dec_surjective v
  simp only
  rw [code_dec_check x]

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7
