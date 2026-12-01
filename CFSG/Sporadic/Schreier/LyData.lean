module

public import CFSG.Sporadic.Ly.Setup
public import CFSG.Sporadic.Schreier.LyBFS
public import CFSG.Sporadic.Schreier.LyWords

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native Matrix

@[expose] def seedFam (hseed : LySeed) (k : ℕ) : J hseed := if k = 0 then a hseed else b hseed

abbrev LyG (hseed : LySeed) : Type := J hseed

@[expose] def lyz (hseed : LySeed) : J hseed := a hseed

@[expose] def cSeed (hseed : LySeed) (j : ℕ) : J hseed := evalWord (seedFam hseed) (seedWord j)

@[expose] def lyC (hseed : LySeed) : Subgroup (J hseed) :=
  Subgroup.closure {cSeed hseed 0, cSeed hseed 1}

@[expose] def cStarList (hseed : LySeed) : List (J hseed) :=
  extendByWords [cSeed hseed 0, cSeed hseed 1] cDerivations.toList

@[expose] def cStar (hseed : LySeed) (j : ℕ) : J hseed := (cStarList hseed).getD j 1

@[expose] def sylowGen (hseed : LySeed) (k : Fin 6) : J hseed :=
  if k.val < 5 then evalWord (cStar hseed) (sylowWords[k.val]!) else lyz hseed

@[expose] def lyS (hseed : LySeed) : Subgroup (J hseed) :=
  Subgroup.closure (Set.range (sylowGen hseed))

@[expose, irreducible] def sylowList (hseed : LySeed) : List (J hseed) :=
  bfsList ((List.finRange 6).map fun k g => sylowGen hseed k * g) 1 (Nat.card (J hseed))

theorem sylowList_def (hseed : LySeed) :
    sylowList hseed = bfsList ((List.finRange 6).map fun k g => sylowGen hseed k * g) 1
      (Nat.card (J hseed)) := by
  unfold sylowList; rfl

@[expose] def sylowElt (hseed : LySeed) (i : ℕ) : J hseed := (sylowList hseed).getD i 1

@[expose] def lyQ (hseed : LySeed) : Subgroup (J hseed) :=
  Subgroup.closure (sylowElt hseed '' {i | i ∈ qIndices.toList})

@[expose] def lyf (hseed : LySeed) : J hseed := sylowElt hseed fIndex

@[expose] def lyN (hseed : LySeed) : Subgroup (J hseed) :=
  Subgroup.normalizer (lyQ hseed : Set (J hseed))

@[expose] def lyv (hseed : LySeed) : J hseed := evalWord (seedFam hseed) transporterWord

@[expose] def iStar : ℕ := fixedIndex

@[expose] def strongWord (j : ℕ) : List ℤ := parseInts ((strongWordsTxt.splitOn "\n").getD j "")

@[expose] def aStarList (hseed : LySeed) : List (J hseed) :=
  extendByWords [a hseed, b hseed] ((List.range 5).map fun j => strongWord (j + 2))

@[expose] def aStar (hseed : LySeed) (j : ℕ) : J hseed := (aStarList hseed).getD j 1

@[expose] def lyH (hseed : LySeed) : Subgroup (J hseed) :=
  Subgroup.closure (aStar hseed '' Set.Icc 2 6)

@[expose] def lyU : Matrix (Fin 111) (Fin 7) (ZMod 5) :=
  Matrix.of fun j m => (bpRootArr[111 * m.val + j.val]! : ZMod 5)

@[expose] def lySmall : Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  Matrix.of fun i j => (bpRootArr[777 + 7 * i.val + j.val]! : ZMod 5)

@[expose] def lyE : Matrix (Fin 111) (Fin 111) (ZMod 5) := lyU * lySmall * lyUᵀ * lyF

abbrev lyNpts : ℕ := 8835156

@[expose, irreducible] def lyOps : List (Matrix (Fin 111) (Fin 111) (ZMod 5)) :=
  bfsList [fun M => mA * M * mA, fun M => mB * M * mB ^ 4] lyE lyNpts

theorem lyOps_def :
    lyOps = bfsList [fun M => mA * M * mA, fun M => mB * M * mB ^ 4] lyE lyNpts := by
  unfold lyOps; rfl

@[expose] def lyOp (i : ℕ) : Matrix (Fin 111) (Fin 111) (ZMod 5) := lyOps.getD i 0

@[expose] def restr7 (hseed : LySeed) (g : J hseed) : Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  Matrix.of fun r c => (mat hseed g * lyU) ⟨r.val, by omega⟩ c

@[expose] def hGen7 (hseed : LySeed) (j : ℕ) : Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  restr7 hseed (aStar hseed (j + 2))

@[expose] def dagStep (hseed : LySeed)
    (vals : List (Matrix (Fin 7) (Fin 7) (ZMod 5))) (e : ℕ × ℕ × ℕ) :
    Matrix (Fin 7) (Fin 7) (ZMod 5) :=
  if e.1 = 0 then hGen7 hseed e.2.1 else if e.1 = 1 then (vals.getD e.2.1 1)⁻¹
    else vals.getD e.2.1 1 * vals.getD e.2.2 1

@[expose] def dagVals (hseed : LySeed) : List (Matrix (Fin 7) (Fin 7) (ZMod 5)) :=
  hDag.toList.foldl (fun vals e => vals ++ [dagStep hseed vals e]) []

@[expose] def lyt (hseed : LySeed) : J hseed := (lyv hseed)⁻¹ * lyz hseed * lyv hseed

@[ext] structure LyOperator where
  val : Matrix (Fin 111) (Fin 111) (ZMod 5)

instance (hseed : LySeed) : MulAction (J hseed) LyOperator where
  smul g E := ⟨mat hseed g * E.val * mat hseed g⁻¹⟩
  one_smul E := by
    ext1
    change mat hseed 1 * E.val * mat hseed 1⁻¹ = E.val
    rw [inv_one, mat_one hseed, Matrix.one_mul, Matrix.mul_one]
  mul_smul g h E := by
    ext1
    change mat hseed (g * h) * E.val * mat hseed (g * h)⁻¹ =
      mat hseed g * (mat hseed h * E.val * mat hseed h⁻¹) * mat hseed g⁻¹
    rw [_root_.mul_inv_rev, mat_mul hseed, mat_mul hseed]
    simp only [Matrix.mul_assoc]

theorem LyOperator.smul_val (hseed : LySeed) (g : J hseed) (E : LyOperator) :
    (g • E).val = mat hseed g * E.val * mat hseed g⁻¹ :=
  rfl

end CFSG.Sporadic.LySchreier

namespace CFSG.Sporadic.Ly.Omega

open CFSG.Sporadic.LySchreier

@[expose] def opE : LyOperator := ⟨lyE⟩

@[expose] def lyLet (hseed : LySeed) (l : ℕ) : J hseed :=
  [aStar hseed 2, aStar hseed 3, (aStar hseed 2)⁻¹, (aStar hseed 3)⁻¹].getD l 1

@[expose] def wordJ (hseed : LySeed) (w : List ℕ) : J hseed := (w.map (lyLet hseed)).prod

@[expose] def lyYB (hseed : LySeed) : J hseed :=
  wordJ hseed (List.replicate 10 [1, 1, 2, 0, 1, 0, 3, 2, 1, 0]).flatten

@[expose] def lyTA (hseed : LySeed) : J hseed :=
  wordJ hseed (List.replicate 4 [2, 2, 3, 3, 3, 1, 2, 2, 1, 1]).flatten

@[expose] def lyTB (hseed : LySeed) : J hseed :=
  wordJ hseed (List.replicate 2 [0, 2, 3, 3, 2, 3, 3, 2, 2, 1]).flatten

open MulAction in
@[expose] def LyFacts (hseed : LySeed) : Prop :=
  Nat.card (J hseed) = 51765179004000000 ∧ IsSimpleGroup (J hseed) ∧
    stabilizer (J hseed) opE = lyH hseed ∧ Nat.card (lyH hseed) = 5859000000 ∧
    Nat.card (orbit (J hseed) opE) = 8835156 ∧
    IsPreprimitive (J hseed) (orbit (J hseed) opE) ∧ lyt hseed • opE = opE ∧
    Nat.card {y : orbit (J hseed) opE // lyt hseed • y = y} ≤ 2772 ∧
    Nat.card {y : orbit (J hseed) opE // lyYB hseed • y = y} ≤ 243 ∧
    Nat.card {y : orbit (J hseed) opE // lyTA hseed • y = y} ≤ 156 ∧
    Nat.card {y : orbit (J hseed) opE // lyTB hseed • y = y} ≤ 6 ∧
    orderOf (lyYB hseed) = 3 ∧
    Nat.card (Subgroup.centralizer {lyYB hseed} ⊓ lyH hseed : Subgroup (J hseed)) ≤ 720

end CFSG.Sporadic.Ly.Omega
