module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

namespace Certificates.A8Nbr476

abbrev M4 := Matrix (Fin 4) (Fin 4) (ZMod 7)

abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 7)

abbrev Case := Bool × ZMod 7 × ZMod 7 × ZMod 7

@[expose] def bas (c : Case) : M4 :=
  !![c.2.1, 1, 1, 1; 0, 1, -1, 0; 0, 0, 1, -1; 1, c.2.2.1, c.2.2.1, c.2.2.1]

@[expose] def basInv (c : Case) : M4 :=
  (3 * (c.2.1 * c.2.2.1 - 1))⁻¹ • !![3 * c.2.2.1, 0, 0, -3;
    -1, 2 * (c.2.1 * c.2.2.1 - 1), c.2.1 * c.2.2.1 - 1, c.2.1;
    -1, -(c.2.1 * c.2.2.1 - 1), c.2.1 * c.2.2.1 - 1, c.2.1;
    -1, -(c.2.1 * c.2.2.1 - 1), -2 * (c.2.1 * c.2.2.1 - 1), c.2.1]

@[expose] def psi (c : Case) : M3 :=
  if c.1 then !![0, 1, 0; 0, 0, 1; c.2.2.2, 0, 0]
  else !![1, -1, 0; 0, 1, -1; c.2.2.2, c.2.2.2, c.2.2.2]

@[expose] def psiInv (c : Case) : M3 :=
  if c.1 then !![0, 0, c.2.2.2⁻¹; 1, 0, 0; 0, 1, 0]
  else !![3, 5, 5 * c.2.2.2⁻¹; 2, 5, 5 * c.2.2.2⁻¹; 2, 4, 5 * c.2.2.2⁻¹]

@[expose] def wgen (t : Bool) (i : Fin 3) : M3 :=
  if t then ![!![1, 0, 0; 0, 6, 0; 0, 1, 1], !![1, 0, 0; 0, 1, 1; 0, 0, 6],
    !![2, 3, 5; 6, 5, 2; 0, 0, 1]] i
  else ![!![0, 1, 0; 1, 0, 0; 0, 0, 1], !![1, 0, 0; 0, 0, 1; 0, 1, 0],
    !![1, 0, 0; 0, 1, 0; 0, 0, 6]] i

@[expose] def blk (M : M3) : M4 :=
  Matrix.of fun i j => if h : i = 0 then (if j = 0 then 1 else 0)
    else if h' : j = 0 then 0 else M (i.pred h) (j.pred h')

@[expose] def genL (c : Case) (i : Fin 3) : M4 :=
  basInv c * blk (psi c * wgen c.1 i * psiInv c) * bas c

@[expose] def genK (k : Fin 3) : M4 :=
  ![!![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
    !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]] k

@[expose] def gens (c : Case) (k : Fin 6) : M4 :=
  if h : k.val < 3 then genL c ⟨k.val, h⟩ else genK ⟨k.val - 3, by omega⟩

@[expose] def IsTransv (X : M4) : Prop :=
  X ≠ 1 ∧ (X - 1) * (X - 1) = 0 ∧
    ∀ i j k l : Fin 4, (X - 1) i k * (X - 1) j l = (X - 1) i l * (X - 1) j k

instance (X : M4) : Decidable (IsTransv X) := by unfold IsTransv; infer_instance

@[expose] def monCubeB (X : M4) : Bool :=
  (List.finRange 4).all (fun i => ((List.finRange 4).filter fun j => X i j != 0).length == 1) &&
    (List.finRange 4).all (fun j => ((List.finRange 4).filter fun i => X i j != 0).length == 1) &&
    (List.finRange 4).all fun i => (List.finRange 4).all fun j => [0, 1, 2, 4].contains (X i j)

@[expose] def IsMonCube (X : M4) : Prop := monCubeB X = true

instance (X : M4) : Decidable (IsMonCube X) := by unfold IsMonCube; infer_instance

@[expose] def vals : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

@[expose] def allCases : List Case :=
  [false, true].flatMap fun t => vals.flatMap fun a => vals.flatMap fun b =>
    (vals.filter fun m => m ≠ 0 ∧ a * b ≠ 1).map fun m => (t, a, b, m)

@[expose] def excCases : List Case :=
  [(true, 1, 2, 6), (true, 3, 3, 2), (true, 2, 1, 3), (true, 6, 5, 1), (true, 4, 4, 5),
    (true, 5, 6, 4)]

@[expose] def wordData : List (Case × List (Fin 6)) := [
  ((false, 0, 0, 1), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 0, 3), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 0, 2), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 0, 6), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 0, 4), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 0, 5), [0, 1, 2, 5, 0, 2, 1, 2, 5, 0, 2, 1, 2, 5, 2]),
  ((false, 0, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 0, 1, 3), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 1, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 1, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 1, 4), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 1, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 3, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 0, 3, 2), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 3, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 3, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 3, 5), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 2, 1), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 2, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 0, 2, 6), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 2, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 2, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 6, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 6, 3), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 6, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 0, 6, 4), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 6, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 4, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 4, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 4, 2), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 4, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 0, 4, 5), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 5, 1), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 0, 5, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 5, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 0, 5, 6), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 0, 5, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 0, 5, 5), [2, 5, 2, 5, 5]),
  ((false, 1, 0, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 1, 0, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 0, 2), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 1, 0, 6), [2, 5, 2, 5, 5]),
  ((false, 1, 0, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 0, 5), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 1, 3, 1), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 1, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 1, 3, 2), [2, 5, 2, 5, 5]),
  ((false, 1, 3, 6), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 1, 3, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 3, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 2, 1), [2, 5, 2, 5, 5]),
  ((false, 1, 2, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 1, 2, 6), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 1, 2, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 1, 2, 5), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 1, 6, 1), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 1, 6, 3), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 1, 6, 2), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 1, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 1, 6, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 1, 6, 5), [2, 5, 2, 5, 5]),
  ((false, 1, 4, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 4, 3), [2, 5, 2, 5, 5]),
  ((false, 1, 4, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 1, 4, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 1, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 1, 4, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 5, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 5, 3), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 1, 5, 2), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 1, 5, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 1, 5, 4), [2, 5, 2, 5, 5]),
  ((false, 1, 5, 5), [2, 5, 2, 5, 5]),
  ((false, 3, 0, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 0, 3), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 3, 0, 2), [2, 5, 2, 5, 5]),
  ((false, 3, 0, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 0, 4), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 3, 0, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 3, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 3, 1, 3), [2, 5, 2, 5, 5]),
  ((false, 3, 1, 2), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 3, 1, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 1, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 1, 5), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 3, 3, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 3, 3, 2), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 3, 3, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 3, 3, 4), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 3, 3, 5), [2, 5, 2, 5, 5]),
  ((false, 3, 2, 1), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 3, 2, 3), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 3, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 3, 2, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 3, 2, 4), [2, 5, 2, 5, 5]),
  ((false, 3, 2, 5), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 3, 6, 1), [2, 5, 2, 5, 5]),
  ((false, 3, 6, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 3, 6, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 3, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 3, 6, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 6, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 4, 1), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 3, 4, 3), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 3, 4, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 3, 4, 6), [2, 5, 2, 5, 5]),
  ((false, 3, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 3, 4, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 0, 1), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 2, 0, 3), [2, 5, 2, 5, 5]),
  ((false, 2, 0, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 0, 6), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 2, 0, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 2, 0, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 2, 1, 3), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 2, 1, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 2, 1, 6), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 2, 1, 4), [2, 5, 2, 5, 5]),
  ((false, 2, 1, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 3, 1), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 2, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 2, 3, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 2, 3, 6), [2, 5, 2, 5, 5]),
  ((false, 2, 3, 4), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 2, 3, 5), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 2, 2, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 2, 2, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 2, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 2, 2, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 2, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 2, 5), [2, 5, 2, 5, 5]),
  ((false, 2, 6, 1), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 2, 6, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 6, 2), [2, 5, 2, 5, 5]),
  ((false, 2, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 2, 6, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 6, 5), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 2, 5, 1), [2, 5, 2, 5, 5]),
  ((false, 2, 5, 3), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 2, 5, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 5, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 2, 5, 4), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 2, 5, 5), [2, 5, 2, 5, 5]),
  ((false, 6, 0, 1), [2, 5, 2, 5, 5]),
  ((false, 6, 0, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 0, 2), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 6, 0, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 6, 0, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 0, 5), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 6, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 6, 1, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 6, 1, 2), [2, 5, 2, 5, 5]),
  ((false, 6, 1, 6), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 6, 1, 4), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 6, 1, 5), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 6, 3, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 6, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 6, 3, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 3, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 3, 4), [2, 5, 2, 5, 5]),
  ((false, 6, 3, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 6, 2, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 2, 3), [2, 5, 2, 5, 5]),
  ((false, 6, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 6, 2, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 2, 4), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 6, 2, 5), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 6, 4, 1), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 6, 4, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 4, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 4, 6), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 6, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 6, 4, 5), [2, 5, 2, 5, 5]),
  ((false, 6, 5, 1), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 6, 5, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 6, 5, 2), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 6, 5, 6), [2, 5, 2, 5, 5]),
  ((false, 6, 5, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 6, 5, 5), [2, 5, 2, 5, 5]),
  ((false, 4, 0, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 0, 3), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 4, 0, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 4, 0, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 0, 4), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 4, 0, 5), [2, 5, 2, 5, 5]),
  ((false, 4, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 4, 1, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 1, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 1, 6), [2, 5, 2, 5, 5]),
  ((false, 4, 1, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 4, 1, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 4, 3, 1), [2, 5, 2, 5, 5]),
  ((false, 4, 3, 3), [2, 5, 2, 5, 5]),
  ((false, 4, 3, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 3, 6), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 4, 3, 4), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 4, 3, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 6, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 6, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 6, 2), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 4, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 4, 6, 4), [2, 5, 2, 5, 5]),
  ((false, 4, 6, 5), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 4, 4, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 4, 4, 3), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 4, 4, 2), [2, 5, 2, 5, 5]),
  ((false, 4, 4, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 4, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 4, 4, 5), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 4, 5, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 4, 5, 3), [2, 5, 2, 5, 5]),
  ((false, 4, 5, 2), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 4, 5, 6), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 4, 5, 4), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 4, 5, 5), [2, 5, 2, 5, 5]),
  ((false, 5, 0, 1), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 5, 0, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 5, 0, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 0, 6), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 5, 0, 4), [2, 5, 2, 5, 5]),
  ((false, 5, 0, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 1, 1), [2, 5, 2, 5, 5]),
  ((false, 5, 1, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 1, 2), [0, 1, 0, 5, 5, 2, 1, 5, 0, 1, 5, 5, 2, 5]),
  ((false, 5, 1, 6), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 5, 1, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 1, 5), [2, 5, 2, 5, 5]),
  ((false, 5, 2, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 2, 3), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 5, 2, 2), [2, 5, 2, 5, 5]),
  ((false, 5, 2, 6), [2, 5, 2, 5, 5]),
  ((false, 5, 2, 4), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 5, 2, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 6, 1), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 5, 6, 3), [2, 5, 2, 5, 5]),
  ((false, 5, 6, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 6, 6), [2, 5, 2, 5, 5]),
  ((false, 5, 6, 4), [0, 1, 2, 1, 0, 5, 0, 1, 2, 1, 0, 5, 5]),
  ((false, 5, 6, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 5, 4, 1), [2, 5, 2, 5, 5]),
  ((false, 5, 4, 3), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 5, 4, 2), [0, 1, 0, 5, 2, 1, 5, 5, 0, 1, 5, 2, 5, 5]),
  ((false, 5, 4, 6), [0, 1, 0, 2, 5, 0, 2, 1, 0, 2, 5, 5, 2]),
  ((false, 5, 4, 4), [2, 5, 2, 5, 5]),
  ((false, 5, 4, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 5, 5, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 5, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((false, 5, 5, 2), [2, 5, 2, 5, 5]),
  ((false, 5, 5, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 5, 5, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((false, 5, 5, 5), [2, 5, 2, 5, 5]),
  ((true, 0, 0, 1), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 0, 3), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 0, 2), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 0, 6), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 0, 4), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 0, 5), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 0, 1, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 0, 1, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 0, 1, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 1, 4), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 1, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 3, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 3, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 0, 3, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 0, 3, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 3, 5), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 2, 1), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 2, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 2, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 0, 2, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 0, 2, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 6, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 6, 3), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 6, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 6, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 0, 6, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 0, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 0, 4, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 4, 2), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 4, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 4, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 0, 4, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 5, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 0, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 0, 5, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 0, 5, 6), [0, 5, 2, 0, 5, 2, 0, 5, 2]),
  ((true, 0, 5, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 0, 5, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 1, 0, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 0, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 1, 0, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 0, 6), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 1, 0, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 1, 0, 5), [2, 5, 2, 5, 5]),
  ((true, 1, 3, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 1, 3, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 3, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 1, 3, 4), [2, 5, 2, 5, 5]),
  ((true, 1, 3, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 2, 1), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 1, 2, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 1, 2, 2), [2, 5, 2, 5, 5]),
  ((true, 1, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 1, 2, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 1, 6, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 6, 3), [2, 5, 2, 5, 5]),
  ((true, 1, 6, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 6, 6), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 1, 6, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 1, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 1, 4, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 4, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 1, 4, 6), [2, 5, 2, 5, 5]),
  ((true, 1, 4, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 4, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 1, 5, 1), [2, 5, 2, 5, 5]),
  ((true, 1, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 1, 5, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 5, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 1, 5, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 1, 5, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 0, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 3, 0, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 0, 2), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 3, 0, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 0, 4), [2, 5, 2, 5, 5]),
  ((true, 3, 0, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 1, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 1, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 3, 1, 6), [2, 5, 2, 5, 5]),
  ((true, 3, 1, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 1, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 3, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 3, 3, 3), [2, 5, 2, 5, 5]),
  ((true, 3, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 3, 3, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 3, 3, 5), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 3, 2, 1), [2, 5, 2, 5, 5]),
  ((true, 3, 2, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 2, 2), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 3, 2, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 3, 2, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 6, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 6, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 6, 2), [2, 5, 2, 5, 5]),
  ((true, 3, 6, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 6, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 3, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 3, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 3, 4, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 4, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 3, 4, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 4, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 3, 4, 5), [2, 5, 2, 5, 5]),
  ((true, 2, 0, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 2, 0, 3), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 2, 0, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 2, 0, 6), [2, 5, 2, 5, 5]),
  ((true, 2, 0, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 0, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 2, 1, 1), [2, 5, 2, 5, 5]),
  ((true, 2, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 2, 1, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 2, 1, 4), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 2, 1, 5), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 2, 3, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 3, 3), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 2, 3, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 2, 3, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 2, 3, 5), [2, 5, 2, 5, 5]),
  ((true, 2, 2, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 2, 2, 3), [2, 5, 2, 5, 5]),
  ((true, 2, 2, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 2, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 2, 2, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 2, 6, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 2, 6, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 2, 6, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 2, 6, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 2, 6, 4), [2, 5, 2, 5, 5]),
  ((true, 2, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 2, 5, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 2, 5, 2), [2, 5, 2, 5, 5]),
  ((true, 2, 5, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 2, 5, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 2, 5, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 0, 1), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 6, 0, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 6, 0, 2), [2, 5, 2, 5, 5]),
  ((true, 6, 0, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 0, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 6, 0, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 1, 1), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 6, 1, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 6, 1, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 1, 4), [2, 5, 2, 5, 5]),
  ((true, 6, 1, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 3, 1), [2, 5, 2, 5, 5]),
  ((true, 6, 3, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 3, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 6, 3, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 3, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 6, 2, 1), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 2, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 6, 2, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 6, 2, 6), [2, 5, 2, 5, 5]),
  ((true, 6, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 6, 2, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 6, 4, 3), [2, 5, 2, 5, 5]),
  ((true, 6, 4, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 4, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 6, 4, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 6, 4, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 6, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 6, 5, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 6, 5, 6), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 6, 5, 4), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 6, 5, 5), [2, 5, 2, 5, 5]),
  ((true, 4, 0, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 4, 0, 3), [2, 5, 2, 5, 5]),
  ((true, 4, 0, 2), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 0, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 4, 0, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 0, 5), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 4, 1, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 1, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 4, 1, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 1, 4), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 4, 1, 5), [2, 5, 2, 5, 5]),
  ((true, 4, 3, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 4, 3, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 4, 3, 2), [2, 5, 2, 5, 5]),
  ((true, 4, 3, 6), [2, 5, 2, 5, 5]),
  ((true, 4, 3, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 3, 5), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 6, 1), [2, 5, 2, 5, 5]),
  ((true, 4, 6, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 6, 2), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 4, 6, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 6, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 4, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 4, 4, 3), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 4, 4, 2), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 4, 4, 6), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 4, 4, 4), [2, 5, 2, 5, 5]),
  ((true, 4, 5, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 4, 5, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 4, 5, 6), [2, 5, 2, 5, 5]),
  ((true, 4, 5, 4), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 4, 5, 5), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 5, 0, 1), [2, 5, 2, 5, 5]),
  ((true, 5, 0, 3), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 0, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 5, 0, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 0, 4), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 5, 0, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 5, 1, 1), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 5, 1, 3), [2, 5, 2, 5, 5]),
  ((true, 5, 1, 2), [2, 5, 2, 5, 5]),
  ((true, 5, 1, 6), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 1, 4), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 1, 5), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 5, 2, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 2, 3), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 5, 2, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 2, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 2, 4), [2, 5, 2, 5, 5]),
  ((true, 5, 2, 5), [2, 5, 2, 5, 5]),
  ((true, 5, 6, 1), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 5, 6, 3), [0, 2, 5, 0, 2, 5, 0, 2, 5]),
  ((true, 5, 6, 2), [2, 5, 2, 5, 5, 2, 5, 2, 5, 5]),
  ((true, 5, 6, 6), [2, 5, 2, 5, 5]),
  ((true, 5, 6, 5), [2, 5, 2, 5, 5]),
  ((true, 5, 4, 1), [2, 5, 2, 5, 5]),
  ((true, 5, 4, 3), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 4, 2), [2, 5, 2, 5, 5]),
  ((true, 5, 4, 6), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 4, 4), [2, 5, 2, 5, 2, 5, 2, 5, 2, 5, 2, 5]),
  ((true, 5, 4, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 5, 1), [0, 2, 0, 5, 0, 2, 0, 5, 5]),
  ((true, 5, 5, 3), [2, 5, 2, 5, 5]),
  ((true, 5, 5, 2), [0, 5, 2, 5, 5, 0, 5, 2, 5, 5]),
  ((true, 5, 5, 6), [0, 5, 5, 2, 5, 0, 5, 5, 2, 5]),
  ((true, 5, 5, 4), [2, 5, 2, 5, 5]),
  ((true, 5, 5, 5), [0, 2, 0, 5, 0, 2, 0, 5, 5])]

@[expose] def monData : List (Case × List (List (ZMod 7)) × List (List (ZMod 7))) := [
  ((true, 1, 2, 6),
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
  ((true, 3, 3, 2),
    [[5, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[3, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
  ((true, 2, 1, 3),
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
  ((true, 6, 5, 1),
    [[5, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[3, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
  ((true, 4, 4, 5),
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]),
  ((true, 5, 6, 4),
    [[5, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
    [[3, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])]

@[expose] def ofRows (r : List (List (ZMod 7))) : M4 :=
  Matrix.of fun i j => (r.getD i.val []).getD j.val 0

@[expose] def A8Claim : Prop :=
  allCases.length = 516 ∧
  (∀ c ∈ allCases, bas c * basInv c = 1 ∧ basInv c * bas c = 1 ∧ psi c * psiInv c = 1 ∧
    psiInv c * psi c = 1) ∧
  (∀ c ∈ allCases, c ∉ excCases → c ∈ wordData.map Prod.fst) ∧
  (∀ e ∈ wordData, IsTransv ((e.2.map (gens e.1)).prod)) ∧
  monData.map Prod.fst = excCases ∧ (∀ c ∈ excCases, c ∈ allCases) ∧
  ∀ e ∈ monData, ofRows e.2.1 * ofRows e.2.2 = 1 ∧
    ∀ k : Fin 6, IsMonCube (ofRows e.2.1 * gens e.1 k * ofRows e.2.2)

abbrev Arr := Array (Array (ZMod 7))

@[expose] def toMat (T : Arr) : M4 := Matrix.of fun i j => (T.getD i.val #[]).getD j.val 0

@[expose] def tab (A : M4) : Arr := Array.ofFn fun i : Fin 4 => Array.ofFn fun j : Fin 4 => A i j

theorem toMat_tab (A : M4) : toMat (tab A) = A := by
  ext i j
  simp [toMat, tab, Array.getD_eq_getD_getElem?]

@[expose] def amul (A B : Arr) : Arr := tab (toMat A * toMat B)

theorem toMat_amul (A B : Arr) : toMat (amul A B) = toMat A * toMat B := toMat_tab _

@[expose] def aprod : List Arr → Arr
  | [] => tab 1
  | a :: l => amul a (aprod l)

theorem toMat_aprod (l : List Arr) : toMat (aprod l) = (l.map toMat).prod := by
  induction l with
  | nil => exact toMat_tab 1
  | cons a l ih => simp [aprod, toMat_amul, ih]

@[expose] def gensA (c : Case) (k : Fin 6) : Arr := tab (gens c k)

theorem toMat_gensA (c : Case) (k : Fin 6) : toMat (gensA c k) = gens c k := toMat_tab _

@[expose] def A8ClaimA : Prop :=
  allCases.length = 516 ∧
  (∀ c ∈ allCases, bas c * basInv c = 1 ∧ basInv c * bas c = 1 ∧ psi c * psiInv c = 1 ∧
    psiInv c * psi c = 1) ∧
  (∀ c ∈ allCases, c ∉ excCases → c ∈ wordData.map Prod.fst) ∧
  (∀ e ∈ wordData, IsTransv (toMat (aprod (e.2.map (gensA e.1))))) ∧
  monData.map Prod.fst = excCases ∧ (∀ c ∈ excCases, c ∈ allCases) ∧
  ∀ e ∈ monData, ofRows e.2.1 * ofRows e.2.2 = 1 ∧
    ∀ k : Fin 6, IsMonCube (toMat (aprod [tab (ofRows e.2.1), gensA e.1 k, tab (ofRows e.2.2)]))

set_option synthInstance.maxSize 2048 in
instance : Decidable A8ClaimA := by unfold A8ClaimA; infer_instance

theorem a8ClaimA_iff : A8ClaimA ↔ A8Claim := by
  rw [A8Claim, A8ClaimA]
  simp only [toMat_aprod, List.map_map, Function.comp_def, toMat_gensA, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, toMat_tab, mul_assoc]

@[expose] def check (_ : Unit := ()) : Bool := decide A8ClaimA

theorem a8Claim_of_check (h : check () = true) : A8Claim :=
  a8ClaimA_iff.mp (of_decide_eq_true h)

end Certificates.A8Nbr476

end

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476

public theorem a8ka_blk_succ_zero (M : M3) (i : Fin 3) : blk M i.succ 0 = 0 := by
  simp [blk]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476

public theorem a8ka_blk_succ_succ (M : M3) (i j : Fin 3) : blk M i.succ j.succ = M i j := by
  simp [blk, Fin.pred_succ]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476

public theorem a8ka_blk_zero_zero (M : M3) : blk M 0 0 = 1 := by
  simp [blk]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476

public theorem a8ka_blk_zero_succ (M : M3) (j : Fin 3) : blk M 0 j.succ = 0 := by
  simp [blk]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_single_vecMul (A : M4) (i : Fin 4) :
    vecMul (Pi.single i 1) A = A i := by
  funext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.mem_univ]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_matrix_eq_of_rows {A B : M4}
    (h : ∀ i, vecMul (Pi.single i (1 : ZMod 7)) A =
      vecMul (Pi.single i (1 : ZMod 7)) B) : A = B := by
  ext i j
  have hh := congrFun (h i) j
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ] using hh

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_pow_mul {g P S : M4} (hrel : g * P = P * S) (n : ℕ) :
    g ^ n * P = P * S ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc g ^ (n + 1) * P = (g ^ n * g) * P := by rw [pow_succ]
        _ = g ^ n * (g * P) := by simp only [mul_assoc]
        _ = g ^ n * (P * S) := by rw [hrel]
        _ = (g ^ n * P) * S := by simp only [mul_assoc]
        _ = (P * S ^ n) * S := by rw [ih]
        _ = P * S ^ (n + 1) := by rw [mul_assoc, pow_succ]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_mul_comm_of_mul_eq_one {A B : M4} (h : A * B = 1) : B * A = 1 := by
  have hdet : Invertible A.det := Matrix.detInvertibleOfRightInverse (A := A) (B := B) h
  let : Invertible A := Matrix.invertibleOfDetInvertible (A := A)
  rw [← Matrix.inv_eq_right_inv h, Matrix.inv_mul_of_invertible]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_sq_eq_one {g P Q S : M4} (hPQ : P * Q = 1) (hrel : g * P = P * S)
    (hS : S * S = 1) : g * g = 1 := by
  calc g * g = (g * g) * (P * Q) := by rw [hPQ, mul_one]
    _ = ((g * g) * P) * Q := by simp only [mul_assoc]
    _ = (g * (g * P)) * Q := by simp only [mul_assoc]
    _ = (g * (P * S)) * Q := by rw [hrel]
    _ = ((g * P) * S) * Q := by simp only [mul_assoc]
    _ = ((P * S) * S) * Q := by rw [hrel]
    _ = (P * (S * S)) * Q := by simp only [mul_assoc]
    _ = (P * 1) * Q := by rw [hS]
    _ = 1 := by rw [mul_one, hPQ]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_old_of_new {G : Type} [Group G] {Bs : Subgroup G}
    {ι ιK : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)} {T T' : M4}
    (hTT' : T * T' = 1) (hι : ∀ b, ι b = vecMul (ιK b) T) (b : Additive ↥Bs) :
    ιK b = vecMul (ι b) T' := by
  rw [hι b, Matrix.vecMul_vecMul, hTT', Matrix.vecMul_one]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_det_ne_zero_of_mul_eq_one {A B : M4} (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact (by decide : (0 : ZMod 7) ≠ 1) hd

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open Matrix

public lemma a8g_fix_of_aut {G : Type} [Group G] {Bs : Subgroup G}
    {ιK : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)}
    {ψ : MulAut ↥Bs} {g : M4} {xb : ↥Bs}
    (hg : ∀ b : ↥Bs, ιK (Additive.ofMul (ψ b)) = vecMul (ιK (Additive.ofMul b)) g)
    (hfix : ψ xb = xb) : vecMul (ιK (Additive.ofMul xb)) g = ιK (Additive.ofMul xb) := by
  rw [← hg xb, hfix]

end CFSG.StandardType.A8Coord

namespace CFSG.KC.A8N476
open Certificates.A8Nbr476

public theorem mem_vals (x : ZMod 7) : x ∈ vals := by
  revert x
  decide

end CFSG.KC.A8N476

namespace CFSG.StandardType.A8Coord
open CFSG.StandardType
open Matrix
open Certificates.A8Nbr476

public theorem a8ka_vecMul_blk_zero (v : Fin 4 → ZMod 7) (M : M3) :
    vecMul v (blk M) 0 = v 0 := by
  change (∑ j : Fin 4, v j * blk M j 0) = v 0
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [a8ka_blk_zero_zero, a8ka_blk_succ_zero]
  ring

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open CFSG.StandardType
open Matrix
open Certificates.A8Nbr476

public theorem a8ka_vecMul_blk_succ (v : Fin 4 → ZMod 7) (M : M3) (i : Fin 3) :
    vecMul v (blk M) i.succ = vecMul (fun j => v j.succ) M i := by
  change (∑ j : Fin 4, v j * blk M j i.succ) = (∑ j : Fin 3, v j.succ * M j i)
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  simp only [a8ka_blk_zero_succ, a8ka_blk_succ_succ]
  ring

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open CFSG.StandardType
open Matrix

public lemma a8g_pow_three_eq_one {g h P Q S T : M4} (hPQ : P * Q = 1)
    (hrelg : g * P = P * S) (hrelh : h * P = P * T) (hST : (S * T) ^ 3 = 1) :
    (g * h) ^ 3 = 1 := by
  have hrel : (g * h) * P = P * (S * T) := by
    rw [mul_assoc, hrelh, ← mul_assoc, hrelg, mul_assoc]
  have hp := a8g_pow_mul hrel 3
  rw [hST, mul_one] at hp
  have hcancel : ((g * h) ^ 3 * P) * Q = (g * h) ^ 3 := by
    rw [mul_assoc, hPQ, mul_one]
  rw [← hcancel, hp, hPQ]

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open CFSG.StandardType
open Matrix

public lemma a8g_ne_one {g h P Q S T : M4} (hPQ : P * Q = 1)
    (hrelg : g * P = P * S) (hrelh : h * P = P * T) (hST : S * T ≠ 1) :
    g * h ≠ 1 := by
  have hQP : Q * P = 1 := a8g_mul_comm_of_mul_eq_one hPQ
  intro hgh
  have hrel : (g * h) * P = P * (S * T) := by
    rw [mul_assoc, hrelh, ← mul_assoc, hrelg, mul_assoc]
  have hP : P = P * (S * T) := by
    rw [← hrel, hgh, one_mul]
  have hT : S * T = 1 := by
    calc S * T = 1 * (S * T) := by rw [one_mul]
      _ = (Q * P) * (S * T) := by rw [hQP]
      _ = Q * (P * (S * T)) := by rw [mul_assoc]
      _ = Q * P := by rw [← hP]
      _ = 1 := hQP
  exact hST hT

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType.A8Coord
open Certificates.A8Nbr476
open CFSG.StandardType
open Matrix

public lemma a8g_rel_of_aut {G : Type} [Group G] {Bs : Subgroup G}
    {ιK ιL : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)} {P : M4}
    (hP : ∀ b, ιL b = vecMul (ιK b) P)
    {ψ : MulAut ↥Bs} {g : M4}
    (hg : ∀ b : ↥Bs, ιK (Additive.ofMul (ψ b)) = vecMul (ιK (Additive.ofMul b)) g)
    {S : M4} (hS : ∀ b : ↥Bs, ιL (Additive.ofMul (ψ b)) = vecMul (ιL (Additive.ofMul b)) S) :
    g * P = P * S := by
  apply a8g_matrix_eq_of_rows
  intro j
  let b : Additive ↥Bs := ιK.symm (Pi.single j 1)
  have hb : ιK b = Pi.single j 1 := AddEquiv.apply_symm_apply ιK _
  have hL : vecMul (Pi.single j 1) (g * P) = ιL (Additive.ofMul (ψ (Additive.toMul b))) := by
    rw [← Matrix.vecMul_vecMul, ← hb]
    change vecMul (vecMul (ιK (Additive.ofMul (Additive.toMul b))) g) P = _
    rw [← hg (Additive.toMul b), ← hP (Additive.ofMul (ψ (Additive.toMul b)))]
  have hR : vecMul (Pi.single j 1) (P * S) = ιL (Additive.ofMul (ψ (Additive.toMul b))) := by
    rw [← Matrix.vecMul_vecMul, ← hb]
    change vecMul (vecMul (ιK b) P) S = _
    rw [← hP b]
    exact (hS (Additive.toMul b)).symm
  rw [hL, hR]

end CFSG.StandardType.A8Coord
