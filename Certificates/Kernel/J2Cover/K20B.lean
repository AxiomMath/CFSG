
module

public import Certificates.Kernel.J2Cover.K20A
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
import CFSG.Certificates.Kernel.J2CoverSnd.Chain

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelJ2Cover

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KC.Child3 CFSG.KC.J2Cover
open CFSG.KC.Misc.ArrEnum CFSG.KC.DecText TxtExternal
open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Th.Native
open CFSG.Sporadic.Schreier.Native CFSG.ComponentClassification.J2Cover
open CFSG.ComponentClassification.J2Cover.External

noncomputable abbrev φ (X : Nat) : Table := arrTable 315 (unpack 315 9 X)

theorem ordT_of {m X : Nat} (hm : 0 < m) (c : CnN 315 9 X) :
    ordTest 315 m (φ X) = ordPK 315 9 m (prodK 315 9 [X]) := by
  unfold ordTest
  exact ordW_unpack (ws := [X]) hm fun Y hY => by rw [List.mem_singleton.1 hY]; exact c

@[expose] noncomputable def f2K (X : Nat) : Bool := ordPK 315 9 2 (prodK 315 9 [X])

@[expose] noncomputable def f3K (X : Nat) : Bool := ordPK 315 9 3 (prodK 315 9 [X])

@[expose] noncomputable def L2 : List Nat := prodList 315 9 1 FD.LR FD.TR f2K

@[expose] noncomputable def L3 : List Nat := prodList 315 9 1 FD.LR FD.TR f3K

theorem hd2 : dOrderTables 2 = L2.map φ ∧ ∀ X ∈ L2, CnN 315 9 X := by
  unfold dOrderTables
  exact Snd.prodList_sound' fD_binds fD_perm FD.hl fun X c => ordT_of (by norm_num) c

theorem hd3 : dOrderTables 3 = L3.map φ ∧ ∀ X ∈ L3, CnN 315 9 X := by
  unfold dOrderTables
  exact Snd.prodList_sound' fD_binds fD_perm FD.hl fun X c => ordT_of (by norm_num) c

@[expose] noncomputable def r7K (X Y : Nat) : Bool := ordPK 315 9 7 (prodK 315 9 [X, Y])

@[expose] noncomputable def r74K (X Y : Nat) : Bool :=
  bAnd(ordPK 315 9 7 (prodK 315 9 [X, Y]), ordPK 315 9 4 (prodK 315 9 [X, Y, X, Y, Y]))

theorem pc1K : Nat.beq (pairCntK L2 L3 r7K) 336 = true := by quickRfl

theorem pc2K : Nat.beq (pairCntK L2 L3 r74K) 336 = true := by quickRfl

theorem len2K : Nat.beq (lenL L2) 21 = true := by quickRfl

theorem fix2K : allL (fun X => Nat.beq (fixK 315 9 X) 11) L2 = true := by quickRfl

theorem lenL_eq : ∀ L : List Nat, lenL L = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (lenL_eq L)

theorem canon2 {X Y : Nat} (cX : CnN 315 9 X) (cY : CnN 315 9 Y) : ∀ Z ∈ [X, Y], CnN 315 9 Z := by
  intro Z hZ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
  rcases hZ with rfl | rfl <;> assumption

theorem pairT_of {X Y : Nat} (cX : CnN 315 9 X) (cY : CnN 315 9 Y) :
    pairTest 315 7 4 2 3 (φ X) (φ Y) = r74K X Y := by
  have hc : ∀ Z ∈ [X, Y, X, Y, Y], CnN 315 9 Z := by
    intro Z hZ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
    rcases hZ with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h1 := ordW_unpack (n := 315) (w := 9) (m := 7) (ws := [X, Y]) (by norm_num) (canon2 cX cY)
  have h2 := ordW_unpack (n := 315) (w := 9) (m := 4) (ws := [X, Y, X, Y, Y]) (by norm_num) hc
  unfold pairTest r74K
  rw [← h1, ← h2]
  rfl

@[expose] noncomputable def cmK (E : Nat) : Bool :=
  bAnd(Nat.beq (pcomp 315 9 (mask 9) E (FD.S 0)) (pcomp 315 9 (mask 9) (FD.S 0) E),
    Nat.beq (pcomp 315 9 (mask 9) E (FD.S 1)) (pcomp 315 9 (mask 9) (FD.S 1) E))

theorem cntCK : Nat.beq (prodCnt 315 9 2 FC.LR FC.TR cmK) 1 = true := by quickRfl

end CertificateChecks.KernelJ2Cover

end
