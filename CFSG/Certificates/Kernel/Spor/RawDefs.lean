module

public import Certificates.Data.Kernel.Spor.Raw
public import Certificates.Data.CFSGNative.Co3Schreier.Basic

public section

namespace CFSG.KS.Raw

open CFSG.KC.Enum CFSG.KS CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

@[expose] noncomputable def unpack (n w P : Nat) : Array Nat :=
  Array.ofFn (n := n) fun i => pg w (mask w) P i.val

@[expose] noncomputable def stepsAt (_n w : Nat) (PS : Nat → Nat) (kS BP i : Nat) : Nat :=
  stepTab kS (fixMaskK w (mask w) PS kS BP i)

@[expose] def Binds (n w : Nat) (PS : Nat → Nat) (kS nb BP : Nat) (S : Array (Array Nat))
    (base : Array Nat) : Prop :=
  0 < n ∧ n + 1 < 2 ^ w ∧ n < 65536 ∧ S.size = kS ∧ (∀ j < kS, S[j]! = unpack n w (PS j)) ∧
    base.size = nb ∧ ∀ t < nb, base[t]! = pg w (mask w) BP t

@[expose] def LevelsOK (n w : Nat) (PS PSI LR TR TRI : Nat → Nat) (kS nb BP : Nat) : Prop :=
  ∀ i < nb, levelK n w (mask w) (n * w) (mask (n * w)) (pidn n w) PS PSI TR TRI kS
    (pg w (mask w) BP i) (stepsAt n w PS kS BP i) (LR i) = true

theorem forall_lt_succ {P : Nat → Prop} {k : Nat} (h : ∀ s < k, P s) (hk : P k) :
    ∀ s < k + 1, P s := by
  intro s hs
  rcases Nat.lt_or_ge s k with h1 | h1
  · exact h s h1
  · have : s = k := by omega
    subst this
    exact hk

theorem forall_lt_zero {P : Nat → Prop} : ∀ s < 0, P s := fun s hs => absurd hs (Nat.not_lt_zero s)

end CFSG.KS.Raw

end

namespace CFSG.KC.G23F48
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem _root_.CFSG.KS.SporSch.unpack_getT {n w P i : Nat} (hi : i < n) : (unpack n w P)[i]! = pg w (mask w) P i := by
  rw [getElem!_pos (unpack n w P) i (by simp [unpack, hi])]
  simp [unpack]

end CFSG.KC.G23F48

namespace CFSG.KS.OrbTree
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem _root_.CFSG.KS.SporSch.RuOrbKS.unpack_sizeR (n w P : Nat) : (unpack n w P).size = n := by
  simp [unpack]

end CFSG.KS.OrbTree

namespace CFSG.KS.MaxD2
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
variable {n : Nat} {w : Nat}

public theorem size_u (p : Nat) : (unpack n w p).size = n := by simp [unpack]

end CFSG.KS.MaxD2

namespace CertificateChecks.KernelLC.Q47
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000
set_option Elab.async false

public theorem unpack_get47 {P p : Nat} (hp : p < 64) : (unpack 64 7 P)[p]! = pg 7 (mask 7) P p := by
  unfold unpack
  rw [getElem!_pos _ p (by rw [Array.size_ofFn]; exact hp), Array.getElem_ofFn]

end CertificateChecks.KernelLC.Q47

namespace CertificateChecks.KernelSpor.Fo22C
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem _root_.CertificateChecks.KernelSpor.Fi24C.ofFn1_get {n w kS : Nat} {PS : Nat → Nat} {j : Nat} (hj : j < kS) :
    (Array.ofFn (n := kS) fun j => unpack n w (PS j.val))[j]! = unpack n w (PS j) := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]

end CertificateChecks.KernelSpor.Fo22C

namespace CertificateChecks.KernelSporSch.TitsGraph
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem _root_.CertificateChecks.Batch27586.unpack_size' (P : Nat) : (unpack 1755 11 P).size = 1755 := by
  simp [unpack]

end CertificateChecks.KernelSporSch.TitsGraph

namespace CFSG.KS.Join

public theorem hexTable_get {d m off : Nat} {s : String} {i : Nat} (hi : i < m) :
    (CFSG.Monster.B.Co2.Native.hexTable d m off s)[i]! =
      CFSG.Monster.B.Co2.Native.hexAt s.toUTF8 (d * (off + i)) d := by
  have hs : i < (CFSG.Monster.B.Co2.Native.hexTable d m off s).size := by
    simp [CFSG.Monster.B.Co2.Native.hexTable, hi]
  rw [getElem!_pos _ i hs]
  simp [CFSG.Monster.B.Co2.Native.hexTable]

end CFSG.KS.Join

namespace CertificateChecks.KernelSpor.Fi22CtiA
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem unpack_size {n w P : Nat} : (unpack n w P).size = n := by
  simp [unpack]

end CertificateChecks.KernelSpor.Fi22CtiA

namespace CertificateChecks.KernelSpor.Q3AG
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

public theorem unpack_getElem {n w X t : Nat} (h : t < (unpack n w X).size) :
    (unpack n w X)[t] = pg w (mask w) X t := by
  simp only [unpack, Array.getElem_ofFn]

end CertificateChecks.KernelSpor.Q3AG

namespace CertificateChecks.KernelSpor.S2307
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem upk_get {P x : Nat} (hx : x < 1782) : (unpack 1782 11 P)[x]! = pg 11 (mask 11) P x :=
  SporSch.unpack_getT hx

end CertificateChecks.KernelSpor.S2307
