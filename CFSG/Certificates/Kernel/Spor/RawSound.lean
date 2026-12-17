module

public import CFSG.Certificates.Kernel.Spor.RawDefs
public import Certificates.Data.Kernel.Spor.Prim
import CFSG.Certificates.Kernel.Spor.RawSiftK
public import Certificates.Data.CFSGNative.Co3Schreier.Basic

public section

namespace CFSG.KS.Raw

open CFSG.KC.Enum CFSG.KS CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

theorem rawChainK_sound {n w kS kO nb BP NS CH chunks : Nat} {PS PSI LR TR TRI : Nat → Nat}
    {S : Array (Array Nat)} {base : Array Nat} {D : List (List Int)}
    (hb : Binds n w PS kS nb BP S base)
    (hh : headK n w (mask w) (n * w) (pidn n w) PS PSI kS kO D nb BP = true)
    (hl : LevelsOK n w PS PSI LR TR TRI kS nb BP)
    (hNS : n ≤ NS * CH)
    (hs : ∀ i < nb, ∀ s < NS, schK n w (mask w) (n * w) (pidn n w) PS PSI LR TR TRI kS BP nb i
      (stepsAt n w PS kS BP i) (s * CH) CH = true) :
    rawChainOK n (S.extract 0 kO) S base (CFSG.Sporadic.Schreier.Co3.Native.wordsArr kO kS D)
      chunks = true :=
  Orb.rawChainOK_of_K hb hh hl hNS hs

theorem rawOrbitSizesK_sound {n w kS nb BP : Nat} {PS PSI LR TR TRI : Nat → Nat}
    {S : Array (Array Nat)} {base : Array Nat}
    (hb : Binds n w PS kS nb BP S base)
    (hp : allN kS (fun j => permOK n w (mask w) (n * w) (PS j) (PSI j)) = true)
    (hl : LevelsOK n w PS PSI LR TR TRI kS nb BP) :
    rawOrbitSizes n S base = (List.range nb).map fun i => rcnt (LR i) :=
  Orb.rawOrbitSizes_of_K hb hp hl

theorem siftK_sound {n w kS nb BP : Nat} {PS PSI LR TR TRI : Nat → Nat}
    {S : Array (Array Nat)} {base : Array Nat} {g : Array Nat} {G : Nat}
    (hb : Binds n w PS kS nb BP S base)
    (hp : allN kS (fun j => permOK n w (mask w) (n * w) (PS j) (PSI j)) = true)
    (hl : LevelsOK n w PS PSI LR TR TRI kS nb BP)
    (hg : g = unpack n w G) (hr : allN n (fun i => Nat.blt (pg w (mask w) G i) n) = true)
    (h : siftK n w (mask w) (n * w) (pidn n w) LR TRI BP nb 0 G = true) :
    siftA n (rawLevels n S base) base 0 g = true :=
  Orb.siftA_of_K hb hp hl hg hr h

theorem range_of_canonK {n w G : Nat} (h : CFSG.KS.Prim.canonK n w (mask w) (n * w) G = true) :
    allN n (fun i => Nat.blt (pg w (mask w) G i) n) = true := by
  unfold CFSG.KS.Prim.canonK at h
  obtain ⟨-, h2⟩ := (bAnd_iff _ _).1 h
  exact ((bAnd_iff _ _).1 h2).2

theorem range_of_permOK {n w G q : Nat} (h : permOK n w (mask w) (n * w) G q = true) :
    allN n (fun i => Nat.blt (pg w (mask w) G i) n) = true := by
  unfold permOK at h
  obtain ⟨-, h2⟩ := (bAnd_iff _ _).1 h
  obtain ⟨-, h3⟩ := (bAnd_iff _ _).1 h2
  refine allN_of_forall fun i hi => ?_
  have h4 := allN_spec h3 i hi
  rw [strictB_eq] at h4
  exact ((bAnd_iff _ _).1 h4).1

end CFSG.KS.Raw

end

namespace CFSG.KS.PEnum
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim

public theorem _root_.CFSG.KC.L34KSnd.unpack_inj' {n w p q : Nat} (hp : canonK n w (mask w) (n * w) p = true)
    (hq : canonK n w (mask w) (n * w) q = true) (h : unpack n w p = unpack n w q) : p = q := by
  obtain ⟨-, hw, hp1, -⟩ := CFSG.KS.PF.canon_facts hp
  obtain ⟨-, -, hq1, -⟩ := CFSG.KS.PF.canon_facts hq
  refine CFSG.KS.PF.eq_of_fields (CFSG.KS.PF.w_pos hw) hp1 hq1 fun i hi => ?_
  rw [← SporSch.unpack_getT hi, ← SporSch.unpack_getT hi, h]

end CFSG.KS.PEnum

namespace CFSG.KS.Raw.Orb
open CFSG.KC.Enum
open CFSG.KS
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Co2
open CFSG.Certificates.Native
open CFSG.Certificates
open CFSG.KS.Raw

public theorem rawChainOK_zero_of_K {n w kS kO nb BP : Nat} {PS PSI : Nat → Nat}
    {S : Array (Array Nat)} {base : Array Nat} {D : List (List Int)}
    (hb : Binds n w PS kS nb BP S base)
    (hh : headK n w (mask w) (n * w) (pidn n w) PS PSI kS kO D nb BP = true) :
    rawChainOK n (S.extract 0 kO) S base (CFSG.Sporadic.Schreier.Co3.Native.wordsArr kO kS D)
      0 = true := by
  obtain ⟨hk, hH⟩ := rawHeadOK_of hb hh
  have hd := hd_of_head hk hH
  have hlv : ∀ i < base.size, levelOK n base[i]! (rawSteps n S base i)
      (rawLevels n S base)[i]! = true := fun i hi => by
    rw [rawLevels_get hi]
    exact levelOK_of (levelOKT_bfs (hd.base_lt i hi) (steps_lt hd))
      (levelTrOK_bfs fun j hj => ⟨_, (step_rep hd hj).choose_spec.1⟩)
  have hsc : ∀ i < base.size, CFSG.Monster.B.Co2.Native.schreierOK n (rawLevels n S base) base i
      (rawSteps n S base i) (rawLevels n S base)[i]! 0 = true := fun i _ => rfl
  change (rawHeadOK n (S.extract 0 kO) S base
      (CFSG.Sporadic.Schreier.Co3.Native.wordsArr kO kS D) &&
    allLt base.size (fun i => levelOK n base[i]! (rawSteps n S base i)
      (rawLevels n S base)[i]!) &&
    allLt base.size (fun i => CFSG.Monster.B.Co2.Native.schreierOK n (rawLevels n S base) base i
      (rawSteps n S base i) (rawLevels n S base)[i]! 0)) = true
  rw [hH, allLt_iff.2 hlv, allLt_iff.2 hsc]
  rfl

end CFSG.KS.Raw.Orb

namespace CFSG.KC.BfsPin
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
variable {n : Nat} {w : Nat}

public theorem _root_.CFSG.KS.WordF.getElem!_unpack (P x : Nat) :
    (unpack n w P)[x]! = if x < n then pg w (mask w) P x else 0 := by
  split
  · next h => exact SporSch.unpack_getT h
  · next h =>
    rw [getElem!_neg]
    · rfl
    · simpa [unpack] using h

end CFSG.KC.BfsPin

namespace CFSG.KC.HeAutK
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Prim

public theorem beq_iff_pts {n w p q : Nat} (hp : canonK n w (mask w) (n * w) p = true)
    (hq : canonK n w (mask w) (n * w) q = true) :
    Nat.beq p q = true ↔ ∀ i < n, pg w (mask w) p i = pg w (mask w) q i := by
  rw [Nat.beq_eq]
  refine ⟨fun h i _ => by rw [h], fun h => ?_⟩
  obtain ⟨-, hw, hp0, -⟩ := CFSG.KS.PF.canon_facts hp
  obtain ⟨-, -, hq0, -⟩ := CFSG.KS.PF.canon_facts hq
  exact CFSG.KS.PF.eq_of_fields (CFSG.KS.PF.w_pos hw) hp0 hq0 h

end CFSG.KC.HeAutK

namespace CertificateChecks.KernelS63.O4238
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
set_option maxRecDepth 400000

public theorem _root_.CertificateChecks.KernelSpor.HN2092.range_of_canonG {n w P : ℕ} (h : canonK n w (mask w) (n * w) P = true) :
    ∀ i < n, pg w (mask w) P i < n := by
  intro i hi
  unfold canonK at h
  obtain ⟨-, h⟩ := (bAnd_iff _ _).1 h
  obtain ⟨-, h⟩ := (bAnd_iff _ _).1 h
  exact Nat.blt_eq.mp (allN_spec h i hi)

end CertificateChecks.KernelS63.O4238

namespace CFSG.KC.O8
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.Enum (pidn permOK pg pcomp)

public theorem perm_head {n w kS kO nb BP : ℕ} {PS PSI : ℕ → ℕ} {D : List (List Int)}
    (hh : headK n w (mask w) (n * w) (pidn n w) PS PSI kS kO D nb BP = true) :
    CFSG.KC.Enum.allN kS (fun j => permOK n w (mask w) (n * w) (PS j) (PSI j)) = true := by
  unfold headK at hh
  simp only [Orb.bAnd_eq, Bool.and_eq_true] at hh
  exact hh.2.2.2.2.1

end CFSG.KC.O8

namespace CFSG.KS.SporSch.CF67K
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Raw.Orb

public theorem sylK_exists {k : Nat} {f : Nat → Bool} (h : (!allN k fun i => !f i) = true) :
    ∃ i < k, f i = true := by
  by_contra hc
  have hall : allN k (fun i => !f i) = true := Orb.allN_iff.2 fun i hi => by
    cases hfi : f i
    · rfl
    · exact (hc ⟨i, hi, hfi⟩).elim
  rw [hall] at h
  exact absurd h (by decide)

end CFSG.KS.SporSch.CF67K

namespace CertificateChecks.KernelU6.Sec3
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.Enum
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Co2 (allLt_iff)
set_option maxRecDepth 400000

public theorem allLt_congrN {n : ℕ} {f g : ℕ → Bool} (h : ∀ p < n, f p = g p) : allLt n f = allN n g :=
  Bool.eq_iff_iff.2 (by
    rw [allLt_iff]
    exact ⟨fun h1 => allN_of_forall fun p hp => (h p hp) ▸ h1 p hp,
      fun h1 p hp => (h p hp).symm ▸ allN_spec h1 p hp⟩)

end CertificateChecks.KernelU6.Sec3

namespace CertificateChecks.KernelSpor.S2307
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
set_option maxRecDepth 400000

public theorem upk_inj {p q : Nat} (hp : canonK 1782 11 (mask 11) (1782 * 11) p = true)
    (hq : canonK 1782 11 (mask 11) (1782 * 11) q = true)
    (h : unpack 1782 11 p = unpack 1782 11 q) : p = q := by
  obtain ⟨-, hw, hp1, -⟩ := CFSG.KS.PF.canon_facts hp
  obtain ⟨-, -, hq1, -⟩ := CFSG.KS.PF.canon_facts hq
  refine CFSG.KS.PF.eq_of_fields (CFSG.KS.PF.w_pos hw) hp1 hq1 fun i hi => ?_
  rw [← SporSch.unpack_getT hi, ← SporSch.unpack_getT hi, h]

end CertificateChecks.KernelSpor.S2307

namespace CFSG.KC.SolMax
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw

end CFSG.KC.SolMax

namespace CFSG.KC.U6Sec3
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
open CFSG.KC.Enum

public theorem canonK_of_permOK {n w p q : ℕ} (hs : szOK n w = true)
    (h : permOK n w (mask w) (n * w) p q = true) : canonK n w (mask w) (n * w) p = true := by
  refine (bAnd_iff _ _).2 ⟨hs, (bAnd_iff _ _).2 ⟨?_, range_of_permOK h⟩⟩
  unfold permOK at h
  exact ((bAnd_iff _ _).1 h).1

end CFSG.KC.U6Sec3

namespace CFSG.KS.McLAS
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Prim
open CFSG.KS.PF

end CFSG.KS.McLAS

namespace CertificateChecks.KernelTitsW
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem allLt_allN (n : Nat) (f : Nat → Bool) : allLt n f = allN n f := by
  apply Bool.eq_iff_iff.mpr
  rw [CFSG.Monster.B.Co2.allLt_iff, CFSG.KS.Raw.Orb.allN_iff]

end CertificateChecks.KernelTitsW

namespace CFSG.KS.Prim
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Mathieu (icode)

public theorem _root_.CFSG.KS.SporSch.lettersK_cons' (j : Nat) (z : Int) (wd : List Int) :
    lettersK j (z :: wd) = bAnd(Nat.blt (nat_lit 0) (icode z),
      bAnd(Nat.ble (Nat.shiftRight (icode z) (nat_lit 1)) j, lettersK j wd)) :=
  Raw.strictB_eq (icode z) (fun c => bAnd(Nat.blt (nat_lit 0) c,
    bAnd(Nat.ble (Nat.shiftRight c (nat_lit 1)) j, lettersK j wd)))

end CFSG.KS.Prim

namespace CFSG.KC.L34KSnd
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Prim
variable {n : Nat} {w : Nat}

public theorem canon_lt {p i : Nat} (hp : canonK n w (mask w) (n * w) p = true) (hi : i < n) :
    pg w (mask w) p i < n :=
  (CFSG.KS.PF.canon_facts hp).2.2.2 i hi

end CFSG.KC.L34KSnd
