module

public import Certificates.Kernel.B45.C260394Y
public import CFSG.Certificates.Kernel.Spor.PK.Perm.CompC
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CertificateChecks.KernelB45.C260394

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KC.LQT.TC CFSG.KC.B45P.RuSyl
  CertificateChecks.KernelMisc CertificateChecks.KernelSporSch.RuG CFSG.Quasithin.B45Exc.Ru

@[expose] noncomputable def wordPB (n w idn : Nat) (G GI : List Nat) (wd : List Int)
    (k : Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (Nat → Nat → Bool) → Bool) (fun k => k idn idn)
    (fun z _ ih k => ih fun A AI => letGP idn G GI z fun L LI =>
      strictB (pcompC n w (mask w) L A) fun B => strictB (pcompC n w (mask w) AI LI) fun BI =>
        k B BI) wd k

@[expose] noncomputable def ppwB (n w p e : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (pidn n w)
    (fun _ ih => strictN ih (fun q => pcompC n w (mask w) p q)) e

@[expose] noncomputable def xPB (TR : Nat → Nat) (o0 o1 c : Nat) : Nat :=
  pcompC 4060 12 (mask 12) (TR (Nat.add o0 (Nat.shiftRight c 3))) (TR (Nat.add o1 (Nat.land c 7)))

@[expose] noncomputable def cjPB (g gi x : Nat) : Nat :=
  pcompC 4060 12 (mask 12) (pcompC 4060 12 (mask 12) g x) gi

@[expose] noncomputable def yPB (TR CD : Nat → Nat) (o0 o1 : Nat) (e : Nat → Nat) (g gi : Nat) :
    Nat :=
  pcompC 4060 12 (mask 12)
    (pcompC 4060 12 (mask 12)
      (pcompC 4060 12 (mask 12) (xPB TR o0 o1 (CD (e 0))) (cjPB g gi (xPB TR o0 o1 (CD (e 1)))))
      (xPB TR o0 o1 (CD (e 2))))
    (cjPB g gi (xPB TR o0 o1 (CD (e 3))))

@[expose] noncomputable def dblCB (TR CD : Nat → Nat) (o0 o1 idn : Nat) (G GI : List Nat)
    (e : Nat → Nat) (wd : List Int) : Bool :=
  bAnd(allN 4 (fun t => Nat.blt (e t) 495),
    wordPB 4060 12 idn G GI wd fun g gi =>
      strictB (yPB TR CD o0 o1 e g gi) fun Y =>
        bAnd(Nat.beq (ppwB 4060 12 Y 29) idn,
          bIf(allN 4060 (fun p => Nat.beq (rdC 12 (mask 12) Y p) p), false, true)))

@[expose] noncomputable def itemB (q d : Nat) : Bool :=
  bIf(Nat.blt (Nat.add (Nat.mul 12 q) d) (WN 0),
    dblCB RuSqS.TR CD (roff 4060 48720 (RuSqS.LR 0)) (roff 4060 48720 (RuSqS.LR 1)) (pidn 4060 12)
      [A0, A1] [A0I, A1I] (quadC WQ (Nat.add (Nat.mul 12 q) d)) (wdOf (Nat.add (Nat.mul 12 q) d)),
    true)

@[expose] noncomputable def dblBC (q : Nat) : Bool :=
  bAnd(idK 4060 12 (mask 12), bAnd(gensTc 4060 12 [A0, A1] [A0I, A1I],
    allN 12 (fun d => itemB q d)))

theorem pcomp_fun_B : pcomp 4060 12 (mask 12) = pcompC 4060 12 (mask 12) :=
  funext fun p => funext fun q => (CFSG.KS.PK.pcompC_eq 4060 12 p q).symm

theorem pg_fun_B : pg 12 (mask 12) = rdC 12 (mask 12) :=
  funext fun p => funext fun i => (CFSG.KS.PK.rdC_eq 12 p i).symm

theorem dblB_eq_C (q : Nat) : dblB q = dblBC q := by
  unfold dblB dblBC itemB
  simp only [CFSG.KS.PF.strictB_eqP]
  unfold CFSG.KC.B45P.RuSyl.dblC dblCB CFSG.KC.LQT.TC.wordP wordPB
    CFSG.KC.B45P.RuSyl.yP yPB CFSG.KC.B45P.RuSyl.cjP cjPB CFSG.KC.B45P.RuSyl.xP xPB
    CFSG.KC.PkPow.ppw ppwB
  rw [pcomp_fun_B, pg_fun_B]

theorem allN12_of {f : Nat → Bool} (h : ∀ d < 12, f d = true) : allN 12 f = true := by
  show bAnd(allBlk 0 f 12, true) = true
  rw [CFSG.KS.Raw.allBlk_of (fun l hl => by simpa using h l hl)]

theorem gensTc_okB : gensTc 4060 12 [A0, A1] [A0I, A1I] = true := by quickRfl

theorem dblBC_of (q : Nat) (h : ∀ d < 12, itemB q d = true) : dblBC q = true := by
  unfold dblBC
  rw [CertificateChecks.KernelSporSch.RuG.idOK, gensTc_okB]
  exact allN12_of h

end CertificateChecks.KernelB45.C260394

end
