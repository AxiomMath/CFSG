module

public import CFSG.Certificates.Kernel.SporSch.LyMatLemmas
public import CFSG.Sporadic.Schreier.LyCheckSylow
import CFSG.Certificates.Kernel.SporSch.LyRunB
import CFSG.Certificates.Kernel.SporSch.LyTxtLemmas
import CFSG.Certificates.Kernel.Spor.PackFld

public section

namespace CFSG.KS.SporSch.LyM

open CFSG.KC.Ord CFSG.Sporadic.He.Native CFSG.Sporadic.LySchreier.Native

theorem wordFromM_eq {w S T L H CM RM ONE LV HV X : Nat} {G GI : Nat → Nat}
    {g gi : Nat → Array (Array Nat)}
    (hc : constsOK 5 w S 111 T L H CM RM ONE LV HV = true)
    (hg : ∀ i, g i = unpackL 111 w S (G i) ∧ validM 5 (111 * S) L H (G i) = true)
    (hgi : ∀ i, gi i = unpackL 111 w S (GI i) ∧ validM 5 (111 * S) L H (GI i) = true)
    (hX : validM 5 (111 * S) L H X = true) (ws : List Int) :
    wordFromM g gi (unpackL 111 w S X) ws =
        unpackL 111 w S (wordR 5 w S 111 T L H CM RM G GI X ws) ∧
      validM 5 (111 * S) L H (wordR 5 w S 111 T L H CM RM G GI X ws) = true :=
  wordFromM_eqL hc hg hgi ws X hX

theorem parseK_sound {cs : List Char} {L : List Int} (h : parseK cs L = true) :
    parseInts (String.ofList cs) = L := by
  rw [CFSG.KS.SporSch.LyTxt.parseInts_ofList]
  exact CFSG.KS.SporSch.LyTxt.parseK_pI h

theorem wordR_append {p w S d T L H CM RM : Nat} {G GI : Nat → Nat} (a b : List Int) (X : Nat) :
    wordR p w S d T L H CM RM G GI X (a ++ b) =
      wordR p w S d T L H CM RM G GI (wordR p w S d T L H CM RM G GI X a) b := by
  induction a generalizing X with
  | nil => rfl
  | cons l a ih =>
    have e1 : ∀ (Y : Nat) (zs : List Int), wordR p w S d T L H CM RM G GI Y (l :: zs) =
        wordR p w S d T L H CM RM G GI (mulR p w S d T L H CM RM Y (letterR G GI l)) zs :=
      fun Y zs => QMdlK.strictN_q (mulR p w S d T L H CM RM Y (letterR G GI l))
        (fun X => wordR p w S d T L H CM RM G GI X zs)
    rw [List.cons_append, e1, e1]
    exact ih _

end CFSG.KS.SporSch.LyM

end
