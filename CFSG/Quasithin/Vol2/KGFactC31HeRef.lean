
module


public import Certificates.Certificate7223

public section

namespace CFSG.Quasithin.KGC31.He

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native CFSG.Sporadic.Schreier.PairNative
  CFSG.Quasithin.KGC31 CFSG.Quasithin.KGC31.Native CFSG.Sporadic.HeldB _root_.Certificates

theorem c_letters :
    (eW ++ qW ++ lsGenW ++ njW).all (lettersOK 2) = true := by
  refine List.all_eq_true.2 fun w hw => List.all_eq_true.2 fun l hl => ?_
  obtain ⟨h0, h2⟩ := Certificates.certificate7223.1.1 w hw l hl
  simpa [h0] using h2

theorem c_centE {x : Equiv.Perm (Fin 8330)} (hx : x ∈ heAutGroup)
    (hc : ∀ i : Fin 4, x * elt (eW.getD i []) = elt (eW.getD i []) * x) : x ∈ heE :=
  Certificates.certificate7223.2.2.1.1 x hx hc

theorem c_centQ {x : Equiv.Perm (Fin 8330)} (hx : x ∈ heAutGroup)
    (hc : ∀ i : Fin 3, x * elt (qW.getD i []) = elt (qW.getD i []) * x) : x ∈ heQ :=
  Certificates.certificate7223.2.2.1.2 x hx hc

end CFSG.Quasithin.KGC31.He

end
