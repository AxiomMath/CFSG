module

public import Certificates.Certificate17037

public section

namespace CFSG.QuasithinUnique.A5

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.QuasithinUnique.DoubleA3
  CFSG.QuasithinUnique.A5.Delta5 CFSG.QuasithinUnique.A5.Action CFSG.QuasithinUnique.A5.Split
  Equiv

theorem pmul : ∀ x y : Perm (Fin 4), rmul (ptab x) (ptab y) = ptab (x * y) :=
  Certificates.certificate17037.2.2.2.1

theorem dtab_fix : ∀ d : DihedralGroup 4, pact (dtab d).2 g1 = g1 ∧ isEven (dtab d).1 :=
  Certificates.certificate17037.2.2.2.2.2.2.1

theorem ptab_fix : ∀ s : Perm (Fin 4), pact (ptab s).2 g1 = g1 ∧ isEven (ptab s).1 :=
  Certificates.certificate17037.2.2.2.2.2.2.2.1

end CFSG.QuasithinUnique.A5
