
module

public import CFSG.Quasithin.Background.HMathieuSyl23
public meta import CFSG.Quasithin.Background.HMathieuSyl23
public import CFSG.Quasithin.Background.HMathieuSyl23Inputs
public import CFSG.Quasithin.Background.HMathieuPT24
public import CFSG.Quasithin.Background.HMathieuPred
public import Certificates.Certificate7072

public section

namespace CFSG.Quasithin.H.Mathieu

theorem greedy23 :
    ∀ k ∈ [1, 2, 3, 4, 5], forallGreedy T23s2.invols (pred23 k) k [] = true :=
  fun k hk => (forallGreedyP_eq pos23s2_eq (pred23 k) k []).symm.trans (Certificates.certificate7072 k hk)

end CFSG.Quasithin.H.Mathieu
