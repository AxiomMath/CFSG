module

public import CFSG.ClassicalInvolution.Q3.Q3T7Q22Psu
import CFSG.ClassicalInvolution.Q3.Q3PsuSup3
import CFSG.ClassicalInvolution.Q3.Q3T7Q22PsuPair

namespace CFSG.ClassicalInvolution.Q3.Q3T7

public theorem psuLayerApi3_proved : Q3T8.Asc77.C22G.PsuLayerApi3 where
  pair := Q3T8.Asc77.C22G.psuLayer_pair3
  sup := by
    intro X _ Φ P K J J' RK RJ RJ' hRJ' hKR hJR hJ'R h1 h2 hc
    exact Q3PsuSup.psuLayer_sup3 P hRJ' hKR hJR hJ'R h1 h2 hc

end CFSG.ClassicalInvolution.Q3.Q3T7
