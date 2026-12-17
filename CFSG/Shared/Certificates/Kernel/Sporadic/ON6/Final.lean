module

public import CFSG.Sporadic.Schreier.ONCheckSmallInputs
import Certificates.Kernel.Sporadic.ON6.Final

namespace CertificateChecks.KernelSpor.ON6K

open Certificates in
open CFSG in
open CFSG.ONSchreier in
open CFSG.ONSchreier.Native in
public theorem facts2215 : smallChainOK 32 Data.T32Chain = true ∧ smallChainOK 120 Data.M120Chain = true ∧
    smallChainOK 120 Data.L120Chain = true ∧ smallChainOK 21 Data.PSL21Chain = true ∧
    smallChainOK 120 Data.PSL120Chain = true ∧
    cOrbitSizes 32 Data.T32Chain.strongGenerators Data.T32Chain.base = [32, 8, 2] ∧
    cOrbitSizes 120 Data.M120Chain.strongGenerators Data.M120Chain.base = [120, 56, 6] ∧
    cOrbitSizes 120 Data.L120Chain.strongGenerators Data.L120Chain.base = [120, 56, 3] ∧
    cOrbitSizes 21 Data.PSL21Chain.strongGenerators Data.PSL21Chain.base = [21, 20, 16, 3] ∧
    cOrbitSizes 120 Data.PSL120Chain.strongGenerators Data.PSL120Chain.base =
      [120, 21, 8] :=
  ⟨t_ok.1, m_ok.1, l_ok.1, p_ok.1, q_ok.1, t_ok.2, m_ok.2, l_ok.2, p_ok.2, q_ok.2⟩

end CertificateChecks.KernelSpor.ON6K
