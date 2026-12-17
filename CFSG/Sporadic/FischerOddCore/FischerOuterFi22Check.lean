module

public import CFSG.Sporadic.FischerOddCore.FischerOuterFi22Data
public import CFSG.Sporadic.FischerOddCore.Fi22Cent
public meta import CFSG.Sporadic.FischerOddCore.FischerOuterFi22Data
public meta import CFSG.Sporadic.FischerOddCore.Fi22Cent
public import CFSG.Sporadic.FischerOddCore.FischerOuterFi22CheckInputs
import Certificates.Kernel.Sporadic.Fi22.C2079

public section

namespace CFSG.Sporadic.FischerOddCore

open CFSG.Monster.B.Co2.Native CFSG.Certificates.Native

theorem fo22N3Chain_ok :
    fo22ChainOK 3510 fo22N3Strong #[9, 0, 1, 2] fo22N3Words 2 7 174182400 = true :=
  CertificateChecks.KernelSpor.Fo22C.facts2079.1

theorem fo22P3Chain_ok :
    fo22ChainOK 1575 fo22P3Strong #[0, 1, 2, 4, 3] fo22P3Words 2 11 174182400 = true :=
  CertificateChecks.KernelSpor.Fo22C.facts2079.2.1

theorem fo22N4Chain_ok :
    fo22ChainOK 3510 fo22N4Strong #[0, 1, 2] fo22N4Words 2 7 1451520 = true :=
  CertificateChecks.KernelSpor.Fo22C.facts2079.2.2.1

theorem fo22P4Chain_ok :
    fo22ChainOK 63 fo22P4Strong #[0, 1, 2, 4, 3, 5] fo22P4Words 2 11 1451520 = true :=
  CertificateChecks.KernelSpor.Fo22C.facts2079.2.2.2.1

theorem fo22P2Chain_ok :
    fo22ChainOK 27 fo22P2Strong #[0, 1, 2, 3, 5, 7] fo22P2Words 3 11 51840 = true :=
  CertificateChecks.KernelSpor.Fo22C.facts2079.2.2.2.2.1

end CFSG.Sporadic.FischerOddCore
