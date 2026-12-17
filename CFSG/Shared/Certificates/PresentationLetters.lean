module

public import CFSG.Certificates.PresentationLetters
public import CFSG.Sporadic.Bridge.M11Data

namespace CertificateChecks.Batch110
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG.Certificates.CosetEnumeration

public theorem facts_0 : factsOK 25648 5 fx fc fy kind wi fs ft fo refs pl (invLetter 2) words [] 0 4000 = true := by
  decide +kernel

end CertificateChecks.Batch110

namespace CertificateChecks.Batch110
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG
open CFSG.Sporadic
open CFSG.Sporadic.Bridge
open CFSG.Sporadic.Bridge.M11Data
open CFSG.Certificates.CosetEnumeration

public theorem cover_0 : coverOK 25648 4 56014 fx fc fy (invLetter 2) ffi live 0 20000 = true := by
  decide +kernel

end CertificateChecks.Batch110
