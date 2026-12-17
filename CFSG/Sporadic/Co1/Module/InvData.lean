
module


public import CFSG.Sporadic.Co1.Module.InvGroup
public import CFSG.Sporadic.Co1.Module.InvDataInputs
public import Certificates.Certificate10070
public import CFSG.Sporadic.Co1.Module.InvFamInputs
public meta import CFSG.Sporadic.Co1.Module.FormsBase1
public meta import CFSG.Sporadic.Co1.Module.OrbitsBase
public meta import Certificates.Data.CFSGNative.Co1.Involutions

public section

set_option Elab.async false

namespace CFSG.Sporadic.Co1.Module

open CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.Co1.InvNative

theorem conj_ok : ∃ W : InvFamW, InvFamOK W :=
  Certificates.certificate10070.2.2.2.2.2.2.1

end CFSG.Sporadic.Co1.Module
