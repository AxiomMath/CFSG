module

import Certificates.Kernel.Misc.G24Facts
public import CFSG.LieType.Multipliers.G24Data

public section

namespace CFSG.LieType.Multipliers.G24

theorem inv_check : invCheck = true :=
  KD.Misc.G24.facts44.1

theorem rel_check : relCheck = true :=
  KD.Misc.G24.facts44.2.1

theorem comm_check : commCheck = true :=
  KD.Misc.G24.facts44.2.2.1

theorem root_check : rootCheck = true :=
  KD.Misc.G24.facts44.2.2.2.1

theorem unit_check : unitCheck = true :=
  KD.Misc.G24.facts45.1

theorem cover_check : coverCheck = true :=
  KD.Misc.G24.facts45.2.1

theorem ker_check : kerCheck = true :=
  KD.Misc.G24.facts45.2.2

end CFSG.LieType.Multipliers.G24
