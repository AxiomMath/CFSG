module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.LieType.Simplicity.Classical
public import CFSG.LieType.Simplicity.Suzuki
public import CFSG.Walter.J1Props.Facts
public import CFSG.Walter.Models

public section

namespace CFSG.QuasithinUnique.Vol2Native.L122A

open CFSG.Quasithin

theorem isSimpleGroup_of_a38Types
    {X : Type} [Group X] (hX : A38Types X) : IsSimpleGroup X := by
  rcases hX with ⟨n, hn⟩ | ⟨n, hn⟩ | hJ | ⟨p, hp, hp3, hn⟩
  · exact (CFSG.LieType.Simplicity.fam_PSL_simplicity X 2 2 n hn).2
  · exact (CFSG.LieType.Simplicity.fam_2b2_simplicity X 2 n hn).2
  · obtain ⟨e⟩ := hJ
    have := CFSG.Walter.J1Props.isSimpleGroup_walterJ1
    exact (e.trans CFSG.Walter.walterJ1EquivNative.symm).isSimpleGroup
  · exact (CFSG.LieType.Simplicity.fam_PSL_simplicity X 2 p 1 hn).2

end CFSG.QuasithinUnique.Vol2Native.L122A

end

namespace CFSG.Quasithin.H13.G2Blk

public theorem isSimple_of_isPSU
    {Q : Type} [Group Q] (h : IsPSU 3 3 1 Q) :
    IsSimpleGroup Q :=
  (CFSG.ClassicalGroups.Unitary.fam_PSU_simplicity _ _ _ _ h).2

end CFSG.Quasithin.H13.G2Blk

namespace CFSG.Quasithin.H13.InspA312
open CFSG.Quasithin
variable {X : Type} [Group X] {n : ℕ} {p : ℕ} {e : ℕ}

public theorem isSimpleGroup_of_isPSL (h : IsPSL n p e X) : IsSimpleGroup X :=
  (CFSG.LieType.Simplicity.fam_PSL_simplicity X n p e h).2

end CFSG.Quasithin.H13.InspA312
