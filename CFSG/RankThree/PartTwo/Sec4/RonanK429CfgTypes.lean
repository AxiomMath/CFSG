module

public import CFSG.RankThree.PartTwo.Sec4.RonanK429Cfg
public import CFSG.RankThree.PartTwo.Sec13.Item13Models
public import CFSG.Sporadic.Mathieu.M12
public import CFSG.Sporadic.Mathieu.M22
public import CFSG.Sporadic.J2
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.Sec4.RonanK429

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.RankThreeEven (projSL projSU)

theorem center_eq_bot_of_isoLThreePi {X : Type} [Group X] [Finite X] [Group.IsPerfect X]
    [Nontrivial X] {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (h : IsoLThreePi X p e) : Subgroup.center X = ⊥ := by
  rcases h with ⟨hq, ⟨φ⟩⟩ | ⟨hq, ⟨φ⟩⟩
  · exact GorensteinWalter.center_eq_bot_of_mulEquiv φ (Sec13.isPerfect_center_projSL p e he hq).2
  · by_cases hq2 : 2 < p ^ e
    · exact GorensteinWalter.center_eq_bot_of_mulEquiv φ (Sec13.isPerfect_center_projSU p e he hq hq2).2
    · exfalso
      have h2 : p ^ e = 2 := by omega
      obtain ⟨rfl, rfl⟩ := (Nat.prime_two.pow_eq_iff).mp h2
      have hs := Sec13.isSolvable_projSU_two
      have hsolv : Group.IsSolvable X :=
        Group.isSolvable_of_surjective (f := φ.symm.toMonoidHom) φ.symm.surjective
      exact Group.IsPerfect.not_isSolvable X hsolv

theorem center_eq_bot_of_isType429
    {X : Type} [Group X] [Finite X] [Group.IsPerfect X]
    [Nontrivial X] (h : IsType429 X) : Subgroup.center X = ⊥ := by
  rcases h with ⟨p, e, hp, he, h⟩ | h | h | h | h
  · exact center_eq_bot_of_isoLThreePi he h
  · obtain ⟨φ⟩ := h
    exact GorensteinWalter.center_eq_bot_of_mulEquiv φ Sec13.isPerfect_center_alt7.2
  · obtain ⟨φ⟩ := h
    have : IsSimpleGroup Blueprint.NativeSporadic.M12 :=
      CFSG.Sporadic.Mathieu.fam_m12_simplicity.2.2
    have : IsSimpleGroup X := φ.isSimpleGroup
    exact center_eq_bot_of_isSimpleGroup_of_isPerfect
  · obtain ⟨φ⟩ := h
    have : IsSimpleGroup Blueprint.NativeSporadic.M22 :=
      CFSG.Sporadic.Mathieu.fam_m22_simplicity.2.2
    have : IsSimpleGroup X := φ.isSimpleGroup
    exact center_eq_bot_of_isSimpleGroup_of_isPerfect
  · obtain ⟨φ⟩ := h
    have : IsSimpleGroup Blueprint.NativeSporadic.J2 := CFSG.Sporadic.J2.isSimpleGroup_J2
    have : IsSimpleGroup X := φ.isSimpleGroup
    exact center_eq_bot_of_isSimpleGroup_of_isPerfect

end CFSG.RankThree.PartTwo.Sec4.RonanK429
