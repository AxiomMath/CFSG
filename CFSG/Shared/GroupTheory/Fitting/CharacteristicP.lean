module

public import CFSG.Foundations.Basic
public import CFSG.Open.LocalVocabulary
import CFSG.GroupTheory.Fitting.CharacteristicP
import CFSG.GroupTheory.LocalCores.Components
import CFSG.LieType.BorelTits.Basic

namespace CFSG.Quasithin.RonanE43
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem generalizedFitting_eq_top_of_simple (hs : IsSimpleGroup X)
    (hnab : ∃ a b : X, a * b ≠ b * a) : CFSG.generalizedFitting X = ⊤ := by
  have := hs
  have hn : (CFSG.generalizedFitting X).Normal :=
    (CFSG.LocalCores.generalized_fitting_characteristic (G := X)).2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.generalizedFitting X) with h | h
  · exfalso
    have hle := CFSG.centralizer_generalizedFitting_le X
    rw [h] at hle
    obtain ⟨a, b, hab⟩ := hnab
    have hall : ∀ y : X, y = 1 := fun y => by
      have hy : y ∈ Subgroup.centralizer ((⊥ : Subgroup X) : Set X) := by
        rw [Subgroup.mem_centralizer_iff]
        intro g hg
        rw [SetLike.mem_coe, Subgroup.mem_bot] at hg
        rw [hg]
        simp
      exact Subgroup.mem_bot.mp (hle hy)
    exact hab (by rw [hall a, hall b])
  · exact h

end CFSG.Quasithin.RonanE43

namespace CFSG.RankThree.PartTwo.Sec20
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem generalizedFitting_eq_of_pCoreOf_le (hchar : CFSG.Assembly.IsCharTwoType G)
    {M X : Subgroup G} (hM : CFSG.Assembly.IsTwoLocal M) (hXM : X ≤ M)
    (hOX : CFSG.Open.pCoreOf 2 M ≤ X) :
    CFSG.generalizedFitting X = CFSG.pCore 2 X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← CFSG.isCharacteristicP_iff_generalizedFitting_eq_pCore]
  have h1 : CFSG.Open.pCoreOf 2 M ≤ CFSG.Open.pCoreOf 2 X :=
    CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hOX
      (hXM.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 M))
      (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 M)
  intro x hx
  have hxG : (x : G) ∈ Subgroup.centralizer (CFSG.Open.pCoreOf 2 X : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx y hy)
  have hxM : (x : G) ∈ CFSG.Open.pCoreOf 2 M :=
    hchar M hM ⟨hXM x.2, Subgroup.centralizer_le h1 hxG⟩
  obtain ⟨y, hy, hyx⟩ := h1 hxM
  have hyx' : y = x := Subtype.ext hyx
  rw [← hyx']
  exact hy

end CFSG.RankThree.PartTwo.Sec20

namespace CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem mem_pCoreOf_of_forall_commute {X : Subgroup G}
    (hF : CFSG.generalizedFitting X = CFSG.pCore 2 X) {x : G} (hxX : x ∈ X)
    (hx : ∀ y ∈ CFSG.Open.pCoreOf 2 X, x * y = y * x) : x ∈ CFSG.Open.pCoreOf 2 X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := (CFSG.isCharacteristicP_iff_generalizedFitting_eq_pCore X 2).mpr hF
  have hmem : (⟨x, hxX⟩ : X) ∈ Subgroup.centralizer (CFSG.pCore 2 X : Set X) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    apply Subtype.ext
    exact (hx y ⟨y, hy, rfl⟩).symm
  have h1 := hc hmem
  exact ⟨_, h1, rfl⟩

end CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof
