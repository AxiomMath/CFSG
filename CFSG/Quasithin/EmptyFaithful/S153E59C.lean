module

public import CFSG.Quasithin.Background.F6CatRecogOut
public import CFSG.LocalAnalysis.ComponentInitial.SmallLinearIsomorphisms
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.L238BridgeAlt57SL
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Adapters.ProjectiveSpecialLinear
import CFSG.Shared.Quasithin.Background.F6CatRecogOut

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

namespace S153E59

section L32

theorem isSimpleGroup_statedSL_three_two : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) := by
  have := CFSG.QuasithinUnique.Bridge.isSimple_sl_zmod2 3 (by norm_num)
  exact (specialLinearGroupEquivStatedSL 3 (ZMod 2)).symm.isSimpleGroup

end L32

section CenterAut

end CenterAut

section AutData

theorem autL32Data {W : Type} [Group W] [Finite W] (A : Subgroup (MulAut W))
    (hA : Nonempty (↥A ≃* MulAut ↥(StatedSL 3 (ZMod 2))))
    (π : ↥(StatedSL 3 (ZMod 2)) →* ↥(oTwoUpper A)) (hπ : Function.Surjective π) :
    Nat.card ↥A = 336 ∧ Nat.card ↥(oTwoUpper A) = 168 ∧ (oTwoUpper A).relIndex A = 2 ∧
      IsSimpleGroup ↥(oTwoUpper A) ∧ ∀ a ∈ A, (∀ b ∈ A, a * b = b * a) → a = 1 := by
  have hfin : Finite (MulAut W) :=
    Finite.of_injective (fun f : MulAut W => (f : W → W)) (fun f g h => MulEquiv.ext (congrFun h))
  obtain ⟨e⟩ := hA
  have hAcard : Nat.card ↥A = 336 := by
    rw [Nat.card_congr e.toEquiv]
    exact card_mulAut_statedSL_three_two
  have hA0ne : oTwoUpper A ≠ ⊥ := by
    intro hbot
    have h2 : IsPGroup 2 ↥A := by
      intro a
      obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper A a.2
      refine ⟨k, Subtype.ext ?_⟩
      rw [hbot, Subgroup.mem_bot] at hk
      simpa using hk
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp h2
    have h3 : 3 ∣ 2 ^ n := by
      rw [← hn, hAcard]
      norm_num
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  have : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) := isSimpleGroup_statedSL_three_two
  have : Nontrivial ↥(oTwoUpper A) := (Subgroup.nontrivial_iff_ne_bot _).mpr hA0ne
  have hinj : Function.Injective π :=
    injective_of_simple π hπ
  let eπ : ↥(StatedSL 3 (ZMod 2)) ≃* ↥(oTwoUpper A) := MulEquiv.ofBijective π ⟨hinj, hπ⟩
  have hA0card : Nat.card ↥(oTwoUpper A) = 168 := by
    rw [← Nat.card_congr eπ.toEquiv, Open.StatedAPI.card_statedSL_three_zmod_two]
  refine ⟨hAcard, hA0card, ?_, eπ.symm.isSimpleGroup, ?_⟩
  · have h1 := Subgroup.relIndex_mul_card (oTwoUpper A) A
    rw [inf_eq_left.mpr (oTwoUpper_le A), hA0card, hAcard] at h1
    omega
  · intro a ha hc
    have hcen : ∀ b : MulAut ↥(StatedSL 3 (ZMod 2)), e ⟨a, ha⟩ * b = b * e ⟨a, ha⟩ := by
      intro b
      obtain ⟨b', rfl⟩ := e.surjective b
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext (hc b' b'.2)
    have h1 := eq_one_of_central_mulAut (fun s hs => statedSL_center hs) hcen
    have : (⟨a, ha⟩ : ↥A) = 1 := e.injective (by rw [h1, map_one])
    exact congrArg Subtype.val this

end AutData

end S153E59

end CFSG.Quasithin
