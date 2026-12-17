module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.TD4
public import CFSG.RankThree.PartTwo.Sec4.Item4Res6ProofSeitzCover
public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LieType.SeitzGeneration.SubfieldPairSUPhan
public import CFSG.LocalAnalysis.GLTheoremA.CatA.I264bFacts
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.NoncommCoprod

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open TauCeti

section Generic

variable {G : Type*} [Group G]

theorem isMulCommutative_sup_of_commute {H L : Subgroup G}
    (hH : ∀ h1 ∈ H, ∀ h2 ∈ H, h1 * h2 = h2 * h1) (hL : ∀ l1 ∈ L, ∀ l2 ∈ L, l1 * l2 = l2 * l1)
    (hc : ∀ h ∈ H, ∀ l ∈ L, h * l = l * h) : IsMulCommutative (H ⊔ L : Subgroup G) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨h1, hh1, l1, hl1, e1⟩ := mem_sup_of_comm hc a.2
  obtain ⟨h2, hh2, l2, hl2, e2⟩ := mem_sup_of_comm hc b.2
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  rw [← e1, ← e2]
  calc h1 * l1 * (h2 * l2) = h1 * (l1 * h2) * l2 := by group
    _ = h1 * (h2 * l1) * l2 := by rw [hc h2 hh2 l1 hl1]
    _ = (h1 * h2) * (l1 * l2) := by group
    _ = (h2 * h1) * (l2 * l1) := by rw [hH h1 hh1 h2 hh2, hL l1 hl1 l2 hl2]
    _ = h2 * (h1 * l2) * l1 := by group
    _ = h2 * (l2 * h1) * l1 := by rw [hc h1 hh1 l2 hl2]
    _ = h2 * l2 * (h1 * l1) := by group

end Generic

section Center

variable {Y : Type} [Group Y] [Finite Y]

theorem isPGroup_center_of_core {K : Subgroup Y} (hcore : CFSG.pPrimeCore 3 ↥K = ⊥) :
    IsPGroup 3 (Subgroup.center ↥K) := by
  intro z
  have hwc : (z : ↥K) ∈ Subgroup.center ↥K := z.2
  have hn : orderOf (z : ↥K) ≠ 0 := (isOfFinOrder_of_finite _).orderOf_pos.ne'
  obtain ⟨a, m, hm, hwm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by norm_num)
  set u : ↥K := (z : ↥K) ^ (3 ^ a) with hu
  have huc : u ∈ Subgroup.center ↥K := (Subgroup.center ↥K).pow_mem hwc _
  have hum : u ^ m = 1 := by
    rw [hu, ← pow_mul, ← hwm, pow_orderOf_eq_one]
  have hdvd : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hum
  have hcop : Nat.Coprime 3 (Nat.card (Subgroup.zpowers u)) := by
    rw [Nat.card_zpowers]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => hm (h.trans hdvd)
  have hN : (Subgroup.zpowers u).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have hc : Commute g u := Subgroup.mem_center_iff.1 huc g
    have hconj : g * u ^ k * g⁻¹ = u ^ k := by
      rw [(hc.zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
    rw [hconj]
    exact hn
  have hNle : Subgroup.zpowers u ≤ CFSG.pPrimeCore 3 ↥K := le_sSup ⟨hN, hcop⟩
  rw [hcore] at hNle
  have hu1 : u = 1 := Subgroup.mem_bot.1 (hNle (Subgroup.mem_zpowers u))
  refine ⟨a, Subtype.ext ?_⟩
  simpa [hu] using hu1

theorem center_bot_of_KHyp_td42
    {K B : Subgroup Y} (hK : KHyp 3 K B)
    (hc : catalogIs (↥K ⧸ Subgroup.center ↥K) fTD42) :
    Subgroup.center ↥K = ⊥ := by
  have hL := CFSG.LocalAnalysis.GLTheoremA.CatB.blueprintLieModel_td4two hc
  exact RankThree.PartTwo.Sec4.RonanK429.center_eq_bot_of_trialityD4
    ((CFSG.Foundations.SteinbergCA.quasisimple_iff ↥K).2.2.1.mpr hK.qs)
    (isPGroup_center_of_core hK.core) (hL.chevalleyExceptionalModel (by decide))

end Center

@[expose] def TD42OuterFix : Prop :=
  ∀ (S : Type) [Group S] [Finite S], catalogIs S fTD42 → ∀ D : Subgroup (MulAut S),
    IsElemAbelian 3 D → Nat.card D = 9 → ¬ D ≤ CFSG.ComponentClassification.OuterAutomorphisms.inner S →
      ∃ α ∈ D, α ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner S ∧
        ∃ F : Subgroup S, IsElemAbelian 3 F ∧ Nat.card F = 9 ∧ ∀ x ∈ F, α x = x

section Aux2

variable {G : Type*} [Group G]

theorem pow3_sup_forall {H L : Subgroup G} (hH : ∀ h ∈ H, h ^ 3 = 1) (hL : ∀ l ∈ L, l ^ 3 = 1)
    (hc : ∀ h ∈ H, ∀ l ∈ L, h * l = l * h) :
    ∀ x ∈ H ⊔ L, x ^ 3 = 1 := by
  intro x hx
  obtain ⟨h1, hh1, l1, hl1, rfl⟩ := mem_sup_of_comm hc hx
  have hcom : Commute h1 l1 := hc h1 hh1 l1 hl1
  rw [hcom.mul_pow, hH h1 hh1, hL l1 hl1, one_mul]

theorem isElemAbelian_map_of_forall {G' : Type*} [Group G'] (f : G →* G') (_hf : Function.Injective f)
    {H : Subgroup G} (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hexp : ∀ x ∈ H, x ^ 3 = 1) :
    IsElemAbelian 3 (H.map f) := by
  refine ⟨isMulCommutative_of_forall _ ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hcomm x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, hexp x hx, map_one]

end Aux2

end CFSG.LocalAnalysis.GLTheoremA
