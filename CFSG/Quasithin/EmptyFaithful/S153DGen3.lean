module

public import CFSG.Quasithin.EmptyFaithful.S153DGen2
public import CFSG.Quasithin.EmptyFaithful.S153D12
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.S153D

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.S1417
open scoped commutatorElement

section Perfect

variable {G : Type*} [Group G]

omit [Group G] in
theorem eq_one_of_isPerfect_of_isSolvable {Q : Type*} [Group Q] [Group.IsPerfect Q]
    [Group.IsSolvable Q] (x : Q) : x = 1 := by
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable Q).solvable
  have h := Group.IsPerfect.derivedSeries_eq_top Q n
  rw [hn] at h
  have hx : x ∈ (⊤ : Subgroup Q) := Subgroup.mem_top x
  rw [← h] at hx
  exact Subgroup.mem_bot.mp hx

end Perfect

section AutOn

variable {G : Type} [Group G]

@[expose] noncomputable def autOnHom {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G)) :
    ↥L →* ↥(autOn L W) :=
  ((conjAct W).comp (Subgroup.inclusion hLN)).codRestrict (autOn L W) fun l =>
    FLc.mem_autOn_iff.mpr ⟨l, hLN l.2, l.2, rfl⟩

theorem autOnHom_coe {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G)) (l : ↥L) :
    ((autOnHom hLN l : ↥(autOn L W)) : MulAut ↥W) = conjAct W ⟨l, hLN l.2⟩ := rfl

theorem autOnHom_eq_one_iff {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (l : ↥L) : autOnHom hLN l = 1 ↔ (l : G) ∈ Subgroup.centralizer (W : Set G) := by
  rw [← Subtype.coe_inj, autOnHom_coe]
  exact A4.conjAct_eq_one_iff

theorem autOnHom_surjective {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G)) :
    Function.Surjective (autOnHom hLN) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, hx, hxL, hxa⟩ := FLc.mem_autOn_iff.mp ha
  exact ⟨⟨x, hxL⟩, Subtype.ext (by rw [autOnHom_coe]; exact hxa)⟩

@[expose] noncomputable def autOnQuot {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (hker : pCoreOf 2 L ≤ Subgroup.centralizer (W : Set G)) :
    ↥L ⧸ CFSG.pCore 2 ↥L →* ↥(autOn L W) :=
  have : (CFSG.pCore 2 ↥L).Normal := CFSG.pCore_normal
  QuotientGroup.lift _ (autOnHom hLN) fun x hx => by
    rw [MonoidHom.mem_ker, autOnHom_eq_one_iff]
    exact hker ((szN4_mem_pCore_iff x).mp hx)

theorem autOnQuot_mk {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (hker : pCoreOf 2 L ≤ Subgroup.centralizer (W : Set G)) (l : ↥L) :
    autOnQuot hLN hker (QuotientGroup.mk l) = autOnHom hLN l := rfl

theorem autOnQuot_surjective {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (hker : pCoreOf 2 L ≤ Subgroup.centralizer (W : Set G)) :
    Function.Surjective (autOnQuot hLN hker) := by
  intro y
  obtain ⟨l, rfl⟩ := autOnHom_surjective hLN y
  exact ⟨QuotientGroup.mk l, rfl⟩

theorem exists_autOnQuot_ne_one {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (hker : pCoreOf 2 L ≤ Subgroup.centralizer (W : Set G))
    (hnt : ¬ L ≤ Subgroup.centralizer (W : Set G)) : ∃ k, autOnQuot hLN hker k ≠ 1 := by
  have : ∃ l ∈ L, l ∉ Subgroup.centralizer (W : Set G) := by
    by_contra hcon
    exact hnt fun x hx => by_contra fun hx' => hcon ⟨x, hx, hx'⟩
  obtain ⟨l, hl, hl'⟩ := this
  exact ⟨QuotientGroup.mk ⟨l, hl⟩, fun h => hl' ((autOnHom_eq_one_iff hLN ⟨l, hl⟩).mp h)⟩

theorem isQuasisimple_autOn {L W : Subgroup G} (hLN : L ≤ Subgroup.normalizer (W : Set G))
    (hq : CFSG.IsQuasisimple (↥L ⧸ CFSG.pCore 2 ↥L))
    (hker : pCoreOf 2 L ≤ Subgroup.centralizer (W : Set G))
    (hnt : ¬ L ≤ Subgroup.centralizer (W : Set G)) : CFSG.IsQuasisimple ↥(autOn L W) :=
  CFSG.LieType.CurtisTits.isQuasisimple_of_surjective hq (autOnQuot_surjective hLN hker)
    (exists_autOnQuot_ne_one hLN hker hnt)

end AutOn

end CFSG.Quasithin.S153D
