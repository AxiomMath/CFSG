module

public import CFSG.Quasithin.EmptyFaithful.R3c23Def
import CFSG.Quasithin.H13.NQRigidWMGroups
public import CFSG.Quasithin.Background.InternalSecB56
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import CFSG.Shared.Open.Defs

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.QuasithinUnique

namespace R3c23

open scoped commutatorElement

section Generic

variable {Ω : Type} [Group Ω]

theorem twoG_inf_eq_bot_of_commute {A B : Subgroup Ω} (hs : IsSimpleGroup ↥A)
    (hq : CFSG.IsQuasisimple ↥A) (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : A ⊓ B = ⊥ := by
  have hcen : Subgroup.center ↥A = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥A) with h | h
    · exact h
    · exfalso
      refine not_commute_of_isQuasisimple1527d hq fun a ha b hb => ?_
      have h1 : (⟨b, hb⟩ : ↥A) ∈ Subgroup.center ↥A := by rw [h]; trivial
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp h1 ⟨a, ha⟩)
  refine eq_bot_iff.2 fun x hx => ?_
  have hxc : (⟨x, hx.1⟩ : ↥A) ∈ Subgroup.center ↥A := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hc g g.2 x hx.2)
  rw [hcen, Subgroup.mem_bot] at hxc
  exact Subgroup.mem_bot.2 (congrArg Subtype.val hxc)

end Generic

section Orders

end Orders

section Factors

variable {Ω : Type} [Group Ω]

theorem twoG_lin2Cover_facts {L : Type} [Group L] (h : Lin2Cover L) :
    IsSimpleGroup L ∧ 60 ≤ Nat.card L ∧ Nat.card L ≠ 168 := by
  obtain ⟨F, _, _, n, hn, hF, ⟨e⟩⟩ := h
  have hcard : Nat.card L = Nat.card F * (Nat.card F ^ 2 - 1) := by
    rw [Nat.card_congr e.toEquiv, GH74.GLS.Stage4.Rest.ng_card_statedSL]
  have : CharP F 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hF
  have h4 : 4 ≤ Nat.card F := by
    rw [hF]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hs : IsSimpleGroup ↥(StatedSL 2 F) :=
    H13.Ch4.CentK.isSimpleGroup_statedSL2_S3 h4
  have h16 : 16 ≤ Nat.card F ^ 2 := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left h4 2
  refine ⟨e.isSimpleGroup, ?_, ?_⟩
  · rw [hcard]
    calc 60 = 4 * 15 := by norm_num
      _ ≤ _ := Nat.mul_le_mul h4 (by omega)
  · rw [hcard]
    by_cases hn2 : n = 2
    · subst hn2
      rw [hF]
      norm_num
    · have h8 : 8 ≤ Nat.card F := by
        rw [hF]
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h64 : 64 ≤ Nat.card F ^ 2 := by
        calc 64 = 8 ^ 2 := by norm_num
          _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left h8 2
      have : 8 * 63 ≤ Nat.card F * (Nat.card F ^ 2 - 1) := Nat.mul_le_mul h8 (by omega)
      omega

theorem twoG_fac_of_simple [Finite Ω] {G : Subgroup Ω} (hs : IsSimpleGroup ↥G)
    (hp : ¬ (Nat.card ↥G).Prime) :
    ∃ K : Subgroup Ω, K ≤ G ∧ (∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧ CFSG.IsQuasisimple ↥K ∧
      (K = G ∨ (Nonempty (↥G ≃* Equiv.Perm (Fin 5)) ∧ Nat.card ↥K = 60)) :=
  ⟨G, le_rfl, fun _ hg _ hk => G.mul_mem (G.mul_mem hg hk) (G.inv_mem hg),
    twoG_isQuasisimple_of_simple hp, Or.inl rfl⟩

theorem twoG_fac_of_perm_five {G : Subgroup Ω} (e : ↥G ≃* Equiv.Perm (Fin 5)) :
    ∃ K : Subgroup Ω, K ≤ G ∧ (∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧ CFSG.IsQuasisimple ↥K ∧
      (K = G ∨ (Nonempty (↥G ≃* Equiv.Perm (Fin 5)) ∧ Nat.card ↥K = 60)) := by
  set f : Equiv.Perm (Fin 5) →* Ω := G.subtype.comp e.symm.toMonoidHom with hf
  have hfinj : Function.Injective f := G.subtype_injective.comp e.symm.injective
  have hcard : Nat.card ↥(alternatingGroup (Fin 5)) = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    rfl
  have _ : IsSimpleGroup ↥(alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hA5 : CFSG.IsQuasisimple ↥(alternatingGroup (Fin 5)) :=
    twoG_isQuasisimple_of_simple (by rw [hcard]; norm_num)
  have e' := (alternatingGroup (Fin 5)).equivMapOfInjective f hfinj
  refine ⟨(alternatingGroup (Fin 5)).map f, ?_, ?_, ?_, Or.inr ⟨⟨e⟩, ?_⟩⟩
  · rintro _ ⟨σ, -, rfl⟩
    exact (e.symm σ).2
  · rintro g hg _ ⟨a, ha, rfl⟩
    have hg' : f (e ⟨g, hg⟩) = g := by simp [hf]
    refine ⟨e ⟨g, hg⟩ * a * (e ⟨g, hg⟩)⁻¹, Subgroup.Normal.conj_mem a ha (e ⟨g, hg⟩), ?_⟩
    rw [map_mul, map_mul, map_inv, hg']
  · exact B1Red.isQuasisimple_of_open
      (Open.IsQuasisimple.of_mulEquiv e'.symm
        (LocalAnalysis.GLTheoremA.T263.DX.open_of_native hA5))
  · rw [← Nat.card_congr e'.toEquiv, hcard]

theorem twoG_fac_of_factorList [Finite Ω] {G : Subgroup Ω} (h : B56FactorList ↥G) :
    (∃ K : Subgroup Ω, K ≤ G ∧ (∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) ∧ CFSG.IsQuasisimple ↥K ∧
        (K = G ∨ (Nonempty (↥G ≃* Equiv.Perm (Fin 5)) ∧ Nat.card ↥K = 60))) ∨
      (Group.IsSolvable ↥G ∧ 3 ∣ Nat.card ↥G) := by
  rcases h with ⟨n, F, _, _, hn, hF, ⟨e⟩⟩ | he | ⟨m, F, _, _, hm, hmodd, hF, ⟨e⟩⟩
  · have hcard : Nat.card ↥G = Nat.card F * (Nat.card F ^ 2 - 1) := by
      rw [Nat.card_congr e.toEquiv, GH74.GLS.Stage4.Rest.ng_card_statedSL]
    by_cases hn1 : n = 1
    · subst hn1
      right
      have h6 : Nat.card ↥G = 6 := by rw [hcard, hF]; norm_num
      exact ⟨sw_isSolvable_of_card_six h6, by rw [h6]; norm_num⟩
    · left
      have : CharP F 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hF
      have h4 : 4 ≤ Nat.card F := by
        rw [hF]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hs : IsSimpleGroup ↥(StatedSL 2 F) :=
        H13.Ch4.CentK.isSimpleGroup_statedSL2_S3 h4
      have : IsSimpleGroup ↥G := e.isSimpleGroup
      refine twoG_fac_of_simple this ?_
      rw [hcard]
      have h16 : 16 ≤ Nat.card F ^ 2 := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left h4 2
      exact Nat.not_prime_mul (by omega) (by omega)
  · obtain ⟨e⟩ := he
    exact Or.inl (twoG_fac_of_perm_five e)
  · left
    have hcard : Nat.card ↥G =
        Nat.card F ^ 3 * ((Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1)) := by
      rw [Nat.card_congr e.toEquiv, card_statedSL_three1527d]
    have hs : IsSimpleGroup ↥(StatedSL 3 F) :=
      CFSG.Quasithin.H13.NQRigid.isSimpleGroup_statedSL_three_odd hF hmodd
    have : IsSimpleGroup ↥G := e.isSimpleGroup
    refine twoG_fac_of_simple this ?_
    rw [hcard]
    have hq : 2 ≤ Nat.card F := by
      rw [hF]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h8 : 8 ≤ Nat.card F ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ Nat.card F ^ 3 := Nat.pow_le_pow_left hq 3
    have h4 : 4 ≤ Nat.card F ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left hq 2
    exact Nat.not_prime_mul (by omega) (by
      have : 3 * 7 ≤ (Nat.card F ^ 2 - 1) * (Nat.card F ^ 3 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega)

end Factors

end R3c23

end CFSG.Quasithin

end

namespace CFSG.Quasithin.C116Three
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem c5_false_of_card_six {G L : Subgroup (MulAut V)} (hG : Nat.card ↥G = 6)
    (hLG : L ≤ G) (hq : CFSG.IsQuasisimple ↥L) : False := by
  have : Group.IsSolvable ↥G := sw_isSolvable_of_card_six hG
  have hsol : Group.IsSolvable ↥L :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hLG)
      (Subgroup.inclusion_injective hLG)
  have : Nontrivial ↥L := (Subgroup.nontrivial_iff_ne_bot L).mpr (case3_ne_bot_of_qs hq)
  have : Group.IsPerfect ↥L := hq.1
  exact Group.IsPerfect.not_isSolvable ↥L hsol

end CFSG.Quasithin.C116Three
