module

public import CFSG.GH74.GLS.Stage2.Signalizer.Ivk8P4S55BTResDC
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResD

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage2.Local
open CFSG.GH74.GLS.Stage2.Final.Thm6.L20 (PairShape)
open scoped commutatorElement

section Perfect

variable {X : Type*} [Group X] [Finite X]

theorem exists_perfect_le_of_not_isSolvable {W : Subgroup X} (h : ¬ Group.IsSolvable ↥W) :
    ∃ D : Subgroup X, D ≤ W ∧ ⁅D, D⁆ = D ∧ D ≠ ⊥ := by
  obtain ⟨D, hD, hne⟩ := exists_perfect_of_not_isSolvable h
  refine ⟨D.map W.subtype, Subgroup.map_subtype_le D, ?_, ?_⟩
  · rw [← Subgroup.map_commutator, hD]
  · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ W.subtype_injective]

end Perfect

theorem exists_perfect_lift_centralizer {K : Type*} [Group K] [Finite K] {N : Subgroup K}
    [N.Normal] (hN : Odd (Nat.card ↥N)) {a : K} (ha : orderOf a = 2) {D : Subgroup (K ⧸ N)}
    (hD : ⁅D, D⁆ = D) (hDa : D ≤ centralizer ({QuotientGroup.mk' N a} : Set (K ⧸ N))) :
    ∃ P : Subgroup K, P ≤ centralizer ({a} : Set K) ∧ ⁅P, P⁆ = P ∧
      P.map (QuotientGroup.mk' N) = D := by
  set A : Subgroup K := centralizer ({a} : Set K) ⊓ D.comap (QuotientGroup.mk' N) with hA
  have hcen := CFSG.ProperTwoGeneratedCore.Assembly.map_centralizer_eq hN ha
  let g : ↥A →* ↥D :=
    ((QuotientGroup.mk' N).comp A.subtype).codRestrict D (fun x => x.2.2)
  have hg : Function.Surjective g := by
    rintro ⟨d, hd⟩
    have hd' : d ∈ (centralizer ({a} : Set K)).map (QuotientGroup.mk' N) := hcen ▸ hDa hd
    obtain ⟨c, hc, rfl⟩ := hd'
    exact ⟨⟨c, hc, hd⟩, rfl⟩
  have htop : ⁅(⊤ : Subgroup ↥D), (⊤ : Subgroup ↥D)⁆ = (⊤ : Subgroup ↥D) := by
    apply Subgroup.map_injective D.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hD]
  obtain ⟨P₀, hP₀, hmap⟩ := perfect_lift g hg htop
  refine ⟨P₀.map A.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2.1
  · rw [← Subgroup.map_commutator, hP₀]
  · have e : (P₀.map A.subtype).map (QuotientGroup.mk' N) = (P₀.map g).map D.subtype := by
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    rw [e, hmap, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem exists_conj_mem_of_sylow {G : Type*} [Group G] [Finite G] {K T : Subgroup G}
    (hT : CFSG.ABGLocalTools.IsSylowOf 2 T K) {y : G} (hy : y ∈ K) (hy2 : y * y = 1) :
    ∃ h ∈ K, h * y * h⁻¹ ∈ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, rfl⟩ := hT
  have hZ : IsPGroup 2 (Subgroup.zpowers (⟨y, hy⟩ : K)) := by
    have hd : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hy2)
    obtain ⟨k, -, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show orderOf y ∣ 2 ^ 1 from hd)
    refine IsPGroup.of_card (n := k) ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, hk']
  obtain ⟨S', hS'⟩ := hZ.exists_le_sylow
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq K S' S
  have hmem : n * ⟨y, hy⟩ * n⁻¹ ∈ (S : Subgroup K) := by
    rw [← hn, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ (hS' (Subgroup.mem_zpowers _))
  exact ⟨n, n.2, ⟨_, hmem, rfl⟩⟩

section Conj

variable {X : Type*} [Group X]

theorem conjugate_inv_of_eq {H K : Subgroup X} {g : X} (h : conjugate H g = K) :
    conjugate K g⁻¹ = H := by
  rw [← h, Quasithin.H13.A7.conjugate_conjugate_eq_conjugate_mul, mul_inv_cancel, ComponentClassification.LiteratureLocal.conjugate_one']

theorem conj_mem_of_conjugate_eq {H K : Subgroup X} {g : X} (h : conjugate K g = H) :
    ∀ a ∈ H, g * a * g⁻¹ ∈ K := by
  intro a ha
  rw [← h] at ha
  obtain ⟨b, hb, hba⟩ := ha
  have e : g * a * g⁻¹ = b := by
    rw [← hba]
    simp [mul_assoc]
  rw [e]
  exact hb

end Conj

section Pair

variable {Q : Type} [Group Q] [Finite Q] {L₁ L₂ : Subgroup Q}

theorem conjugate_dichotomy (h : PairShape L₁ L₂) (g : Q) :
    (conjugate L₁ g = L₁ ∧ conjugate L₂ g = L₂) ∨
      (conjugate L₁ g = L₂ ∧ conjugate L₂ g = L₁) := by
  have hc : ∀ {K : Subgroup Q}, IsComponent K → IsComponent (conjugate K g) := fun hK =>
    CFSG.LocalCores.isComponent_map_mulEquiv (MulAut.conj g⁻¹) hK
  have hne : conjugate L₁ g ≠ conjugate L₂ g := fun he =>
    h.ne (Subgroup.map_injective (MulAut.conj g⁻¹).injective he)
  rcases h.comps _ (hc h.c₁) with h1 | h1 <;> rcases h.comps _ (hc h.c₂) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hne

theorem mem_normalizer_sup (h : PairShape L₁ L₂) (g : Q) :
    g ∈ normalizer ((L₁ ⊔ L₂ : Subgroup Q) : Set Q) := by
  apply LocalAnalysis.SteinbergBV.ConstantRank.mem_normalizer_of_conjugate_eq
  have e : conjugate (L₁ ⊔ L₂) g = conjugate L₁ g ⊔ conjugate L₂ g := Subgroup.map_sup _ _ _
  rcases conjugate_dichotomy h g with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [e, h1, h2]
  · rw [e, h1, h2, sup_comm]

end Pair

variable {G : Type} [Group G] [Finite G] {z : G}

theorem swaps_conj_of_mem {L₁ L₂ : Subgroup (CentralizerBar z)} (h : PairShape L₁ L₂)
    {y d : G} (hsw : Swaps z y L₁ L₂) (hdC : d ∈ Cen z) : Swaps z (d * y * d⁻¹) L₁ L₂ := by
  obtain ⟨hyC, h1, h2⟩ := hsw
  have hC : d * y * d⁻¹ ∈ Cen z :=
    (Cen z).mul_mem ((Cen z).mul_mem hdC hyC) ((Cen z).inv_mem hdC)
  have e : toBar z ⟨d * y * d⁻¹, hC⟩ =
      toBar z ⟨d, hdC⟩ * toBar z ⟨y, hyC⟩ * (toBar z ⟨d, hdC⟩)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  refine ⟨hC, ?_, ?_⟩ <;> rw [e, ← Quasithin.H13.A7.conjugate_conjugate_eq_conjugate_mul, ← Quasithin.H13.A7.conjugate_conjugate_eq_conjugate_mul] <;>
    rcases conjugate_dichotomy h (toBar z ⟨d, hdC⟩) with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
  · rw [hd1, h1, conjugate_inv_of_eq hd2]
  · rw [hd1, h2, conjugate_inv_of_eq hd2]
  · rw [hd2, h2, conjugate_inv_of_eq hd1]
  · rw [hd2, h1, conjugate_inv_of_eq hd1]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.ResD
