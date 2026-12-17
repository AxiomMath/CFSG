module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
import CFSG.Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Group.Pointwise.Set.Card

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

variable (p : ℕ) (G : Type*) [Group G]

section pPrimeCore_properties

variable {G} {p}

lemma CFSG.normalPPrimeSubgroups_nonempty : (normalPPrimeSubgroups p G).Nonempty := by
  refine ⟨⊥, ?_⟩
  constructor
  · infer_instance
  · simp

lemma CFSG.directedOn_normal_pPrimeSubgroups :
    DirectedOn (· ≤ ·) (normalPPrimeSubgroups p G) := by
  classical
  intro A hA B hB
  rcases hA with ⟨hA_normal, hA_coprime⟩
  rcases hB with ⟨hB_normal, hB_coprime⟩
  refine ⟨A ⊔ B, ⟨?_, ?_⟩, le_sup_left, le_sup_right⟩
  · have : A.Normal := hA_normal
    have : B.Normal := hB_normal
    exact Subgroup.sup_normal A B
  · -- Show `Nat.Coprime p (Nat.card (A ⊔ B))` using the cardinality formula for `A ⊔ B = A * B`.
    have : B.Normal := hB_normal
    have hmul : (↑(A ⊔ B) : Set G) = (A : Set G) * (B : Set G) := by
      simpa using (Subgroup.mul_normal A B)
    have hcard_sup_set :
        Nat.card (↑(A ⊔ B) : Set G) = Nat.card ((A : Set G) * (B : Set G) : Set G) :=
      Nat.card_congr (Set.equivOfEq hmul)
    have hcard_sup : Nat.card (↥(A ⊔ B)) = Nat.card ((A : Set G) * (B : Set G) : Set G) := by
      simpa using hcard_sup_set
    have hcard_mul :
        Nat.card ((A : Set G) * (B : Set G) : Set G) =
          Nat.card B * Nat.card ((A : Set G).image (↑) : Set (G ⧸ B)) := by
      simpa using
        (Subgroup.card_mul_eq_card_subgroup_mul_card_quotient (s := B) (t := (A : Set G)))
    have hset_image :
        ((A : Set G).image (↑) : Set (G ⧸ B)) =
          (A.map (QuotientGroup.mk' B) : Set (G ⧸ B)) := by
      -- `Subgroup.coe_map` and `QuotientGroup.coe_mk'` identify the set image with the subgroup map.
      simp [Subgroup.coe_map]
    have hcard_image_set :
        Nat.card ((A : Set G).image (↑) : Set (G ⧸ B)) =
          Nat.card (A.map (QuotientGroup.mk' B) : Set (G ⧸ B)) :=
      Nat.card_congr (Set.equivOfEq hset_image)
    have hcard_image_subgroup :
        Nat.card ((A : Set G).image (↑) : Set (G ⧸ B)) = Nat.card (A.map (QuotientGroup.mk' B)) := by
      have hcard_coe :
          Nat.card (A.map (QuotientGroup.mk' B) : Set (G ⧸ B)) =
            Nat.card (A.map (QuotientGroup.mk' B)) := rfl
      exact hcard_image_set.trans hcard_coe
    have hcard_image_dvd :
        Nat.card (A.map (QuotientGroup.mk' B)) ∣ Nat.card A :=
      Subgroup.card_map_dvd (H := A) (QuotientGroup.mk' B)
    have hcoprime_image :
        Nat.Coprime p (Nat.card ((A : Set G).image (↑) : Set (G ⧸ B))) := by
      have : Nat.Coprime p (Nat.card (A.map (QuotientGroup.mk' B))) :=
        Nat.Coprime.of_dvd_right hcard_image_dvd hA_coprime
      simpa [hcard_image_subgroup] using this
    have hcoprime_prod :
        Nat.Coprime p (Nat.card B * Nat.card ((A : Set G).image (↑) : Set (G ⧸ B))) :=
      Nat.Coprime.mul_right hB_coprime hcoprime_image
    have hcoprime_mul : Nat.Coprime p (Nat.card ((A : Set G) * (B : Set G) : Set G)) := by
      simpa [hcard_mul] using hcoprime_prod
    -- Rewrite along `hcard_sup` to finish.
    -- `Nat.card (A ⊔ B)` means `Nat.card ↥(A ⊔ B)`.
    simpa using (show Nat.Coprime p (Nat.card (↥(A ⊔ B))) by
      rw [hcard_sup]
      exact hcoprime_mul)

public theorem CFSG.pPrimeCore_eq_bot_iff : pPrimeCore p G = ⊥ ↔ ∀ (K : Subgroup G), K.Normal → Nat.Coprime p (Nat.card K) → K = ⊥ := by
  constructor
  · intro h K hK_normal hK_coprime
    exact (sSup_eq_bot.mp h) K ⟨hK_normal, hK_coprime⟩
  · intro h
    rw [pPrimeCore, sSup_eq_bot]
    intro K ⟨hK_normal, hK_coprime⟩
    exact h K hK_normal hK_coprime

/-- The `p'`-core is preserved under group isomorphisms. -/
public theorem CFSG.pPrimeCore_map_iso {G G' : Type*} [Group G] [Group G'] (p : ℕ)
    (f : G ≃* G') : (pPrimeCore p G).map f.toMonoidHom = pPrimeCore p G' := by
  -- Let S be the set of normal subgroups of G with order coprime to p
  let S : Set (Subgroup G) := {K | K.Normal ∧ Nat.Coprime p (Nat.card K)}
  let S' : Set (Subgroup G') := {K' | K'.Normal ∧ Nat.Coprime p (Nat.card K')}
  -- The order isomorphism induced by f on subgroup lattices
  let F : Subgroup G ≃o Subgroup G' := MulEquiv.mapSubgroup f
  -- Show that F maps S to S' bijectively
  have h_image : F '' S = S' := by
    ext K'
    constructor
    · rintro ⟨K, ⟨hK_normal, hK_coprime⟩, h⟩
      have : F K = K.map f.toMonoidHom := rfl
      rw [this] at h
      subst h
      constructor
      · -- K.map f is normal because f is surjective
        exact Subgroup.Normal.map hK_normal f.toMonoidHom f.surjective
      · -- Cardinality preserved under isomorphism
        have : K ≃* K.map f.toMonoidHom := MulEquiv.subgroupMap f K
        have hcard : Nat.card K = Nat.card (K.map f.toMonoidHom) :=
          Nat.card_congr this.toEquiv
        rwa [← hcard]
    · intro ⟨hK'_normal, hK'_coprime⟩
      -- The preimage under F.symm = map f.symm
      have h_symm_normal : (F.symm K').Normal := by
        dsimp [F]
        exact Subgroup.Normal.map hK'_normal f.symm.toMonoidHom f.symm.surjective
      have h_symm_coprime : Nat.Coprime p (Nat.card (F.symm K')) := by
        have : F.symm K' ≃* K' := (MulEquiv.subgroupMap f.symm K').symm
        have hcard : Nat.card (F.symm K') = Nat.card K' := Nat.card_congr this.toEquiv
        rw [hcard]
        exact hK'_coprime
      refine ⟨F.symm K', ⟨h_symm_normal, h_symm_coprime⟩, ?_⟩
      simp [F, Subgroup.map_map]
  -- Now compute using OrderIso.map_sSup
  calc
    (pPrimeCore p G).map f.toMonoidHom = (sSup S).map f.toMonoidHom := rfl
    _ = F (sSup S) := rfl
    _ = ⨆ K ∈ S, F K := OrderIso.map_sSup F S
    _ = sSup (F '' S) := by simp [sSup_image]
    _ = sSup S' := by rw [h_image]
    _ = pPrimeCore p G' := rfl

/-- The `p'`-core is characteristic. -/
public instance CFSG.pPrimeCore_characteristic : (pPrimeCore p G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  simpa using (pPrimeCore_map_iso (G := G) (G' := G) (p := p) (f := φ))


/-- The `p'`-core is normal. -/
@[instance]
public theorem CFSG.pPrimeCore_normal : (pPrimeCore p G).Normal := by
  classical
  refine ⟨?_⟩
  intro n hn g
  dsimp [pPrimeCore] at hn
  have hdir := directedOn_normal_pPrimeSubgroups (G := G) (p := p)
  have hne := normalPPrimeSubgroups_nonempty (G := G) (p := p)
  rcases ((Subgroup.mem_sSup_of_directedOn hne hdir).mp hn) with ⟨K, hK, hnK⟩
  exact Subgroup.mem_sSup_of_mem hK (hK.1.conj_mem n hnK g)

variable [Finite G] [Fact p.Prime]

/-- The order of the `p'`-core is coprime to `p`. -/
public theorem CFSG.pPrimeCore_coprime_card : Nat.Coprime p (Nat.card (pPrimeCore p G)) := by
  classical
  have hp : Nat.Prime p := Fact.out
  refine (hp.coprime_iff_not_dvd).2 ?_
  intro hpdvd
  have : Fintype (pPrimeCore p G) := Fintype.ofFinite (pPrimeCore p G)
  have hpdvd' : p ∣ Fintype.card (pPrimeCore p G) := by
    simpa [Nat.card_eq_fintype_card] using hpdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := pPrimeCore p G) p hpdvd'
  have hxmem : (x : G) ∈ pPrimeCore p G := x.property
  have hxmem' :
      (x : G) ∈ sSup {K : Subgroup G | K.Normal ∧ Nat.Coprime p (Nat.card K)} := by
    exact hxmem
  have hdir := directedOn_normal_pPrimeSubgroups (G := G) (p := p)
  have hne := normalPPrimeSubgroups_nonempty (G := G) (p := p)
  rcases ((Subgroup.mem_sSup_of_directedOn hne hdir).mp hxmem') with ⟨K, hK, hxK⟩
  have hp_dvd : p ∣ Nat.card K := by
    have horder_dvd : orderOf (x : G) ∣ Nat.card K :=
      Subgroup.orderOf_dvd_natCard K hxK
    have horder : orderOf (x : G) = p := by
      simpa [Subgroup.orderOf_coe] using hx
    simpa [horder] using horder_dvd
  have hnot : ¬ p ∣ Nat.card K := (hp.coprime_iff_not_dvd).1 hK.2
  exact (hnot hp_dvd).elim

public theorem CFSG.isPGroup_of_nilpotent_normal (N : Subgroup G) (hN_normal : N.Normal) (hN_nilpotent : Group.IsNilpotent (↥N))
    (hcore : pPrimeCore p G = ⊥) : IsPGroup p N := by
  by_contra h_not
  rw [IsPGroup.iff_card] at h_not
  have h_card_ne_zero : Nat.card (↥N) ≠ 0 := by
    have : Finite N := inferInstance
    have hpos : 0 < Nat.card (↥N) := by
      rw [Finite.card_pos_iff (α := ↥N)]
      exact ⟨⟨1, N.one_mem⟩⟩
    linarith
  have h_not' : ∀ n, Nat.card (↥N) ≠ p ^ n := by
    simpa using h_not
  have hp_prime : Nat.Prime p := Fact.out
  rcases CFSG.hkt_exists_prime_dvd_ne_of_not_prime_power h_card_ne_zero h_not' with
    ⟨q, hq_prime, hq_dvd, hq_ne⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  let Q : Sylow q N := Classical.choice Sylow.nonempty
  have hQ_ne_bot : (Q : Subgroup N) ≠ ⊥ := by
    apply Sylow.ne_bot_of_dvd_card Q hq_dvd
  have : Group.IsNilpotent (↥N) := hN_nilpotent
  have h_normcond : NormalizerCondition N := Group.normalizerCondition_of_isNilpotent
  have hQ_normal : (Q : Subgroup N).Normal :=
    Sylow.normal_of_normalizerCondition h_normcond Q
  have hQ_char : (Q : Subgroup N).Characteristic :=
    Sylow.characteristic_of_normal Q hQ_normal
  have : N.Normal := hN_normal
  have : (Q : Subgroup N).Characteristic := hQ_char
  have : ((Q : Subgroup N).map N.subtype).Normal := inferInstance
  have hQ_pgroup : IsPGroup q (Q : Subgroup N) := Q.isPGroup
  have hQ_map_pgroup : IsPGroup q ((Q : Subgroup N).map N.subtype) :=
    IsPGroup.map hQ_pgroup N.subtype
  rcases (IsPGroup.iff_card.mp hQ_map_pgroup) with ⟨n, hcard⟩
  have hcoprime : Nat.Coprime p (Nat.card ((Q : Subgroup N).map N.subtype)) := by
    rw [hcard]
    exact CFSG.coprime_pow_of_ne hp_prime hq_prime hq_ne.symm n
  have hQ_eq_bot := (pPrimeCore_eq_bot_iff.mp hcore ((Q : Subgroup N).map N.subtype) inferInstance hcoprime)
  apply hQ_ne_bot
  have hQ_eq_bot' : (Q : Subgroup N) = ⊥ :=
    Subgroup.map_injective Subtype.coe_injective (by
      simpa [Subgroup.map_bot] using hQ_eq_bot)
  exact hQ_eq_bot'

end pPrimeCore_properties

namespace CFSG.GH74.Generic.BProg.B2.Prop31

public theorem exists_odd_quotient_equiv {K L : Type*} [Group K] [Group L] [Finite K] (φ : K →* L)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ pPrimeCore 2 K) :
    ∃ (Z : Subgroup L) (_ : Z.Normal), Odd (Nat.card Z) ∧
      Nonempty ((K ⧸ pPrimeCore 2 K) ≃* (L ⧸ Z)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := pPrimeCore 2 K
  have hNn : N.Normal := pPrimeCore_normal
  have hZn : (N.map φ).Normal := hNn.map φ hφ
  refine ⟨N.map φ, hZn, ?_, ?_⟩
  · exact Odd.of_dvd_nat (Nat.coprime_two_left.1 pPrimeCore_coprime_card) (Subgroup.card_map_dvd _ _)
  · let ψ : K →* L ⧸ N.map φ := (QuotientGroup.mk' (N.map φ)).comp φ
    have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ
    have hψker : ψ.ker = N := by
      ext k
      constructor
      · intro hk
        have hk' : φ k ∈ N.map φ := (QuotientGroup.eq_one_iff _).1 hk
        obtain ⟨n, hn, hnk⟩ := hk'
        have hmem : n⁻¹ * k ∈ φ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hnk, inv_mul_cancel]
        have h2 := hker hmem
        have h3 := N.mul_mem hn h2
        simpa using h3
      · intro hk
        exact (QuotientGroup.eq_one_iff _).2 ⟨k, hk, rfl⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hψker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)⟩

end CFSG.GH74.Generic.BProg.B2.Prop31

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.SubAbs
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pPrimeCore_odd : Odd (Nat.card (pPrimeCore 2 G)) :=
  Nat.coprime_two_left.mp (pPrimeCore_coprime_card (p := 2) (G := G))

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.SubAbs

namespace CFSG.GH74.GLS.Stage2.Local.Prop28

public theorem quot_pPrimeCore_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nonempty ((A ⧸ pPrimeCore 2 A) ≃* (B ⧸ pPrimeCore 2 B)) :=
  ⟨QuotientGroup.congr _ _ e (pPrimeCore_map_iso 2 e)⟩

end CFSG.GH74.GLS.Stage2.Local.Prop28

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L20

public theorem _root_.CFSG.GH74.GLS.IVK.Proofs2.Ivk93M12.odd_orderOf_of_mem_pPrimeCore' {X : Type} [Group X] [Finite X] {a : X}
    (ha : a ∈ pPrimeCore 2 X) : Odd (orderOf a) := by
  have hd : orderOf (⟨a, ha⟩ : ↥(pPrimeCore 2 X)) ∣ Nat.card ↥(pPrimeCore 2 X) := orderOf_dvd_natCard _
  have hodd : Odd (Nat.card ↥(pPrimeCore 2 X)) :=
    Nat.coprime_two_left.mp (pPrimeCore_coprime_card (p := 2) (G := X))
  have h1 := Odd.of_dvd_nat hodd hd
  rwa [Subgroup.orderOf_mk] at h1

end CFSG.GH74.GLS.Stage2.Final.Thm6.L20

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L1

public theorem _root_.CFSG.ComponentClassification.GrSLit.pPrimeCore_eq_bot_of_isPGroup {P : Type*} [Group P] [Finite P] (h : IsPGroup 2 P) :
    pPrimeCore 2 P = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop := pPrimeCore_coprime_card (p := 2) (G := P)
  obtain ⟨k, hk⟩ := h.exists_card_eq
  have hd : Nat.card ↥(pPrimeCore 2 P) ∣ 2 ^ k := hk ▸ Subgroup.card_subgroup_dvd_card _
  have h1 : Nat.card ↥(pPrimeCore 2 P) = 1 :=
    Nat.Coprime.eq_one_of_dvd (hcop.symm.pow_right k) hd
  exact Subgroup.card_eq_one.mp h1

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L1

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.map_pPrimeCore_le_of_normal' [Fact p.Prime] {H K : Subgroup G} (hle : H ≤ K)
    (hN : (H.subgroupOf K).Normal) :
    (CFSG.pPrimeCore p H).map H.subtype ≤ (CFSG.pPrimeCore p K).map K.subtype := by
  set H' : Subgroup K := H.subgroupOf K with hH'
  have : H'.Normal := hN
  let e : H' ≃* H := Subgroup.subgroupOfEquivOfLe hle
  have hA : ((CFSG.pPrimeCore p H').map H'.subtype).Normal := inferInstance
  have hAcop : Nat.Coprime p (Nat.card ((CFSG.pPrimeCore p H').map H'.subtype)) := by
    rw [Subgroup.card_map_of_injective H'.subtype_injective]
    exact CFSG.pPrimeCore_coprime_card
  have hAle : (CFSG.pPrimeCore p H').map H'.subtype ≤ CFSG.pPrimeCore p K :=
    le_sSup ⟨hA, hAcop⟩
  have hid : (CFSG.pPrimeCore p H).map H.subtype =
      ((CFSG.pPrimeCore p H').map H'.subtype).map K.subtype := by
    rw [Subgroup.map_map, ← CFSG.pPrimeCore_map_iso p e, Subgroup.map_map]
    rfl
  rw [hid]
  exact Subgroup.map_mono hAle

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG.GH74.GLS.C3.Layer2

public theorem pPrimeCore_map_le_of_normal {X : Type*} [Group X] [Finite X] (D : Subgroup X) [D.Normal] :
    (CFSG.pPrimeCore 2 D).map D.subtype ≤ CFSG.pPrimeCore 2 X := by
  have hMn : ((CFSG.pPrimeCore 2 D).map D.subtype).Normal := by
    refine ⟨fun m hm g => ?_⟩
    obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hm
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal g d, ?_, ?_⟩
    · have h := Subgroup.characteristic_iff_comap_eq.mp
        (inferInstance : (CFSG.pPrimeCore 2 D).Characteristic) (MulAut.conjNormal g)
      have hd' : d ∈ (CFSG.pPrimeCore 2 D).comap (MulAut.conjNormal g).toMonoidHom := by
        rw [h]; exact hd
      exact hd'
    · exact MulAut.conjNormal_apply g d
  have hMcop : Nat.Coprime 2 (Nat.card ((CFSG.pPrimeCore 2 D).map D.subtype)) := by
    rw [Subgroup.card_map_of_injective D.subtype_injective]
    exact pPrimeCore_coprime_card
  exact le_sSup ⟨hMn, hMcop⟩

end CFSG.GH74.GLS.C3.Layer2

namespace CFSG.ComponentClassification.GrSLit
open CFSG
open Subgroup
variable {X : Type*} [Group X]

public theorem _root_.CFSG.ComponentClassification.UnbalancedGS.odd_card_map_pPrimeCore_two [Finite X] (H : Subgroup X) :
    Odd (Nat.card ((pPrimeCore 2 H).map H.subtype)) := by
  rw [Subgroup.card_map_of_injective H.subtype_injective]
  exact Nat.coprime_two_left.mp (pPrimeCore_coprime_card (p := 2) (G := H))

end CFSG.ComponentClassification.GrSLit

namespace CFSG

public theorem eq_or_eq_inv_of_mem_zpowers_of_pow_three {H : Type*} [Group H] {a b : H}
    (ha : a ^ 3 = 1) (hb : b ∈ Subgroup.zpowers a) (hb1 : b ≠ 1) :
    b = a ∨ b = a⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hz : a ^ (3 : ℤ) = 1 := by simpa using ha
  have hk' : a ^ (k % 3) = b := by rw [← zpow_eq_zpow_emod k hz]; exact hk
  have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  have hge : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  interval_cases h : k % 3
  · exfalso; apply hb1; rw [← hk', zpow_zero]
  · left; rw [← hk', zpow_one]
  · right
    rw [← hk', zpow_two]
    have h3 : a * a * a = 1 := by
      simpa [pow_succ, pow_two, mul_assoc] using ha
    have h2 : a * a = a⁻¹ := by
      have := congrArg (fun x => x * a⁻¹) h3
      simpa [mul_assoc] using this
    exact h2

end CFSG

namespace CFSG.ComponentClassification.HarrisLit.L33.E2

public theorem _root_.CFSG.ComponentClassification.BMCase.gmat_pPrimeCore_eq_bot_of_mulEquiv {A B : Type*} [Group A] [Group B] (E : A ≃* B)
    (h : pPrimeCore 2 B = ⊥) : pPrimeCore 2 A = ⊥ := by
  have h1 := pPrimeCore_map_iso 2 E
  rw [h] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ E.injective).mp h1

end CFSG.ComponentClassification.HarrisLit.L33.E2

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem _root_.CFSG.RankThree.PartTwo.Sec13.F135Last.r3L1_pPrimeCore_eq_bot_of_normal {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    (hX : CFSG.pPrimeCore p X = ⊥) (Y : Subgroup X) [Y.Normal] : CFSG.pPrimeCore p ↥Y = ⊥ := by
  have : ((CFSG.pPrimeCore p ↥Y).map Y.subtype).Normal := inferInstance
  have hcop : Nat.Coprime p (Nat.card ((CFSG.pPrimeCore p ↥Y).map Y.subtype)) := by
    rw [Subgroup.card_map_of_injective Y.subtype_injective]
    exact CFSG.pPrimeCore_coprime_card
  have hbot := (CFSG.pPrimeCore_eq_bot_iff (p := p) (G := X)).1 hX _ inferInstance hcop
  exact (Subgroup.map_eq_bot_iff_of_injective _ Y.subtype_injective).1 hbot

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.OddStandard.ThmC.O2.A8

public theorem oc_odd_card (L : Type) [Group L] [Finite L] : Odd (Nat.card (pPrimeCore 2 L)) :=
  Nat.coprime_two_left.1 pPrimeCore_coprime_card

end CFSG.OddStandard.ThmC.O2.A8

namespace CFSG.HardMathSupport.Solomon.Coordinator

public theorem i1021_exists_prime_ne {X : Type} [Group X] [Finite X] {q : ℕ} {Y : Subgroup X}
    (hY : ¬ IsPGroup q Y) : ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ Nat.card Y := by
  by_contra hno
  push Not at hno
  apply hY
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_)
  intro d hd hdd
  by_contra hne
  exact hno d hd hne hdd

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem bc_ker_le {F P : Subgroup X} (hPF : P ≤ F) :
    ((QuotientGroup.mk' (pPrimeCore 2 ↥F)).comp (Subgroup.inclusion hPF)).ker ≤
      pPrimeCore 2 ↥P := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set φ := (QuotientGroup.mk' (pPrimeCore 2 ↥F)).comp (Subgroup.inclusion hPF)
  have hodd : Nat.Coprime 2 (Nat.card φ.ker) := by
    let g : φ.ker →* pPrimeCore 2 ↥F :=
      { toFun := fun a => ⟨Subgroup.inclusion hPF (a : ↥P), by
          have h := a.2
          rw [MonoidHom.mem_ker] at h
          exact (QuotientGroup.eq_one_iff _).1 h⟩
        map_one' := rfl
        map_mul' := fun a b => rfl }
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      have := congrArg (fun y : pPrimeCore 2 ↥F => ((y : ↥F) : X)) hab
      exact this
    exact Nat.Coprime.coprime_dvd_right (Subgroup.card_dvd_of_injective g hg)
      pPrimeCore_coprime_card
  exact le_sSup ⟨inferInstance, hodd⟩

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.GLS.TwoThin

end CFSG.GH74.GLS.TwoThin

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section8

public theorem card_pPrimeCore_subgroupOf {X : Type*} [Group X] [Finite X]
    {M K : Subgroup X} (hKM : K ≤ M) (p : ℕ) :
    Nat.card (CFSG.pPrimeCore p ↥(K.subgroupOf M)) =
      Nat.card (CFSG.pPrimeCore p ↥K) := by
  let e : ↥(K.subgroupOf M) ≃* ↥K := Subgroup.subgroupOfEquivOfLe hKM
  rw [← CFSG.pPrimeCore_map_iso p e]
  exact (Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective).symm

end CFSG.LocalAnalysis.AGL81TheoremCD.Section8

namespace CFSG.EvenSmallLie.CatalogOrders

public theorem mem_of_prime_dvd {p N : ℕ} (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, x.1.Prime)
    (hN : (l.map fun x => x.1 ^ x.2).prod = N) (hp : p.Prime) (h : p ∣ N) :
    p ∈ l.map Prod.fst :=
  mem_of_prime_dvd_prod_pow hp l hl (hN ▸ h)

end CFSG.EvenSmallLie.CatalogOrders

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.OddStandard.Solomon75

namespace CFSG.ComponentClassification.Burgoyne.C
open CFSG
open Subgroup
open scoped commutatorElement MatrixGroups
variable {R : Type*} [Group R] [Finite R]

public theorem _root_.CFSG.ComponentClassification.FooteLit.not_mem_pPrimeCore_two_of_orderOf {a : R} (ha : orderOf a = 2) : a ∉ pPrimeCore 2 R := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hmem
  have hdvd : orderOf (⟨a, hmem⟩ : pPrimeCore 2 R) ∣ Nat.card (pPrimeCore 2 R) :=
    orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk, ha] at hdvd
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 pPrimeCore_coprime_card hdvd

end CFSG.ComponentClassification.Burgoyne.C

namespace CFSG.ComponentClassification.HarrisLit.T1.P58b
open CFSG
open Subgroup
variable {K : Type} [Group K] [Finite K]

public theorem _root_.CFSG.OddStandard.HigherRank.F3.Ident.orderOf_mk_pPrimeCore_two {z : K} (hz : orderOf z = 2) :
    orderOf (QuotientGroup.mk' (pPrimeCore 2 K) z) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · have hz2 : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    rw [← map_pow, hz2, map_one]
  · intro h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    have h2 : orderOf z ∣ Nat.card ↥(pPrimeCore 2 K) := by
      rw [← Subgroup.orderOf_mk z h1]
      exact orderOf_dvd_natCard _
    rw [hz] at h2
    exact (Nat.prime_two.coprime_iff_not_dvd.mp pPrimeCore_coprime_card) h2

end CFSG.ComponentClassification.HarrisLit.T1.P58b

namespace CFSG.ComponentClassification.UnbalancedCorr
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem nested_le_normalizer_map_pPrimeCore (T : Subgroup G) :
    T ≤ normalizer (((pPrimeCore 2 ↥T).map T.subtype : Subgroup G) : Set G) := by
  have hle : (pPrimeCore 2 ↥T).map T.subtype ≤ T := map_subtype_le _
  rw [← normal_subgroupOf_iff_le_normalizer hle]
  have h : ((pPrimeCore 2 ↥T).map T.subtype).subgroupOf T = pPrimeCore 2 ↥T :=
    comap_map_eq_self_of_injective T.subtype_injective _
  rw [h]
  infer_instance

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.GH74.GLS.Th2.Obs

public theorem _root_.CFSG.ComponentClassification.HarrisLit.L415.pPrimeCore_eq_bot_of_simple_even {C : Type*} [Group C] [Finite C] (hs : IsSimpleGroup C)
    (heven : 2 ∣ Nat.card C) : pPrimeCore 2 C = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (pPrimeCore 2 C) with h | h
  · exact h
  · exfalso
    have hodd : Odd (Nat.card (pPrimeCore 2 C)) := Nat.coprime_two_left.1 pPrimeCore_coprime_card
    rw [h, Subgroup.card_top] at hodd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 heven)

end CFSG.GH74.GLS.Th2.Obs

namespace CFSG.ComponentClassification.SolMax.SwapP2
open CFSG
open Subgroup
variable {X : Type} [Group X]

public theorem ya_odd_card_core [Finite X] (R : Subgroup X) :
    Odd (Nat.card ((pPrimeCore 2 ↥R).map R.subtype)) := by
  rw [Subgroup.card_map_of_injective R.subtype_injective]
  exact Nat.coprime_two_left.mp pPrimeCore_coprime_card

end CFSG.ComponentClassification.SolMax.SwapP2

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.MI.pPrimeCore_coprime_card_any (p : ℕ) (G : Type*) [Group G] [Finite G] :
    Nat.Coprime p (Nat.card (pPrimeCore p G)) := by
  refine Nat.coprime_of_dvd fun q hq hqp => ?_
  have : Fact q.Prime := ⟨hq⟩
  have hle : pPrimeCore p G ≤ pPrimeCore q G :=
    sSup_le fun N hN =>
      le_sSup (show N ∈ {K : Subgroup G | K.Normal ∧ Nat.Coprime q (Nat.card K)} from
        ⟨hN.1, Nat.Coprime.coprime_dvd_left hqp hN.2⟩)
  intro hqd
  exact (hq.coprime_iff_not_dvd).1 (pPrimeCore_coprime_card (p := q) (G := G))
    (hqd.trans (Subgroup.card_dvd_of_le hle))

end CFSG

namespace CFSG.ComponentClassification.GrSLit.L34HeldCenter
open CFSG
open Subgroup
variable {J : Type*} [Group J] [Finite J]

public theorem not_two_dvd_card_pPrimeCore : ¬ 2 ∣ Nat.card (pPrimeCore 2 J) :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 pPrimeCore_coprime_card

end CFSG.ComponentClassification.GrSLit.L34HeldCenter

namespace CFSG.ClassicalInvolution.ModelFacts

public theorem nonempty_ringEquiv_of_natCard_eq {F F' : Type} [Field F] [Field F'] [Finite F]
    [Finite F'] (h : Nat.card F = Nat.card F') : Nonempty (F ≃+* F') := by
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  exact ⟨FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h])⟩

end CFSG.ClassicalInvolution.ModelFacts

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement

public theorem center_quot_pPrimeCore_eq_bot_congr {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (h : center (A ⧸ pPrimeCore 2 A) = ⊥) : center (B ⧸ pPrimeCore 2 B) = ⊥ := by
  rw [← Subgroup.map_center_eq (QuotientGroup.congr _ _ e (pPrimeCore_map_iso 2 e)), h,
    Subgroup.map_bot]

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75

public theorem card_quot_pPrimeCore_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card (A ⧸ pPrimeCore 2 A) = Nat.card (B ⧸ pPrimeCore 2 B) :=
  Nat.card_congr (QuotientGroup.congr _ _ e (pPrimeCore_map_iso 2 e)).toEquiv

end CFSG.OddStandard.Solomon75

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public theorem covtbar_not_dvd_card (Γ : Type) [Group Γ] [Finite Γ] :
    ¬ 3 ∣ Nat.card (CFSG.pPrimeCore 3 Γ) :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 CFSG.pPrimeCore_coprime_card

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.ComponentClassification.GHarris
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Semidihedral.FixedCoreNontrivial.inf_pPrimeCore_eq_bot_of_isPGroup {P : Subgroup G} (hP : IsPGroup 2 P) :
    P ⊓ pPrimeCore 2 G = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hcop : Nat.Coprime (Nat.card P) (Nat.card (pPrimeCore 2 G)) := by
    rw [hk]
    exact Nat.Coprime.pow_left k pPrimeCore_coprime_card
  rw [← card_eq_one]
  exact Nat.eq_one_of_dvd_coprimes hcop (card_dvd_of_le inf_le_left)
    (card_dvd_of_le inf_le_right)

end CFSG.ComponentClassification.GHarris

namespace CFSG.GH74.Uniqueness.SU.SU8.Setup
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GH74.Uniqueness.SU.SU7.Bar.odd_pPrimeCore (H : Subgroup G) : Odd (Nat.card (pPrimeCore 2 ↥H)) :=
  Nat.coprime_two_left.mp (CFSG.pPrimeCore_coprime_card (G := ↥H) (p := 2))

end CFSG.GH74.Uniqueness.SU.SU8.Setup

namespace CFSG.GH74.GLS.Th2.Bal

public theorem eq_one_of_sq_of_mem_pPrimeCore {X : Type*} [Group X] [Finite X] {h : X} (h2 : h * h = 1)
    (hO : h ∈ pPrimeCore 2 X) : h = 1 := by
  have hcop : Nat.Coprime 2 (Nat.card (pPrimeCore 2 X)) := pPrimeCore_coprime_card
  have hdvd : orderOf (⟨h, hO⟩ : pPrimeCore 2 X) ∣ Nat.card (pPrimeCore 2 X) :=
    orderOf_dvd_natCard _
  have h2' : orderOf (⟨h, hO⟩ : pPrimeCore 2 X) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    simpa [sq] using h2
  have h1 : orderOf (⟨h, hO⟩ : pPrimeCore 2 X) = 1 := by
    have : Nat.Coprime (orderOf (⟨h, hO⟩ : pPrimeCore 2 X)) (Nat.card (pPrimeCore 2 X)) := by
      refine Nat.Coprime.coprime_dvd_left h2' hcop
    exact Nat.Coprime.eq_one_of_dvd this hdvd
  have := orderOf_eq_one_iff.mp h1
  exact congrArg Subtype.val this

end CFSG.GH74.GLS.Th2.Bal

namespace CFSG.GH74.M12

public theorem factorization_192_two : Nat.factorization 192 2 = 6 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have h : (192 : ℕ) = 2 ^ 6 * 3 := by norm_num
  rw [h, Nat.multiplicity_mul (by norm_num) (by norm_num), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by norm_num)]

end CFSG.GH74.M12

namespace CFSG.HardMathSupport.Solomon.Coordinator

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.RankThree.PartTwo.Sec21
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.FooteLit.pPrimeCore_two_eq_bot_of_isSimpleGroup [Finite G] [IsSimpleGroup G] {z : G}
    (hz : orderOf z = 2) : CFSG.pPrimeCore 2 G = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (CFSG.pPrimeCore 2 G).Normal := CFSG.pPrimeCore_normal
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.pPrimeCore 2 G) with h | h
  · exact h
  · exfalso
    have hcop := CFSG.pPrimeCore_coprime_card (p := 2) (G := G)
    rw [h, Subgroup.card_top] at hcop
    have h2 : 2 ∣ Nat.card G := hz ▸ orderOf_dvd_natCard z
    rw [Nat.Coprime, Nat.gcd_eq_left h2] at hcop
    exact absurd hcop (by norm_num)

end CFSG.RankThree.PartTwo.Sec21

namespace CFSG.SignalizerFunctorTheorem.NonLocal

public theorem _root_.CFSG.charP_two_of_card_two' {k : Type} [Field k] (hk : Nat.card k = 2) : CharP k 2 := by
  have : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype k := Fintype.ofFinite k
  have hk' : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card]; exact hk
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_card_eq_prime hk'

end CFSG.SignalizerFunctorTheorem.NonLocal

namespace CFSG.GH74.GLS.C3.Layer1.Bk.PU4
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

public theorem _root_.CFSG.ComponentClassification.GSThmB.Pump516.map_ne_one_of_orderOf_eq_two {w : K} (hw : orderOf w = 2) :
    QuotientGroup.mk' (pPrimeCore 2 K) w ≠ 1 := by
  intro h1
  have hwO : w ∈ pPrimeCore 2 K := (QuotientGroup.eq_one_iff w).1 h1
  have h2 : orderOf w ∣ Nat.card (pPrimeCore 2 K) := by
    have := Subgroup.orderOf_dvd_natCard (pPrimeCore 2 K) hwO
    simpa [Subgroup.orderOf_coe] using this
  rw [hw] at h2
  exact (Nat.not_even_iff_odd.2 Stage2.Signalizer.Odd87.SubAbs.pPrimeCore_odd) (even_iff_two_dvd.2 h2)

end CFSG.GH74.GLS.C3.Layer1.Bk.PU4

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.Sol78.center_isPGroup_two [Finite G] (hO : pPrimeCore 2 G = ⊥) :
    IsPGroup 2 ↥(center G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isPGroup_of_nilpotent_normal (center G) inferInstance CommGroup.isNilpotent hO

end CFSG.ComponentClassification.HarrisLit

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small
open Subgroup
variable {Hh : Type} [Group Hh] [Finite Hh]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UCK.UC46.not_dvd_card_pPrimeCore_three : ¬ 3 ∣ Nat.card (CFSG.pPrimeCore 3 Hh) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp CFSG.pPrimeCore_coprime_card

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem ker_le_pPrimeCore {T K : Subgroup G} (hTK : T ≤ K) :
    ((QuotientGroup.mk' (pPrimeCore 2 K)).comp (Subgroup.inclusion hTK)).ker ≤ pPrimeCore 2 T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ψ := (QuotientGroup.mk' (pPrimeCore 2 K)).comp (Subgroup.inclusion hTK) with hψ
  have hmap : ψ.ker.map (Subgroup.inclusion hTK) ≤ pPrimeCore 2 K := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (QuotientGroup.mk' (pPrimeCore 2 K)) (Subgroup.inclusion hTK x) = 1 := hx
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have hcop : Nat.Coprime 2 (Nat.card ψ.ker) := by
    rw [← Subgroup.card_map_of_injective (Subgroup.inclusion_injective hTK)]
    exact Nat.Coprime.coprime_dvd_right (Subgroup.card_dvd_of_le hmap)
      (pPrimeCore_coprime_card (p := 2) (G := ↥K))
  exact le_sSup ⟨ψ.normal_ker, hcop⟩

end CFSG.ComponentClassification.FooteLit

namespace CFSG.GH74.Generic.BProg.B2.Thm2Comp
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_isPGroup {M : Subgroup G} {E : Subgroup ↥M} (hE : IsPGroup 2 ↥E) :
    ∀ x ∈ E, QuotientGroup.mk' (pPrimeCore 2 ↥M) x = 1 → x = 1 := by
  obtain ⟨n, hn⟩ := hE.exists_card_eq
  have hcop : Nat.Coprime (Nat.card ↥E) (Nat.card ↥(pPrimeCore 2 ↥M)) := by
    rw [hn]
    exact Nat.Coprime.pow_left n pPrimeCore_coprime_card
  intro x hx hx1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx1
  have hdisj := Subgroup.disjoint_of_coprime_natCard hcop
  have : x ∈ E ⊓ pPrimeCore 2 ↥M := ⟨hx, hx1⟩
  rw [hdisj.eq_bot, Subgroup.mem_bot] at this
  exact this

end CFSG.GH74.Generic.BProg.B2.Thm2Comp

namespace CFSG.GH74.Generic.BProg.B3.S3Sec29I1

public theorem eq_one_of_mem_pPrimeCore {X : Type} [Group X] [Finite X] {g : X}
    (hg : g ∈ pPrimeCore 2 X) (h2 : ∃ n : ℕ, orderOf g = 2 ^ n) : g = 1 := by
  obtain ⟨n, hn⟩ := h2
  have hdvd : orderOf g ∣ Nat.card (pPrimeCore 2 X) := Subgroup.orderOf_dvd_natCard _ hg
  have hcop : Nat.Coprime 2 (Nat.card (pPrimeCore 2 X)) := CFSG.pPrimeCore_coprime_card
  have h1 : orderOf g = 1 := by
    rw [hn] at hdvd ⊢
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left n hcop) hdvd
    exact this
  exact orderOf_eq_one_iff.1 h1

end CFSG.GH74.Generic.BProg.B3.S3Sec29I1

namespace CFSG.ComponentClassification.HarrisLit.T1.F3L226S
open CFSG
open Subgroup
open scoped MatrixGroups commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem eq_one_of_mem_pPrimeCore {K : Subgroup X} {x : ↥K} (hx : x ∈ pPrimeCore 2 ↥K) {n : ℕ}
    (hxn : x ^ 2 ^ n = 1) : x = 1 := by
  have hodd := OddStandard.ThmC.O2.A8.oc_odd_card ↥K
  have h1 : orderOf (⟨x, hx⟩ : ↥(pPrimeCore 2 ↥K)) ∣ 2 ^ n :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hxn))
  have h2 : orderOf (⟨x, hx⟩ : ↥(pPrimeCore 2 ↥K)) ∣ Nat.card ↥(pPrimeCore 2 ↥K) :=
    orderOf_dvd_natCard _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  rcases j with _ | j
  · rw [pow_zero, orderOf_eq_one_iff] at hj
    exact congrArg Subtype.val hj
  · exfalso
    rw [hj, pow_succ] at h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_left 2 _) h2))

end CFSG.ComponentClassification.HarrisLit.T1.F3L226S

namespace CFSG.ComponentClassification.Burgoyne.C

public theorem odd_card_pPrimeCore {R : Type*} [Group R] [Finite R] : Odd (Nat.card (pPrimeCore 2 R)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.coprime_two_left.mp pPrimeCore_coprime_card

end CFSG.ComponentClassification.Burgoyne.C

namespace CFSG.ComponentClassification.GSThmB.X11

public theorem odd_orderOf_of_mem_core {L : Type*} [Group L] [Finite L] {u : L}
    (hu : u ∈ pPrimeCore 2 L) : Odd (orderOf u) := by
  have h1 := orderOf_dvd_natCard (⟨u, hu⟩ : ↥(pPrimeCore 2 L))
  rw [Subgroup.orderOf_mk] at h1
  have h2 : ¬ 2 ∣ Nat.card (pPrimeCore 2 L) :=
    (Nat.prime_two.coprime_iff_not_dvd).mp (pPrimeCore_coprime_card (p := 2) (G := L))
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  exact fun h3 => h2 (h3.trans h1)

end CFSG.ComponentClassification.GSThmB.X11

namespace CFSG.RankThree.PartTwo.Sec20
open Subgroup
variable {X : Type*} [Group X]

open scoped Pointwise in
public theorem natCard_sup_le {R S : Subgroup X} (h : ∀ p ∈ R, ∀ q ∈ S, p * q = q * p) :
    Nat.card ↥(R ⊔ S) ≤ Nat.card R * Nat.card S := by
  have hRS : R ≤ centralizer (S : Set X) := fun p hp =>
    mem_centralizer_iff.2 fun q hq => (h p hp q hq).symm
  have hcoe : ((R ⊔ S : Subgroup X) : Set X) = (R : Set X) * S :=
    coe_mul_of_left_le_normalizer_right R S (hRS.trans (centralizer_le_normalizer _))
  calc Nat.card ↥(R ⊔ S) = Nat.card (((R ⊔ S : Subgroup X) : Set X)) := rfl
    _ = Nat.card ((R : Set X) * S : Set X) := by rw [hcoe]
    _ ≤ Nat.card (R : Set X) * Nat.card (S : Set X) := Set.natCard_mul_le

end CFSG.RankThree.PartTwo.Sec20

namespace CFSG.Quasithin.F53Mod

public theorem card_lt_of_ne_top {G : Type*} [Group G] [Finite G] {U : Subgroup G} (h : U ≠ ⊤) :
    Nat.card U < Nat.card G := by
  have h1 := Subgroup.card_mul_index U
  have h2 : U.index ≠ 1 := fun h' => h (Subgroup.index_eq_one.mp h')
  have h3 : U.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h4 : 0 < Nat.card U := Nat.card_pos
  nlinarith [Nat.pos_of_ne_zero h3, show 2 ≤ U.index by omega]

end CFSG.Quasithin.F53Mod

namespace CFSG.Quasithin.H13.KGAutCover

public theorem card_eq_of_odd_index {M : Type*} [Group M] [Finite M] {U : Subgroup M} {k m : ℕ}
    (hU : IsPGroup 2 U) (hUi : ¬ 2 ∣ U.index) (hM : Nat.card M = 2 ^ k * m) (hm : ¬ 2 ∣ m) :
    Nat.card U = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj⟩ := hU.exists_card_eq
  have h1 := Subgroup.card_mul_index U
  rw [hj, hM] at h1
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  have hi0 : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 := congrArg (multiplicity 2) h1
  rw [Nat.multiplicity_mul (by positivity) hi0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hUi, Nat.multiplicity_mul (by positivity) hm0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hm] at h2
  simp only [add_zero] at h2
  rw [hj, h2]

end CFSG.Quasithin.H13.KGAutCover

namespace CFSG.GH74.Generic.BProg.B2.T1KleM
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem eq_one_of_mem_pPrimeCore {c : X} (hc : c ∈ pPrimeCore 2 X) {n : ℕ} (hcn : c ^ (2 ^ n) = 1) :
    c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : orderOf c ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hcn
  have h2 : orderOf c ∣ Nat.card (pPrimeCore 2 X) := Subgroup.orderOf_dvd_natCard _ hc
  have h3 : orderOf c = 1 :=
    Nat.eq_one_of_dvd_coprimes ((CFSG.pPrimeCore_coprime_card (p := 2) (G := X)).pow_left n) h1 h2
  exact orderOf_eq_one_iff.1 h3

end CFSG.GH74.Generic.BProg.B2.T1KleM

namespace CFSG.ComponentClassification.CatFactsL4U4
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H]

public theorem _root_.CFSG.ComponentClassification.SolMax.odd_orderOf_of_mem_oddCoreIn {K : Subgroup H} {z : H}
    (hz : z ∈ (pPrimeCore 2 K).map K.subtype) : Odd (orderOf z) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy, rfl⟩ := hz
  have hcop : Nat.Coprime 2 (Nat.card (pPrimeCore 2 K)) := pPrimeCore_coprime_card
  have hodd : Odd (Nat.card (pPrimeCore 2 K)) :=
    Nat.odd_iff.2 (by
      rcases Nat.even_or_odd (Nat.card (pPrimeCore 2 K)) with he | ho
      · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.1 he) hcop)
          (by norm_num)
      · exact Nat.odd_iff.1 ho)
  have h1 : orderOf (y : H) = orderOf (⟨y, hy⟩ : pPrimeCore 2 K) :=
    (Subgroup.orderOf_coe y).trans (Subgroup.orderOf_coe (⟨y, hy⟩ : pPrimeCore 2 K))
  rw [subtype_apply, h1]
  exact Odd.of_dvd_nat hodd (orderOf_dvd_natCard _)

end CFSG.ComponentClassification.CatFactsL4U4

namespace CFSG.Semidihedral.FixedCoreNontrivial
variable {E : Type} [Group E]

public theorem injOn_mk_of_isPGroup [Finite E] {P : Subgroup E} (hP : IsPGroup 2 P) :
    Set.InjOn (QuotientGroup.mk' (CFSG.pPrimeCore 2 E)) P := by
  intro x hx y hy hxy
  have h : x⁻¹ * y ∈ CFSG.pPrimeCore 2 E := (QuotientGroup.eq).mp hxy
  have hP' : x⁻¹ * y ∈ P := P.mul_mem (P.inv_mem hx) hy
  have h1 : x⁻¹ * y ∈ P ⊓ CFSG.pPrimeCore 2 E := Subgroup.mem_inf.mpr ⟨hP', h⟩
  rw [inf_pPrimeCore_eq_bot_of_isPGroup hP, Subgroup.mem_bot] at h1
  exact (inv_mul_eq_one.mp h1)

end CFSG.Semidihedral.FixedCoreNontrivial

namespace CFSG.ComponentClassification.GrSLit.L34HeldCenter
open CFSG
open Subgroup
variable {J : Type*} [Group J] [Finite J]

public theorem eq_one_of_mem_pPrimeCore {x : J} (hx : x ∈ pPrimeCore 2 J) {k : ℕ} (hk : x ^ 2 ^ k = 1) :
    x = 1 := by
  obtain ⟨i, -, hix⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hk)
  have h2 : orderOf x ∣ Nat.card (pPrimeCore 2 J) := Subgroup.orderOf_dvd_natCard _ hx
  cases i with
  | zero => rwa [pow_zero, orderOf_eq_one_iff] at hix
  | succ i =>
    rw [hix] at h2
    exact absurd ((dvd_pow_self 2 (Nat.succ_ne_zero i)).trans h2) not_two_dvd_card_pPrimeCore

end CFSG.ComponentClassification.GrSLit.L34HeldCenter

namespace CFSG.OddStandard.Solomon75.Sec6L51B
open Subgroup
open CFSG
open scoped commutatorElement

public theorem isPGroup_center_of_pPrimeCore_eq_bot {Q : Type} [Group Q] [Finite Q]
    (hO : pPrimeCore 2 Q = ⊥) : IsPGroup 2 ↥(center Q) := by
  intro z
  have hz0 : orderOf (z : Q) ≠ 0 := (orderOf_pos (z : Q)).ne'
  obtain ⟨a, m, hm, hdec⟩ := Nat.exists_eq_two_pow_mul_odd hz0
  have hyc : (z : Q) ^ (2 ^ a) ∈ center Q := (center Q).pow_mem z.2 _
  have hyo : orderOf ((z : Q) ^ (2 ^ a)) = m := by
    rw [orderOf_pow_of_dvd (by positivity) (by rw [hdec]; exact dvd_mul_right _ _), hdec]
    exact Nat.mul_div_cancel_left m (by positivity)
  have hN : (zpowers ((z : Q) ^ (2 ^ a))).Normal :=
    Subgroup.normal_of_le_center ((zpowers_le (G := Q)).2 hyc)
  have hbot : zpowers ((z : Q) ^ (2 ^ a)) = ⊥ := by
    refine (pPrimeCore_eq_bot_iff.1 hO) _ hN ?_
    rw [Nat.card_zpowers, hyo]
    exact Nat.coprime_two_left.2 hm
  have h1 : (z : Q) ^ (2 ^ a) = 1 := by
    have := Subgroup.mem_zpowers ((z : Q) ^ (2 ^ a))
    rwa [hbot, Subgroup.mem_bot] at this
  exact ⟨a, Subtype.ext (by simpa using h1)⟩

end CFSG.OddStandard.Solomon75.Sec6L51B

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

public theorem pPrimeCore_eq_bot_of_simple {z : G} (hz : orderOf z = 2) : pPrimeCore 2 G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (pPrimeCore 2 G) with h | h
  · exact h
  · exfalso
    have hdvd := Subgroup.orderOf_dvd_natCard (pPrimeCore 2 G) (h ▸ mem_top z)
    rw [hz] at hdvd
    exact absurd hdvd (Nat.prime_two.coprime_iff_not_dvd.mp pPrimeCore_coprime_card)

end CFSG.ComponentClassification.HarrisLit

namespace CFSG.CGT.Foote81L6.Normalizer

public theorem map_pPrimeCore_le {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] :
    (pPrimeCore 2 N).map N.subtype ≤ pPrimeCore 2 G := by
  refine le_sSup ⟨ConjAct.normal_of_characteristic_of_normal, ?_⟩
  rw [Subgroup.card_map_of_injective N.subtype_injective]
  exact pPrimeCore_coprime_card

end CFSG.CGT.Foote81L6.Normalizer
