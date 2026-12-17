module

public import CFSG.Quasithin.Vol2.Ch11SecU1Mem2
public import CFSG.Quasithin.Background.E3ClosedTwo
public import CFSG.Quasithin.Vol2.Ch11SecU1Defs
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Defs

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecU1

open CFSG.Open CFSG.Quasithin

theorem componentMember_holds : ComponentMember := by
  intro G _ _ T A L₀ hT hAT hA hs hnab hτN hL hidx
  set τ := E1.tauOf ⊤ T A with hτdef
  have hτT : τ ≤ T := E1.tauOf_le _ _ _
  have hT2 : IsPGroup 2 T := hT.2.1
  have hAτ : A ≤ τ := le_sup_left.trans (E1.le_tauOf hT hAT hA)
  set K := L₀ ⊔ τ with hKdef
  have hLK : L₀ ≤ K := le_sup_left
  have hτK : τ ≤ K := le_sup_right
  have hAK : A ≤ K := hAτ.trans hτK
  have hKN : K ≤ Subgroup.normalizer (L₀ : Set G) := sup_le Subgroup.le_normalizer hτN
  have hSyl : IsSylowIn 2 (T ⊓ K) K := E2.E22N.E111R.isSylowIn_inf_sup hT2 hτT hτN hL
  refine ⟨le_top, le_inf hτT hτK, hSyl, Or.inr ?_⟩
  set L := L₀.subgroupOf K with hLdef
  set C := (Subgroup.centralizer (L₀ : Set G)).subgroupOf K with hCdef
  have hLn : L.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hLK).mpr hKN
  have hCn : C.Normal := by
    refine ⟨fun c hc g => ?_⟩
    rw [hCdef, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff] at hc ⊢
    intro h hh
    have hg : (g : G)⁻¹ ∈ Subgroup.normalizer (L₀ : Set G) := hKN (K.inv_mem g.2)
    have hh' : (g : G)⁻¹ * h * (g : G)⁻¹⁻¹ ∈ L₀ := (Subgroup.mem_normalizer_iff.mp hg h).mp hh
    have h1 := hc _ hh'
    rw [inv_inv] at h1
    push_cast
    calc h * ((g : G) * c * (g : G)⁻¹) = g * ((g : G)⁻¹ * h * g * c) * (g : G)⁻¹ := by group
      _ = g * (c * ((g : G)⁻¹ * h * g)) * (g : G)⁻¹ := by rw [h1]
      _ = g * c * (g : G)⁻¹ * h := by group
  have : IsSimpleGroup ↥L := (Subgroup.subgroupOfEquivOfLe hLK).isSimpleGroup
  have hnabL : ∃ a b : ↥L, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hnab
    let e := (Subgroup.subgroupOfEquivOfLe hLK).symm
    exact ⟨e a, e b, fun h => hab (e.injective (by rw [map_mul, map_mul, h]))⟩
  have hZ := HardMathSupport.Solomon.Coordinator.b3Lie_center_eq_bot hnab
  have hLC : L ⊓ C = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    obtain ⟨hxL, hxC⟩ := Subgroup.mem_inf.mp hx
    rw [hLdef, Subgroup.mem_subgroupOf] at hxL
    rw [hCdef, Subgroup.mem_subgroupOf] at hxC
    have hc : (⟨x, hxL⟩ : ↥L₀) ∈ Subgroup.center ↥L₀ := Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC y y.2)
    rw [hZ, Subgroup.mem_bot] at hc
    have h1 : (x : G) = 1 := by simpa using congrArg Subtype.val hc
    exact Subgroup.mem_bot.mpr (Subtype.ext h1)
  have hcent : ∀ q : ↥K, (∀ l ∈ L, l * q = q * l) → q ∈ C := fun q h => by
    rw [hCdef, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val (h ⟨y, hLK hy⟩ (by rw [hLdef, Subgroup.mem_subgroupOf]; exact hy))
  have hτ' : IsPGroup 2 ↥(τ.subgroupOf K) :=
    (hT2.to_le hτT).comap_of_injective K.subtype K.subtype_injective
  have hsup : L ⊔ τ.subgroupOf K = ⊤ := (Subgroup.codisjoint_subgroupOf_sup L₀ τ).eq_top
  have htwo : ∀ q : ↥K, ∃ k : ℕ, q ^ 2 ^ k ∈ L := fun q => by
    have hq : q ∈ L ⊔ τ.subgroupOf K := hsup ▸ Subgroup.mem_top q
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hq
    obtain ⟨k, hk⟩ := hτ' ⟨z, hz⟩
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff y).mpr hy, one_mul, ← QuotientGroup.mk_pow,
      show z ^ 2 ^ k = 1 by simpa using congrArg Subtype.val hk, QuotientGroup.mk_one]
  have hAS := Comp.almostSimple_map hnabL hLC hcent htwo
  have hC2 : IsPGroup 2 C := Comp.isPGroup_two hLC htwo
  set φ := QuotientGroup.mk' C with hφdef
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective C
  have hker : φ.ker = C := QuotientGroup.ker_mk' C
  have hO2 : CFSG.Open.pCore 2 (↥K ⧸ C) = ⊥ :=
    le_bot_iff.mp (Timmesfeld.Bridge.pCore_le_solvableRadical.trans hAS.solvableRadical_eq_bot.le)
  have hZC : E1.IsTwoClosed ((CFSG.Open.pCore 2 (↥K ⧸ C)).comap φ) := by
    rw [hO2, MonoidHom.comap_bot, hker]
    exact ⟨C, ⟨le_rfl, hC2, by rw [Subgroup.relIndex_self]; norm_num⟩,
      by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  have hSylQ : IsSylowIn 2 ((T ⊓ K).subgroupOf K) ⊤ := by
    have h := (E1.isSylowIn_subgroupOf_iff (H := K) inf_le_right le_rfl).mpr hSyl
    rwa [Subgroup.subgroupOf_self] at h
  have hBS : A.subgroupOf K ≤ (T ⊓ K).subgroupOf K := fun x hx => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact ⟨hAT hx, hAK hx⟩
  have hB : (A.subgroupOf K).map φ ≠ ⊥ := by
    intro h
    rw [Subgroup.map_eq_bot_iff, hker] at h
    have hAC : A ≤ Subgroup.centralizer (L₀ : Set G) := fun a ha =>
      h (show (⟨a, hAK ha⟩ : ↥K) ∈ A.subgroupOf K from ha)
    rw [inf_eq_left.mpr hAC, Subgroup.relIndex_self] at hidx
    omega
  have hCS : C ≤ (T ⊓ K).subgroupOf K := by
    have h2 := pCoreOf_le_of_isSylowTwoOf hSylQ
    rw [B6.pCoreOf_top] at h2
    exact (CFSG.LieType.BorelTits.le_pCore 2 hCn hC2).trans h2
  have hres : twoResidual (⊤ : Subgroup ↥K) = perfectCore (⊤ : Subgroup ↥K) :=
    E1.twoResidual_eq_perfectCore_of_surjective φ hφ hSylQ
      (fun M hSM hM => by rwa [hker, sup_eq_left.mpr (hCS.trans hSM)] at hM)
      (by rw [hAS.twoResidual_eq, hAS.perfectCore_eq])
  refine ⟨E1.eTwo_of_surjective φ hφ hZC hSylQ.2.1 hBS hres (hAS.eTwo hB), ?_⟩
  rw [← E1.card_barRad_eq_of_surjective φ hφ (E1.isSolvable_ker_of_isTwoClosed φ hZC)]
  unfold E1.barRad
  rw [Subgroup.card_map_of_injective (by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hAS.solvableRadical_eq_bot]),
    ← Subgroup.relIndex_ker, hker,
    ← Subgroup.relIndex_map_map_of_injective _ _ K.subtype_injective,
    Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hAK,
    ← Subgroup.inf_relIndex_right, inf_assoc, inf_eq_right.mpr hAK,
    inf_comm (Subgroup.centralizer (L₀ : Set G)) A, hidx]
  norm_num

end CFSG.Quasithin.Vol2.Ch11.SecU1
