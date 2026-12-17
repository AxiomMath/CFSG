
module

public import CFSG.Quasithin.Vol2.Ch1Quotient

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique

variable {G : Type} [Group G] [Finite G]

@[expose] def modO2Image (H L : Subgroup G) : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H) :=
  (L.subgroupOf H).map (QuotientGroup.mk' (CFSG.pCore 2 ↥H))

theorem modO2Image_bijOn (H : Subgroup G) :
    Set.BijOn (modO2Image H) (cComp H) (cComp (⊤ : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H))) := by
  have : (CFSG.pCore 2 ↥H).Normal := CFSG.pCore_normal
  exact (cComp_quotient_bijOn (CFSG.pCore 2 ↥H) (isSolvable_pCore_two_group ↥H)).comp
    (cComp_subgroupOf_bijOn H)

theorem modO2Image_mem_cComp {H L : Subgroup G} (hL : L ∈ cComp H) :
    modO2Image H L ∈ cComp (⊤ : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)) :=
  (modO2Image_bijOn H).mapsTo hL

theorem modO2Image_injOn (H : Subgroup G) : Set.InjOn (modO2Image H) (cComp H) :=
  (modO2Image_bijOn H).injOn

theorem exists_cComp_modO2Image_eq {H : Subgroup G}
    {K : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H)} (hK : K ∈ cComp (⊤ : Subgroup (↥H ⧸ CFSG.pCore 2 ↥H))) :
    ∃ L ∈ cComp H, modO2Image H L = K :=
  (modO2Image_bijOn H).surjOn hK

theorem exists_modO2_surjection {H L : Subgroup G} (hL : L ∈ cComp H) :
    ∃ ψ : ↥L →* ↥(modO2Image H L), Function.Surjective ψ ∧ ψ.ker = CFSG.pCore 2 ↥L := by
  have hLH : L ≤ H := le_of_mem_cComp hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hNn : (CFSG.pCore 2 ↥H).Normal := CFSG.pCore_normal
  set N := CFSG.pCore 2 ↥H with hN
  let φ : ↥L →* (↥H ⧸ N) := (QuotientGroup.mk' N).comp (Subgroup.inclusion hLH)
  have hrange : φ.range = modO2Image H L := by
    unfold modO2Image
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  have hker : φ.ker = CFSG.pCore 2 ↥L := by
    apply le_antisymm
    ·
      have hkp : IsPGroup 2 φ.ker := by
        intro x
        have hx : Subgroup.inclusion hLH (x : ↥L) ∈ N := by
          have := x.2
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff] at this
          exact this
        obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥H)) ⟨_, hx⟩
        refine ⟨k, Subtype.ext ?_⟩
        have h1 : (Subgroup.inclusion hLH (x : ↥L)) ^ 2 ^ k = 1 := congrArg Subtype.val hk
        rw [← map_pow] at h1
        exact (Subgroup.inclusion_injective hLH) (by simpa using h1)
      exact le_sSup ⟨inferInstance, hkp⟩
    ·
      intro x hx
      have hxG : (x : G) ∈ pCoreOf 2 L := by
        exact ⟨x, hx, rfl⟩
      have hxH : (x : G) ∈ pCoreOf 2 H :=
        A4.pCoreOf_le_of_subnormal 2 (subnormal_of_mem_cComp hL) hxG
      have hxH' : (x : G) ∈ (CFSG.pCore 2 ↥H).map H.subtype := by
        exact hxH
      obtain ⟨y, hy, hyx⟩ := hxH'
      have hy' : y = Subgroup.inclusion hLH x := Subtype.ext hyx
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, ← hy']
      exact hy
  refine ⟨((MulEquiv.subgroupCongr hrange).toMonoidHom).comp φ.rangeRestrict, ?_, ?_⟩
  · exact (MulEquiv.subgroupCongr hrange).surjective.comp φ.rangeRestrict_surjective
  · rw [MonoidHom.ker_comp_of_injective _ _ (MulEquiv.subgroupCongr hrange).injective,
      MonoidHom.ker_rangeRestrict, hker]

theorem modO2_mulEquiv {H L : Subgroup G} (hL : L ∈ cComp H) :
    Nonempty ((↥L ⧸ CFSG.pCore 2 ↥L) ≃* ↥(modO2Image H L)) := by
  obtain ⟨ψ, hsurj, hker⟩ := exists_modO2_surjection hL
  have hnorm : (CFSG.pCore 2 ↥L).Normal := CFSG.pCore_normal
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem modO2Image_inf_eq {X P K : Subgroup G} (hOP : pCoreOf 2 X ≤ P) :
    modO2Image X (P ⊓ K) = modO2Image X P ⊓ modO2Image X K := by
  apply le_antisymm
  · exact le_inf (Subgroup.map_mono fun x hx => (Subgroup.mem_subgroupOf.mp hx).1)
      (Subgroup.map_mono fun x hx => (Subgroup.mem_subgroupOf.mp hx).2)
  · rintro _ ⟨⟨p, hp, hpk⟩, ⟨k, hk, rfl⟩⟩
    replace hp : (p : G) ∈ P := Subgroup.mem_subgroupOf.mp hp
    replace hk : (k : G) ∈ K := Subgroup.mem_subgroupOf.mp hk
    have hpk' : p⁻¹ * k ∈ CFSG.pCore 2 ↥X := by
      rw [← QuotientGroup.eq]
      exact hpk
    have hO : ((p⁻¹ * k : ↥X) : G) ∈ pCoreOf 2 X := by
      exact ⟨_, hpk', rfl⟩
    have hkP : (k : G) ∈ P := by
      have := P.mul_mem hp (hOP hO)
      simpa using this
    exact ⟨k, Subgroup.mem_subgroupOf.mpr ⟨hkP, hk⟩, rfl⟩

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.Vol2.Ch11.SecS
variable {G : Type} [Group G]

public theorem modO2Image_perfect {K A : Subgroup G} (hA : A ≤ K) (hp : ⁅A, A⁆ = A) :
    ⁅modO2Image K A, modO2Image K A⁆ = modO2Image K A := by
  have hA' : ⁅A.subgroupOf K, A.subgroupOf K⁆ = A.subgroupOf K := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA, hp]
  unfold modO2Image
  rw [← Subgroup.map_commutator, hA']

end CFSG.Quasithin.Vol2.Ch11.SecS

namespace CFSG.Quasithin.H13.Lem3313B
variable {G : Type} [Group G] {H₀ : Subgroup G}

public theorem _root_.CFSG.Quasithin.H13.L32A.R727.modO2Image_sup {A B : Subgroup G} (hA : A ≤ H₀) (hB : B ≤ H₀) :
    modO2Image H₀ (A ⊔ B) = modO2Image H₀ A ⊔ modO2Image H₀ B := by
  unfold modO2Image
  rw [Subgroup.subgroupOf_sup hA hB, Subgroup.map_sup]

end CFSG.Quasithin.H13.Lem3313B

namespace CFSG.Quasithin.Vol2.Ch10.SecB.KRT
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {M₁ : Subgroup G} {J : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.C10KH.le_sup_of_xbar_le {X : Subgroup G} (hJM : J ≤ M₁)
    (h : modO2Image M₁ J ≤ modO2Image M₁ X) : J ≤ X ⊔ pCoreOf 2 M₁ := by
  intro j hj
  have hjM : j ∈ M₁ := hJM hj
  obtain ⟨k, hk, hkj⟩ := h ⟨⟨j, hjM⟩, hj, rfl⟩
  have hq : k⁻¹ * ⟨j, hjM⟩ ∈ CFSG.pCore 2 ↥M₁ := QuotientGroup.eq.mp hkj
  have hqG : ((k⁻¹ * ⟨j, hjM⟩ : ↥M₁) : G) ∈ pCoreOf 2 M₁ := by
    exact ⟨_, hq, rfl⟩
  have hj' : j = (k : G) * ((k⁻¹ * ⟨j, hjM⟩ : ↥M₁) : G) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  rw [hj']
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (show (k : G) ∈ X from hk))
    (Subgroup.mem_sup_right hqG)

end CFSG.Quasithin.Vol2.Ch10.SecB.KRT

namespace CFSG.Quasithin.H13.L32A
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem modO2Image_mono {H A B : Subgroup G} (h : A ≤ B) : modO2Image H A ≤ modO2Image H B :=
  Subgroup.map_mono fun x hx => (h hx : (x : G) ∈ B)

end CFSG.Quasithin.H13.L32A
