module

public import CFSG.GroupTheory.ABGLocalTools.Constraint
import CFSG.GroupTheory.LocalCores.PrimeSetCore

public section

open Subgroup
open scoped Pointwise

namespace CFSG.ABGLocalTools

variable {G : Type*} [Group G] {p : ℕ}

theorem IsSylowOf.exists_mem_conj [Finite G] [Fact p.Prime] {P P' K : Subgroup G}
    (h : IsSylowOf p P K) (h' : IsSylowOf p P' K) :
    ∃ k ∈ K, ∀ x : G, x ∈ P' ↔ k⁻¹ * x * k ∈ P := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q Q'
  have key : ∀ y : K, y ∈ (Q' : Subgroup K) ↔ g⁻¹ * y * g ∈ (Q : Subgroup K) := by
    intro y
    rw [← hg]
    change y ∈ MulAut.conj g • (Q : Subgroup K) ↔ _
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  refine ⟨g, g.2, fun x => ?_⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * y * g, (key y).mp hy, by simp⟩
  · rintro ⟨z, hz, hzx⟩
    have hzx' : (z : G) = (g : G)⁻¹ * x * g := hzx
    have hx : x = (g : G) * z * (g : G)⁻¹ := by rw [hzx']; group
    have hxK : x ∈ K := by
      rw [hx]
      exact K.mul_mem (K.mul_mem g.2 z.2) (K.inv_mem g.2)
    refine ⟨⟨x, hxK⟩, (key _).mpr ?_, rfl⟩
    have : g⁻¹ * ⟨x, hxK⟩ * g = z := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hzx'.symm)
    rw [this]
    exact hz

section Cores

variable {H : Type*} [Group H]

theorem isPConstrained_of_centralizer_le [Finite H] [Fact p.Prime] {P : Subgroup H}
    (hP : IsSylowOf p P (Op_p'p p H)) (hC : centralizer (P : Set H) ≤ Op_p'p p H) :
    IsPConstrained p H := by
  intro P' hP' x hx
  obtain ⟨k, hk, hconj⟩ := hP.exists_mem_conj hP'
  have hxc : k⁻¹ * x * k ∈ centralizer (P : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy' : k * y * k⁻¹ ∈ P' := by
      rw [hconj]
      have : k⁻¹ * (k * y * k⁻¹) * k = y := by group
      rw [this]
      exact hy
    have h1 := (Subgroup.mem_centralizer_iff.mp hx) _ hy'
    calc y * (k⁻¹ * x * k) = k⁻¹ * ((k * y * k⁻¹) * x) * k := by group
      _ = k⁻¹ * (x * (k * y * k⁻¹)) * k := by rw [h1]
      _ = k⁻¹ * x * k * y := by group
  have h2 := hC hxc
  have : x = k * (k⁻¹ * x * k) * k⁻¹ := by group
  rw [this]
  exact (Op_p'p p H).mul_mem ((Op_p'p p H).mul_mem hk h2) ((Op_p'p p H).inv_mem hk)

instance Op_p'p_characteristic : (Op_p'p p H).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  have hM : (pPrimeCore p H).map φ.toMonoidHom = pPrimeCore p H :=
    Subgroup.characteristic_iff_map_eq.mp inferInstance φ
  let φ' : H ⧸ pPrimeCore p H ≃* H ⧸ pPrimeCore p H :=
    QuotientGroup.congr (pPrimeCore p H) (pPrimeCore p H) φ hM
  have hcore := pCore_map_iso p φ'
  change QuotientGroup.mk' (pPrimeCore p H) (φ x) ∈ pCore p (H ⧸ pPrimeCore p H)
  rw [← hcore]
  refine ⟨QuotientGroup.mk' (pPrimeCore p H) x, hx, ?_⟩
  change φ' (QuotientGroup.mk x) = QuotientGroup.mk (φ x)
  exact QuotientGroup.congr_mk _ _ φ hM x

theorem pPrimeCore_map_subtype_eq_inf [Finite H] [Fact p.Prime] {N : Subgroup H}
    (hN : N.Normal) : (pPrimeCore p N).map N.subtype = N ⊓ pPrimeCore p H := by
  rw [pPrimeCore_eq_piCore, pPrimeCore_eq_piCore]
  exact LocalCores.prime_set_core_normal_intersection _ hN

theorem exists_pow_mem_pPrimeCore_of_mem_Op_p'p {x : H} (hx : x ∈ Op_p'p p H) :
    ∃ k : ℕ, x ^ p ^ k ∈ pPrimeCore p H := by
  obtain ⟨k, hk⟩ := (pCore_isPGroup (G := H ⧸ pPrimeCore p H) (p := p)) ⟨_, hx⟩
  refine ⟨k, ?_⟩
  have := congrArg Subtype.val hk
  simp only [Subgroup.coe_pow, Subgroup.coe_one] at this
  rwa [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this

theorem le_Op_p'p_of_normal {X : Subgroup H} (hX : X.Normal)
    (hpow : ∀ x ∈ X, ∃ k : ℕ, x ^ p ^ k ∈ pPrimeCore p H) : X ≤ Op_p'p p H := by
  have hmap : (X.map (QuotientGroup.mk' (pPrimeCore p H))).Normal :=
    hX.map _ (QuotientGroup.mk'_surjective _)
  have hp : IsPGroup p (X.map (QuotientGroup.mk' (pPrimeCore p H))) := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hpow x hx
    refine ⟨k, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hk
  have hle : X.map (QuotientGroup.mk' (pPrimeCore p H)) ≤ pCore p (H ⧸ pPrimeCore p H) :=
    le_sSup (show X.map (QuotientGroup.mk' (pPrimeCore p H)) ∈
      {K : Subgroup (H ⧸ pPrimeCore p H) | K.Normal ∧ IsPGroup p K} from ⟨hmap, hp⟩)
  intro x hx
  exact hle ⟨x, hx, rfl⟩

theorem Op_p'p_map_subtype_eq_inf [Finite H] [Fact p.Prime] {N : Subgroup H}
    (hN : N.Normal) : (Op_p'p p N).map N.subtype = N ⊓ Op_p'p p H := by
  have hM := pPrimeCore_map_subtype_eq_inf (p := p) hN
  apply le_antisymm
  · refine le_inf (Subgroup.map_subtype_le _) ?_
    have hnormal : ((Op_p'p p N).map N.subtype).Normal :=
      ConjAct.normal_of_characteristic_of_normal
    apply le_Op_p'p_of_normal hnormal
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := exists_pow_mem_pPrimeCore_of_mem_Op_p'p hy
    refine ⟨k, ?_⟩
    have := Subgroup.mem_map_of_mem N.subtype hk
    rw [hM] at this
    simpa using this.2
  · have hnormal : ((N ⊓ Op_p'p p H).subgroupOf N).Normal := Subgroup.normal_subgroupOf
    have hle : (N ⊓ Op_p'p p H).subgroupOf N ≤ Op_p'p p N := by
      apply le_Op_p'p_of_normal hnormal
      intro y hy
      obtain ⟨k, hk⟩ := exists_pow_mem_pPrimeCore_of_mem_Op_p'p hy.2
      refine ⟨k, ?_⟩
      have hmem : ((y ^ p ^ k : N) : H) ∈ N ⊓ pPrimeCore p H := ⟨(y ^ p ^ k).2, by simpa using hk⟩
      rw [← hM] at hmem
      obtain ⟨z, hz, hzy⟩ := hmem
      have : z = y ^ p ^ k := Subtype.ext hzy
      rw [← this]
      exact hz
    intro x hx
    exact ⟨⟨x, hx.1⟩, hle hx, rfl⟩

end Cores

end CFSG.ABGLocalTools

end

namespace CFSG.ComponentClassification.AschbacherTheorem3.FourEight
open CFSG.ABGLocalTools
variable {X : Type} [Group X] [Finite X]

public theorem isSylowOf_exists_conj_mem {p : ℕ} [Fact p.Prime] {P K H : Subgroup X}
    (hP : IsSylowOf p P K) (hHK : H ≤ K) (hH : IsPGroup p H) :
    ∃ k ∈ K, ∀ h ∈ H, k⁻¹ * h * k ∈ P := by
  have hH' : IsPGroup p (H.subgroupOf K) := hH.comap_subtype
  obtain ⟨Q, hQ⟩ := hH'.exists_le_sylow
  have hQs : IsSylowOf p ((Q : Subgroup K).map K.subtype) K := ⟨Q, rfl⟩
  obtain ⟨k, hk, hkey⟩ := CFSG.ABGLocalTools.IsSylowOf.exists_mem_conj hP hQs
  refine ⟨k, hk, fun h hh => ?_⟩
  apply (hkey h).mp
  exact ⟨⟨h, hHK hh⟩, hQ hh, rfl⟩

end CFSG.ComponentClassification.AschbacherTheorem3.FourEight

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven
open Subgroup
open scoped MatrixGroups

public lemma exists_sylow_sl2_of_isSylowOf {F : Type} [Field F] {X : Type} [Group X] [Finite X]
    {J Q : Subgroup X} (e : ↥J ≃* SL(2, F))
    (hQ : CFSG.ABGLocalTools.IsSylowOf 2 Q J) :
    ∃ Q' : Sylow 2 SL(2, F), ∀ A ∈ (Q' : Subgroup SL(2, F)),
      ∃ z : ↥J, (z : X) ∈ Q ∧ e.toMonoidHom z = A := by
  obtain ⟨T, hT⟩ := hQ
  let Q' : Sylow 2 SL(2, F) := T.mapSurjective (f := e.toMonoidHom) e.surjective
  have hQ'coe : (Q' : Subgroup SL(2, F)) = (T : Subgroup ↥J).map e.toMonoidHom :=
    Sylow.coe_mapSurjective e.surjective T
  refine ⟨Q', fun A hA => ?_⟩
  rw [hQ'coe] at hA
  obtain ⟨z, hzT, hzA⟩ := Subgroup.mem_map.mp hA
  exact ⟨z, hT ▸ Subgroup.mem_map_of_mem J.subtype hzT, hzA⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UCTenSeven

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155R1.res1_le_sup_inf_normalizer [Finite G] {r : ℕ} [Fact r.Prime]
    {H K P : Subgroup G} (hKH : K ≤ H) (hHK : H ≤ Subgroup.normalizer (K : Set G))
    (hP : IsSylowOf r P K) :
    H ≤ K ⊔ (H ⊓ Subgroup.normalizer (P : Set G)) := by
  intro h hh
  set P' : Subgroup G := P.map (MulAut.conj h).toMonoidHom with hP'
  have hmem : ∀ y : G, y ∈ P' ↔ h⁻¹ * y * h ∈ P := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have e : h⁻¹ * ((MulAut.conj h).toMonoidHom z) * h = z := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      rw [e]
      exact hz
    · intro hy
      refine ⟨h⁻¹ * y * h, hy, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  have hP'K : P' ≤ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp (hHK hh) z).mp (hP.le hz)
  have hP'syl : IsSylowOf r P' K := by
    refine isSylowOf_of_card hP'K ?_
    rw [hP', Subgroup.card_map_of_injective (MulAut.conj h).injective]
    exact hP.card_eq
  obtain ⟨k, hk, hconj⟩ := hP.exists_mem_conj hP'syl
  have hn : k⁻¹ * h ∈ Subgroup.normalizer (P : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have e1 : (k⁻¹ * h) * y * (k⁻¹ * h)⁻¹ = k⁻¹ * (h * y * h⁻¹) * k := by group
    have e2 : h⁻¹ * (h * y * h⁻¹) * h = y := by group
    rw [e1, ← hconj, hmem, e2]
  have hkh : k⁻¹ * h ∈ H := H.mul_mem (H.inv_mem (hKH hk)) hh
  have e : h = k * (k⁻¹ * h) := by group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right ⟨hkh, hn⟩)

end CFSG.ABGTheoremB

namespace CFSG.RankThree.PartTwo.Sec10
open CFSG
open CFSG.ABGLocalTools (IsSylowOf)

end CFSG.RankThree.PartTwo.Sec10

namespace CFSG.StronglyEmbedded.SteinbergBU
open Subgroup
variable {G : Type*} [Group G]

end CFSG.StronglyEmbedded.SteinbergBU

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.ABGLocalTools
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem exists_mem_normalizer_of_not_isSylowOf {P : Subgroup G} (hP : IsPGroup 2 P)
    (hPG : ¬ IsSylowOf 2 P ⊤) :
    ∃ S : Sylow 2 G, P ≤ S ∧ ∃ z ∈ (S : Subgroup G), z ∈ normalizer (P : Set G) ∧ z ∉ P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hPS⟩ := hP.exists_le_sylow
  have hne : P ≠ (S : Subgroup G) := by
    intro hPS'
    apply hPG
    rw [isSylowOf_iff]
    refine ⟨le_top, hP, ?_⟩
    rw [hPS', relIndex_top_right]
    exact Sylow.not_dvd_index S
  set I := P.subgroupOf (S : Subgroup G) with hI
  have hIlt : I < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne (le_antisymm hPS fun x hx => ?_)
    have : (⟨x, hx⟩ : (S : Subgroup G)) ∈ I := by
      rw [htop]
      trivial
    exact mem_subgroupOf.mp this
  have : Group.IsNilpotent (S : Subgroup G) := S.isPGroup.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent (G := (S : Subgroup G)) I hIlt
  obtain ⟨x, hxN, hxI⟩ := exists_mem_notMem_of_lt hlt
  have hxN' : (x : G) ∈ normalizer (P : Set G) := by
    have : x ∈ (normalizer (P : Set G)).subgroupOf (S : Subgroup G) := by
      rw [subgroupOf_normalizer_eq hPS]
      exact hxN
    exact mem_subgroupOf.mp this
  exact ⟨S, hPS, x, x.2, hxN', fun hx => hxI (mem_subgroupOf.mpr hx)⟩

end CFSG.ComponentClassification.GMS78

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G] {p : ℕ}

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG.Semidihedral.AllPrime
open CFSG.Semidihedral
open CFSG.ABGLocalTools
open scoped Pointwise
variable {N : Type*} {Q : Type*} [Group N] [Group Q] [Finite N] [Finite Q] {φ : Q →* MulAut N} {r : ℕ} [Fact r.Prime]

public theorem exists_sylow_comap_inl (P : Sylow r (N ⋊[φ] Q)) :
    ∃ S : Sylow r N, ∀ n : N, n ∈ (S : Subgroup N) ↔
      (SemidirectProduct.inl n : N ⋊[φ] Q) ∈ (P : Subgroup (N ⋊[φ] Q)) := by
  have := r1n_finite_semidirect (N := N) (Q := Q) (φ := φ)
  let W' : Subgroup (N ⋊[φ] Q) := (SemidirectProduct.inl : N →* N ⋊[φ] Q).range
  have hW' : W'.Normal := by
    have h : W' = (SemidirectProduct.rightHom : N ⋊[φ] Q →* Q).ker :=
      SemidirectProduct.range_inl_eq_ker_rightHom
    rw [h]
    infer_instance
  have hPsyl : IsSylowOf r (P : Subgroup (N ⋊[φ] Q)) ⊤ := by
    rw [isSylowOf_iff, Subgroup.relIndex_top_right]
    exact ⟨le_top, P.isPGroup, P.not_dvd_index⟩
  have hPW := hPsyl.inf_of_le_normalizer le_top (Subgroup.normalizer_eq_top_iff.mpr hW').ge
  have hcardW : Nat.card W' = Nat.card N := by
    change Nat.card (SemidirectProduct.inl : N →* N ⋊[φ] Q).range = _
    rw [MonoidHom.range_eq_map, Subgroup.card_map_of_injective SemidirectProduct.inl_injective,
      Subgroup.card_top]
  have hmap : ((P : Subgroup (N ⋊[φ] Q)).comap SemidirectProduct.inl).map
      (SemidirectProduct.inl : N →* N ⋊[φ] Q) = (P : Subgroup (N ⋊[φ] Q)) ⊓ W' := by
    rw [Subgroup.map_comap_eq, inf_comm]
  have hcard : Nat.card ((P : Subgroup (N ⋊[φ] Q)).comap SemidirectProduct.inl) =
      r ^ (Nat.card N).factorization r := by
    rw [← Subgroup.card_map_of_injective (f := (SemidirectProduct.inl : N →* N ⋊[φ] Q))
      SemidirectProduct.inl_injective, hmap, hPW.card_eq, hcardW]
  exact ⟨Sylow.ofCard _ hcard, fun n => Iff.rfl⟩

end CFSG.Semidihedral.AllPrime

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem frattini_split {p : ℕ} [Fact p.Prime] {Y S : Subgroup G}
    (hS : CFSG.ABGLocalTools.IsSylowOf p S Y) {g : G}
    (hg : g ∈ Subgroup.normalizer (Y : Set G)) :
    ∃ k ∈ Y, ∃ m ∈ Subgroup.normalizer (S : Set G), g = k * m := by
  have hS' : CFSG.ABGLocalTools.IsSylowOf p (S.map (MulAut.conj g).toMonoidHom) Y := by
    refine CFSG.ABGLocalTools.isSylowOf_of_card ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 hg s).1 (hS.le hs)
    · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hS.card_eq]
  obtain ⟨k, hk, hconj⟩ := hS.exists_mem_conj hS'
  have hkx : k⁻¹ * g ∈ Subgroup.normalizer (S : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro s
    have e1 : g * s * g⁻¹ ∈ S.map (MulAut.conj g).toMonoidHom ↔ s ∈ S := by
      constructor
      · rintro ⟨t, ht, hts⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hts
        exact mul_left_cancel (mul_right_cancel hts) ▸ ht
      · exact fun hs => ⟨s, hs, rfl⟩
    have e2 := hconj (g * s * g⁻¹)
    rw [e1, show k⁻¹ * (g * s * g⁻¹) * k = (k⁻¹ * g) * s * (k⁻¹ * g)⁻¹ by group] at e2
    exact e2
  exact ⟨k, hk, k⁻¹ * g, hkx, by group⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

namespace CFSG.ABGTheoremB.Setting
open CFSG.ABGLocalTools
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

public theorem sylowK_exists_mem_normalizer {P K : Subgroup G} (hP : IsSylowOf p P K) {x : G}
    (hx : x ∈ Subgroup.normalizer (K : Set G)) :
    ∃ k ∈ K, k⁻¹ * x ∈ Subgroup.normalizer (P : Set G) := by
  obtain ⟨k, hk, hconj⟩ := hP.exists_mem_conj (isSylowOf_map_conj' hP hx)
  refine ⟨k, hk, ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h1 : y ∈ P ↔ x * y * x⁻¹ ∈ P.map (MulAut.conj x).toMonoidHom := by
    constructor
    · intro hy
      exact ⟨y, hy, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩
    · rintro ⟨z, hz, hzy⟩
      have hzy' : x * z * x⁻¹ = x * y * x⁻¹ := hzy
      rwa [← mul_left_cancel (mul_right_cancel hzy')]
  rw [h1, hconj, show k⁻¹ * (x * y * x⁻¹) * k = k⁻¹ * x * y * (k⁻¹ * x)⁻¹ by group]

end CFSG.ABGTheoremB.Setting

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.ABGLocalTools

public theorem isSylowOf_top_of_isSylowOf_normalizer' {G : Type} [Group G] [Finite G]
    {R : Subgroup G} (hR : IsSylowOf 2 R (normalizer (R : Set G))) : IsSylowOf 2 R ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hnot
  obtain ⟨S, hRS, z, hzS, hzN, hzR⟩ := exists_mem_normalizer_of_not_isSylowOf hR.isPGroup hnot
  have heq := hR.eq_of_le le_sup_left (sup_le hR.le (zpowers_le.mpr hzN))
    (S.isPGroup.to_le (sup_le hRS (zpowers_le.mpr hzS)))
  exact hzR (heq ▸ Subgroup.mem_sup_right (mem_zpowers z))

end CFSG.ComponentClassification.GMS78
