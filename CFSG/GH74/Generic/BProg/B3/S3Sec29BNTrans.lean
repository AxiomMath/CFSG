module

public import CFSG.GH74.Generic.BProg.B3.S3Ctx29
public import CFSG.GH74.Generic.BProg.B3.S3Sec29Defs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.GH74.Generic.BProg.Vocab

public section

namespace CFSG.GH74.Generic.BProg.B3

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.BProg CFSG.Blueprint
  CFSG.Assembly.LowTwoRank CFSG.LocalCores CFSG.ClassicalInvolution.Balance Subgroup
  CFSG.ABGLocalTools
open scoped commutatorElement Pointwise

namespace S3Sec29BNTrans

section Sylow

variable {G : Type} [Group G] [Finite G]

theorem exists_o_normalizing {O B : Subgroup G} (hOB : B ≤ normalizer (O : Set G))
    (hOodd : Odd (Nat.card O)) (hB2 : IsPGroup 2 B) {g : G}
    (hg : B.map (MulAut.conj g).toMonoidHom ≤ B ⊔ O) :
    ∃ o ∈ O, B.map (MulAut.conj (o⁻¹ * g)).toMonoidHom = B := by
  classical
  set Y : Subgroup G := B ⊔ O with hY
  have hOY : O ≤ Y := le_sup_right
  have hBY : B ≤ Y := le_sup_left
  have hYN : Y ≤ normalizer (O : Set G) := sup_le hOB Subgroup.le_normalizer
  let B' : Subgroup Y := B.subgroupOf Y
  let O' : Subgroup Y := O.subgroupOf Y
  let Q' : Subgroup Y := (B.map (MulAut.conj g).toMonoidHom).subgroupOf Y
  have hO'n : O'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hOY).2 hYN
  have hO'odd : Odd (Nat.card O') := by
    rw [show Nat.card O' = Nat.card O from LocalAnalysis.UniquenessCase.PartTwo.s16c4v1_shp_card_subgroupOf hOY]
    exact hOodd
  have hB'2 : IsPGroup 2 B' := hB2.comap_subtype
  have hQ'2 : IsPGroup 2 Q' := (hB2.map (MulAut.conj g).toMonoidHom).comap_subtype
  have hsup : B' ⊔ O' = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hBY hOY]
    exact Subgroup.subgroupOf_self _
  have hdec : ∀ y : Y, ∃ o ∈ O', ∃ b ∈ B', y = o * b := by
    intro y
    have hy : y ∈ O' ⊔ B' := by rw [sup_comm, hsup]; exact Subgroup.mem_top y
    rw [Subgroup.mem_sup_of_normal_left] at hy
    obtain ⟨o, ho, b, hb, rfl⟩ := hy
    exact ⟨o, ho, b, hb, rfl⟩
  have hmax : ∀ {P : Subgroup Y}, IsPGroup 2 P → B' ≤ P → P = B' := by
    intro P hP hle
    apply le_antisymm _ hle
    intro p hp
    obtain ⟨o, ho, b, hb, rfl⟩ := hdec p
    have hbP : b ∈ P := hle hb
    have hoP : o ∈ P := by
      have := P.mul_mem hp (P.inv_mem hbP)
      simpa using this
    have := eq_one_of_pgroup_of_odd hP hO'odd hoP ho
    rw [this, one_mul]
    exact hb
  let SB : Sylow 2 Y := ⟨B', hB'2, fun {P} hP hle => (hmax hP hle).le⟩
  obtain ⟨S, hQS⟩ := hQ'2.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq Y SB S
  have hScoe : (S : Subgroup Y) = MulAut.conj h • (B' : Subgroup Y) := by
    rw [← hh, Sylow.coe_subgroup_smul]
  have hcardQ : Nat.card Q' = Nat.card B' := by
    rw [show Nat.card Q' = Nat.card ↥(B.map (MulAut.conj g).toMonoidHom) from
      LocalAnalysis.UniquenessCase.PartTwo.s16c4v1_shp_card_subgroupOf hg, show Nat.card B' = Nat.card B from LocalAnalysis.UniquenessCase.PartTwo.s16c4v1_shp_card_subgroupOf hBY]
    exact Subgroup.card_map_of_injective (MulAut.conj g).injective
  have hSc : Nat.card (S : Subgroup Y) = Nat.card B' := by
    rw [hScoe]
    exact Subgroup.card_map_of_injective (MulAut.conj h).injective
  have hQeq : Q' = (S : Subgroup Y) := by
    refine Subgroup.eq_of_le_of_card_ge hQS ?_
    rw [hSc, hcardQ]
  obtain ⟨o, ho, b, hb, hhob⟩ := hdec h
  have ho' : (o : G) ∈ O := Subgroup.mem_subgroupOf.1 ho
  have hb' : (b : G) ∈ B := Subgroup.mem_subgroupOf.1 hb
  have hhG : (h : G) = (o : G) * (b : G) := congrArg Subtype.val hhob
  have hle : B.map (MulAut.conj ((o : G)⁻¹ * g)).toMonoidHom ≤ B := by
    rintro _ ⟨z, hz, rfl⟩
    have hw : g * z * g⁻¹ ∈ Y := hg ⟨z, hz, by simp [MulAut.conj_apply]⟩
    have hw' : (⟨g * z * g⁻¹, hw⟩ : Y) ∈ Q' :=
      Subgroup.mem_subgroupOf.2 ⟨z, hz, by simp [MulAut.conj_apply]⟩
    rw [hQeq, hScoe, Subgroup.mem_smul_pointwise_iff_exists] at hw'
    obtain ⟨s, hs, hsw⟩ := hw'
    have hs' : (s : G) ∈ B := Subgroup.mem_subgroupOf.1 hs
    have hsw' : (h : G) * (s : G) * (h : G)⁻¹ = g * z * g⁻¹ := by
      have := congrArg Subtype.val hsw
      simpa [MulAut.smul_def, MulAut.conj_apply] using this
    have key : ((o : G)⁻¹ * g) * z * ((o : G)⁻¹ * g)⁻¹ = (b : G) * (s : G) * (b : G)⁻¹ := by
      calc ((o : G)⁻¹ * g) * z * ((o : G)⁻¹ * g)⁻¹ = (o : G)⁻¹ * (g * z * g⁻¹) * (o : G) := by
            group
        _ = (o : G)⁻¹ * ((h : G) * (s : G) * (h : G)⁻¹) * (o : G) := by rw [hsw']
        _ = (b : G) * (s : G) * (b : G)⁻¹ := by rw [hhG]; group
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [key]
    exact B.mul_mem (B.mul_mem hb' hs') (B.inv_mem hb')
  exact ⟨o, ho', Subgroup.eq_of_le_of_card_ge hle
    (Subgroup.card_map_of_injective (MulAut.conj _).injective).ge⟩

end Sylow

end S3Sec29BNTrans

theorem ntrans_proved (G : Type) [Group G] [Finite G] : NTrans G := by
  classical
  intro x K A B E y a₀ hterm hQ3 hsrc hext hrank hEK hAE hEel hE4 hyE hy1 haE ha1
  have hK : IsPCompIn 2 (centralizer ({x} : Set G)) K := hterm.1.2.2
  have hKC : K ≤ centralizer ({x} : Set G) := hK.1
  have hZ := B1.PilotS3.center_trivial_of_shape3 hK hQ3
  obtain ⟨hAB, hxB, hBC, hBel, -, -, hBeq⟩ := hext
  have hEp : IsPGroup 2 ↥E := CFSG.IsElementaryAbelian.isPGroup 2 ↥E
  have hBp : IsPGroup 2 ↥B := CFSG.IsElementaryAbelian.isPGroup 2 ↥B
  have hBc : ∀ a ∈ B, ∀ c ∈ B, a * c = c * a := C3.Layer1.Thm1.comm_of_isElementaryAbelian' hBel
  have hEc : ∀ a ∈ E, ∀ c ∈ E, a * c = c * a := C3.Layer1.Thm1.comm_of_isElementaryAbelian' hEel
  have hEA : E ≤ A := hAE ▸ le_sup_left
  have hEB : E ≤ B := hEA.trans hAB
  have hxB0 : x ∈ B ⊓ cSec K := Subgroup.mem_inf.2 ⟨hxB, S3Ctx29.mem_cSec_of_le_centralizer hKC⟩
  have hBsup : B = E ⊔ (B ⊓ cSec K) := by
    calc B = A ⊔ (B ⊓ cSec K) := hBeq
      _ = E ⊔ zpowers x ⊔ (B ⊓ cSec K) := by rw [← hAE]
      _ = E ⊔ (B ⊓ cSec K) := by
        rw [sup_assoc, sup_eq_right.2 (Subgroup.zpowers_le.2 hxB0)]
  have hcomm : ∀ e ∈ E, ∀ c ∈ B ⊓ cSec K, e * c = c * e := fun e he c hc =>
    hBc e (hEB he) c (Subgroup.mem_inf.1 hc).1
  have hsq : ∀ e ∈ E, e * e = 1 := fun e he => by
    have := elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := E) e he
    rwa [sq] at this
  have hBK : B ⊓ K = E := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hzB, hzK⟩ := Subgroup.mem_inf.1 hz
      have hzm : z ∈ E ⊔ (B ⊓ cSec K) := hBsup ▸ hzB
      obtain ⟨e, he, c, hc, rfl⟩ := exists_mul_of_mem_sup_of_comm hcomm hzm
      have hcK : c ∈ K := by
        have := K.mul_mem (K.inv_mem (hEK he)) hzK
        simpa using this
      have hc1 : c = 1 := S3Ctx29.eq_one_of_mem_cSec hZ (inf_le_right : B ⊓ K ≤ K)
        (hBp.to_le inf_le_left) (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hc).1, hcK⟩)
        (Subgroup.mem_inf.1 hc).2
      rw [hc1, mul_one]
      exact he
    · exact le_inf hEB hEK
  by_cases hay : a₀ = y
  · exact ⟨1, ⟨⟨one_mem _, one_mem _⟩, one_mem _⟩, by simp [hay]⟩
  set π : ↥K →* ↥K ⧸ pPrimeCore 2 ↥K := QuotientGroup.mk' (pPrimeCore 2 ↥K) with hπ
  have hπE : ∀ (e : G) (he : e ∈ E) (e' : G) (he' : e' ∈ E),
      π ⟨e, hEK he⟩ = π ⟨e', hEK he'⟩ → e = e' := by
    intro e he e' he' h
    have h1 : (⟨e, hEK he⟩ : ↥K)⁻¹ * ⟨e', hEK he'⟩ ∈ pPrimeCore 2 ↥K := QuotientGroup.eq.1 h
    have h2 : e⁻¹ * e' ∈ pPrimeCoreOf 2 K := ⟨_, h1, rfl⟩
    have h3 : e⁻¹ * e' = 1 :=
      S3Theta52.eq_one_of_mem_of_mem_pPrimeCoreOf hEp (mul_mem (inv_mem he) he') h2
    exact inv_mul_eq_one.1 h3
  set a' : ↥K := ⟨a₀, hEK haE⟩ with ha'
  set y' : ↥K := ⟨y, hEK hyE⟩ with hy'
  have ha2 : a' * a' = 1 := Subtype.ext (hsq a₀ haE)
  have hy2 : y' * y' = 1 := Subtype.ext (hsq y hyE)
  have hay' : a' * y' = y' * a' := Subtype.ext (hEc a₀ haE y hyE)
  have hπ1 : ∀ (e : G) (he : e ∈ E), π ⟨e, hEK he⟩ = 1 → e = 1 := by
    intro e he h
    have h1 : (⟨e, hEK he⟩ : ↥K) ∈ pPrimeCore 2 ↥K := (QuotientGroup.eq_one_iff _).1 h
    exact S3Theta52.eq_one_of_mem_of_mem_pPrimeCoreOf hEp he ⟨_, h1, rfl⟩
  set ua : ↥K ⧸ pPrimeCore 2 ↥K := π a' with hua
  set ub : ↥K ⧸ pPrimeCore 2 ↥K := π y' with hub
  have hua2 : ua * ua = 1 := by rw [hua, ← map_mul, ha2, map_one]
  have hub2 : ub * ub = 1 := by rw [hub, ← map_mul, hy2, map_one]
  have huab : ua * ub = ub * ua := by rw [hua, hub, ← map_mul, ← map_mul, hay']
  have hua1 : ua ≠ 1 := fun h => ha1 (hπ1 a₀ haE h)
  have hub1 : ub ≠ 1 := fun h => hy1 (hπ1 y hyE h)
  have huab' : ua ≠ ub := fun h => hay (hπE a₀ haE y hyE h)
  obtain ⟨c, hc1, hc2⟩ := S3Rk1Four.cycFour_of_qShape3 hQ3 ua ub hua2 hub2 huab hua1 hub1 huab'
  have hcb : c⁻¹ * ua * c = ub := by rw [← hc2]; group
  have hcabab : c⁻¹ * (ua * ub) * c = ua := by rw [← hc1]; group
  have hcab : c⁻¹ * ub * c = ua * ub := by
    have h2 : c⁻¹ * (ua * ub) * c = (c⁻¹ * ua * c) * (c⁻¹ * ub * c) := by group
    rw [h2, hcb] at hcabab
    have hubinv : ub⁻¹ = ub := inv_eq_of_mul_eq_one_right hub2
    calc c⁻¹ * ub * c = ub⁻¹ * (ub * (c⁻¹ * ub * c)) := by group
      _ = ub⁻¹ * ua := by rw [hcabab]
      _ = ua * ub := by rw [hubinv, huab.symm]
  obtain ⟨g₀', hg₀'⟩ := QuotientGroup.mk'_surjective (pPrimeCore 2 ↥K) c⁻¹
  have hg₀'π : π g₀' = c⁻¹ := hg₀'
  set g₀ : G := (g₀' : G) with hg₀
  have hg₀K : g₀ ∈ K := g₀'.2
  have hπconj : ∀ k : ↥K, π (g₀' * k * g₀'⁻¹) = c⁻¹ * π k * c := by
    intro k
    rw [map_mul, map_mul, map_inv, hg₀'π, inv_inv]
  have hconjE : ∀ (e : G) (he : e ∈ E), ∃ (e' : G) (he' : e' ∈ E),
      π (g₀' * ⟨e, hEK he⟩ * g₀'⁻¹) = π ⟨e', hEK he'⟩ := by
    intro e he
    have hk1 : (⟨1, hEK (one_mem E)⟩ : ↥K) = 1 := rfl
    have hyy : (⟨a₀ * y, hEK (E.mul_mem haE hyE)⟩ : ↥K) = a' * y' := rfl
    rcases mem_four_of_card hE4 haE hyE ha1 hy1 hay hsq he with
      h1 | h1 | h1 | h1
    · have hk : (⟨e, hEK he⟩ : ↥K) = 1 := Subtype.ext h1
      refine ⟨1, one_mem E, ?_⟩
      rw [hk, hk1]
      simp
    · have hk : (⟨e, hEK he⟩ : ↥K) = a' := Subtype.ext h1
      refine ⟨y, hyE, ?_⟩
      rw [hk, hπconj]
      exact hcb
    · have hk : (⟨e, hEK he⟩ : ↥K) = y' := Subtype.ext h1
      refine ⟨a₀ * y, E.mul_mem haE hyE, ?_⟩
      rw [hk, hπconj, hyy, map_mul]
      exact hcab
    · have hk : (⟨e, hEK he⟩ : ↥K) = a' * y' := Subtype.ext h1
      refine ⟨a₀, haE, ?_⟩
      rw [hk, hπconj, map_mul]
      exact hcabab
  have hgE : ∀ e ∈ E, g₀ * e * g₀⁻¹ ∈ B ⊔ pPrimeCoreOf 2 K := by
    intro e he
    obtain ⟨e', he', h⟩ := hconjE e he
    have h1 : (⟨e', hEK he'⟩ : ↥K)⁻¹ * (g₀' * ⟨e, hEK he⟩ * g₀'⁻¹) ∈ pPrimeCore 2 ↥K :=
      QuotientGroup.eq.1 h.symm
    have h2 : e'⁻¹ * (g₀ * e * g₀⁻¹) ∈ pPrimeCoreOf 2 K := ⟨_, h1, rfl⟩
    have h3 : g₀ * e * g₀⁻¹ = e' * (e'⁻¹ * (g₀ * e * g₀⁻¹)) := by group
    rw [h3]
    exact mul_mem (Subgroup.mem_sup_left (hEB he')) (Subgroup.mem_sup_right h2)
  have hgB0 : ∀ c ∈ B ⊓ cSec K, g₀ * c * g₀⁻¹ ∈ B ⊔ pPrimeCoreOf 2 K := by
    intro c hc
    have h1 : ⁅g₀, c⁆ ∈ pPrimeCoreOf 2 K := (Subgroup.mem_inf.1 hc).2.2.2 g₀ hg₀K
    have h3 : g₀ * c * g₀⁻¹ = ⁅g₀, c⁆ * c := by
      simp only [commutatorElement_def]
      group
    rw [h3]
    exact mul_mem (Subgroup.mem_sup_right h1) (Subgroup.mem_sup_left (Subgroup.mem_inf.1 hc).1)
  have hmapBO : B.map (MulAut.conj g₀).toMonoidHom ≤ B ⊔ pPrimeCoreOf 2 K := by
    rw [Subgroup.map_le_iff_le_comap]
    calc B = E ⊔ (B ⊓ cSec K) := hBsup
      _ ≤ (B ⊔ pPrimeCoreOf 2 K).comap (MulAut.conj g₀).toMonoidHom :=
        sup_le (fun e he => by simpa [MulAut.conj_apply] using hgE e he)
          (fun c hc => by simpa [MulAut.conj_apply] using hgB0 c hc)
  have hBNK : B ≤ normalizer (K : Set G) := by
    calc B = E ⊔ (B ⊓ cSec K) := hBsup
      _ ≤ normalizer (K : Set G) :=
        sup_le (fun e he => Subgroup.le_normalizer (hEK he))
          (fun c hc => (Subgroup.mem_inf.1 hc).2.1)
  have hBN : B ≤ normalizer (pPrimeCoreOf 2 K : Set G) := fun b hb =>
    TwoThin.mem_normalizer_pPrimeCoreOf (hBNK hb)
  obtain ⟨o, hoO, hnB⟩ := S3Sec29BNTrans.exists_o_normalizing hBN
    (Stage2.Signalizer.L52Two.odd_card_O K) hBp hmapBO
  obtain ⟨o', ho', hoo'⟩ := hoO
  set g' : ↥K := o'⁻¹ * g₀' with hg'
  have hgg' : (g' : G) = o⁻¹ * g₀ := by
    rw [hg', ← hoo']
    rfl
  set g : G := o⁻¹ * g₀ with hg
  have hgK : g ∈ K := by rw [← hgg']; exact g'.2
  have hgNB : g ∈ normalizer (B : Set G) := Subgroup.mem_normalizer_iff_map_conj_eq.2 hnB
  have hgNE : g ∈ normalizer (E : Set G) := by
    have h1 : g ∈ normalizer (B : Set G) ⊓ normalizer (K : Set G) :=
      Subgroup.mem_inf.2 ⟨hgNB, Subgroup.le_normalizer hgK⟩
    have h2 := Subgroup.inf_normalizer_le_normalizer_inf h1
    rwa [hBK] at h2
  have hgx : g * x * g⁻¹ = x := by
    have := Subgroup.mem_centralizer_singleton_iff.1 (hKC hgK)
    rw [this]
    group
  have hgNA : g ∈ normalizer (A : Set G) := by
    refine Subgroup.mem_normalizer_iff_map_conj_eq.2 ?_
    rw [hAE, Subgroup.map_sup, Subgroup.mem_normalizer_iff_map_conj_eq.1 hgNE,
      MonoidHom.map_zpowers]
    show E ⊔ zpowers (g * x * g⁻¹) = E ⊔ zpowers x
    rw [hgx]
  refine ⟨g, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hgK, hgNA⟩, hgNB⟩, ?_⟩
  have hE' : g * a₀ * g⁻¹ ∈ E := (Subgroup.mem_normalizer_iff.1 hgNE a₀).1 haE
  have hπg : π g' = c⁻¹ := by
    have hπo : π o' = 1 := (QuotientGroup.eq_one_iff o').2 ho'
    rw [hg', map_mul, map_inv, hπo, inv_one, one_mul, hg₀'π]
  have h1 : π ⟨g * a₀ * g⁻¹, hEK hE'⟩ = π y' := by
    have : (⟨g * a₀ * g⁻¹, hEK hE'⟩ : ↥K) = g' * a' * g'⁻¹ := by
      apply Subtype.ext
      simp [hgg', ha']
    rw [this, map_mul, map_mul, map_inv, hπg, inv_inv, ← hua]
    exact hcb
  exact hπE _ hE' y hyE h1

end CFSG.GH74.Generic.BProg.B3
