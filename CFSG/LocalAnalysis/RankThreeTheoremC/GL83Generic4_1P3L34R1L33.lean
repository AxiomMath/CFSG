module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic4_1P3L34R1Comm
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83Generic4_1P3R1P34d
import CFSG.LocalAnalysis.RankFourTheoremC.PPointPlane
import CFSG.LocalAnalysis.RankThreeTheoremC.GenericCaseSetup
import CFSG.LocalAnalysis.RankThreeTheoremC.InvariantTwoConstrained
import CFSG.RankThree.PartOne.HNB.Tools
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.ABGLocalTools Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem l34_false_of_bad_conj_line (hS : Setting G) (hU0 : FullCoreLocal G) (hD1 : TheoremD1 G)
    (hK1 : KFactL34TwoSignalizer) (hK2 : KFactL34Three) (hK10 : KFactL34OuterCentralizer)
    (hSig : SignalizerTwoGroupKFact) (hp : 3 ∈ rankThreeSigmaA G) {P : Sylow 3 G}
    {M : Subgroup G} (hM : IsCoreMaxLocal 3 P M) {x : G} (hgen : IsGenericPoint 3 P M x)
    {J : Subgroup G} (hJ : IsL34Normal M x J) {D L₀ : Subgroup G}
    (hDE : D ≤ ((P : Subgroup G) ⊓ J) ⊔ zpowers x) (hD : IsElemAbelian 3 D) (hL₀D : L₀ ≤ D)
    (hL₀bad : ⁅pCoreOf 2 M ⊓ centralizer (L₀ : Set G), D⁆ ≠ ⊥) {g : G}
    (hg : L₀ = (zpowers x).map (MulAut.conj g).toMonoidHom) : False := by
  obtain ⟨hEel, hEcard, -⟩ := l34_omega hS hU0 hK1 hK2 hK10 hp hM hgen hJ
  obtain ⟨hPM, -⟩ := sylow_le_of_isCoreMaxLocal hS hp hM
  set C : Subgroup G := centralizer ({x} : Set G) with hC
  set E : Subgroup G := ((P : Subgroup G) ⊓ J) ⊔ zpowers x with hE
  have hEM : E ≤ M := (sup_le inf_le_left (zpowers_le.mpr hgen.1)).trans hPM
  have hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := fun a ha b hb =>
    szb_comm_of_isMulComm hEel.1 ha hb
  set T₀ : Subgroup G := pCoreOf 2 M with hT₀
  have hT₀2 : IsPGroup 2 T₀ := CFSG.PreuniquenessRankFour.Helpers.pCoreOf_isPGroup 2 M
  have hMT₀ : M ≤ normalizer (T₀ : Set G) :=
    CFSG.PreuniquenessRankFour.Helpers.subgroup_normalizes_pCoreOf 2 M
  have hDp : IsPGroup 3 D := CFSG.RankThreeCoreUniqueness.Helpers.elementary_isPGroup 3 D hD
  set A : Subgroup G := T₀ ⊓ centralizer (L₀ : Set G) with hA
  set T : Subgroup G := ⁅A, D⁆ with hT
  have hL₀E : L₀ ≤ E := hL₀D.trans hDE
  have hEL : E ≤ centralizer (L₀ : Set G) := fun q hq =>
    mem_centralizer_iff.mpr fun l hl => hEc l (hL₀E hl) q hq
  have hEA : E ≤ normalizer (A : Set G) := fun q hq =>
    WeakClosure81.seven_twelve_root_mem_normalizer_inf (hMT₀ (hEM hq)) (p34_mem_normalizer_centralizer_of_le (hEL hq))
  have hED : E ≤ normalizer (D : Set G) := fun q hq =>
    centralizer_le_normalizer D (mem_centralizer_iff.mpr fun d hd => hEc d (hDE hd) q hq)
  have hDA : D ≤ normalizer (A : Set G) := fun d hd => hEA (hDE hd)
  have hA2 : IsPGroup 2 A := hT₀2.to_le inf_le_left
  have hTA : T ≤ A := Subgroup.commutator_le.mpr fun a ha d hd => by
    have h1 := (mem_normalizer_iff.mp (hDA hd) a⁻¹).mp (A.inv_mem ha)
    have h2 : ⁅a, d⁆ = a * (d * a⁻¹ * d⁻¹) := by
      rw [commutatorElement_def]; group
    rw [h2]
    exact A.mul_mem ha h1
  have hTT : ⁅T, D⁆ = T := by
    have hcop : Nat.Coprime (Nat.card D) (Nat.card A) := by
      obtain ⟨a, ha⟩ := hDp.exists_card_eq
      obtain ⟨b, hb⟩ := hA2.exists_card_eq
      rw [ha, hb]
      exact Nat.Coprime.pow _ _ (by norm_num)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnil : Group.IsNilpotent A := hA2.isNilpotent
    exact GL83.commutator_double_eq_self D A hDA hcop
      inferInstance
  have hT2 : IsPGroup 2 T := hA2.to_le hTA
  have hTL : T ≤ centralizer (L₀ : Set G) := hTA.trans inf_le_right
  have hET : E ≤ normalizer (T : Set G) := fun q hq =>
    mem_normalizer_commutator_of_mem (hEA hq) (hED hq)
  set κ : G →* G := (MulAut.conj g⁻¹).toMonoidHom with hκ
  have hκinj : Function.Injective κ := (MulAut.conj g⁻¹).injective
  have hxL : g * x * g⁻¹ ∈ L₀ := hg ▸ ⟨x, mem_zpowers x, rfl⟩
  have hκx : κ (g * x * g⁻¹) = x := by
    change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
    group
  have hCL : ∀ y ∈ centralizer (L₀ : Set G), κ y ∈ C := by
    intro y hy
    rw [hC, mem_centralizer_singleton_iff]
    have h1 := mem_centralizer_iff.mp hy (g * x * g⁻¹) hxL
    have h2 : κ (g * x * g⁻¹ * y) = κ (y * (g * x * g⁻¹)) := congrArg κ h1
    rw [map_mul κ (g * x * g⁻¹) y, map_mul κ y (g * x * g⁻¹), hκx] at h2
    exact h2.symm
  have hTsC : T.map κ ≤ C := by
    rintro _ ⟨t, ht, rfl⟩
    exact hCL t (hTL ht)
  have hEsC : E.map κ ≤ C := by
    rintro _ ⟨q, hq, rfl⟩
    exact hCL q (hEL hq)
  have hEsel : IsElemAbelian 3 (E.map κ) :=
    CFSG.PreuniquenessRankFour.Helpers.elementary_abelian_map 3 hEel κ
  have hEscard : Nat.card (E.map κ) = 3 ^ 3 := by
    rw [Subgroup.card_map_of_injective hκinj]
    exact hEcard
  have hTs2 : IsPGroup 2 (T.map κ) := hT2.map κ
  have hEsTs : E.map κ ≤ normalizer ((T.map κ : Subgroup G) : Set G) := by
    rintro _ ⟨q, hq, rfl⟩
    exact Subgroup.le_normalizer_map κ ⟨q, hET hq, rfl⟩
  have hcomm := l34_commutator_mem hS hU0 hK1 hK2 hK10 hSig hp hM hgen hJ hEsC hEsel hEscard
    hTsC hTs2 hEsTs
  have hTsDs : ⁅T.map κ, D.map κ⁆ = T.map κ := by
    rw [← Subgroup.map_commutator, hTT]
  have hTsO : T.map κ ≤ GLBPrimeCore 3 C := by
    calc T.map κ = ⁅T.map κ, D.map κ⁆ := hTsDs.symm
      _ ≤ GLBPrimeCore 3 C := Subgroup.commutator_le.mpr fun t ht d hd =>
        hcomm t ht d (Subgroup.map_mono hDE hd)
  have hTsne : T.map κ ≠ ⊥ := fun hb => hL₀bad
    ((Subgroup.map_eq_bot_iff_of_injective T hκinj).mp hb)
  obtain ⟨n, hn⟩ := hTs2.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hTsne (Subgroup.card_eq_one.mp (by simpa using hn))
  have h2dvd : 2 ∣ Nat.card (T.map κ) := by
    rw [hn]
    exact dvd_pow_self 2 hn0
  exact odd_card_pPrimeCoreIn_of_not_le hS hD1 hp hM hgen.2.2.2.ge hgen.2.1.2.2.2.2
    (h2dvd.trans (Subgroup.card_dvd_of_le (hTsO.trans (glbPrimeCore_le_pPrimeCoreIn 3 C))))

theorem l34_not_exists_conj_lines (hS : Setting G) (hU0 : FullCoreLocal G) (hD1 : TheoremD1 G)
    (hK1 : KFactL34TwoSignalizer) (hK2 : KFactL34Three) (hK10 : KFactL34OuterCentralizer)
    (hSig : SignalizerTwoGroupKFact) (hp : 3 ∈ rankThreeSigmaA G) {P : Sylow 3 G}
    {M : Subgroup G} (hM : IsCoreMaxLocal 3 P M) {x : G} (hgen : IsGenericPoint 3 P M x)
    {J : Subgroup G} (hJ : IsL34Normal M x J) {D : Subgroup G}
    (hDE : D ≤ ((P : Subgroup G) ⊓ J) ⊔ zpowers x) (hD : IsElemAbelian 3 D)
    (hDcard : Nat.card D = 3 ^ 2) :
    ¬ ∃ S : Finset (Subgroup G), S.card = 3 ∧ ∀ L ∈ S, L ≤ D ∧ Nat.card L = 3 ∧
        ∃ g : G, L = (zpowers x).map (MulAut.conj g).toMonoidHom := by
  classical
  rintro ⟨S, hScard, hS'⟩
  obtain ⟨hPM, -⟩ := sylow_le_of_isCoreMaxLocal hS hp hM
  have hDM : D ≤ M := (hDE.trans (sup_le inf_le_left (zpowers_le.mpr hgen.1))).trans hPM
  set T₀ : Subgroup G := pCoreOf 2 M with hT₀
  have hT₀2 : IsPGroup 2 T₀ := CFSG.PreuniquenessRankFour.Helpers.pCoreOf_isPGroup 2 M
  have hMT₀ : M ≤ normalizer (T₀ : Set G) :=
    CFSG.PreuniquenessRankFour.Helpers.subgroup_normalizes_pCoreOf 2 M
  have hcop : Nat.Coprime 3 (Nat.card T₀) := by
    obtain ⟨b, hb⟩ := hT₀2.exists_card_eq
    rw [hb]
    exact Nat.Coprime.pow_right _ (by norm_num)
  have hC : ∀ d ∈ D, (∀ t ∈ T₀, d * t = t * d) → d = 1 := by
    intro d hd hdc
    have hdT : d ∈ T₀ := hS.charTwo M hM.1.1
      ⟨hDM hd, mem_centralizer_iff.mpr fun t ht => (hdc t ht).symm⟩
    obtain ⟨k, hk⟩ := hT₀2 ⟨d, hdT⟩
    have h2 : orderOf d ∣ 2 ^ k :=
      orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
    have hp' : orderOf d ∣ 3 := orderOf_dvd_of_pow_eq_one (hD.2 d hd)
    have hcoprime : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right _ (by norm_num)
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (hcoprime.gcd_eq_one ▸ Nat.dvd_gcd hp' h2))
  obtain ⟨L₁, L₂, hne, ⟨hL₁D, hL₁c, hL₁b⟩, ⟨hL₂D, hL₂c, hL₂b⟩⟩ :=
    CFSG.LocalAnalysis.RankFourTheoremC.exists_two_bad_lines Nat.prime_three hD hDcard
      (fun d hd => hMT₀ (hDM hd)) hcop hC
  have hkey : ∀ L ∈ S, ⁅T₀ ⊓ centralizer (L : Set G), D⁆ ≠ ⊥ → False := fun L hL hbad => by
    obtain ⟨hLD, -, g, hg⟩ := hS' L hL
    exact l34_false_of_bad_conj_line hS hU0 hD1 hK1 hK2 hK10 hSig hp hM hgen hJ hDE hD hLD hbad
      hg
  by_cases h1 : L₁ ∈ S
  · exact hkey L₁ h1 hL₁b
  by_cases h2 : L₂ ∈ S
  · exact hkey L₂ h2 hL₂b
  have hcard : (insert L₁ (insert L₂ S)).card = 3 + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, h1]), Finset.card_insert_of_notMem h2,
      hScard]
  have := CFSG.LocalAnalysis.RankFourTheoremC.card_lines_le Nat.prime_three hDcard
    (insert L₁ (insert L₂ S)) (by
      intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact ⟨hL₁D, hL₁c⟩
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact ⟨hL₂D, hL₂c⟩
      obtain ⟨hLD, hLc, -⟩ := hS' L hL
      exact ⟨hLD, hLc⟩)
  omega

end CFSG.LocalAnalysis.RankThreeTheoremC
