module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Basic
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Lines
import CFSG.Goldschmidt.Steps.Sec82PGroup
import CFSG.GroupTheory.SteinbergBSNormalPlane
import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.RankThree.PartOne.K1214.CycAlg
import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank65Plane
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.GroupTheory.SteinbergBSNormalPlane
import CFSG.Shared.RankThree.PartOne.S9.Planes.Basic_2

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.AGLEmbedding Subgroup

section General

variable {G : Type} [Group G] [Finite G]

private theorem p65r2_pRank_centralizer_ge {p : ℕ} (hp : p.Prime) {R U : Subgroup G}
    (hR : IsPGroup p R) (hUR : U ≤ R) (hRU : R ≤ normalizer (U : Set G)) (hU : IsElemAbelian p U)
    (hUc : Nat.card U = p ^ 2) (hR4 : 4 ≤ Open.pRank p R) :
    3 ≤ Open.pRank p (R ⊓ centralizer (U : Set G)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hAR, hA, hAc⟩ := RankThreeTheoremC.exists_isElemAbelian_of_le_pRank hp hR4
  have hidx := p65r2_relIndex_centralizer_le hp hR hUR hRU hU hUc
  have hrel : (centralizer (U : Set G)).relIndex A ≤ p :=
    (relIndex_le_of_le_right hAR (by
      rw [Subgroup.relIndex]
      exact Subgroup.index_ne_zero_of_finite)).trans hidx
  have h1 := relIndex_mul_card (centralizer (U : Set G)) A
  have hcard : p ^ 3 ≤ Nat.card ↥(centralizer (U : Set G) ⊓ A) := by
    by_contra hlt
    push Not at hlt
    have h3 : (centralizer (U : Set G)).relIndex A * Nat.card ↥(centralizer (U : Set G) ⊓ A) <
        p * p ^ 3 := Nat.mul_lt_mul_of_le_of_lt hrel hlt hp.pos
    rw [h1, hAc] at h3
    exact absurd h3 (by rw [← pow_succ']; exact lt_irrefl _)
  have hE : IsElemAbelian p (centralizer (U : Set G) ⊓ A) := IsElemAbelian.mono hA inf_le_right
  obtain ⟨k, hk⟩ := (elementary_isPGroup p _ hE).exists_card_eq
  have hk3 : 3 ≤ k := by
    rw [hk] at hcard
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hcard
  exact hk3.trans (GLTheoremA.S11.y10xE_le_pRank hp (le_inf (inf_le_right.trans hAR) inf_le_left) hE hk)

end General

section Situation

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x z : G}

private theorem p65r2_conj_not_mem (hS : Situation G p P M) (hx : Point P M x) {U : Subgroup G}
    (hU3 : ∀ u ∈ U, 3 ≤ Open.pRank p (centralizer ({u} : Set G))) (g : G) : g * x * g⁻¹ ∉ U := by
  intro hxU
  have h3 := hU3 _ hxU
  have h2 := hx.pRank_centralizer_le hS
  rw [p65r2_pRank_centralizer_conj hS.prime] at h3
  omega

private theorem p65r2_not_conj (hS : Situation G p P M) (hx : Point P M x) {U : Subgroup G}
    (hU3 : ∀ u ∈ U, 3 ≤ Open.pRank p (centralizer ({u} : Set G))) (g : G) :
    (zpowers x ⊔ zpowers z).map (MulAut.conj g).toMonoidHom ≠ U := by
  intro hgU
  refine p65r2_conj_not_mem hS hx hU3 g ?_
  rw [← hgU]
  exact ⟨x, Subgroup.mem_sup_left (mem_zpowers x), rfl⟩

private theorem p65r2_central_mem_zpowers (hS : Situation G p P M) (hx : Point P M x)
    (hz : Central P z) {Q U : Subgroup G} (hBQ : zpowers x ⊔ zpowers z ≤ Q) (hUQ : U ≤ Q)
    (hU : IsElemAbelian p U) (hU9 : Nat.card U = p ^ 2)
    (hU3 : ∀ u ∈ U, 3 ≤ Open.pRank p (centralizer ({u} : Set G))) {w : G}
    (hw3 : orderOf w = p) (hwc : ∀ q ∈ Q, q * w = w * q) : w ∈ zpowers z := by
  by_contra hwz
  have hprime := hS.prime
  have hpl := plane_of_central hS hx hz
  have hwp : w ^ p = 1 := by rw [← hw3]; exact pow_orderOf_eq_one w
  have hwB : w ∈ zpowers x ⊔ zpowers z := hpl.mem_of_mem_centralizer w
    (mem_centralizer_iff.2 fun b hb => hwc b (hBQ hb)) hwp
  have h2 := pRank_centralizer_le_of_mem_plane hS hx hz hwB hwz
  have h3 : 3 ≤ Open.pRank p (centralizer ({w} : Set G)) := by
    by_cases hwU : w ∈ U
    · exact hU3 w hwU
    · have hc : ∀ u ∈ U, u * w = w * u := fun u hu => hwc u (hUQ hu)
      obtain ⟨hel, hcard⟩ := p65r2_sup_zpowers hprime hU hwp hwU hc
      refine GLTheoremA.S11.y10xE_le_pRank hprime ?_ hel (k := 3) (by rw [hcard, hU9]; ring)
      exact sup_le (fun u hu => mem_centralizer_singleton_iff.2 (hc u hu))
        (zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl))
  omega

private theorem p65r2_weakly_closed (hS : Situation G p P M) (hx : Point P M x)
    (hz : Central P z) {Q U : Subgroup G} (hBQ : zpowers x ⊔ zpowers z ≤ Q) (hUQ : U ≤ Q)
    (hU : IsElemAbelian p U) (hU9 : Nat.card U = p ^ 2)
    (hU3 : ∀ u ∈ U, 3 ≤ Open.pRank p (centralizer ({u} : Set G))) {w : G}
    (hw3 : orderOf w = p) (hwc : ∀ q ∈ Q, q * w = w * q) {g : G}
    (hg : g * w * g⁻¹ ∈ zpowers x ⊔ zpowers z) : g * w * g⁻¹ ∈ zpowers w := by
  have hwz : w ∈ zpowers z := p65r2_central_mem_zpowers hS hx hz hBQ hUQ hU hU9 hU3 hw3 hwc
  have : Fact p.Prime := ⟨hS.prime⟩
  have hz3 : orderOf z = p := orderOf_eq_prime hz.pow_eq_one hz.ne_one
  have heq : zpowers w = zpowers z := Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hwz)
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hz3, hw3])
  obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (show z ∈ zpowers w by rw [heq]; exact mem_zpowers z)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hwz
  have hgz : g * z * g⁻¹ ∈ zpowers x ⊔ zpowers z := by
    have : g * z * g⁻¹ = (g * w * g⁻¹) ^ j := by rw [conj_zpow, hj]
    rw [this]
    exact zpow_mem hg j
  have hgz' := mem_zpowers_of_conj_mem_plane hS hx hz hgz
  have : g * w * g⁻¹ = (g * z * g⁻¹) ^ k := by rw [conj_zpow, hk]
  rw [heq, this]
  exact zpow_mem hgz' k

private theorem p65r2_centralizer_le (hS : Situation G p P M) {E : Subgroup G} (hEM : E ≤ M)
    (hE : IsElemAbelian p E) (hE3 : Nat.card E = p ^ 3) {y : G} (hyM : y ∈ M)
    (hy : orderOf y = p) (hEy : E ≤ centralizer ({y} : Set G)) :
    centralizer ({y} : Set G) ≤ M :=
  hS.centralizer_le_of_pRank hyM hy
    (GLTheoremA.S11.y10xE_le_pRank hS.prime (le_inf hEM hEy) hE hE3)

private theorem p65r2_normalizer_zpowers_le (hS : Situation G p P M) {E : Subgroup G}
    (hEM : E ≤ M) (hE : IsElemAbelian p E) (hE3 : Nat.card E = p ^ 3) {y : G} (hyM : y ∈ M)
    (hy : orderOf y = p) (hEy : E ≤ centralizer ({y} : Set G)) :
    normalizer ((zpowers y : Subgroup G) : Set G) ≤ M := by
  have hprime := hS.prime
  have : Fact p.Prime := ⟨hprime⟩
  have hCM := p65r2_centralizer_le hS hEM hE hE3 hyM hy hEy
  obtain ⟨S, hES, hSC, hS3, hSidx⟩ :=
    RankThreeTheoremC.exists_sylow_le_of_isPGroup hprime hEy (elementary_isPGroup p E hE)
  have hSsyl : CFSG.ABGLocalTools.IsSylowOf p S (centralizer ({y} : Set G)) :=
    CFSG.ABGLocalTools.isSylowOf_iff.mpr ⟨hSC, hS3, hSidx⟩
  have hS2 : 2 ≤ Open.pRank p S := by
    have := GLTheoremA.S11.y10xE_le_pRank hprime hES hE hE3
    omega
  have hSM : normalizer (S : Set G) ≤ M := hS.normalizer_le hS3 (hSC.trans hCM) hS2
  exact (CFSG.LocalAnalysis.RankThreeTheoremC.le_sup_normalizer_of_isSylowOf
    (CFSG.normalizer_zpowers_le_normalizer_centralizer' y)
    hSsyl).trans (sup_le hCM hSM)

private theorem p65r2_normalizer_le_of_le_U (hS : Situation G p P M) {E U S : Subgroup G}
    (hEM : E ≤ M) (hE : IsElemAbelian p E) (hE3 : Nat.card E = p ^ 3)
    (hEU : E ≤ centralizer (U : Set G)) (hUM : U ≤ M) (hU : IsElemAbelian p U)
    (hU9 : Nat.card U = p ^ 2) (hSU : S ≤ U) (hS1 : 1 ≤ Open.pRank p S) :
    normalizer (S : Set G) ≤ M := by
  have hprime := hS.prime
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨E₁, hE₁S, -, hE₁c⟩ := RankThreeTheoremC.exists_isElemAbelian_of_le_pRank hprime (k := 1) hS1
  have hS3 : p ≤ Nat.card S := by
    have := Subgroup.card_le_of_le hE₁S
    rw [hE₁c] at this
    simpa using this
  obtain ⟨i, hi, hSi⟩ := (Nat.dvd_prime_pow hprime).1
    (show Nat.card S ∣ p ^ 2 by simpa [hU9] using Subgroup.card_dvd_of_le hSU)
  have hp1 := hprime.one_lt
  have hS : Nat.card S = p ∨ Nat.card S = p ^ 2 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [pow_zero] at hSi
      omega
    · exact Or.inl (by rw [hSi, pow_one])
    · exact Or.inr hSi
  rcases hS with hSc | hSc
  · have hSne : S ≠ ⊥ := fun hb => by
      rw [hb, Subgroup.card_bot] at hSc
      omega
    obtain ⟨u, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hSne
    have hu1' : (u : G) ≠ 1 := fun h1 => hu1 (Subtype.ext h1)
    have huS : (u : G) ∈ S := u.2
    have hup : (u : G) ^ p = 1 := hU.2 u (hSU huS)
    have hord : orderOf (u : G) = p := orderOf_eq_prime hup hu1'
    have heq : zpowers (u : G) = S := Subgroup.eq_of_le_of_card_ge (zpowers_le.2 huS)
      (by rw [Nat.card_zpowers, hord, hSc])
    rw [← heq]
    exact p65r2_normalizer_zpowers_le hS hEM hE hE3 (hUM (hSU huS)) hord
      (hEU.trans (centralizer_le (Set.singleton_subset_iff.2 (hSU huS))))
  · have hSeq : S = U := Subgroup.eq_of_le_of_card_ge hSU (by rw [hSc, hU9])
    subst hSeq
    refine hS.normalizer_le (IsPGroup.of_card (n := 2) hU9) hUM ?_
    exact GLTheoremA.S11.y10xE_le_pRank hprime le_rfl hU hU9

set_option linter.unusedVariables false in
theorem p65_centralizer_cyclic (hK : KFactP65RankTwo) (hS : Situation G p P M)
    (hx : Point P M x) (hz : Central P z) {f : ℕ} (hf : f.Prime) (hf2 : f ≠ 2) (hfp : f ≠ p)
    {F Fs R : Subgroup G} (hF : IsPGroup f F) (hF1 : F ≠ ⊥)
    (hBF : zpowers x ⊔ zpowers z ≤ normalizer (F : Set G))
    (hHM : ¬ normalizer (F : Set G) ≤ M) (hFs : IsPGroup f Fs) (hFsM : Fs ≤ M)
    (hBFs : zpowers x ⊔ zpowers z ≤ normalizer (Fs : Set G)) (hFFs : F < Fs)
    (hmax : ∀ F' : Subgroup G, F' ≤ M → IsPGroup f F' → F' ≠ ⊥ →
      zpowers x ⊔ zpowers z ≤ normalizer (F' : Set G) → Nat.card F < Nat.card F' →
      normalizer (F' : Set G) ≤ M)
    (hrankH : Open.pRank p (normalizer (F : Set G)) ≤ 2)
    (hR : IsPGroup p R) (hRM : R ≤ M) (hBR : zpowers x ⊔ zpowers z ≤ R)
    (hRFs : R ≤ normalizer (Fs : Set G)) (hR4 : 4 ≤ Open.pRank p R) :
    IsCyclic (R ⊓ centralizer (Fs : Set G) : Subgroup G) := by
  classical
  by_contra hnc
  have hprime := hS.prime
  have : Fact p.Prime := ⟨hprime⟩
  have : Fact f.Prime := ⟨hf⟩
  have : IsSimpleGroup G := hS.simple
  have hpl := plane_of_central hS hx hz
  have hBP : zpowers x ⊔ zpowers z ≤ (P : Subgroup G) := hpl.isIsolatedPlane.1
  have hRn : R ≤ normalizer ((R ⊓ centralizer (Fs : Set G) : Subgroup G) : Set G) :=
    (le_inf le_normalizer (hRFs.trans (normalizer_le_normalizer_CE Fs))).trans
      inf_normalizer_le_normalizer_inf
  obtain ⟨U, hUC, hRU, hUc, hUp, hUcomm⟩ :=
    CFSG.Goldschmidt.Sec82.exists_normal_plane_le_of_le hprime hS.ne_two hR inf_le_left hRn hnc
  have hU : IsElemAbelian p U :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p U).1
      (CFSG.IsElementaryAbelian.of_forall hUcomm hUp)
  have hUR : U ≤ R := hUC.trans inf_le_left
  have hUFs : U ≤ centralizer (Fs : Set G) := hUC.trans inf_le_right
  have hUM : U ≤ M := hUR.trans hRM
  obtain ⟨E, hEC, hE, hEc⟩ := RankThreeTheoremC.exists_isElemAbelian_of_le_pRank hprime
    (p65r2_pRank_centralizer_ge hprime hR hUR hRU hU hUc hR4)
  have hEM : E ≤ M := (hEC.trans inf_le_left).trans hRM
  have hEU : E ≤ centralizer (U : Set G) := hEC.trans inf_le_right
  have hU3 : ∀ u ∈ U, 3 ≤ Open.pRank p (centralizer ({u} : Set G)) := fun u hu =>
    GLTheoremA.S11.y10xE_le_pRank hprime (hEU.trans (centralizer_le (Set.singleton_subset_iff.2 hu))) hE hEc
  have hBU : zpowers x ⊔ zpowers z ≠ U := by
    intro hBU
    have := p65r2_conj_not_mem hS hx hU3 1
    rw [one_mul, inv_one, mul_one] at this
    exact this (hBU ▸ Subgroup.mem_sup_left (mem_zpowers x))
  obtain ⟨y, hyFs, hyN, hyF⟩ := kx_exists_mem_normalizer_not_mem_of_lt hFs hFFs
  have hEF : F < Fs ⊓ normalizer (F : Set G) := by
    rw [lt_iff_le_and_exists_mem_notMem]
    exact ⟨le_inf hFFs.le le_normalizer, y, ⟨hyFs, hyN⟩, hyF⟩
  have hE'p : IsPGroup f ↥(Fs ⊓ normalizer (F : Set G)) := hFs.to_le inf_le_left
  have hBN : zpowers x ⊔ zpowers z ≤
      normalizer ((Fs ⊓ normalizer (F : Set G) : Subgroup G) : Set G) :=
    (le_inf hBFs (hBF.trans le_normalizer)).trans inf_normalizer_le_normalizer_inf
  have hUN : U ≤ normalizer ((Fs ⊓ normalizer (F : Set G) : Subgroup G) : Set G) :=
    hUFs.trans ((centralizer_le (SetLike.coe_subset_coe.2 inf_le_left)).trans
      (centralizer_le_normalizer _))
  have hUH : U ≤ normalizer (F : Set G) :=
    hUFs.trans ((centralizer_le (SetLike.coe_subset_coe.2 hFFs.le)).trans
      (centralizer_le_normalizer _))
  have hHK : CatalogSimpleSections ↥(normalizer (F : Set G)) :=
    catalogSimpleSections_of_isKProper hS.toGlobal.d1Global.kProper _
      (p65r2_normalizer_ne_top hF1 hFFs)
  have hrank2 : Open.pRank p (normalizer (F : Set G)) = 2 :=
    le_antisymm hrankH (GLTheoremA.S11.y10xE_le_pRank hprime hBF hpl.isElemAbelian hpl.card_eq)
  have hQ₀ : IsPGroup p ↥(zpowers x ⊔ zpowers z ⊔ U) := hR.to_le (sup_le hBR hUR)
  obtain ⟨Q, hQ₀Q, hQH, hQ3, hQidx⟩ := RankThreeTheoremC.exists_sylow_le_of_isPGroup hprime (sup_le hBF hUH) hQ₀
  have hBQ : zpowers x ⊔ zpowers z ≤ Q := le_sup_left.trans hQ₀Q
  have hUQ : U ≤ Q := le_sup_right.trans hQ₀Q
  have hQM : Q ≤ M := le_of_plane_le hS hBP (centralizer_plane_le hS hz) hQ3 hBQ
  have hcyc : IsCyclic (center Q) :=
    p65r2_isCyclic_center hprime hQ3 hBQ hUQ hpl.card_eq hU hUc hpl.mem_of_mem_centralizer hBU
  have hcop : Nat.Coprime (Nat.card ↥(Fs ⊓ normalizer (F : Set G))) (2 * p) := by
    obtain ⟨n, hn⟩ := hE'p.exists_card_eq
    rw [hn]
    exact Nat.Coprime.pow_left n (Nat.Coprime.mul_right
      ((Nat.coprime_primes hf Nat.prime_two).2 hf2) ((Nat.coprime_primes hf hprime).2 hfp))
  have hW := hK G p (normalizer (F : Set G)) Q (zpowers x ⊔ zpowers z) U hprime hS.p_ge hHK hrank2
    hQH hQ3 hQidx hcyc hBQ hpl.isElemAbelian hpl.card_eq hUQ hU hUc
    (fun g _ => p65r2_not_conj hS hx hU3 g)
    (fun w _ hw3 hwc g _ hg => p65r2_weakly_closed hS hx hz hBQ hUQ hU hUc hU3 hw3 hwc hg)
    ⟨normalizer (F : Set G) ⊓ M, inf_le_left, fun heq => hHM (inf_eq_left.1 heq),
      fun S hSU hS1 g hg => ⟨hg.2,
        p65r2_normalizer_le_of_le_U hS hEM hE hEc hEU hUM hU hUc hSU hS1 hg.1⟩,
      fun S hSQ hS2 g hg => ⟨hg.2, hS.normalizer_le (hQ3.to_le hSQ) (hSQ.trans hQM) hS2 hg.1⟩⟩
    (Fs ⊓ normalizer (F : Set G)) inf_le_right (sup_le hBN hUN) hcop
  obtain ⟨-, hHO, hOc⟩ :=
    CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec p (normalizer (F : Set G))
  have hOM : rankThreePrimeCore p (normalizer (F : Set G)) ≤ M :=
    p65_le_of_plane_centralizers_le hprime hU hUc (hUH.trans hHO)
      ((Nat.Prime.coprime_iff_not_dvd hprime).1 hOc) fun u hu hu1 =>
        p65r2_centralizer_le hS hEM hE hEc (hUM hu) (orderOf_eq_prime (hUp u hu) hu1)
          (hEU.trans (centralizer_le (Set.singleton_subset_iff.2 hu)))
  exact hHM (p65_normalizer_le_of_enlarged hprime hf (hR.to_le hBR) hmax hBF hOM hEF hE'p hBN hW)

end Situation

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
