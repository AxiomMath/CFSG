module

public import CFSG.LocalAnalysis.RankFourTheoremC.PPointDelta
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.PrimeComplementCore
public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.LocalAnalysis.AGLEmbedding.NongenerationTransfer
import CFSG.Assembly.LowTwoRankDefs
import CFSG.Assembly.RankThreeEvenDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.KFactSections3

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers CFSG.ABGLocalTools CFSG.AGLEmbedding
  CFSG.LocalAnalysis.RankThreeTheoremC Subgroup

section Quot

variable {G : Type} [Group G] [Finite G]

theorem exists_sylow_through {p : ℕ} {P : Sylow p G} {M : Subgroup G}
    (hFC : FullCoreLocality G) (hloc : D1Local p P M) {U H : Subgroup G} (hUp : IsPGroup p U)
    (hU2 : 2 ≤ Open.pRank p U) (hUM : U ≤ M) (hUH : U ≤ H) :
    ∃ F : Subgroup G, IsSylowOf p F H ∧ U ≤ F ∧ F ≤ M := by
  have hprime := hloc.beta.1
  have : Fact p.Prime := ⟨hprime⟩
  have hUA : U ≤ H ⊓ M := le_inf hUH hUM
  obtain ⟨T₁, hT₁⟩ := (hUp.comap_subtype (K := H ⊓ M)).exists_le_sylow
  set F'' : Subgroup G := (T₁ : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype
  have hF''A : IsSylowOf p F'' (H ⊓ M) := ⟨T₁, rfl⟩
  have hUF'' : U ≤ F'' := fun r hr => ⟨⟨r, hUA hr⟩, hT₁ hr, rfl⟩
  have hF''M : F'' ≤ M := hF''A.le.trans inf_le_right
  have hF''H : F'' ≤ H := hF''A.le.trans inf_le_left
  have hF''p : IsPGroup p F'' := hF''A.isPGroup
  obtain ⟨T₂, hT₂⟩ := (hF''p.comap_subtype (K := H)).exists_le_sylow
  set F' : Subgroup G := (T₂ : Subgroup ↥H).map H.subtype
  have hF'H : IsSylowOf p F' H := ⟨T₂, rfl⟩
  have hF''F' : F'' ≤ F' := fun r hr => ⟨⟨r, hF''H hr⟩, hT₂ hr, rfl⟩
  refine ⟨F', hF'H, hUF''.trans hF''F', ?_⟩
  have hF'F'' : F' ≤ F'' := by
    by_contra hnle
    have hlt : F''.subgroupOf F' < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop => hnle (Subgroup.subgroupOf_eq_top.mp htop)
    have : Group.IsNilpotent ↥F' := hF'H.isPGroup.isNilpotent
    obtain ⟨n, hn, hnB⟩ := exists_mem_notMem_of_lt
      (Group.normalizerCondition_of_isNilpotent _ hlt)
    rw [← Subgroup.subgroupOf_normalizer_eq hF''F'] at hn
    have hrk : 2 ≤ Open.pRank p F'' :=
      hU2.trans (CFSG.PreuniquenessRankFour.Helpers.pRank_mono p hprime hUF'')
    have hnM : (n : G) ∈ M := normalizer_le_of_two_le_pRank hFC hloc hF''p hF''M hrk hn
    have hQA : F'' ⊔ zpowers (n : G) ≤ H ⊓ M :=
      sup_le hF''A.le (zpowers_le.mpr ⟨hF'H.le n.2, hnM⟩)
    have hQF' : F'' ⊔ zpowers (n : G) ≤ F' := sup_le hF''F' (zpowers_le.mpr n.2)
    have hQ : F'' ⊔ zpowers (n : G) = F'' :=
      hF''A.eq_of_le le_sup_left hQA (hF'H.isPGroup.to_le hQF')
    exact hnB (hQ ▸ Subgroup.mem_sup_right (mem_zpowers (n : G)))
  exact hF'F''.trans hF''M

end Quot

section Fin

variable {Y : Type*} [Group Y] [Finite Y]

theorem centralizes_of_normal_centralizer (hcore : primeComplementCore (G := Y) 3 = ⊥)
    {Γ O K S R : Subgroup Y} {x : Y} (hxo : orderOf x = 3) (hcop : Nat.Coprime 3 (Nat.card O))
    (hOΓ : ∀ g ∈ Γ, ∀ o ∈ O, g * o * g⁻¹ ∈ O) (hxΓ : x ∈ Γ) (hKn : K.Normal)
    (hKC : K ≤ centralizer ({x} : Set Y)) (hKΓ : ¬ K ≤ Γ) (hSyl : IsSylowOf 3 S ⊤)
    (hΩ : ∀ s ∈ S, s ^ 3 = 1 → s ∈ R)
    (hothers : ∀ a ∈ R, a ≠ 1 → zpowers a ≠ zpowers x → centralizer ({a} : Set Y) ≤ Γ) :
    ∀ o ∈ O, o * x = x * o := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx3 : x ^ 3 = 1 := by rw [← hxo]; exact pow_orderOf_eq_one x
  intro o ho
  have hdO : o * x * o⁻¹ * x⁻¹ ∈ O := by
    have := O.mul_mem ho (hOΓ x hxΓ o⁻¹ (O.inv_mem ho))
    simpa [mul_assoc] using this
  have hfin : o * x * o⁻¹ * x⁻¹ = 1 → o * x = x * o := fun h => by
    have h1 : o * x * o⁻¹ = x := mul_inv_eq_one.mp h
    calc o * x = (o * x * o⁻¹) * o := by group
      _ = x * o := by rw [h1]
  by_cases hxK : x ∈ K
  ·
    have hc : o * x * o⁻¹ ∈ K := hKn.conj_mem x hxK o
    have hcx : (o * x * o⁻¹) * x = x * (o * x * o⁻¹) := mem_centralizer_singleton_iff.mp (hKC hc)
    apply hfin
    have hcomm : Commute (o * x * o⁻¹) x⁻¹ := by
      have : Commute (o * x * o⁻¹) x := hcx
      exact this.inv_right
    have hc3 : (o * x * o⁻¹) ^ 3 = 1 := by rw [conj_pow, hx3, mul_one, mul_inv_cancel]
    have hg3 : (o * x * o⁻¹ * x⁻¹) ^ 3 = 1 := by
      rw [hcomm.mul_pow, hc3, inv_pow, hx3, inv_one, one_mul]
    have hord : orderOf (o * x * o⁻¹ * x⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
    have hord2 : orderOf (o * x * o⁻¹ * x⁻¹) ∣ Nat.card O := by
      have := orderOf_dvd_natCard (⟨_, hdO⟩ : O)
      rwa [Subgroup.orderOf_mk] at this
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord hord2)
  ·
    have h3K : 3 ∣ Nat.card K := by
      by_contra h3
      have hKcop : Nat.Coprime 3 (Nat.card K) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
      have := normal_coprime_le_primeComplementCore 3 K hKn hKcop
      rw [hcore] at this
      exact hKΓ (this.trans bot_le)
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 h3K
    have hko : orderOf (k : Y) = 3 := (Subgroup.orderOf_coe k).trans hk
    obtain ⟨Q, hQ⟩ : ∃ Q : Sylow 3 Y, (Q : Subgroup Y) = S := by
      obtain ⟨-, hp, hdvd⟩ := isSylowOf_iff.1 hSyl
      rw [Subgroup.relIndex_top_right] at hdvd
      exact ⟨hp.toSylow hdvd, IsPGroup.toSylow_coe _ _⟩
    have hkp : IsPGroup 3 (zpowers (k : Y)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hko, pow_one])
    obtain ⟨Q', hQ'⟩ := hkp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y Q Q'
    have hkQ' : (k : Y) ∈ ((g • Q : Sylow 3 Y) : Subgroup Y) := by
      rw [hg]
      exact hQ' (mem_zpowers _)
    rw [Sylow.coe_subgroup_smul, hQ, Subgroup.mem_smul_pointwise_iff_exists] at hkQ'
    obtain ⟨a, haS, hak⟩ := hkQ'
    have hak2 : g * a * g⁻¹ = (k : Y) := by
      simpa [MulAut.smul_def, MulAut.conj_apply] using hak
    have hak' : a = g⁻¹ * (k : Y) * g := by
      rw [← hak2]
      group
    have haK : a ∈ K := by
      rw [hak']
      simpa using hKn.conj_mem (k : Y) k.2 g⁻¹
    have ha3 : a ^ 3 = 1 := by
      have h1 : (g⁻¹ * (k : Y) * g) ^ 3 = g⁻¹ * (k : Y) ^ 3 * g := by
        simpa using conj_pow (a := g⁻¹) (b := (k : Y)) (i := 3)
      have hk3 : (k : Y) ^ 3 = 1 := by rw [← hko]; exact pow_orderOf_eq_one _
      rw [hak', h1, hk3]
      group
    have haR : a ∈ R := hΩ a haS ha3
    have ha1 : a ≠ 1 := by
      intro h1
      rw [h1] at hak2
      have : (k : Y) = 1 := by simpa using hak2.symm
      rw [this, orderOf_one] at hko
      omega
    have hax : zpowers a ≠ zpowers x := by
      intro h
      apply hxK
      have : x ∈ zpowers a := h ▸ mem_zpowers x
      exact zpowers_le.mpr haK this
    have hCa := hothers a haR ha1 hax
    have hCK : centralizer (K : Set Y) ≤ Γ :=
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr haK)).trans hCa
    have hCn : (centralizer (K : Set Y)).Normal := ⟨fun c hc y => by
      rw [mem_centralizer_iff]
      intro k hk
      have h1 : (y⁻¹ * k * y) * c = c * (y⁻¹ * k * y) := by
        have := mem_centralizer_iff.mp hc (y⁻¹ * k * y) (by simpa using hKn.conj_mem k hk y⁻¹)
        exact this
      calc k * (y * c * y⁻¹) = y * ((y⁻¹ * k * y) * c) * y⁻¹ := by group
        _ = y * (c * (y⁻¹ * k * y)) * y⁻¹ := by rw [h1]
        _ = y * c * y⁻¹ * k := by group⟩
    have hxC : x ∈ centralizer (K : Set Y) := by
      rw [mem_centralizer_iff]
      intro k hk
      exact mem_centralizer_singleton_iff.mp (hKC hk)
    have hdC : o * x * o⁻¹ * x⁻¹ ∈ centralizer (K : Set Y) :=
      Subgroup.mul_mem _ (hCn.conj_mem x hxC o) (Subgroup.inv_mem _ hxC)
    have hDbot : O ⊓ centralizer (K : Set Y) = ⊥ := by
      refine eq_bot_of_normal_in_normal hcore (C := centralizer (K : Set Y)) inf_le_right
        (hcop.coprime_dvd_right (Subgroup.card_dvd_of_le inf_le_left)) ?_
      intro c hc δ hδ
      exact ⟨hOΓ c (hCK hc) δ hδ.1, hCn.conj_mem δ hδ.2 c⟩
    exact hfin (by simpa using (Subgroup.mem_bot.mp (hDbot ▸ (⟨hdO, hdC⟩ :
      o * x * o⁻¹ * x⁻¹ ∈ O ⊓ centralizer (K : Set Y)))))

end Fin

end CFSG.LocalAnalysis.RankFourTheoremC
