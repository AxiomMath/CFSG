module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection9.theorem_9_1
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-!
# Corollary 9.2 from BG Section 9

This file contains the support package and proof of Corollary 9.2 from `docs/section9.tex`.
-/

section Section9

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]

public theorem CFSG.section9_c92_exists_pSubgroup_two_le_generatorRank_of_two_le_groupRank
    {R : Type*} [Group R] [Finite R] (hrank : 2 ≤ groupRank R) :
    ∃ p : Nat.Primes, ∃ A : Subgroup R,
      IsPGroup p.val A ∧ IsMulCommutative A ∧ 2 ≤ generatorRank A := by
  let S : Set ℕ := {n : ℕ | ∃ q : ℕ, Nat.Prime q ∧ n ≤ primeRank q R}
  have hrank' : 1 < sSup S := by
    exact lt_of_lt_of_le (by decide : 1 < 2) (by simpa [groupRank, S] using hrank)
  have hSbdd : BddAbove S := by
    refine ⟨Nat.card R, ?_⟩
    intro n hn
    rcases hn with ⟨q, _hqprime, hnq⟩
    exact hnq.trans (CFSG.primeRank_le_natCard (p := q) R)
  have hSnonempty : S.Nonempty := by
    by_contra hS
    have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have : ¬ 1 < sSup S := by simp [hSempty]
    exact this hrank'
  have hsSup_mem : sSup S ∈ S := Nat.sSup_mem hSnonempty hSbdd
  rcases hsSup_mem with ⟨q, hqprime, hsSup_le⟩
  have hqrank : 1 < primeRank q R := lt_of_lt_of_le hrank' hsSup_le
  let T : Set ℕ :=
    {n : ℕ | ∃ A : Subgroup R, IsPGroup q A ∧ IsMulCommutative A ∧ n ≤ generatorRank A}
  have hqrank' : 1 < sSup T := by
    simpa [primeRank, T] using hqrank
  have hTbdd : BddAbove T := by
    refine ⟨Nat.card R, ?_⟩
    intro n hn
    rcases hn with ⟨A, _hAq, _hAcomm, hnA⟩
    exact hnA.trans <|
      (CFSG.generatorRank_le_natCard_local A).trans (Subgroup.card_le_card_group A)
  have hTnonempty : T.Nonempty := by
    by_contra hT
    have hTempty : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    have : ¬ 1 < sSup T := by simp [hTempty]
    exact this hqrank'
  have htSup_mem : sSup T ∈ T := Nat.sSup_mem hTnonempty hTbdd
  rcases htSup_mem with ⟨A, hAq, hAcomm, htSup_le⟩
  exact ⟨⟨q, hqprime⟩, A, hAq, hAcomm,
    Nat.succ_le_of_lt (lt_of_lt_of_le hqrank' htSup_le)⟩

public theorem CFSG.section9_c92_generatorRank_at_least_two_of_elementaryAbelian_card_p_sq
    {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [Finite A]
    [IsElementaryAbelian p A] (hA : Nat.card A = p ^ 2) :
    2 ≤ generatorRank A := by
  let : CommGroup A := IsMulCommutative.instCommGroup
  have hcard_dvd : Nat.card A ∣ p ^ Group.rank A := by
    simpa using card_dvd_exponent_pow_rank' (G := A) (n := p) (fun a =>
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
        (show Monoid.exponent A ∣ p by simpa using IsElementaryAbelian.exponent_dvd_p p A) a)
  rw [hA] at hcard_dvd
  have hle_rank : 2 ≤ Group.rank A := by
    exact (Nat.pow_dvd_pow_iff_le_right (Nat.Prime.one_lt (Fact.out : Nat.Prime p))).mp hcard_dvd
  simpa [generatorRank_eq_group_rank] using hle_rank

omit [IsMinCE G] in
private theorem CFSG.section9_c92_exists_elementaryAbelian_noncyclic_subgroup_of_two_le_groupRank
    {K : Subgroup G} (hKrank : 2 ≤ groupRank K) :
    ∃ p : ℕ, p.Prime ∧ ∃ B : Subgroup G,
      B ≤ K ∧ IsElementaryAbelian p B ∧ ¬ IsCyclic B := by
  classical
  obtain ⟨p0, A0, hA0p, hA0comm, hA0gen⟩ :=
    section9_c92_exists_pSubgroup_two_le_generatorRank_of_two_le_groupRank (R := K) hKrank
  let p : ℕ := p0.val
  have hp : p.Prime := p0.property
  let : Fact p.Prime := ⟨hp⟩
  let Ωsub : Subgroup A0 := omega₁ (G := A0) (p := p)
  have : Fact (IsPGroup p A0) := ⟨hA0p⟩
  have hΩelem : IsElementaryAbelian p Ωsub := by
    let : IsMulCommutative A0 := hA0comm
    simpa [Ωsub] using IsElementaryAbelian.omega₁_of_isMulCommutative (p := p) A0
  have hΩcard :
      Nat.card Ωsub = Nat.card (A0 ⧸ frattini A0) := by
    let : IsMulCommutative A0 := hA0comm
    simpa [Ωsub] using
      CFSG.omega₁_card_eq_card_quotient_frattini_of_commutative_local (p := p) A0
  have hquot_rank : 2 ≤ generatorRank (A0 ⧸ frattini A0) :=
    hA0gen.trans (generatorRank_le_generatorRank_quotient_frattini (p := p) A0)
  have hpow_le_quot : p ^ 2 ≤ Nat.card (A0 ⧸ frattini A0) := by
    let : IsElementaryAbelian p (A0 ⧸ frattini A0) :=
      isElementaryAbelian_quotient_frattini (R := A0) (p := p)
    calc
      p ^ 2 ≤ p ^ generatorRank (A0 ⧸ frattini A0) := by
        exact Nat.pow_le_pow_right (Nat.Prime.pos (Fact.out : Nat.Prime p)) hquot_rank
      _ ≤ Nat.card (A0 ⧸ frattini A0) := by
        exact CFSG.elementaryAbelian_card_ge_pow_generatorRank_local
          (p := p) (A0 ⧸ frattini A0)
  have hpow_le_Ω : p ^ 2 ≤ Nat.card Ωsub := by
    rw [hΩcard]
    exact hpow_le_quot
  have hΩp : IsPGroup p Ωsub := IsElementaryAbelian.isPGroup p Ωsub
  rcases hΩp.exists_card_eq with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    rw [hk] at hpow_le_Ω
    exact
      (Nat.pow_le_pow_iff_right (Nat.Prime.one_lt (Fact.out : Nat.Prime p))).mp hpow_le_Ω
  have : Ωsub.Normal := by
    let : Ωsub.Characteristic := by
      simpa [Ωsub] using (omega₁_characteristic (G := A0) (p := p))
    infer_instance
  have : Fact (IsPGroup p A0) := ⟨hA0p⟩
  obtain ⟨C, _hCnorm, hCΩ, hCcard⟩ :=
    lemma_1_22 (G := A0) p Ωsub inferInstance k hk 2 hk2
  have hCelem : IsElementaryAbelian p C := by
    let : IsElementaryAbelian p Ωsub := hΩelem
    exact CFSG.isElementaryAbelian_of_le (p := p) hCΩ
  let f : A0 →* G := K.subtype.comp A0.subtype
  let B : Subgroup G := C.map f
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext <| Subtype.ext <| by
      simpa [f] using hxy
  have hB_le_K : B ≤ K := by
    intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨c, _hc, rfl⟩
    exact ((c : A0) : K).2
  have hBelem : IsElementaryAbelian p B := by
    let : IsElementaryAbelian p C := hCelem
    simpa [B, f] using IsElementaryAbelian.map (p := p) (A := C) f
  have hBgen_eq : generatorRank B = generatorRank C := by
    simpa [B, f] using CFSG.section9_t91_generatorRank_map_injective_eq (A := C) f hf_inj
  have hCgen : 2 ≤ generatorRank C := by
    let : IsElementaryAbelian p C := hCelem
    exact section9_c92_generatorRank_at_least_two_of_elementaryAbelian_card_p_sq (p := p) hCcard
  have hBnoncyc : ¬ IsCyclic B := by
    intro hcyc
    have hle : generatorRank B ≤ 1 := generatorRank_le_one_of_isCyclic (G := B) hcyc
    omega
  exact ⟨p, hp, B, hB_le_K, hBelem, hBnoncyc⟩

public theorem CFSG.section9_c92_not_isCyclic_min_ce :
    ¬ IsCyclic G := by
  intro hcyc
  let : IsCyclic G := hcyc
  let : CommGroup G := IsCyclic.commGroup
  exact IsMinCE.not_solvable (G := G) (_root_.Group.isSolvable_of_comm (fun a b : G => mul_comm a b))

private theorem CFSG.section9_c92_bot_not_unique :
    (⊥ : Subgroup G) ∉ section9UniqueSubgroups G := by
  classical
  intro hbot
  rcases hbot with ⟨_hproper, M, hMuniq⟩
  have hMcont : M ∈ section9MaximalSubgroupsContaining (⊥ : Subgroup G) := by
    rw [hMuniq]
    simp
  have hMtop : M = ⊤ := by
    apply top_le_iff.mp
    intro g _hg
    by_cases hgcyc : Subgroup.zpowers g = ⊤
    · exact False.elim <|
        section9_c92_not_isCyclic_min_ce
          ((isCyclic_iff_exists_zpowers_eq_top (α := G)).2 ⟨g, hgcyc⟩)
    · rcases eq_top_or_exists_le_coatom (Subgroup.zpowers g) with htop | ⟨N, hNcoatom, hgN⟩
      · exact False.elim (hgcyc htop)
      · have hNmax : N ∈ section9MaximalSubgroups G := hNcoatom
        have hNcont : N ∈ section9MaximalSubgroupsContaining (⊥ : Subgroup G) :=
          ⟨hNmax, bot_le⟩
        have hNM : N = M := by
          have hNsingle : N ∈ ({M} : Set (Subgroup G)) := by
            simpa [hMuniq] using hNcont
          simpa using hNsingle
        exact hNM ▸ hgN (Subgroup.mem_zpowers g)
  exact hMcont.1.1 hMtop

public theorem CFSG.section9_c92_unique_ne_bot
    {L : Subgroup G} (hL : L ∈ section9UniqueSubgroups G) :
    L ≠ ⊥ := by
  intro hLbot
  exact section9_c92_bot_not_unique (by simpa [hLbot] using hL)

omit [IsMinCE G] in
public theorem CFSG.section9_c92_le_unique_maximal_of_le
    {Y X M : Subgroup G} (hYX : Y ≤ X) (hXproper : X ≠ ⊤)
    (hMuniq : section9MaximalSubgroupsContaining Y = {M}) :
    X ≤ M := by
  classical
  rcases eq_top_or_exists_le_coatom X with hXtop | ⟨N, hNcoatom, hXN⟩
  · exact False.elim (hXproper hXtop)
  have hNmax : N ∈ section9MaximalSubgroups G := hNcoatom
  have hNcont : N ∈ section9MaximalSubgroupsContaining Y := ⟨hNmax, hYX.trans hXN⟩
  have hNM : N = M := by
    have hNsingle : N ∈ ({M} : Set (Subgroup G)) := by
      simpa [hMuniq] using hNcont
    simpa using hNsingle
  simpa [hNM] using hXN

private theorem CFSG.section9_c92_proper_of_le_centralizer_unique
    {L K : Subgroup G} (hL : L ∈ section9UniqueSubgroups G)
    (hK : K ≤ Subgroup.centralizer (L : Set G)) :
    K ≠ ⊤ := by
  intro hKtop
  have hLbot : L = ⊥ := by
    apply le_bot_iff.mp
    intro l hl
    have hl_center : l ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hxK : x ∈ K := by
        rw [hKtop]
        exact Subgroup.mem_top x
      have hxcent : x ∈ Subgroup.centralizer (L : Set G) := hK hxK
      exact ((Subgroup.mem_centralizer_iff.mp hxcent) l hl).symm
    simpa [center_eq_bot_of_min_ce (G := G)] using hl_center
  exact section9_c92_unique_ne_bot hL hLbot

/-- Corollary 9.2. -/
public theorem CFSG.corollary_9_2
    {L K : Subgroup G} (hL : L ∈ section9UniqueSubgroups G)
    (hK : K ≤ Subgroup.centralizer (L : Set G)) (hKrank : 2 ≤ groupRank K) :
    K ∈ section9UniqueSubgroups G := by
  classical
  have hLunique := hL
  rcases hL with ⟨_hLproper, M, hMuniq⟩
  have hMcont : M ∈ section9MaximalSubgroupsContaining L := by
    rw [hMuniq]
    simp
  have hMmax : M ∈ section9MaximalSubgroups G := hMcont.1
  have hKproper : K ≠ ⊤ :=
    section9_c92_proper_of_le_centralizer_unique hLunique hK
  obtain ⟨p, hp, B, hBK, hBelem, hBnoncyc⟩ :=
    section9_c92_exists_elementaryAbelian_noncyclic_subgroup_of_two_le_groupRank
      (K := K) hKrank
  let : Fact p.Prime := ⟨hp⟩
  have hcentralizer_le_M :
      ∀ b : G, b ∈ B → b ≠ 1 → Subgroup.centralizer ({b} : Set G) ≤ M := by
    intro b hb hbne
    have hL_le_cent : L ≤ Subgroup.centralizer ({b} : Set G) := by
      intro l hl
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have hyb : y = b := by simpa using hy
      subst y
      have hbK : b ∈ K := hBK hb
      have hbcentL : b ∈ Subgroup.centralizer (L : Set G) := hK hbK
      exact ((Subgroup.mem_centralizer_iff.mp hbcentL) l hl).symm
    exact section9_c92_le_unique_maximal_of_le
      hL_le_cent (CFSG.centralizer_singleton_ne_top_of_ne_one hbne) hMuniq
  have hB_le_M : B ≤ M := by
    intro b hb
    by_cases hbne : b ≠ 1
    · have hbcent : b ∈ Subgroup.centralizer ({b} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        have hyb : y = b := by simpa using hy
        subst y
        rfl
      exact hcentralizer_le_M b hb hbne hbcent
    · have hb1 : b = 1 := not_not.mp hbne
      simp [hb1]
  have hBunique : B ∈ section9UniqueSubgroups G :=
    theorem_9_1 (p := p) (M := M) (B := B) hMmax
      ⟨hB_le_M, hBelem⟩ hBnoncyc (Or.inl hcentralizer_le_M)
  exact section9_unique_of_le hBK hKproper hBunique

end Section9
