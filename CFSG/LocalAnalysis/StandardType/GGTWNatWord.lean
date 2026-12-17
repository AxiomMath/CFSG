module

public import CFSG.LocalAnalysis.StandardType.GGTWNatBase

public section

namespace CFSG.StandardType

open Certificates.TwoDepSmall Certificates.DepASmall

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def GGTWNValid (p N : ℕ) (q : GGDepANPair) : Prop :=
  q.1.length = N - 1 ∧ q.2.length = N - 1 ∧ ggDepANDot p q.2 q.1 = 2 % p

abbrev ggTWNRflOf (p N : ℕ) (q : GGDepANPair) : Module.End (ZMod p) (GGTWE p N) :=
  ggTWRefl (ggTWNToZ p N q.1) (ggTWNToZ p N q.2)

@[expose] def ggTWNNews (p N : ℕ) (news : List GGDepANPair) : Set (GGTWE p N × GGTWE p N) :=
  {t | ∃ q ∈ news, t = (ggTWNToZ p N q.1, ggTWNToZ p N q.2)}

private lemma l05nE3_pair_i {p N : ℕ} (hN : 3 ≤ N) (i : Fin (N - 1)) :
    ggDepAdot (ggTWα p N i) (ggTWh p N i) = 2 := by
  rw [ggDepAdot]
  by_cases hi : i.val = 0
  · rw [Finset.sum_eq_single_of_mem (⟨0, by omega⟩ : Fin (N - 1)) (Finset.mem_univ _)]
    · have hα : ggTWα p N i (⟨0, by omega⟩ : Fin (N - 1)) = -1 := by
        rw [ggTWα, hi]
        rw [ite_eq_right (by omega : ¬ ((0 : ℕ) + 2 = N)),
          ite_eq_right (by omega : ¬ ((0 : ℕ) + 1 = 0)),
          ite_eq_left (by omega : (0 : ℕ) + 2 = 0 ∨ (0 : ℕ) = 0)]
      have hh : ggTWh p N i (⟨0, by omega⟩ : Fin (N - 1)) = -2 := by
        rw [ggTWh]
        rw [ite_eq_right (by omega : ¬ ((0 : ℕ) + 2 = N)), ite_eq_left hi]
        norm_num
      rw [hα, hh]
      ring
    · intro j _ hj
      have hjv : j.val ≠ 0 := by
        intro h; apply hj; apply Fin.ext; simpa using h
      have hα0 : ggTWα p N i j = 0 := by
        by_cases hj2 : j.val + 2 = N
        · rw [ggTWα, ite_eq_left hj2]
        · rw [ggTWα, ite_eq_right hj2, hi]
          rw [ite_eq_right (by omega : ¬ (j.val + 1 = 0)),
            ite_eq_right (by omega : ¬ (j.val + 2 = 0 ∨ j.val = 0))]
      rw [hα0, zero_mul]
  · let j0 : Fin (N - 1) := ⟨i.val - 1, by omega⟩
    have hj0val : j0.val = i.val - 1 := rfl
    rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ _)]
    · have hα : ggTWα p N i j0 = 2 := by
        have hj2 : ¬ (j0.val + 2 = N) := by rw [hj0val]; omega
        have h1 : j0.val + 1 = i.val := by rw [hj0val]; omega
        rw [ggTWα, ite_eq_right hj2, ite_eq_left h1]
      have hh : ggTWh p N i j0 = 1 := by
        have hj2 : ¬ (j0.val + 2 = N) := by rw [hj0val]; omega
        have h1 : j0.val + 1 = i.val := by rw [hj0val]; omega
        rw [ggTWh, ite_eq_right hj2, ite_eq_right hi, ite_eq_left h1]
      rw [hα, hh, mul_one]
    · intro j _ hj
      have hji : ¬ (j.val + 1 = i.val) := by
        intro h
        apply hj
        apply Fin.ext
        rw [hj0val]
        omega
      have hh0 : ggTWh p N i j = 0 := by
        by_cases hj2 : j.val + 2 = N
        · rw [ggTWh, ite_eq_left hj2]
        · rw [ggTWh, ite_eq_right hj2, ite_eq_right hi, ite_eq_right hji]
      rw [hh0, mul_zero]

private lemma l05nE3_cast_neg (p : ℕ) [Fact p.Prime] (x : ℕ) :
    (((p - x % p) % p : ℕ) : ZMod p) = -(x : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt x hp)), ZMod.natCast_self,
    ZMod.natCast_mod]
  ring

private lemma l05nE3_cast_pred (p : ℕ) [Fact p.Prime] :
    (((p - 1) % p : ℕ) : ZMod p) = -1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [ZMod.natCast_mod, Nat.cast_sub hp, ZMod.natCast_self]
  ring

private lemma l05nE3_dot_of_valid {p N : ℕ} [Fact p.Prime] {q : GGDepANPair}
    (h : GGTWNValid p N q) :
    ggDepAdot (ggTWNToZ p N q.2) (ggTWNToZ p N q.1) = 2 := by
  have hcast := ggDepANDot_cast (p := p) (N := N - 1) q.2 q.1 h.2.1 h.1
  rw [h.2.2, ZMod.natCast_mod] at hcast
  exact hcast.symm

private lemma l05nE3_valid_of_dot {p N : ℕ} [Fact p.Prime] {q : GGDepANPair}
    (hq1 : q.1.length = N - 1) (hq2 : q.2.length = N - 1)
    (h : ggDepAdot (ggTWNToZ p N q.2) (ggTWNToZ p N q.1) = 2) :
    ggDepANDot p q.2 q.1 = 2 % p := by
  have hcast := ggDepANDot_cast (p := p) (N := N - 1) q.2 q.1 hq2 hq1
  rw [h] at hcast
  have h2 : ((ggDepANDot p q.2 q.1 : ℕ) : ZMod p) = ((2 % p : ℕ) : ZMod p) := by
    rw [ZMod.natCast_mod]; exact hcast
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  simpa [ggDepANDot, Nat.mod_mod] using h2

theorem ggTWNGen_valid {p N : ℕ} [Fact p.Prime] (_hp : 3 ≤ p) (hN : 5 ≤ N)
    {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {g : ℕ} (hg : g < N - 1 + news.length) :
    GGTWNValid p N (ggTWNGen p N news g) := by
  by_cases h : g + 1 < N
  · have hg' : g < N - 1 := by omega
    have hHlen : (ggTWNH p N g).length = N - 1 := ggTWNH_length p N g
    have hAlen : (ggTWNA p N g).length = N - 1 := ggTWNA_length p N g
    have hH : ggTWNToZ p N (ggTWNH p N g) = ggTWh p N ⟨g, hg'⟩ :=
      ggTWNH_toZ (p := p) (N := N) ⟨g, hg'⟩
    have hA : ggTWNToZ p N (ggTWNA p N g) = ggTWα p N ⟨g, hg'⟩ :=
      ggTWNA_toZ (p := p) (N := N) ⟨g, hg'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [ggTWNGen, ite_eq_left h] using hHlen
    · simpa [ggTWNGen, ite_eq_left h] using hAlen
    · have hdot : ggDepAdot (ggDepANToZ p (N - 1) (ggTWNA p N g))
          (ggDepANToZ p (N - 1) (ggTWNH p N g)) = 2 := by
        change ggDepAdot (ggTWNToZ p N (ggTWNA p N g)) (ggTWNToZ p N (ggTWNH p N g)) = 2
        rw [hA, hH]
        exact l05nE3_pair_i (by omega) ⟨g, hg'⟩
      have hcast := ggDepANDot_cast (p := p) (N := N - 1) (ggTWNA p N g) (ggTWNH p N g)
        hAlen hHlen
      rw [hdot] at hcast
      have h2 : ((ggDepANDot p (ggTWNA p N g) (ggTWNH p N g) : ℕ) : ZMod p) =
          ((2 % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]; exact hcast
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      simpa [ggTWNGen, ite_eq_left h, ggDepANDot, Nat.mod_mod] using h2
  · have hk : g + 1 - N < news.length := by omega
    have hmem : news[g + 1 - N] ∈ news := List.getElem_mem hk
    have hq := hnews (news[g + 1 - N]) hmem
    rw [ggTWNGen, ite_eq_right h,
      List.getD_eq_getElem (l := news) (d := ([], [])) (n := g + 1 - N) hk]
    exact hq

theorem ggTWNGen_mem {p N : ℕ} [Fact p.Prime] (_hp : 3 ≤ p) (hN : 5 ≤ N)
    {news : List GGDepANPair}
    {g : ℕ} (hg : g < N - 1 + news.length) :
    ggTWNRflOf p N (ggTWNGen p N news g) ∈
      Submonoid.closure (ggTWGens p N (ggTWNNews p N news)) := by
  by_cases h : g + 1 < N
  · have hg' : g < N - 1 := by omega
    have hH : ggTWNToZ p N (ggTWNH p N g) = ggTWh p N ⟨g, hg'⟩ :=
      ggTWNH_toZ (p := p) (N := N) ⟨g, hg'⟩
    have hA : ggTWNToZ p N (ggTWNA p N g) = ggTWα p N ⟨g, hg'⟩ :=
      ggTWNA_toZ (p := p) (N := N) ⟨g, hg'⟩
    simp only [ggTWNRflOf, ggTWNGen, ite_eq_left h, hH, hA]
    exact Submonoid.subset_closure (Or.inl ⟨⟨g, hg'⟩, rfl⟩)
  · have hk : g + 1 - N < news.length := by omega
    rw [ggTWNRflOf, ggTWNGen, ite_eq_right h,
      List.getD_eq_getElem (l := news) (d := ([], [])) (n := g + 1 - N) hk]
    refine Submonoid.subset_closure (Or.inr ?_)
    exact ⟨(ggTWNToZ p N (news[g + 1 - N]).1, ggTWNToZ p N (news[g + 1 - N]).2),
      ⟨news[g + 1 - N], List.getElem_mem hk, rfl⟩, rfl⟩

public lemma l05nE3_word_cons (p N : ℕ) (news : List GGDepANPair) (q : GGDepANPair) (g : ℕ)
    (w : List ℕ) :
    ggTWNWord p N news q (g :: w) =
      ggDepANConj p (ggTWNWord p N news q w) (ggTWNGen p N news g) := by
  simp [ggTWNWord]

private lemma l05nE3_word {p N : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hN : 5 ≤ N)
    {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q)
    (S : Submonoid (Module.End (ZMod p) (GGTWE p N)))
    (hmem : ∀ g : ℕ, g < N - 1 + news.length → ggTWNRflOf p N (ggTWNGen p N news g) ∈ S)
    (w : List ℕ) (hw : ∀ g ∈ w, g < N - 1 + news.length)
    (q : GGDepANPair) (hq : GGTWNValid p N q) (hqm : ggTWNRflOf p N q ∈ S) :
    GGTWNValid p N (ggTWNWord p N news q w) ∧ ggTWNRflOf p N (ggTWNWord p N news q w) ∈ S := by
  revert hw q hq hqm
  induction w with
  | nil => intro hw q hq hqm; simpa [ggTWNWord] using ⟨hq, hqm⟩
  | cons g w ih =>
      intro hw q hq hqm
      rw [l05nE3_word_cons]
      have hg : g < N - 1 + news.length := hw g (by simp)
      have hw' : ∀ g' ∈ w, g' < N - 1 + news.length := fun g' hg' => hw g' (by simp [hg'])
      obtain ⟨ihQ, ihM⟩ := ih hw' q hq hqm
      have hG : GGTWNValid p N (ggTWNGen p N news g) := ggTWNGen_valid hp hN hnews hg
      have hQ1 : (ggTWNWord p N news q w).1.length = N - 1 := ihQ.1
      have hQ2 : (ggTWNWord p N news q w).2.length = N - 1 := ihQ.2.1
      have hG1 : (ggTWNGen p N news g).1.length = N - 1 := hG.1
      have hG2 : (ggTWNGen p N news g).2.length = N - 1 := hG.2.1
      have hconj := l05nNC_conj_length (p := p) hQ1 hQ2 hG1 hG2
      have hdq := l05nE3_dot_of_valid ihQ
      have hdg := l05nE3_dot_of_valid hG
      obtain ⟨hc1, hc2⟩ := l05nNC_toZ_conj (p := p) hQ1 hQ2 hG1 hG2
      have hc1' : ggTWNToZ p N (ggDepANConj p (ggTWNWord p N news q w) (ggTWNGen p N news g)).1 =
          ggTWNToZ p N (ggTWNWord p N news q w).1 -
            ggDepAdot (ggTWNToZ p N (ggTWNGen p N news g).2)
              (ggTWNToZ p N (ggTWNWord p N news q w).1) •
              ggTWNToZ p N (ggTWNGen p N news g).1 := hc1
      have hc2' : ggTWNToZ p N (ggDepANConj p (ggTWNWord p N news q w) (ggTWNGen p N news g)).2 =
          ggTWNToZ p N (ggTWNWord p N news q w).2 -
            ggDepAdot (ggTWNToZ p N (ggTWNWord p N news q w).2)
              (ggTWNToZ p N (ggTWNGen p N news g).1) •
              ggTWNToZ p N (ggTWNGen p N news g).2 := hc2
      refine ⟨⟨hconj.1, hconj.2, ?_⟩, ?_⟩
      · apply l05nE3_valid_of_dot hconj.1 hconj.2
        rw [hc1', hc2']
        exact l05nNC_conj_dot (ggTWNToZ p N (ggTWNWord p N news q w).1)
          (ggTWNToZ p N (ggTWNWord p N news q w).2)
          (ggTWNToZ p N (ggTWNGen p N news g).1) (ggTWNToZ p N (ggTWNGen p N news g).2) hdq hdg
      · simp only [ggTWNRflOf, ggTWRefl]
        rw [hc1', hc2']
        rw [← l05nNC_refl_conj (ggTWNToZ p N (ggTWNWord p N news q w).1)
          (ggTWNToZ p N (ggTWNWord p N news q w).2)
          (ggTWNToZ p N (ggTWNGen p N news g).1) (ggTWNToZ p N (ggTWNGen p N news g).2) hdg]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hmem g hg) ihM) (hmem g hg)

theorem ggTWNWord_valid_mem {p N : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hN : 5 ≤ N)
    {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {q : GGDepANPair} (hq : GGTWNValid p N q)
    (hqm : ggTWNRflOf p N q ∈ Submonoid.closure (ggTWGens p N (ggTWNNews p N news)))
    {w : List ℕ} (hw : ∀ g ∈ w, g < N - 1 + news.length) :
    GGTWNValid p N (ggTWNWord p N news q w) ∧
      ggTWNRflOf p N (ggTWNWord p N news q w) ∈
        Submonoid.closure (ggTWGens p N (ggTWNNews p N news)) := by
  exact l05nE3_word hp hN hnews (Submonoid.closure (ggTWGens p N (ggTWNNews p N news)))
    (fun g hg => ggTWNGen_mem hp hN hg) w hw q hq hqm

theorem ggTWNTv_sound {p N : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hN : 5 ≤ N)
    {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) (R : List (List ℕ)) (w : GGDepANWit)
    (hv : ggTWNKillValid N (N - 1 + news.length) (GGTWNKill.tv w) = true)
    (ht : ggTWNKillTest p N news R (GGTWNKill.tv w) = true) :
    ∃ g ∈ Submonoid.closure (ggTWGens p N (ggTWNNews p N news)), GGTWIsTv g := by
  have hp3 : 3 ≤ p := by omega
  have hv' := hv
  simp only [ggTWNKillValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv'
  obtain ⟨⟨⟨hvg1, hvg2⟩, hvw1⟩, hvw2⟩ := hv'
  set q1 : GGDepANPair := ggTWNWord p N news (ggTWNGen p N news w.g1) w.w1 with hq1def
  set q2 : GGDepANPair := ggTWNWord p N news (ggTWNGen p N news w.g2) w.w2 with hq2def
  have ht' : ggDepANTestPair p q1 q2 = true := by
    rw [hq1def, hq2def]
    simpa only [ggTWNKillTest] using ht
  have h1 : GGTWNValid p N q1 ∧
      ggTWNRflOf p N q1 ∈ Submonoid.closure (ggTWGens p N (ggTWNNews p N news)) :=
    ggTWNWord_valid_mem hp3 hN hnews (ggTWNGen_valid hp3 hN hnews hvg1)
      (ggTWNGen_mem hp3 hN hvg1) hvw1
  have h2 : GGTWNValid p N q2 ∧
      ggTWNRflOf p N q2 ∈ Submonoid.closure (ggTWGens p N (ggTWNNews p N news)) :=
    ggTWNWord_valid_mem hp3 hN hnews (ggTWNGen_valid hp3 hN hnews hvg2)
      (ggTWNGen_mem hp3 hN hvg2) hvw2
  obtain ⟨hv1, hm1⟩ := h1
  obtain ⟨hv2, hm2⟩ := h2
  have hp2 : p ≠ 2 := by omega
  have htv := ggDepANTestPair_sound (p := p) (N := N - 1) hp2 q1 q2
    hv1.1 hv1.2.1 hv2.1 hv2.2.1 hv1.2.2 hv2.2.2 ht'
  refine ⟨ggTWRefl (ggTWNToZ p N q1.1) (ggTWNToZ p N q1.2) *
      ggTWRefl (ggTWNToZ p N q2.1) (ggTWNToZ p N q2.2), ?_, ?_⟩
  · exact Submonoid.mul_mem _ hm1 hm2
  · exact htv.2.2

end CFSG.StandardType

end

namespace CFSG.StandardType.TWLK
open Certificates.DepASmall
open CFSG.StandardType

public lemma kHK_isRefl {p N : ℕ} [Fact p.Prime] {q : GGDepANPair} (hq : GGTWNValid p N q) :
    GGTWIsRefl (ggTWNRflOf p N q) := by
  refine ⟨ggTWNToZ p N q.1, ggTWNToZ p N q.2, ?_, rfl⟩
  have h := ggDepANDot_cast (p := p) (N := N - 1) q.2 q.1 hq.2.1 hq.1
  rw [hq.2.2, ZMod.natCast_mod] at h
  exact h.symm

end CFSG.StandardType.TWLK
