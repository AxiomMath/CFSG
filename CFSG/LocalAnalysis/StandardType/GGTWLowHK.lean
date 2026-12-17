module

public import Certificates.Data.TwoDepSmallLow
public import CFSG.LocalAnalysis.StandardType.GGTWNatLine
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Shared.LocalAnalysis.StandardType.GGDepASmallNat
import CFSG.Shared.LocalAnalysis.StandardType.GGTWNatBase

public section

namespace CFSG.StandardType

open Certificates.TwoDepSmall Certificates.DepASmall Certificates.TwoDepSmallLow

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private lemma l05nLH_length_of_veceq {p : ℕ} {a b : List ℕ} (h : ggTWLVecEq p a b = true) :
    a.length = b.length := by
  rw [ggTWLVecEq, Bool.and_eq_true] at h
  exact decide_eq_true_eq.mp h.1

private lemma l05nLH_toZ_of_veceq {p N : ℕ} {a b : List ℕ} (h : ggTWLVecEq p a b = true) :
    ggTWNToZ p N a = ggTWNToZ p N b := by
  rw [ggTWLVecEq, Bool.and_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hlen' : a.length = b.length := decide_eq_true_eq.mp hlen
  funext j
  simp only [ggTWNToZ, ggDepANToZ]
  by_cases hj : j.val < a.length
  · have hkb : j.val < b.length := by rw [← hlen']; exact hj
    have hzip : j.val < (List.zipWith (fun x y => x % p == y % p) a b).length := by
      rw [List.length_zipWith, ← hlen', min_self]; exact hj
    have hcoord := (List.all_eq_true.mp hall) _ (List.getElem_mem hzip)
    simp only [id_eq] at hcoord
    rw [List.getElem_zipWith, beq_iff_eq] at hcoord
    rw [List.getD_eq_getElem (l := a) (d := 0) (n := j.val) hj,
      List.getD_eq_getElem (l := b) (d := 0) (n := j.val) hkb]
    exact castEq hcoord
  · rw [List.getD_eq_default (l := a) (d := 0) (n := j.val) (by omega),
      List.getD_eq_default (l := b) (d := 0) (n := j.val) (by omega)]

private lemma l05nLH_veceq_of_toZ_eq {p N : ℕ} {a b : List ℕ} (ha : a.length = N - 1)
    (hb : b.length = N - 1) (h : ggTWNToZ p N a = ggTWNToZ p N b) :
    ggTWLVecEq p a b = true := by
  rw [ggTWLVecEq, Bool.and_eq_true]
  refine ⟨decide_eq_true_eq.mpr (by rw [ha, hb]), ?_⟩
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  change (List.zipWith (fun x y => x % p == y % p) a b)[k] = true
  rw [List.getElem_zipWith, beq_iff_eq]
  apply kHK_mod_eq_of_cast_eq
  have hka : k < a.length := by rw [List.length_zipWith] at hk; omega
  have hkb : k < b.length := by rw [List.length_zipWith] at hk; omega
  have hkN : k < N - 1 := by rw [← ha]; exact hka
  have hcong := congrFun h ⟨k, hkN⟩
  simp only [ggTWNToZ, ggDepANToZ] at hcong
  rw [List.getD_eq_getElem (l := a) (d := 0) (n := k) hka,
    List.getD_eq_getElem (l := b) (d := 0) (n := k) hkb] at hcong
  exact hcong

private lemma l05nLH_news_mem_fst {p N : ℕ} (pos : GGTWPos) {news : List GGDepANPair}
    {q : GGDepANPair} (hq : q ∈ news) : q.1 ∈ (ggTWLOGens p N (ggTWPosNat pos) news).map (·.1) :=
  List.mem_map.mpr ⟨q, TWLK.kHK_news_mem pos hq, rfl⟩

private lemma l05nLH_H_mem_fst {p N : ℕ} (pos : GGTWPos) {news : List GGDepANPair}
    (i : {i : Fin (N - 1) // ggTWInJ N pos i.val}) :
    ggTWNH p N i.1.val ∈ (ggTWLOGens p N (ggTWPosNat pos) news).map (·.1) :=
  List.mem_map.mpr ⟨(ggTWNH p N i.1.val, ggTWNA p N i.1.val),
    TWLK.kHK_jgens_mem pos i.1.isLt ((ggTWNInJ_iff pos i.1.val).mpr i.2), rfl⟩

private lemma l05nLH_og_lengths {p N : ℕ} (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {q : GGDepANPair}
    (hq : q ∈ ggTWLOGens p N (ggTWPosNat pos) news) :
    q.1.length = N - 1 ∧ q.2.length = N - 1 := by
  rw [ggTWLOGens, List.mem_append] at hq
  rcases hq with hq | hq
  · rcases List.mem_map.mp hq with ⟨c, _, rfl⟩
    exact ⟨ggTWNH_length p N c, ggTWNA_length p N c⟩
  · exact ⟨(hnews q hq).1, (hnews q hq).2.1⟩

private lemma l05nLH_stable_implies {p : ℕ} {og : List GGDepANPair} {cs R : List (List ℕ)}
    (h : ggTWLStable p og cs R = true) :
    (∀ c ∈ cs, ∃ r ∈ R, ggTWLVecEq p c r = true) ∧
      (∀ u ∈ R, ∀ g ∈ og, ∃ r ∈ R, ggTWLVecEq p (ggTWNRefl p g u) r = true) := by
  rw [ggTWLStable, Bool.and_eq_true] at h
  refine ⟨fun c hc => List.any_eq_true.mp (List.all_eq_true.mp h.1 c hc),
    fun u hu g hg => List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 u hu) g hg)⟩

private lemma l05nLH_gen_mem {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    {q : GGDepANPair} (hq : q ∈ ggTWLOGens p N (ggTWPosNat pos) news) :
    ggTWRefl (ggTWNToZ p N q.1) (ggTWNToZ p N q.2) ∈
      ggTWOGens p N pos (ggTWNNews p N news) := by
  rw [ggTWLOGens, List.mem_append] at hq
  rcases hq with hq | hq
  · rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
    rcases List.mem_filter.mp hc with ⟨hcR, hinj⟩
    rw [List.mem_range] at hcR
    have hcfin : c < N - 1 := hcR
    rw [ggTWNH_toZ (p := p) (N := N) ⟨c, hcfin⟩, ggTWNA_toZ (p := p) (N := N) ⟨c, hcfin⟩]
    exact Or.inl ⟨⟨⟨c, hcfin⟩, (ggTWNInJ_iff pos c).mp hinj⟩, Set.mem_univ _, rfl⟩
  · exact Or.inr ⟨(ggTWNToZ p N q.1, ggTWNToZ p N q.2), ⟨q, hq, rfl⟩, rfl⟩

private lemma l05nLH_getD_centre {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    {k : ℕ} (hk : k < (ggTWLOGens p N (ggTWPosNat pos) news).length) :
    ggTWNToZ p N ((ggTWLOGens p N (ggTWPosNat pos) news).getD k ([], [])).1 ∈
      ggTWOCentres p N pos (ggTWNNews p N news) := by
  set q : GGDepANPair := (ggTWLOGens p N (ggTWPosNat pos) news).getD k ([], []) with hqdef
  have hqmem : q ∈ ggTWLOGens p N (ggTWPosNat pos) news := by
    rw [hqdef]; exact kHK_getD_og _ _ hk
  rw [ggTWLOGens, List.mem_append] at hqmem
  rcases hqmem with hq | hq
  · rcases List.mem_map.mp hq with ⟨c, hc, hceq⟩
    rw [← hceq]
    rcases List.mem_filter.mp hc with ⟨hcR, hinj⟩
    rw [List.mem_range] at hcR
    have hcfin : c < N - 1 := hcR
    rw [ggTWNH_toZ (p := p) (N := N) ⟨c, hcfin⟩]
    exact Or.inl ⟨⟨⟨c, hcfin⟩, (ggTWNInJ_iff pos c).mp hinj⟩, Set.mem_univ _, rfl⟩
  · exact Or.inr ⟨(ggTWNToZ p N q.1, ggTWNToZ p N q.2), ⟨q, hq, rfl⟩, rfl⟩

private abbrev l05nLH_P {p N : ℕ} (Rl : List (List ℕ)) (v : GGTWE p N) : Prop :=
  ∃ u0 ∈ Rl, ggTWNToZ p N u0 = v ∧ u0.length = N - 1

private lemma l05nLH_P_centres {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {Rl : List (List ℕ)}
    (hcontains : ∀ a ∈ (ggTWLOGens p N (ggTWPosNat pos) news).map (·.1), ∃ r ∈ Rl,
      ggTWLVecEq p a r = true) :
    ∀ c ∈ ggTWOCentres p N pos (ggTWNNews p N news), l05nLH_P Rl c := by
  intro c hc
  rw [ggTWOCentres, Set.mem_union] at hc
  rcases hc with hc | hc
  · rcases hc with ⟨i, -, rfl⟩
    obtain ⟨r, hrR, hveq⟩ := hcontains (ggTWNH p N i.1.val) (l05nLH_H_mem_fst pos i)
    refine ⟨r, hrR, ?_, ?_⟩
    · rw [← l05nLH_toZ_of_veceq hveq, ggTWNH_toZ]
    · rw [← l05nLH_length_of_veceq hveq]; exact ggTWNH_length p N i.1.val
  · rcases hc with ⟨t, ht, rfl⟩
    rcases ht with ⟨q, hq, rfl⟩
    obtain ⟨r, hrR, hveq⟩ := hcontains q.1 (l05nLH_news_mem_fst pos hq)
    refine ⟨r, hrR, ?_, ?_⟩
    · rw [← l05nLH_toZ_of_veceq hveq]
    · rw [← l05nLH_length_of_veceq hveq]; exact (hnews q hq).1

private lemma l05nLH_P_step_q {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {Rl : List (List ℕ)}
    (hstep : ∀ u ∈ Rl, ∀ g ∈ ggTWLOGens p N (ggTWPosNat pos) news,
      ∃ r ∈ Rl, ggTWLVecEq p (ggTWNRefl p g u) r = true)
    {q : GGDepANPair} (hq : q ∈ ggTWLOGens p N (ggTWPosNat pos) news) {v : GGTWE p N}
    (hv : l05nLH_P Rl v) :
    l05nLH_P Rl (ggTWRefl (ggTWNToZ p N q.1) (ggTWNToZ p N q.2) v) := by
  obtain ⟨u0, hu0R, hu0eq, hu0len⟩ := hv
  obtain ⟨r, hrR, hveq⟩ := hstep u0 hu0R q hq
  obtain ⟨hq1, hq2⟩ := l05nLH_og_lengths pos hnews hq
  refine ⟨r, hrR, ?_, ?_⟩
  · rw [← l05nLH_toZ_of_veceq hveq, l05nE4_toZ_refl hq1 hq2 hu0len, hu0eq]
  · rw [← l05nLH_length_of_veceq hveq]
    exact l05nE4_refl_length hq1 hu0len

private lemma l05nLH_P_gen {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {Rl : List (List ℕ)}
    (hstep : ∀ u ∈ Rl, ∀ g ∈ ggTWLOGens p N (ggTWPosNat pos) news,
      ∃ r ∈ Rl, ggTWLVecEq p (ggTWNRefl p g u) r = true)
    {g : Module.End (ZMod p) (GGTWE p N)}
    (hg : g ∈ ggTWOGens p N pos (ggTWNNews p N news)) {v : GGTWE p N} (hv : l05nLH_P Rl v) :
    l05nLH_P Rl (g v) := by
  rw [ggTWOGens, Set.mem_union] at hg
  rcases hg with hg | hg
  · rcases hg with ⟨i, -, rfl⟩
    have hq : (ggTWNH p N i.1.val, ggTWNA p N i.1.val) ∈ ggTWLOGens p N (ggTWPosNat pos) news :=
      TWLK.kHK_jgens_mem pos i.1.isLt ((ggTWNInJ_iff pos i.1.val).mpr i.2)
    have h := l05nLH_P_step_q pos hnews hstep hq hv
    rwa [ggTWNH_toZ (p := p) (N := N) i.1, ggTWNA_toZ (p := p) (N := N) i.1] at h
  · rcases hg with ⟨t, ht, rfl⟩
    rcases ht with ⟨q, hqnews, rfl⟩
    exact l05nLH_P_step_q pos hnews hstep (TWLK.kHK_news_mem pos hqnews) hv

private lemma l05nLH_P_closure {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {Rl : List (List ℕ)}
    (hstep : ∀ u ∈ Rl, ∀ g ∈ ggTWLOGens p N (ggTWPosNat pos) news,
      ∃ r ∈ Rl, ggTWLVecEq p (ggTWNRefl p g u) r = true)
    {W : Module.End (ZMod p) (GGTWE p N)}
    (hW : W ∈ Submonoid.closure (ggTWOGens p N pos (ggTWNNews p N news))) :
    ∀ (v : GGTWE p N), l05nLH_P Rl v → l05nLH_P Rl (W v) := by
  induction hW using Submonoid.closure_induction with
  | mem x hx => intro v hv; exact l05nLH_P_gen pos hnews hstep hx hv
  | one => intro v hv; simpa using hv
  | mul x y hx hy ihx ihy => intro v hv; exact ihx (y v) (ihy v hv)

private lemma l05nLH_roots_repr {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) {Rl : List (List ℕ)}
    (hcontains : ∀ a ∈ (ggTWLOGens p N (ggTWPosNat pos) news).map (·.1), ∃ r ∈ Rl,
      ggTWLVecEq p a r = true)
    (hstep : ∀ u ∈ Rl, ∀ g ∈ ggTWLOGens p N (ggTWPosNat pos) news,
      ∃ r ∈ Rl, ggTWLVecEq p (ggTWNRefl p g u) r = true)
    {v : GGTWE p N}
    (hv : v ∈ ggTWRoots (ggTWOGens p N pos (ggTWNNews p N news))
      (ggTWOCentres p N pos (ggTWNNews p N news))) : l05nLH_P Rl v := by
  rw [ggTWRoots] at hv
  rcases hv with ⟨W, hW, c, hc, rfl⟩
  exact l05nLH_P_closure pos hnews hstep hW c (l05nLH_P_centres pos hnews hcontains c hc)

private lemma l05nLH_foldr_roots {p N : ℕ} [Fact p.Prime] (pos : GGTWPos) {news : List GGDepANPair}
    (hnews : ∀ q ∈ news, GGTWNValid p N q) (ow : List ℕ) (v0 : List ℕ)
    (how : ∀ k ∈ ow, k < (ggTWLOGens p N (ggTWPosNat pos) news).length) (hv0 : v0.length = N - 1) :
    ∃ W ∈ Submonoid.closure (ggTWOGens p N pos (ggTWNNews p N news)),
      ggTWNToZ p N
          (ow.foldr (fun k acc =>
            ggTWNRefl p ((ggTWLOGens p N (ggTWPosNat pos) news).getD k ([], [])) acc) v0)
        = W (ggTWNToZ p N v0) := by
  let og := ggTWLOGens p N (ggTWPosNat pos) news
  induction ow with
  | nil => exact ⟨1, Submonoid.one_mem _, by simp⟩
  | cons k ow ih =>
      have hk : k < og.length := how k (List.mem_cons_self ..)
      have how' : ∀ k' ∈ ow, k' < og.length := fun k' hk' => how k' (List.mem_cons_of_mem k hk')
      obtain ⟨W, hWmem, hWeq⟩ := ih how'
      set q : GGDepANPair := og.getD k ([], []) with hqdef
      have hqmem : q ∈ og := kHK_getD_og og ([], []) hk
      have hqlen := l05nLH_og_lengths pos hnews hqmem
      have hlen := TWLK.kHK_foldr_length (p := p) og ow v0
        (fun q hq => (l05nLH_og_lengths pos hnews hq).1) how' hv0
      refine ⟨ggTWRefl (ggTWNToZ p N q.1) (ggTWNToZ p N q.2) * W, ?_, ?_⟩
      · exact Submonoid.mul_mem _ (Submonoid.subset_closure (l05nLH_gen_mem pos hqmem)) hWmem
      · rw [List.foldr_cons, l05nE4_toZ_refl hqlen.1 hqlen.2 hlen, hWeq]
        rfl

theorem ggTWLHKTest_sound {p N : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hN : 5 ≤ N) (pos : GGTWPos)
    {news : List GGDepANPair} (hnews : ∀ q ∈ news, GGTWNValid p N q) (y : List ℕ)
    (hy : y.length = N - 1) (w : GGTWLHK)
    (h : ggTWLHKTest p N (ggTWPosNat pos) news y w = true) :
    GGTWKill .other p N pos (ggTWNNews p N news) (ggTWNToZ p N y) := by
  classical
  let og := ggTWLOGens p N (ggTWPosNat pos) news
  let Rl := ggTWLOrbit p og 40 (og.map (·.1))
  let sp := ggTWNWord p N news (ggTWNGen p N news w.g) w.w
  let vlist := w.ow.foldr (fun k acc => ggTWNRefl p (og.getD k ([], [])) acc)
    (og.getD w.oc ([], [])).1
  let sv := ggTWNRefl p sp vlist
  have hh := h
  dsimp only [ggTWLHKTest] at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨⟨hg1, hw1⟩, hoc⟩, how⟩, hstab⟩, hdot⟩, hpar⟩ := hh
  have hstab' : ggTWLStable p og (og.map (·.1)) Rl = true := hstab
  have hword := ggTWNWord_valid_mem (p := p) (N := N) hp hN hnews
    (ggTWNGen_valid (p := p) (N := N) hp hN hnews hg1)
    (ggTWNGen_mem (p := p) (N := N) hp hN hg1) hw1
  have hsp : GGTWNValid p N sp := hword.1
  refine Or.inr ⟨ggTWNRflOf p N sp, hword.2, TWLK.kHK_isRefl hsp, ?_, ?_⟩
  · have hdy : ggDepAdot (ggTWNToZ p N sp.2) (ggTWNToZ p N y) = 0 := by
      have hcast := ggDepANDot_cast (p := p) (N := N - 1) sp.2 y hsp.2.1 hy
      rw [kHK_cast_eq_zero_of_mod_eq hdot] at hcast
      exact hcast.symm
    show ggTWNRflOf p N sp (ggTWNToZ p N y) = ggTWNToZ p N y
    rw [l05nPT_refl_apply, hdy, zero_smul, sub_zero]
  · obtain ⟨hcontains, hstep⟩ := l05nLH_stable_implies hstab'
    have hv0 : ((og.getD w.oc ([], [])).1).length = N - 1 :=
      (l05nLH_og_lengths pos hnews (kHK_getD_og og ([], []) hoc)).1
    have hvlen : vlist.length = N - 1 :=
      TWLK.kHK_foldr_length (p := p) og w.ow (og.getD w.oc ([], [])).1
        (fun q hq => (l05nLH_og_lengths pos hnews hq).1) how hv0
    refine ⟨ggTWNToZ p N vlist, ?_, ?_⟩
    · obtain ⟨W, hWmem, hWeq⟩ :=
        l05nLH_foldr_roots pos hnews w.ow (og.getD w.oc ([], [])).1 how hv0
      exact ⟨W, hWmem, ggTWNToZ p N (og.getD w.oc ([], [])).1,
        l05nLH_getD_centre pos hoc, hWeq⟩
    · intro w' hw' c d hc heq
      obtain ⟨u0, hu0R, hu0eq, hu0len⟩ := l05nLH_roots_repr pos hnews hcontains hstep hw'
      have hsv : ggTWNToZ p N sv = ggTWNRflOf p N sp (ggTWNToZ p N vlist) := by
        show ggTWNToZ p N (ggTWNRefl p sp vlist) =
          ggTWRefl (ggTWNToZ p N sp.1) (ggTWNToZ p N sp.2) (ggTWNToZ p N vlist)
        exact l05nE4_toZ_refl hsp.1 hsp.2.1 hvlen
      rw [← hsv] at heq
      rw [← hu0eq] at heq
      have hR : ggTWNToZ p N sv =
          ggTWNToZ p N (ggTWNAdd p (ggDepANSmul p c.val u0) (ggDepANSmul p d.val y)) := by
        rw [heq]
        simp only [ggTWNToZ]
        rw [TWLK.kHK_toZ_add (p := p) (N := N - 1)
              (l05nNC_smul_length (p := p) (N := N - 1) hu0len)
              (l05nNC_smul_length (p := p) (N := N - 1) hy),
            l05nNC_toZ_smul (p := p) (N := N - 1) hu0len c.val,
            l05nNC_toZ_smul (p := p) (N := N - 1) hy d.val,
            ZMod.natCast_zmod_val c, ZMod.natCast_zmod_val d]
      have hveceq : ggTWLVecEq p sv
          (ggTWNAdd p (ggDepANSmul p c.val u0) (ggDepANSmul p d.val y)) = true :=
        l05nLH_veceq_of_toZ_eq (p := p) (l05nE4_refl_length hsp.1 hvlen)
          (TWLK.kHK_add_length (l05nNC_smul_length hu0len) (l05nNC_smul_length hy)) hR
      have hcval : c.val ≠ 0 := by
        intro h0
        apply hc
        rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero]
      have hpar_true : ggTWLParMod p y u0 sv = true := by
        rw [ggTWLParMod]
        refine List.any_eq_true.mpr ⟨c.val, List.mem_range.mpr (ZMod.val_lt c), ?_⟩
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true_eq.mpr hcval, ?_⟩
        exact List.any_eq_true.mpr ⟨d.val, List.mem_range.mpr (ZMod.val_lt d), hveceq⟩
      have hh2 := hpar u0 hu0R
      rw [hpar_true] at hh2
      exact Bool.false_ne_true hh2

end CFSG.StandardType

end
