module

public import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.HardMathSupport.Lang.Proving.FixedOrderCongruence
public import CFSG.LocalAnalysis.SolvableSignalizer.CoprimeAction
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs12d
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs16a
public import CFSG.Quasithin.Background.Asc81cTenFourA
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Data.Nat.ModEq
import CFSG.Shared.LocalAnalysis.SolvableSignalizer.Basic
import CFSG.Shared.Quasithin.Background.A1bPGroups
import CFSG.Shared.Quasithin.Background.A1bPGroups_2
import CFSG.Shared.Quasithin.Background.A1bPGroups_3

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.SolvableSignalizer

variable {W : Type} [CommGroup W]

private noncomputable instance s168e3_e9_mulAutFintype [Finite W] : Fintype (MulAut W) := by
  classical
  haveI : Fintype W := Fintype.ofFinite W
  exact Fintype.ofInjective (fun f : MulAut W => (f : W → W))
    (fun f g h => MulEquiv.ext (congrFun h))

private noncomputable instance s168e3_e9_subgroupFintype [Finite W] :
    Fintype (Subgroup (MulAut W)) := by
  classical
  haveI : Fintype (MulAut W) := s168e3_e9_mulAutFintype
  exact Fintype.ofInjective (fun X : Subgroup (MulAut W) => (X : Set (MulAut W)))
    SetLike.coe_injective

private abbrev s168e3_e9_idx (L : Subgroup (MulAut W)) : Type :=
  {H : Subgroup (MulAut W) // H ≤ L ∧ Nat.card H = 3}

private noncomputable instance s168e3_e9_idxFintype [Finite W] (L : Subgroup (MulAut W)) :
    Fintype (s168e3_e9_idx L) := by
  classical
  haveI : Fintype (Subgroup (MulAut W)) := s168e3_e9_subgroupFintype
  exact Fintype.ofInjective (fun H : s168e3_e9_idx L => H.1) (fun _ _ h => Subtype.ext h)

private lemma s168e3_e9_iSup_fixV_eq_top [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    {L : Subgroup (MulAut W)} (hL : IsElemAbelianOfRank 3 2 ↥L) :
    (⨆ H : s168e3_e9_idx L, fixV H.1) = ⊤ := by
  have hEA : CFSG.IsElementaryAbelian 3 ↥L := s16e_e9_isElementaryAbelian hL
  let : CommGroup ↥L := IsMulCommutative.instCommGroup
  have hcardL : Nat.card ↥L = 9 := s16e_d5_card_L hL
  have hcop : ¬ 3 ∣ Nat.card W := by
    have h2 : IsPGroup 2 W := isPGroup_two_of_sq_eq_one hW
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp h2
    rw [hn]
    intro h
    exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h) (by norm_num)
  have hcard : 3 ^ 2 ≤ Nat.card ↥L := by rw [hcardL]; norm_num
  have h := CFSG.SolvableSignalizer.iSup_fixedSubgroup_eq_top (A := ↥L) 3 Nat.prime_three
    L.subtype hcard hcop
  rw [eq_top_iff] at h ⊢
  refine le_trans h ?_
  refine iSup₂_le ?_
  intro a ha
  rw [s16e_e9_fixedSubgroup_eq_fixV_zpowers a]
  refine le_iSup (fun H : s168e3_e9_idx L => fixV H.1)
    ⟨Subgroup.zpowers (a : MulAut W), Subgroup.zpowers_le.mpr a.2, ?_⟩
  rw [Nat.card_zpowers, Subgroup.orderOf_coe]
  have hdvd : orderOf a ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (s16e_e9_pow_three hL a)
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact absurd (orderOf_eq_one_iff.mp h1) ha
  · exact h3

private lemma s168e3_e9_iSupIndep_fixV [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    {L : Subgroup (MulAut W)} (hL : IsElemAbelianOfRank 3 2 ↥L)
    (hfixL : fixV L = ⊥) :
    iSupIndep (fun H : s168e3_e9_idx L => fixV H.1) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hLcard : Nat.card ↥L = 9 := s16e_d5_card_L hL
  intro H
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x hx
  rw [Subgroup.mem_inf] at hx
  obtain ⟨hxH, hxSup⟩ := hx
  let N : W →* W :=
    { toFun := fun w => ∏ h : ↥H.1, (h : MulAut W) w
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [map_mul]
        rw [Finset.prod_mul_distrib] }
  have hNx : N x = x := by
    change (∏ h : ↥H.1, (h : MulAut W) x) = x
    have hfix : ∀ h : ↥H.1, (h : MulAut W) x = x := fun h => (mem_fixV.mp hxH) h.1 h.2
    rw [Finset.prod_congr rfl (fun h _ => hfix h), Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, H.2.2]
    rw [show x ^ 3 = x ^ 2 * x by rw [pow_succ], hW x, one_mul]
  have hker : (⨆ (H' : s168e3_e9_idx L) (_ : H' ≠ H), fixV H'.1) ≤ N.ker := by
    refine iSup₂_le ?_
    intro H' hH' w hw
    rw [MonoidHom.mem_ker]
    have hwH' : ∀ h : ↥H.1, (h : MulAut W) w ∈ fixV H'.1 := by
      intro h
      rw [mem_fixV]
      intro k hk
      have hkL : k ∈ L := H'.2.1 hk
      have hhL : (h : MulAut W) ∈ L := H.2.1 h.2
      have hcomm : k * (h : MulAut W) = (h : MulAut W) * k :=
        s16h_e3_CycTwo_comm_of_rank hL hkL hhL
      calc k ((h : MulAut W) w) = (k * (h : MulAut W)) w := by rw [MulAut.mul_apply]
        _ = ((h : MulAut W) * k) w := by rw [hcomm]
        _ = (h : MulAut W) (k w) := by rw [MulAut.mul_apply]
        _ = (h : MulAut W) w := by rw [mem_fixV.mp hw k hk]
    have hNmem : N w = ∏ h : ↥H.1, (h : MulAut W) w := rfl
    have hNfixH' : N w ∈ fixV H'.1 := by
      rw [hNmem]
      exact Subgroup.prod_mem (fixV H'.1) (fun h _ => hwH' h)
    have hNfixH : N w ∈ fixV H.1 := by
      rw [mem_fixV]
      intro k hk
      have hthis : k (N w) = ∏ h : ↥H.1, (((⟨k, hk⟩ : ↥H.1) * h : ↥H.1) : MulAut W) w := by
        rw [hNmem]
        rw [show k (∏ h : ↥H.1, (h : MulAut W) w) =
          ∏ h : ↥H.1, k ((h : MulAut W) w) from map_prod k.toMonoidHom _ _]
        refine Finset.prod_congr rfl (fun h _ => ?_)
        change k ((h : MulAut W) w) = (k * (h : MulAut W)) w
        rw [MulAut.mul_apply]
      rw [hthis]
      refine Fintype.prod_bijective (fun h : ↥H.1 => (⟨k, hk⟩ : ↥H.1) * h)
        (Group.mulLeft_bijective (⟨k, hk⟩ : ↥H.1)) _ _ (fun h => rfl)
    have hbot : fixV H.1 ⊓ fixV H'.1 = ⊥ := by
      rw [← RankThreeUC.fixV_sup_RT,
        s16e_e9_sup_eq_L H.2.1 H'.2.1 H.2.2 H'.2.2 hLcard
          (fun h => hH' (Subtype.ext h).symm), hfixL]
    have : N w ∈ (⊥ : Subgroup W) := by
      rw [← hbot]
      exact Subgroup.mem_inf.mpr ⟨hNfixH, hNfixH'⟩
    exact Subgroup.mem_bot.mp this
  have hxker : x ∈ N.ker := hker hxSup
  rw [MonoidHom.mem_ker, hNx] at hxker
  exact Subgroup.mem_bot.mpr hxker

private lemma s168e3_e9_exists_irr_le [Finite W] {L : Subgroup (MulAut W)}
    (hL : IsElemAbelianOfRank 3 2 ↥L) (hfixL : fixV L = ⊥) {X : Subgroup W}
    (hXst : StableUnder L X) (hXne : X ≠ ⊥) :
    ∃ I : Subgroup W, I ∈ irrSet L ∧ I ≤ X := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let T : Set (Subgroup W) := {I | I ≤ X ∧ I ≠ ⊥ ∧ StableUnder L I}
  have hT : T.Nonempty := ⟨X, le_rfl, hXne, hXst⟩
  have hex : ∃ m, ∃ I : Subgroup W, I ∈ T ∧ Nat.card I = m := by
    obtain ⟨I, hI⟩ := hT
    exact ⟨Nat.card I, I, hI, rfl⟩
  obtain ⟨I, hIT, hIcard⟩ := Nat.find_spec hex
  have hIle : I ≤ X := hIT.1
  have hIne : I ≠ ⊥ := hIT.2.1
  have hIst : StableUnder L I := hIT.2.2
  have hmin : ∀ J : Subgroup W, J ∈ T → Nat.card I ≤ Nat.card J := by
    intro J hJ
    have h := Nat.find_min' hex ⟨J, hJ, rfl⟩
    rwa [← hIcard] at h
  have hcomm_st : StableUnder L (commSub I L) := by
    intro x hxL
    have hxS : ∀ d ∈ {c | ∃ l ∈ L, ∃ w ∈ I, l w * w⁻¹ = c}, x d ∈ commSub I L := by
      rintro d ⟨l, hlL, w, hwI, rfl⟩
      refine Subgroup.subset_closure ⟨l, hlL, x w, hIst x hxL w hwI, ?_⟩
      have h1 : x (l w) = l (x w) := by
        have hcomm : x * l = l * x := s16h_e3_CycTwo_comm_of_rank hL hxL hlL
        rw [← MulAut.mul_apply, hcomm, MulAut.mul_apply]
      rw [map_mul, map_inv, h1]
    have hmap_le : (commSub I L).map x.toMonoidHom ≤ commSub I L := by
      rw [commSub, MonoidHom.map_closure, Subgroup.closure_le]
      rintro d ⟨c, hcS, rfl⟩
      exact hxS c hcS
    intro c hc
    exact hmap_le ⟨c, hc, rfl⟩
  have hcomm_le : commSub I L ≤ I := commSub_le_of_invariant hIst
  have hcomm_ne : commSub I L ≠ ⊥ := by
    intro h
    have : I ≤ fixV L := commSub_eq_bot_iff.mp h
    rw [hfixL] at this
    exact hIne (le_bot_iff.mp this)
  have hcomm_eq : commSub I L = I := by
    refine Subgroup.eq_of_le_of_card_ge hcomm_le ?_
    exact hmin (commSub I L) ⟨hcomm_le.trans hIle, hcomm_ne, hcomm_st⟩
  have hIrr : IsIrrOn L I (I ⊓ fixV L) := by
    refine ⟨?_, hIst, ?_, ?_⟩
    · rw [hfixL, inf_bot_eq]
      exact bot_lt_iff_ne_bot.mpr hIne
    · rw [hfixL, inf_bot_eq]
      intro x _ u hu
      rw [Subgroup.mem_bot] at hu ⊢
      rw [hu, map_one]
    · intro J hJst _ hJI
      by_cases hJ : J = ⊥
      · exact Or.inl (by rw [hJ, hfixL, inf_bot_eq])
      · refine Or.inr ?_
        have hJmem : J ∈ T := ⟨hJI.trans hIle, hJ, hJst⟩
        exact Subgroup.eq_of_le_of_card_ge hJI (hmin J hJmem)
  exact ⟨I, ⟨hcomm_eq, hIrr⟩, hIle⟩

private lemma s168e3_e9_conj_of_ne_bot [Finite W] (_hW : ∀ w : W, w ^ 2 = 1)
    {L A : Subgroup (MulAut W)} (_hLA : L ≤ A)
    (hLn : ∀ g ∈ A, L.map (MulAut.conj g).toMonoidHom = L)
    (hL : IsElemAbelianOfRank 3 2 ↥L) (hfixL : fixV L = ⊥) (htr : IrrSpanTrans A L)
    {H H' : Subgroup (MulAut W)} (hHL : H ≤ L) (hHc : Nat.card H = 3)
    (hHne : fixV H ≠ ⊥) (hH'L : H' ≤ L) (hH'c : Nat.card H' = 3) (hH'ne : fixV H' ≠ ⊥) :
    ∃ g ∈ A, H.map (MulAut.conj g).toMonoidHom = H' := by
  have hLcard : Nat.card ↥L = 9 := s16e_d5_card_L hL
  obtain ⟨I, hIirr, hIle⟩ := s168e3_e9_exists_irr_le hL hfixL
    (s16e_e9_stableUnder_fixV hL H hHL) hHne
  obtain ⟨J, hJirr, hJle⟩ := s168e3_e9_exists_irr_le hL hfixL
    (s16e_e9_stableUnder_fixV hL H' hH'L) hH'ne
  obtain ⟨g, hgA, hsec⟩ := htr.2 I hIirr J hJirr
  rw [hfixL, sup_bot_eq, sup_bot_eq] at hsec
  have hpt := s16e_e9_ptStab_eq_of_secIsoOn hsec
  have hIne : I ≠ ⊥ := by
    intro h
    have hlt := hIirr.2.1
    rw [h, bot_inf_eq] at hlt
    exact absurd hlt (lt_irrefl (⊥ : Subgroup W))
  have hHcent : H ≤ centSub I := by
    intro h hh
    rw [mem_centSub]
    intro y hy
    exact mem_fixV.mp (hIle hy) h hh
  have hCne : L ⊓ centSub I ≠ L := by
    intro h
    have hLI : L ≤ centSub I := h ▸ inf_le_right
    have hIbot : I ≤ fixV L := by
      intro y hy
      rw [mem_fixV]
      intro x hx
      exact mem_centSub.mp (hLI hx) y hy
    rw [hfixL] at hIbot
    exact hIne (le_bot_iff.mp hIbot)
  have hIH : L ⊓ centSub I = H :=
    s16e_e9_eq_of_card_three_le hHL hHc (le_inf hHL hHcent) inf_le_left hLcard hCne
  have hH'cent : H' ≤ centSub J := by
    intro h hh
    rw [mem_centSub]
    intro y hy
    exact mem_fixV.mp (hJle hy) h hh
  have hCne' : L ⊓ centSub J ≠ L := by
    intro h
    have hLJ : L ≤ centSub J := h ▸ inf_le_right
    have hJbot : J ≤ fixV L := by
      intro y hy
      rw [mem_fixV]
      intro x hx
      exact mem_centSub.mp (hLJ hx) y hy
    rw [hfixL] at hJbot
    have hJne : J ≠ ⊥ := by
      intro h
      have hlt := hJirr.2.1
      rw [h, bot_inf_eq] at hlt
      exact absurd hlt (lt_irrefl (⊥ : Subgroup W))
    exact hJne (le_bot_iff.mp hJbot)
  have hJH : L ⊓ centSub J = H' :=
    s16e_e9_eq_of_card_three_le hH'L hH'c (le_inf hH'L hH'cent) inf_le_left hLcard hCne'
  have hmap : (L ⊓ centSub I).map (MulAut.conj g).toMonoidHom =
      L ⊓ centSub (I.map g.toMonoidHom) := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective, hLn g hgA,
      s16e_e9_centSub_map_conj]
  refine ⟨g, hgA, ?_⟩
  rw [← hIH, hmap, hpt, hJH]

private lemma s168e3_e9_rk_eq_of_ne_bot [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    {L A : Subgroup (MulAut W)} (hLA : L ≤ A)
    (hLn : ∀ g ∈ A, L.map (MulAut.conj g).toMonoidHom = L)
    (hL : IsElemAbelianOfRank 3 2 ↥L) (hfixL : fixV L = ⊥) (htr : IrrSpanTrans A L)
    {H H' : Subgroup (MulAut W)} (hHL : H ≤ L) (hHc : Nat.card H = 3)
    (hHne : fixV H ≠ ⊥) (hH'L : H' ≤ L) (hH'c : Nat.card H' = 3) (hH'ne : fixV H' ≠ ⊥) :
    rk ↥(fixV H) = rk ↥(fixV H') := by
  obtain ⟨g, -, hg⟩ :=
    s168e3_e9_conj_of_ne_bot hW hLA hLn hL hfixL htr hHL hHc hHne hH'L hH'c hH'ne
  have hcard : Nat.card ↥(fixV H) = Nat.card ↥(fixV H') := by
    rw [← hg, Quasithin.fixV_map_conj_eq H g,
      Subgroup.card_map_of_injective g.injective]
  rw [card_eq_two_pow hW (fixV H), card_eq_two_pow hW (fixV H')] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard

theorem s168e3_e9_blocks [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    (hcard : Nat.card W = 2 ^ 6) {A L : Subgroup (MulAut W)} (hLA : L ≤ A)
    (hLn : ∀ g ∈ A, L.map (MulAut.conj g).toMonoidHom = L)
    (hL : IsElemAbelianOfRank 3 2 ↥L) (hWL : commSub ⊤ L = ⊤) (htr : IrrSpanTrans A L) :
    ∃ Z : Subgroup W, rk ↥Z = 2 ∧ sSupIndep (conjSubs A Z) ∧ sSup (conjSubs A Z) = ⊤ ∧
      (conjSubs A Z).ncard = 3 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hfixL : fixV L = ⊥ := s16e_e9_fixV_eq_bot hW hL hWL
  have hLcard : Nat.card ↥L = 9 := s16e_d5_card_L hL
  have hsup : (⨆ H : s168e3_e9_idx L, fixV H.1) = ⊤ := s168e3_e9_iSup_fixV_eq_top hW hL
  have hind : iSupIndep (fun H : s168e3_e9_idx L => fixV H.1) :=
    s168e3_e9_iSupIndep_fixV hW hL hfixL
  have hprod : Nat.card W = ∏ H : s168e3_e9_idx L, Nat.card ↥(fixV H.1) := by
    have key := s16e_e9_card_iSup_finset (Finset.univ) hind
    simp only [Finset.mem_univ, iSup_true] at key
    rw [show Nat.card W = Nat.card ↥(⊤ : Subgroup W) by rw [Subgroup.card_top], ← hsup]
    exact key
  have hsum : ∑ H : s168e3_e9_idx L, rk ↥(fixV H.1) = 6 := by
    have h1 : Nat.card W = 2 ^ (∑ H : s168e3_e9_idx L, rk ↥(fixV H.1)) := by
      rw [hprod]
      rw [show (∏ H : s168e3_e9_idx L, Nat.card ↥(fixV H.1)) =
        ∏ H : s168e3_e9_idx L, 2 ^ rk ↥(fixV H.1) from
        Finset.prod_congr rfl (fun H _ => card_eq_two_pow hW _)]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hcard] at h1
    exact Nat.pow_right_injective (by norm_num : 1 < 2) h1.symm
  have heven : ∀ H : s168e3_e9_idx L, Even (rk ↥(fixV H.1)) :=
    fun H => s16e_e9_even_rk_fixV hW hcard hL H.2.1 H.2.2
  have hconst : ∀ H H' : s168e3_e9_idx L, rk ↥(fixV H.1) ≠ 0 → rk ↥(fixV H'.1) ≠ 0 →
      rk ↥(fixV H.1) = rk ↥(fixV H'.1) := by
    intro H H' hH hH'
    refine s168e3_e9_rk_eq_of_ne_bot hW hLA hLn hL hfixL htr
      H.2.1 H.2.2 ?_ H'.2.1 H'.2.2 ?_
    · exact fun h => hH ((rk_eq_zero_iff hW).mpr h)
    · exact fun h => hH' ((rk_eq_zero_iff hW).mpr h)
  have hne6 : ∀ H : s168e3_e9_idx L, rk ↥(fixV H.1) ≠ 6 := by
    intro H hrk
    have htop : fixV H.1 = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [card_eq_two_pow hW (fixV H.1), hrk, hcard]
    have hHbot : H.1 = ⊥ := by
      rw [eq_bot_iff]
      intro h hh
      rw [Subgroup.mem_bot]
      ext x
      exact mem_fixV.mp (htop ▸ Subgroup.mem_top x) h hh
    have hc3 := H.2.2
    rw [hHbot, Subgroup.card_bot] at hc3
    norm_num at hc3
  obtain ⟨hScard, hSval⟩ := s16e_e9_count (fun H : s168e3_e9_idx L => rk ↥(fixV H.1))
    hsum heven hconst hne6
  set S : Finset (s168e3_e9_idx L) :=
    Finset.univ.filter (fun H : s168e3_e9_idx L => rk ↥(fixV H.1) ≠ 0) with hS
  have hScard' : S.card = 3 := by simpa [hS] using hScard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨H₀, hH₀⟩ := hSne
  have hH₀ne : fixV H₀.1 ≠ ⊥ := by
    have hk : rk ↥(fixV H₀.1) ≠ 0 := by simpa [hS] using hH₀
    exact fun h => hk ((rk_eq_zero_iff hW).mpr h)
  have hH₀rk : rk ↥(fixV H₀.1) = 2 :=
    hSval H₀ (fun h => hH₀ne ((rk_eq_zero_iff hW).mp h))
  let Z : Subgroup W := fixV H₀.1
  have hfixV_Z : ∀ g : MulAut W,
      Z.map g.toMonoidHom = fixV (H₀.1.map (MulAut.conj g).toMonoidHom) := by
    intro g
    show (fixV H₀.1).map g.toMonoidHom = fixV (H₀.1.map (MulAut.conj g).toMonoidHom)
    rw [← Quasithin.fixV_map_conj_eq H₀.1 g]
  have hnotbot : ∀ g : MulAut W, Z.map g.toMonoidHom ≠ ⊥ := by
    intro g h
    have hcardZ : Nat.card ↥Z = 2 ^ 2 := by
      show Nat.card ↥(fixV H₀.1) = 2 ^ 2
      rw [card_eq_two_pow hW (fixV H₀.1), hH₀rk]
    have h1 : Nat.card ↥(Z.map g.toMonoidHom) = 1 := by rw [h]; exact Subgroup.card_bot
    rw [Subgroup.card_map_of_injective g.injective, hcardZ] at h1
    norm_num at h1
  have hZFix : ∀ {H : s168e3_e9_idx L}, H ∈ S → fixV H.1 ≠ ⊥ := by
    intro H hH
    have hk : rk ↥(fixV H.1) ≠ 0 := by simpa [hS] using hH
    exact fun h => hk ((rk_eq_zero_iff hW).mpr h)
  have hconj_eq : conjSubs A Z = (fun H : s168e3_e9_idx L => fixV H.1) '' (S : Set _) := by
    ext X
    constructor
    · rintro ⟨g, hgA, rfl⟩
      refine ⟨⟨H₀.1.map (MulAut.conj g).toMonoidHom, ?_, ?_⟩, ?_, ?_⟩
      · exact (Subgroup.map_mono H₀.2.1).trans (le_of_eq (hLn g hgA))
      · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]; exact H₀.2.2
      · rw [Finset.mem_coe, hS]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hzero
        rw [rk_eq_zero_iff hW, ← hfixV_Z g] at hzero
        exact absurd hzero (hnotbot g)
      · show fixV (H₀.1.map (MulAut.conj g).toMonoidHom) = Z.map (g : MulAut W).toMonoidHom
        rw [hfixV_Z g]
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨g, hgA, hg⟩ := s168e3_e9_conj_of_ne_bot hW hLA hLn hL hfixL htr
        H₀.2.1 H₀.2.2 hH₀ne H.2.1 H.2.2 (hZFix hH)
      refine ⟨g, hgA, ?_⟩
      rw [hfixV_Z g, hg]
  have hInjS : Set.InjOn (fun H : s168e3_e9_idx L => fixV H.1) (S : Set (s168e3_e9_idx L)) :=
    fun H hH H' hH' heq => hind.injOn (hZFix hH) (hZFix hH') heq
  have hindS : iSupIndep (fun H : (S : Set (s168e3_e9_idx L)) => fixV H.1.1) := by
    intro H
    refine (hind H.1).mono_right ?_
    refine iSup_le fun H' => iSup_le fun hH' => ?_
    refine le_iSup₂_of_le H'.1 (fun h => hH' (Subtype.ext h)) le_rfl
  have hZsInd : sSupIndep (conjSubs A Z) := by
    rw [hconj_eq, Set.image_eq_range]
    exact hindS.sSupIndep_range
  have hZssup : sSup (conjSubs A Z) = ⊤ := by
    rw [hconj_eq]
    refine le_antisymm le_top ?_
    rw [← hsup]
    refine iSup_le fun H => ?_
    by_cases hH : H ∈ S
    · exact le_sSup ⟨H, hH, rfl⟩
    · have hz : rk ↥(fixV H.1) = 0 := by
        by_contra hz
        exact hH (by simpa [hS] using hz)
      have hHz : fixV H.1 = ⊥ := (rk_eq_zero_iff hW).mp hz
      rw [hHz]; exact bot_le
  have hZncard : (conjSubs A Z).ncard = 3 := by
    rw [hconj_eq, hInjS.ncard_image, Set.ncard_coe_finset, hScard']
  exact ⟨Z, hH₀rk, hZsInd, hZssup, hZncard⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
