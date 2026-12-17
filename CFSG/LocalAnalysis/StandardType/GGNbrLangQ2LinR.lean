module

public import CFSG.LocalAnalysis.StandardType.GGNbrLangQ2Cover
public import CFSG.LocalAnalysis.StandardType.GGNbrLangQ2LinBlock
public import CFSG.LocalAnalysis.StandardType.GGNbrLangQ1TorLinLift

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly


private lemma l02qq2lr_orderOf_linConjAut_odd {N p n : ℕ} {K : Type} [Field K] [Finite K]
    (hN : 2 ≤ N) (hn : 1 ≤ n) (hK : Nat.card K = 2 ^ n)
    {g : GL (Fin N) K}
    {u : MulAut (LargeEvenProj (LargeEvenSLGroup (Fin N) K))}
    (hgu : u = TableB.linConjAut (Fin N) K g) (huord : orderOf u = p)
    (hp : p.Prime) (hp2 : p ≠ 2) : Odd (orderOf g) := by
  classical
  have hker : TableB.linConjAut (Fin N) K (g ^ p) = 1 := by
    rw [map_pow, ← hgu, ← huord, pow_orderOf_eq_one]
  obtain ⟨c, hc⟩ := l02qj9_linConjAut_eq_one_scalar hN hker
  have hgp : (g ^ p) ^ (2 ^ n - 1) = 1 := by
    rw [← hc, ← map_pow]
    have hcunit : c ^ (2 ^ n - 1) = 1 := by
      have : Fintype Kˣ := Fintype.ofFinite Kˣ
      have hcard : Fintype.card Kˣ = 2 ^ n - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_units, hK]
      have := pow_card_eq_one (x := c)
      rwa [hcard] at this
    rw [hcunit, map_one]
  have hgpow : g ^ (p * (2 ^ n - 1)) = 1 := by
    rw [pow_mul]; exact hgp
  have hdvd : orderOf g ∣ p * (2 ^ n - 1) := orderOf_dvd_iff_pow_eq_one.mpr hgpow
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hnodd : Odd (2 ^ n - 1) := by
    have h2n : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (show 1 ≤ (2 : ℕ) by norm_num) hn
      simpa using this
    obtain ⟨k, hk⟩ := Nat.even_pow.mpr ⟨even_two, Nat.one_le_iff_ne_zero.mp hn⟩
    exact ⟨k - 1, by omega⟩
  exact (hpodd.mul hnodd).of_dvd_nat hdvd

theorem q2RToral_tagA {N n p : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : ¬(p ∣ N ∧ p ∣ 2 ^ n - 1)) {K : Type} [Field K] [Finite K] (hK : Nat.card K = 2 ^ n)
    {A : Subgroup (MulAut (LargeEvenProj (LargeEvenSLGroup (Fin N) K)))} (hA : IsElemAbelian p A)
    (hAI : ∀ a ∈ A, ∃ g : GL (Fin N) K, a = TableB.linConjAut (Fin N) K g)
    {u : MulAut (LargeEvenProj (LargeEvenSLGroup (Fin N) K))} (hu : u ∈ A) (hou : orderOf u = p)
    {J : Subgroup (LargeEvenProj (LargeEvenSLGroup (Fin N) K))}
    (hJ : CFSG.Open.IsComponentOf J (ggAutFixedSubgroup u))
    (hAJ : ∀ a ∈ A, ∀ j ∈ J, a j ∈ J)
    (M : Subgroup (MulAut (↥J ⧸ Subgroup.center ↥J)))
    (hM : ∀ α ∈ M, ∃ a ∈ A, ∀ j j' : ↥J,
      (j' : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) = a (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) →
        α (QuotientGroup.mk j) = QuotientGroup.mk j') :
    Q2LinearLift M := by
  classical
  have : CharP K 2 := charP_two_of_card hK
  obtain ⟨g_u, hgu⟩ := hAI u hu
  have hgodd : Odd (orderOf g_u) :=
    l02qq2lr_orderOf_linConjAut_odd hN hn hK hgu hou hp hp2
  have hJc : CFSG.Open.IsComponentOf J
      (ggAutFixedSubgroup (TableB.linConjAut (Fin N) K g_u)) := by
    rwa [← hgu]
  obtain ⟨C, hC, hCSL, hJeq⟩ := q1TorLin_component_lift hN g_u J hJc
  obtain ⟨m, D, iD, iFin, ψ, π, hsquare⟩ := q2Lin_block hN g_u hgodd C hC hCSL J hJeq
  let H : Subgroup (GL (Fin N) K) := A.comap (TableB.linConjAut (Fin N) K)
  have hnot' : ¬ (p ∣ N ∧ p ∣ Nat.card K - 1) := by
    rintro ⟨h1, h2⟩
    exact hnot ⟨h1, by rwa [hK] at h2⟩
  have hHcomm : IsMulCommutative H :=
    ggBstarAbelianPreimageJLin_comm_of_not_dvd hp hnot' A hA
  have hguH : g_u ∈ H := by
    change TableB.linConjAut (Fin N) K g_u ∈ A
    rw [← hgu]; exact hu
  have : IsMulCommutative H := hHcomm
  let Cc : Subgroup (GL (Fin N) K) := Subgroup.centralizer ({g_u} : Set (GL (Fin N) K))
  have hHle : H ≤ Cc := by
    intro h hh
    rw [Subgroup.mem_centralizer_singleton_iff]
    show h * g_u = g_u * h
    exact congrArg Subtype.val (mul_comm' (⟨h, hh⟩ : H) (⟨g_u, hguH⟩ : H))
  let f : ↥H →* GL (Fin m) D := π.comp (Subgroup.inclusion hHle)
  let G : Subgroup (GL (Fin m) D) := f.range
  have hGcomm : IsMulCommutative G := inferInstance
  refine ⟨m, D, iD, iFin, ψ, G, hGcomm, ?_⟩
  intro α hαM
  obtain ⟨a, haA, hrel⟩ := hM α hαM
  obtain ⟨g_a, hga⟩ := hAI a haA
  have hgaH : g_a ∈ H := by
    change TableB.linConjAut (Fin N) K g_a ∈ A
    rw [← hga]; exact haA
  have hgacent : g_a ∈ Cc := hHle hgaH
  refine ⟨π ⟨g_a, hgacent⟩, ?_, ?_⟩
  · exact MonoidHom.mem_range.mpr ⟨⟨g_a, hgaH⟩, rfl⟩
  · ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    induction x using QuotientGroup.induction_on with
    | H j =>
      have hcond : ((⟨a (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)),
          hAJ a haA (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) j.2⟩ : ↥J) :
          LargeEvenProj (LargeEvenSLGroup (Fin N) K)) =
          TableB.linConjAut (Fin N) K g_a
            (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) := by
        simp only [← hga]
      have hS := hsquare ⟨g_a, hgacent⟩ j
        ⟨a (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)),
          hAJ a haA (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) j.2⟩ hcond
      have hrelj := hrel j
        ⟨a (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)),
          hAJ a haA (j : LargeEvenProj (LargeEvenSLGroup (Fin N) K)) j.2⟩ rfl
      simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      rw [hrelj]
      exact hS.symm

theorem q2RLevel_linear : Q2RLevel .linear := by
  intro p d Q lab hΛ hfits
  obtain ⟨t, l, n⟩ := lab
  obtain ⟨hp, hp2, hpd, hpQ, ht, hl, hQ⟩ := hfits
  have ht' : t = .A := ht
  subst ht'
  have hpd' : p ∣ l := by rwa [← hl] at hpd
  have hQsub : Q = 2 ^ n := hQ
  subst hQsub
  simp only [LargeEvenInLambda2] at hΛ
  obtain ⟨hn, hdl, _⟩ := hΛ
  intro Qc hQc
  dsimp only [LargeEvenRawDatum] at hQc ⊢
  obtain ⟨K, i1, i2, hK, hq⟩ := hQc
  refine ⟨K, i1, i2, hK, hq, ?_⟩
  intro A hAab hAI u hu hou J hJ hAJ Kq iq iFq hKq hne M hM
  have hN : 2 ≤ l + 1 := by omega
  have hnot : ¬ (p ∣ l + 1 ∧ p ∣ 2 ^ n - 1) := by
    rintro ⟨h1, h2⟩
    exact hp.not_dvd_one (by
      have := Nat.dvd_sub h1 hpd'
      simpa using this)
  exact q2RToral_tagA hN hn hp hp2 hnot hK hAab
    (fun a ha => TableB.exists_eq_linConjAut (hAI a ha)) hu hou hJ hAJ M hM

theorem q2RLevel_fieldTwo : Q2RLevel .fieldTwo := by
  intro p d Q lab hΛ hfits
  obtain ⟨t, l, n⟩ := lab
  obtain ⟨hp, hp2, hpd, hpQ, ht, hn1, hrank, hp3, hQ⟩ := hfits
  have ht' : t = .A := ht
  subst ht'
  have hn1' : n = 1 := hn1
  subst hn1'
  have hQsub : Q = 4 := hQ
  subst hQsub
  have hp3' : p = 3 := hp3
  subst hp3'
  simp only [LargeEvenInLambda2] at hΛ
  obtain ⟨hn, hdl, _⟩ := hΛ
  have hN : 2 ≤ l + 1 := by omega
  have hnot : ¬ (3 ∣ l + 1 ∧ 3 ∣ 2 ^ 1 - 1) := by
    rintro ⟨-, h2⟩
    exact hp.not_dvd_one (by simp at h2)
  intro Qc hQc
  dsimp only [LargeEvenRawDatum] at hQc ⊢
  obtain ⟨K, i1, i2, hK, hq⟩ := hQc
  refine ⟨K, i1, i2, hK, hq, ?_⟩
  intro A hAab hAI u hu hou J hJ hAJ Kq iq iFq hKq hne M hM
  exact q2RToral_tagA hN hn hp hp2 hnot hK hAab
    (fun a ha => TableB.exists_eq_linConjAut (hAI a ha)) hu hou hJ hAJ M hM

end CFSG.StandardType
