module

public import CFSG.LocalAnalysis.StandardType.GGTableBUnitaryTorus
import CFSG.LocalAnalysis.StandardType.GGTableBUnitaryLift

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

section UnitaryRank

section Helpers

open CFSG.Assembly TableB CFSG.RankThree.Classical2 CFSG.RankThree.Classical
  CFSG.SectionRank.OddCover CFSG.ClassicalGroups.UnitaryFlag CFSG.LocalAnalysis.ComponentInitial
open TableBU
open CFSG.LieType.Steinberg

private noncomputable def pThreeTorusGen {K : Type} [Field K] {d : ℕ} (hd4 : 4 < d) (ζ : Kˣ)
    (j : Fin 4) : Fin d → Kˣ :=
  (Pi.mulSingle (⟨j, by omega⟩ : Fin d) ζ : Fin d → Kˣ) *
    (Pi.mulSingle (⟨4, hd4⟩ : Fin d) ζ⁻¹ : Fin d → Kˣ)

private theorem pThreeTorusGen_apply {K : Type} [Field K] {d : ℕ} (hd4 : 4 < d) (ζ : Kˣ)
    (j : Fin 4) (i : Fin d) :
    pThreeTorusGen hd4 ζ j i =
      (if (i : ℕ) = (j : ℕ) then ζ else 1) * (if (i : ℕ) = 4 then ζ⁻¹ else 1) := by
  simp only [pThreeTorusGen, Pi.mul_apply, Pi.mulSingle_apply, Fin.ext_iff]

private theorem pThreeTorusGen_pow {K : Type} [Field K] {d : ℕ} {ζ : Kˣ} {k : ℕ}
    (hζ : ζ ^ k = 1) (hd4 : 4 < d) (j : Fin 4) (i : Fin d) :
    pThreeTorusGen hd4 ζ j i ^ k = 1 := by
  rw [pThreeTorusGen_apply, mul_pow]
  have h3 : (ζ⁻¹) ^ k = 1 := by rw [inv_pow, hζ, inv_one]
  split_ifs <;> simp [hζ, h3]

private theorem pThreeTorusGen_prod {K : Type} [Field K] {d : ℕ} (hd4 : 4 < d) (ζ : Kˣ)
    (j : Fin 4) : ∏ i, pThreeTorusGen hd4 ζ j i = 1 := by
  simp only [pThreeTorusGen, Pi.mul_apply, Finset.prod_mul_distrib, Fintype.prod_pi_mulSingle']
  group

private theorem pThreeTorusGen_eq_one {K : Type} [Field K] {d : ℕ} (hd4 : 4 < d) (ζ : Kˣ)
    {i : Fin d} {j : Fin 4} (hij : (i : ℕ) ≠ (j : ℕ)) (hi4 : (i : ℕ) ≠ 4) :
    pThreeTorusGen hd4 ζ j i = 1 := by
  rw [pThreeTorusGen_apply]
  simp [hij, hi4]

private theorem pThreeTorusGen_orderOf {K : Type} [Field K] {d : ℕ} (hd4 : 4 < d) {ζ : Kˣ}
    (hζo : orderOf ζ = 3) (j : Fin 4) :
    orderOf (pThreeTorusGen hd4 ζ j ⟨j, by omega⟩) = 3 := by
  rw [pThreeTorusGen_apply]
  have h2 : ¬ ((j : ℕ) = 4) := by omega
  simp [h2, hζo]

private theorem exists_elemAbelian_pThree_unitarySU {K : Type} [Field K] [Finite K] {n d : ℕ}
    (hK : Nat.card K = (2 ^ n) ^ 2) (hn : 1 ≤ n) (hd : d = 5 ∨ d = 6)
    (hpq : 3 ∣ 2 ^ n + 1) :
    ∃ E₀ : Subgroup (LargeEvenSUGroup (Fin d) K (2 ^ n)),
      IsElemAbelian 3 E₀ ∧ Nat.card E₀ = 3 ^ 4 ∧
        E₀ ⊓ (LargeEvenProjMk (LargeEvenSUGroup (Fin d) K (2 ^ n))).ker = ⊥ := by
  classical
  have hp : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have : NeZero 3 := ⟨hp.ne_zero⟩
  have hKd : UnitaryFieldData 2 n K := unitaryFieldData_of_card hK hn
  have hd4 : 4 < d := by rcases hd with h | h <;> omega
  set H := LargeEvenSUGroup (Fin d) K (2 ^ n) with hH
  obtain ⟨ζ, hζo, hζq⟩ := exists_orderOf_eq_norm_one hKd hp hpq
  have hζ3 : ζ ^ 3 = 1 := hζo ▸ pow_orderOf_eq_one ζ
  let c : Fin 4 → Fin d → Kˣ := pThreeTorusGen hd4 ζ
  have hcp : ∀ j i, c j i ^ 3 = 1 := fun j i => pThreeTorusGen_pow hζ3 hd4 j i
  have hcprod : ∀ j, ∏ i, c j i = 1 := fun j => pThreeTorusGen_prod hd4 ζ j
  have hcnorm : ∀ j i, c j i ^ (2 ^ n + 1) = 1 := fun j i => pThreeTorusGen_pow hζq hd4 j i
  have hmemH : ∀ a, diagHom d (expHom c hcp a) ∈ H := fun a =>
    diagHom_expHom_mem_unitarySU hKd c hcp hcprod hcnorm a
  have hpriv : ∀ j, ∃ i, (∀ j', j' ≠ j → c j' i = 1) ∧ orderOf (c j i) = 3 := by
    intro j
    refine ⟨⟨j, by omega⟩, fun j' hj' => ?_, ?_⟩
    · show pThreeTorusGen hd4 ζ j' ⟨j, by omega⟩ = 1
      exact pThreeTorusGen_eq_one hd4 ζ (fun h => hj' (Fin.ext h.symm)) (Nat.ne_of_lt j.isLt)
    · show orderOf (pThreeTorusGen hd4 ζ j ⟨j, by omega⟩) = 3
      exact pThreeTorusGen_orderOf hd4 hζo j
  have hexpinj := expHom_injective c hcp hpriv
  set φ : Multiplicative (Fin 4 → ZMod 3) →* H :=
    ((diagHom d).comp (expHom c hcp)).codRestrict H hmemH with hφ
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 : diagHom d (expHom c hcp a) = diagHom d (expHom c hcp b) := congrArg Subtype.val hab
    exact hexpinj (diagHom_injective d h1)
  set E₀ := φ.range with hE₀
  have hE₀card : Nat.card E₀ = 3 ^ 4 := by
    rw [hE₀, Nat.card_congr (MonoidHom.ofInjective hφinj).toEquiv.symm,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hapow : ∀ a : Multiplicative (Fin 4 → ZMod 3), a ^ 3 = 1 := by
    intro a
    rw [← toAdd_eq_zero, toAdd_pow]
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [ZMod.natCast_self, zero_mul]
    rfl
  have hE₀ab : IsElemAbelian 3 E₀ := isElemAbelian_range (fun a b => mul_comm a b) hapow φ
  set q := LargeEvenProjMk H with hq
  have hkerq : q.ker = (LargeEvenScalars (Fin d) K).subgroupOf H := QuotientGroup.ker_mk' _
  have hscal : ∀ x : H, x ∈ q.ker → (x : GL (Fin d) K) ∈ Subgroup.center (GL (Fin d) K) := by
    intro x hx
    rw [hkerq, Subgroup.mem_subgroupOf] at hx
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  have hE₀q : E₀ ⊓ q.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨a, rfl⟩, hx⟩
    have hcen : diagHom d (expHom c hcp a) ∈ Subgroup.center (GL (Fin d) K) := hscal _ hx
    have htc := diagHom_eq_of_mem_center hcen
    have htp : ∀ i, expHom c hcp a i ^ 3 = 1 := by
      intro i
      have h1 : expHom c hcp a ^ 3 = 1 := by rw [← map_pow, hapow, map_one]
      exact congrFun h1 i
    have ht1 : expHom c hcp a = 1 := by
      have hlast : ∃ u, u = 1 ∧ ∀ i, expHom c hcp a i = u := by
        by_cases h3d : 3 ∣ d
        ·
          have hd6 : d = 6 := by
            rcases hd with h | h
            · subst h; norm_num at h3d
            · exact h
          have h5d : (5 : ℕ) < d := by omega
          refine ⟨expHom c hcp a ⟨5, h5d⟩, ?_, fun i => htc _ _⟩
          rw [expHom_apply]
          refine Finset.prod_eq_one fun j _ => ?_
          have hj1 : c j ⟨5, h5d⟩ = 1 := by
            show pThreeTorusGen hd4 ζ j ⟨5, h5d⟩ = 1
            have hj5 : (j : ℕ) < 5 := Nat.lt_trans j.isLt (by norm_num)
            exact pThreeTorusGen_eq_one (i := ⟨5, h5d⟩) (j := j) hd4 ζ
              (Ne.symm (Nat.ne_of_lt hj5)) (by norm_num)
          rw [hj1, one_pow]
        ·
          refine ⟨expHom c hcp a ⟨0, by omega⟩, ?_, fun i => htc _ _⟩
          set u := expHom c hcp a ⟨0, by omega⟩ with hu
          have hdet := ((mem_unitarySU_iff hKd).mp (hmemH a)).1
          rw [det_diagHom] at hdet
          have hud : u ^ d = 1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val, Units.val_one, ← hdet]
            rw [Finset.prod_congr rfl fun i _ => congrArg Units.val (htc i ⟨0, by omega⟩),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hcop : Nat.gcd d 3 = 1 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h3d)
          have h1 := pow_gcd_eq_one.mpr ⟨hud, htp ⟨0, by omega⟩⟩
          rwa [hcop, pow_one] at h1
      obtain ⟨u, hu1, hu⟩ := hlast
      funext i
      rw [hu i, hu1]
      rfl
    have ha1 : a = 1 := hexpinj (by rw [ht1, map_one])
    rw [ha1, map_one]
    exact Subgroup.one_mem _
  exact ⟨E₀, hE₀ab, hE₀card, hE₀q⟩

private theorem unitarySU_split_section
    {K : Type} [Field K] [Finite K]
    {n d : ℕ} (hK : Nat.card K = (2 ^ n) ^ 2) (hn : 1 ≤ n) (hd : d = 5 ∨ d = 6) :
    ∀ (E : Type) [Group E] [Finite E] (π : E →* LargeEvenSUGroup (Fin d) K (2 ^ n)),
      Function.Surjective π → π.ker ≤ Subgroup.center E → Nat.Coprime 2 (Nat.card π.ker) →
        ∃ s : LargeEvenSUGroup (Fin d) K (2 ^ n) →* E, ∀ h, π (s h) = h := by
  have hKd : UnitaryFieldData 2 n K := unitaryFieldData_of_card hK hn
  have : CharP K 2 := hKd.charP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd3 : 3 ≤ d := by rcases hd with h | h <;> omega
  have hdq : (d, 2 ^ n) ≠ (3, 2) := by
    rintro h
    have h1 : d = 3 := congrArg Prod.fst h
    rcases hd with h5 | h6 <;> omega
  intro E _ _ π hπ hcen hC
  by_cases he : Even d
  · exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_exists_section_of_coprime
      (F := K) (p := 2) (f := n) hK he (by omega) E π hπ hcen hC
  · exact CFSG.LieType.Steinberg.CentralExt.SUOdd.statedSU_odd_exists_section_of_central
      (F := K) (p := 2) (f := n) hK hn hd3 he hdq hπ hcen

end Helpers

theorem ggTablePThree_unitaryThreeRank
    {X : Type} [Group X] [Finite X]
    (hM : LargeEvenMarking X fun lab _ _ _ _ _ =>
      lab.tag = .twA ∧ (lab.rank = 4 ∨ lab.rank = 5) ∧ 3 ∣ 2 ^ lab.n + 1) :
    ∃ E : Subgroup X, IsElemAbelian 3 E ∧ Nat.card E = 3 ^ 4 ∧ E ⊓ Subgroup.center X = ⊥ := by
  classical
  obtain ⟨-, lab, hlab, hraw⟩ := hM
  obtain ⟨t, l, n⟩ := lab
  obtain ⟨R₀, iR₀, I₀, F₀, hs₀, hna₀, θ₀, hP₀⟩ := largeEvenRawDatum_exists hraw
  dsimp only at hP₀
  have htag : t = .twA := hP₀.1
  subst htag
  dsimp only [LargeEvenRawDatum] at hraw
  obtain ⟨K, iK, iKf, hK, hs, hna, θ, hθP⟩ := hraw
  have hn : 1 ≤ n := hlab.1
  have hrank : l = 4 ∨ l = 5 := hθP.2.1
  have hpq : 3 ∣ 2 ^ n + 1 := hθP.2.2
  set d : ℕ := l + 1 with hd_def
  have hd : d = 5 ∨ d = 6 := by
    rw [hd_def]
    rcases hrank with h | h <;> omega
  obtain ⟨E₀, hE₀ab, hE₀card, hE₀q⟩ :=
    exists_elemAbelian_pThree_unitarySU (K := K) (n := n) (d := d) hK hn hd hpq
  have hsplit := unitarySU_split_section (K := K) (n := n) (d := d) hK hn hd
  let ψ : X →* LargeEvenProj (LargeEvenSUGroup (Fin d) K (2 ^ n)) :=
    θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))
  have hψ : Function.Surjective ψ := θ.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : ψ.ker = Subgroup.center X := by
    ext x
    rw [MonoidHom.mem_ker]
    change θ (QuotientGroup.mk x) = 1 ↔ x ∈ Subgroup.center X
    rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]
  obtain ⟨E, hEab, hEcard, hEker⟩ :=
    exists_lift_of_section_noU (LargeEvenProjMk (LargeEvenSUGroup (Fin d) K (2 ^ n)))
      hsplit Nat.prime_three (by norm_num) hE₀ab hE₀q ψ hψ hker.le
  exact ⟨E, hEab, hEcard.trans hE₀card, by rw [hker] at hEker; exact hEker⟩

end UnitaryRank

end CFSG.StandardType
