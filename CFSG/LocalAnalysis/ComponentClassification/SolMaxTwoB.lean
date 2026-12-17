module

public import CFSG.LocalAnalysis.ComponentClassification.SolMaxSig36K
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.ComponentClassification.SolMax

open CFSG Subgroup Equiv

variable {X : Type} [Group X]

section General

variable {M : Subgroup X} {m : ℕ} {θ : ↥M ⧸ pPrimeCore 2 ↥M ≃* alternatingGroup (Fin m)}
  {ρ : ↥(normalizer (M : Set X)) →* Perm (Fin m)}

theorem rho_eq_one_of_mem_oddCore_le (hρ : IsPermAction θ ρ) [Finite X] (hm : 9 ≤ m) {e₀ : X}
    (he₀N : e₀ ∈ normalizer (M : Set X)) (he₀2 : e₀ * e₀ = 1)
    (he₀4 : (ρ ⟨e₀, he₀N⟩).supportFinset.card ≤ 4)
    (hON : (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map
      (centralizer ({e₀} : Set X)).subtype ≤ normalizer (M : Set X)) {o : X}
    (ho : o ∈ (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map
      (centralizer ({e₀} : Set X)).subtype) : ρ ⟨o, hON ho⟩ = 1 := by
  classical
  set O := (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map
    (centralizer ({e₀} : Set X)).subtype with hOdef
  set τ := ρ ⟨e₀, he₀N⟩ with hτdef
  have hτ2 : τ * τ = 1 := by
    rw [hτdef, ← map_mul, show (⟨e₀, he₀N⟩ : ↥(normalizer (M : Set X))) * ⟨e₀, he₀N⟩ = 1 from
      Subtype.ext he₀2, map_one]
  have hOodd : Odd (Nat.card O) := by
    rw [hOdef, card_map_of_injective (centralizer ({e₀} : Set X)).subtype_injective]
    exact Nat.coprime_two_left.mp pPrimeCore_coprime_card
  set I : Subgroup (Perm (Fin m)) := (O.subgroupOf (normalizer (M : Set X))).map ρ with hIdef
  have hIA : ∀ p ∈ I, p ∈ alternatingGroup (Fin m) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Perm.mem_alternatingGroup]
    refine CGT.PushingUpLit.BHS.sign_eq_one_of_odd_orderOf ?_
    have h1 : Odd (orderOf z) := by
      have h2 := orderOf_dvd_natCard (⟨(z : X), hz⟩ : ↥O)
      have h3 : orderOf (⟨(z : X), hz⟩ : ↥O) = orderOf z := by
        rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe z]
      rw [h3] at h2
      exact hOodd.of_dvd_nat h2
    exact h1.of_dvd_nat (orderOf_map_dvd ρ z)
  set Q : Subgroup (alternatingGroup (Fin m)) := I.comap (alternatingGroup (Fin m)).subtype
    with hQdef
  have hQodd : Odd (Nat.card Q) := by
    have h1 : Nat.card Q ∣ Nat.card I := by
      rw [← card_map_of_injective (alternatingGroup (Fin m)).subtype_injective]
      exact card_dvd_of_le (map_comap_le _ _)
    have h2 : Nat.card I ∣ Nat.card O := by
      have h3 := LocalAnalysis.UniquenessCase.PartTwo.s15_Three_card_eq_card_map_mul_card_ker ρ (O.subgroupOf (normalizer (M : Set X)))
      rw [Nat.card_congr (subgroupOfEquivOfLe hON).toEquiv] at h3
      exact ⟨_, h3⟩
    exact hOodd.of_dvd_nat (h1.trans h2)
  have hQc : ∀ g ∈ Q, (g : Perm (Fin m)) * τ = τ * g := by
    intro g hg
    obtain ⟨z, hz, hzg⟩ := hg
    rw [show (g : Perm (Fin m)) = ρ z from hzg.symm, hτdef, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    have hzC : (z : X) ∈ centralizer ({e₀} : Set X) := map_subtype_le _ hz
    exact mem_centralizer_singleton_iff.mp hzC
  have hQn : ∀ b ∈ fixAlt τ, ∀ g ∈ Q, b * g * b⁻¹ ∈ Q := by
    intro b hb g hg
    obtain ⟨x, hxC, hx⟩ := hρ.exists_lift he₀N he₀2 (commute_of_mem_fixAlt hb)
    have hρx : ρ ⟨x, le_normalizer x.2⟩ = (b : Perm (Fin m)) := by
      rw [hρ.apply_of_mem (by omega) x, hx]
    obtain ⟨z, hz, hzg⟩ := hg
    have hzO : (z : X) ∈ O := hz
    have hxzO : (x : X) * z * (x : X)⁻¹ ∈ O :=
      (mem_normalizer_iff.mp (LocalAnalysis.RankFourTheoremC.PEmpty.I292.le_normalizer_map_subtype _ hxC) z).mp hzO
    show ((b * g * b⁻¹ : alternatingGroup (Fin m)) : Perm (Fin m)) ∈ I
    refine ⟨⟨_, hON hxzO⟩, hxzO, ?_⟩
    have h1 : (⟨(x : X) * z * (x : X)⁻¹, hON hxzO⟩ : ↥(normalizer (M : Set X))) =
        ⟨x, le_normalizer x.2⟩ * z * (⟨x, le_normalizer x.2⟩)⁻¹ := rfl
    rw [h1, map_mul, map_mul, map_inv, hρx, hzg]
    rfl
  have hτc : τ.supportFinset.card ≤ m := by
    have := Finset.card_le_univ τ.supportFinset
    rwa [Fintype.card_fin] at this
  have hQ := eq_bot_of_odd_of_commute hτ2 he₀4 (by omega) hQodd hQc hQn
  have hmem : ρ ⟨o, hON ho⟩ ∈ I := ⟨⟨o, hON ho⟩, ho, rfl⟩
  have h1 : (⟨ρ ⟨o, hON ho⟩, hIA _ hmem⟩ : alternatingGroup (Fin m)) ∈ Q := hmem
  rw [hQ, mem_bot] at h1
  exact congrArg Subtype.val h1

theorem false_of_two_components_of_ker_two (hρ : IsPermAction θ ρ) [Finite X] (hm : 9 ≤ m)
    {H : Subgroup X} (hHN : H ≤ normalizer (M : Set X))
    {e₀ : X}
    (he₀H : e₀ ∈ H) (he₀2 : e₀ * e₀ = 1) (he₀4 : (ρ ⟨e₀, hHN he₀H⟩).supportFinset.card = 2)
    (hOH : (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map
      (centralizer ({e₀} : Set X)).subtype ≤ H)
    {N N' : Subgroup X} (hNC : N ≤ centralizer ({e₀} : Set X))
    (hNpc : IsPComponent 2 (N.subgroupOf (centralizer ({e₀} : Set X))))
    (hN'C : N' ≤ centralizer ({e₀} : Set X))
    (hN'pc : IsPComponent 2 (N'.subgroupOf (centralizer ({e₀} : Set X)))) (hne : N ≠ N')
    (hNH : N ≤ H) (hN'H : N' ≤ H) {r r' : ℕ} (hr : m - 4 ≤ r) (hr' : m - 4 ≤ r')
    (hNk : ∀ (z : X) (hz : z ∈ N), ρ ⟨z, hHN (hNH hz)⟩ = 1 → z ∈ coreNOf N)
    (hN'k : ∀ (z : X) (hz : z ∈ N'), ρ ⟨z, hHN (hN'H hz)⟩ = 1 → z ∈ coreNOf N')
    (θN : ↥N ⧸ pPrimeCore 2 ↥N ≃* alternatingGroup (Fin r))
    (θN' : ↥N' ⧸ pPrimeCore 2 ↥N' ≃* alternatingGroup (Fin r')) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he₀N : e₀ ∈ normalizer (M : Set X) := hHN he₀H
  have hNN : N ≤ normalizer (M : Set X) := hNH.trans hHN
  have hN'N : N' ≤ normalizer (M : Set X) := hN'H.trans hHN
  have hρO : ∀ (o : X) (ho : o ∈ (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map
      (centralizer ({e₀} : Set X)).subtype), ρ ⟨o, hHN (hOH ho)⟩ = 1 := fun o ho =>
    rho_eq_one_of_mem_oddCore_le hρ (by omega) he₀N he₀2 (by rw [he₀4]; norm_num)
      (hOH.trans hHN) ho
  set A := (N.subgroupOf (normalizer (M : Set X))).map ρ with hAdef
  set A' := (N'.subgroupOf (normalizer (M : Set X))).map ρ with hA'def
  set B := ((coreNOf N).subgroupOf (normalizer (M : Set X))).map ρ with hBdef
  have hN'K : N' ≤ UnbalancedLayer.coreActionKernel N :=
    GSThmB.B5a.le_coreActionKernel_of_ne hNC hN'C hNpc hN'pc hne
  have hcomm : ∀ a ∈ A, ∀ a' ∈ A', a * a' = a' * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨-, hK⟩ := UnbalancedLayer.mem_coreActionKernel.mp (hN'K hx')
    obtain ⟨c, hc, hceq⟩ := hK x hx
    have hcO : (x : X)⁻¹ * (x' : X)⁻¹ * x * x' ∈
        (pPrimeCore 2 ↥(centralizer ({e₀} : Set X))).map (centralizer ({e₀} : Set X)).subtype :=
      pPrimeCore_le_of_isPComponent hNC hNpc ⟨c, hc, hceq⟩
    have h1 := hρO _ hcO
    have h2 : (⟨(x : X)⁻¹ * (x' : X)⁻¹ * x * x', hHN (hOH hcO)⟩ : ↥(normalizer (M : Set X))) =
        x⁻¹ * x'⁻¹ * x * x' := rfl
    rw [h2, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    calc ρ x * ρ x' = ρ x' * ρ x * ((ρ x)⁻¹ * (ρ x')⁻¹ * ρ x * ρ x') := by group
      _ = ρ x' * ρ x := by rw [h1, mul_one]
  set K₀ := (fixAlt (ρ ⟨e₀, he₀N⟩)).map (alternatingGroup (Fin m)).subtype with hK₀def
  have hNperf : ⁅N, N⁆ = N := GH74.GLS.Stage2.Final.Thm6.L2011.perfect_of_pCompIn hNC hNpc
  have hN'perf : ⁅N', N'⁆ = N' := GH74.GLS.Stage2.Final.Thm6.L2011.perfect_of_pCompIn hN'C hN'pc
  have hAK₀ : A ⊔ A' ≤ K₀ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hxo : (x : X) ∈ oddGen N := by rw [oddGen_eq_of_perfect hNperf]; exact hx
      exact rho_mem_fixAlt_of_mem_oddGen he₀N he₀2 (by rw [he₀4]; norm_num) hNN hNC hxo x.2
    · rintro _ ⟨x, hx, rfl⟩
      have hxo : (x : X) ∈ oddGen N' := by rw [oddGen_eq_of_perfect hN'perf]; exact hx
      exact rho_mem_fixAlt_of_mem_oddGen he₀N he₀2 (by rw [he₀4]; norm_num) hN'N hN'C hxo x.2
  have hτc : (ρ ⟨e₀, he₀N⟩).supportFinset.card ≤ m := by
    have := Finset.card_le_univ (ρ ⟨e₀, he₀N⟩).supportFinset
    rwa [Fintype.card_fin] at this
  have hK₀card : Nat.card K₀ = (m - 2).factorial / 2 := by
    rw [hK₀def, card_map_of_injective (alternatingGroup (Fin m)).subtype_injective,
      card_fixAlt (by omega), he₀4]
  have hr4 : 4 ≤ r := by omega
  have hAB : A ⊓ A' ≤ B := by
    rintro _ ⟨⟨x, hx, rfl⟩, ha'⟩
    refine ⟨x, ?_, rfl⟩
    show (x : X) ∈ coreNOf N
    have hxN : (x : X) ∈ N := hx
    have hcent : θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N) ∈
        center (alternatingGroup (Fin r)) := by
      rw [mem_center_iff]
      intro q
      obtain ⟨q', rfl⟩ := θN.surjective q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
      have hyN : (y : X) ∈ normalizer (M : Set X) := hNN y.2
      have hρc : ρ ⟨y, hyN⟩ * ρ x = ρ x * ρ ⟨y, hyN⟩ :=
        hcomm _ ⟨⟨y, hyN⟩, y.2, rfl⟩ _ ha'
      have hz : (y : X) * x * (y : X)⁻¹ * (x : X)⁻¹ ∈ coreNOf N := by
        have hzN : (y : X) * x * (y : X)⁻¹ * (x : X)⁻¹ ∈ N :=
          mul_mem (mul_mem (mul_mem y.2 hxN) (inv_mem y.2)) (inv_mem hxN)
        refine hNk _ hzN ?_
        have h1 : (⟨(y : X) * x * (y : X)⁻¹ * (x : X)⁻¹, hHN (hNH hzN)⟩ :
            ↥(normalizer (M : Set X))) = ⟨y, hyN⟩ * x * (⟨y, hyN⟩)⁻¹ * x⁻¹ := rfl
        rw [h1, map_mul, map_mul, map_mul, map_inv, map_inv, hρc]
        group
      obtain ⟨z, hz', hzeq⟩ := hz
      have h2 : y * ⟨x, hxN⟩ * y⁻¹ * (⟨x, hxN⟩ : ↥N)⁻¹ ∈ pPrimeCore 2 ↥N := by
        have h3 : y * ⟨x, hxN⟩ * y⁻¹ * (⟨x, hxN⟩ : ↥N)⁻¹ = z := Subtype.ext hzeq.symm
        rw [h3]
        exact hz'
      rw [← QuotientGroup.eq_one_iff] at h2
      have h4 := congrArg θN h2
      rw [map_one, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv, map_mul, map_mul, map_mul, map_inv,
        map_inv] at h4
      calc θN (y : ↥N ⧸ pPrimeCore 2 ↥N) * θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N) =
          θN (y : ↥N ⧸ pPrimeCore 2 ↥N) * θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N) *
            (θN (y : ↥N ⧸ pPrimeCore 2 ↥N))⁻¹ *
            (θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N))⁻¹ *
            θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N) * θN (y : ↥N ⧸ pPrimeCore 2 ↥N) := by
            group
        _ = θN ((⟨x, hxN⟩ : ↥N) : ↥N ⧸ pPrimeCore 2 ↥N) * θN (y : ↥N ⧸ pPrimeCore 2 ↥N) := by
            rw [h4, one_mul]
    rw [alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega), mem_bot,
      ← map_one θN] at hcent
    have h5 := θN.injective hcent
    rw [QuotientGroup.eq_one_iff] at h5
    exact ⟨_, h5, rfl⟩
  have hcardN := card_eq_of_alt (by omega) θN
  have hcardN' := card_eq_of_alt (by omega) θN'
  have hNs : Nat.card (N.subgroupOf (normalizer (M : Set X))) = Nat.card N :=
    Nat.card_congr (subgroupOfEquivOfLe hNN).toEquiv
  have hN's : Nat.card (N'.subgroupOf (normalizer (M : Set X))) = Nat.card N' :=
    Nat.card_congr (subgroupOfEquivOfLe hN'N).toEquiv
  have hONs : Nat.card ((coreNOf N).subgroupOf (normalizer (M : Set X))) =
      Nat.card (coreNOf N) :=
    Nat.card_congr (subgroupOfEquivOfLe ((map_subtype_le _).trans hNN)).toEquiv
  have hk₁ := LocalAnalysis.UniquenessCase.PartTwo.s15_Three_card_eq_card_map_mul_card_ker ρ (N.subgroupOf (normalizer (M : Set X)))
  have hk₂ := LocalAnalysis.UniquenessCase.PartTwo.s15_Three_card_eq_card_map_mul_card_ker ρ
    ((coreNOf N).subgroupOf (normalizer (M : Set X)))
  have hk₃ := LocalAnalysis.UniquenessCase.PartTwo.s15_Three_card_eq_card_map_mul_card_ker ρ (N'.subgroupOf (normalizer (M : Set X)))
  have hinf : N.subgroupOf (normalizer (M : Set X)) ⊓ ρ.ker =
      (coreNOf N).subgroupOf (normalizer (M : Set X)) ⊓ ρ.ker := by
    apply le_antisymm
    · rintro z ⟨hz, hzk⟩
      refine ⟨?_, hzk⟩
      exact hNk _ hz hzk
    · rintro z ⟨hz, hzk⟩
      exact ⟨(map_subtype_le (pPrimeCore 2 ↥N) : coreNOf N ≤ N) hz, hzk⟩
  have hk₃le : Nat.card (N'.subgroupOf (normalizer (M : Set X)) ⊓ ρ.ker : Subgroup _) ≤
      Nat.card (coreNOf N') := by
    have h1 : N'.subgroupOf (normalizer (M : Set X)) ⊓ ρ.ker ≤
        (coreNOf N').subgroupOf (normalizer (M : Set X)) := by
      rintro z ⟨hz, hzk⟩
      exact hN'k _ hz hzk
    rw [← Nat.card_congr (subgroupOfEquivOfLe ((map_subtype_le _).trans hN'N)).toEquiv]
    exact Subgroup.card_le_of_le h1
  rw [← hAdef, hNs, hinf] at hk₁
  rw [← hBdef, hONs] at hk₂
  rw [← hA'def, hN's] at hk₃
  set k₁ := Nat.card ((coreNOf N).subgroupOf (normalizer (M : Set X)) ⊓ ρ.ker : Subgroup _)
    with hk₁def
  have hk₁pos : 0 < k₁ := Nat.card_pos
  have hONpos : 0 < Nat.card (coreNOf N') := Nat.card_pos
  have hA : Nat.card A = (r.factorial / 2) * Nat.card B := by
    have h1 : Nat.card A * k₁ = (r.factorial / 2) * Nat.card B * k₁ := by
      rw [← hk₁, hcardN, hk₂, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hk₁pos h1
  have hA' : r'.factorial / 2 ≤ Nat.card A' := by
    have h1 : (r'.factorial / 2) * Nat.card (coreNOf N') ≤
        Nat.card A' * Nat.card (coreNOf N') := by
      rw [← hcardN', hk₃]
      exact Nat.mul_le_mul_left _ hk₃le
    exact Nat.le_of_mul_le_mul_right h1 hONpos
  have hAnorm : A ≤ normalizer (A' : Set (Perm (Fin m))) := by
    intro a ha
    rw [mem_normalizer_iff]
    intro b
    constructor
    · intro hb
      have h2 : a * b * a⁻¹ = b := by rw [hcomm a ha b hb]; group
      rw [h2]
      exact hb
    · intro hb
      have h1 := hcomm a ha _ hb
      have h2 : a * b * a⁻¹ = b := by
        calc a * b * a⁻¹ = a⁻¹ * (a * (a * b * a⁻¹)) := by group
          _ = a⁻¹ * ((a * b * a⁻¹) * a) := by rw [h1]
          _ = b := by group
      rw [← h2]
      exact hb
  have hsup := EvenSmallLie.UnitarySix.YamadaEnd.card_sup_mul_card_inf hAnorm
  have hsupK : Nat.card (A ⊔ A' : Subgroup _) ≤ (m - 2).factorial / 2 := by
    rw [← hK₀card]
    exact Subgroup.card_le_of_le hAK₀
  have hinfB : Nat.card (A ⊓ A' : Subgroup _) ≤ Nat.card B := Subgroup.card_le_of_le hAB
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hkey : (r.factorial / 2) * (r'.factorial / 2) ≤ (m - 2).factorial / 2 := by
    have h1 : (r.factorial / 2) * Nat.card A' * Nat.card B ≤
        ((m - 2).factorial / 2) * Nat.card B := by
      calc (r.factorial / 2) * Nat.card A' * Nat.card B = Nat.card A * Nat.card A' := by
            rw [hA]; ring
        _ = Nat.card (A ⊔ A' : Subgroup _) * Nat.card (A ⊓ A' : Subgroup _) := hsup.symm
        _ ≤ ((m - 2).factorial / 2) * Nat.card B := Nat.mul_le_mul hsupK hinfB
    have h2 := Nat.le_of_mul_le_mul_right h1 hBpos
    exact (Nat.mul_le_mul_left _ hA').trans h2
  have hlt := sq_card_alt_gt (m - 4) (by omega)
  rw [show m - 4 + 2 = m - 2 by omega] at hlt
  have hfr : (m - 4).factorial / 2 ≤ r.factorial / 2 :=
    Nat.div_le_div_right (Nat.factorial_le hr)
  have hfr' : (m - 4).factorial / 2 ≤ r'.factorial / 2 :=
    Nat.div_le_div_right (Nat.factorial_le hr')
  have := Nat.mul_le_mul hfr hfr'
  omega

end General

end CFSG.ComponentClassification.SolMax
