module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection13.lemma_13_1
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.HallSubgroups.Conjugacy
import Mathlib.Data.Finset.NatDivisors
import Mathlib.GroupTheory.Schreier
import CFSG.Mathlib.GroupTheory.Sylow

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-! # Corollary 13 2 from BG Section 13 -/

section Section13

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]
private theorem CFSG.section13_prime_mem_E_of_tau13
    {M E E₁₂ E₁ E₂ E₃ : Subgroup G} {p : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (hpτ13 : p ∈ section12Tau1Primes M ∪ section12Tau3Primes M) :
    p ∈ subgroupPrimeSet E := by
  exact section12_prime_mem_E_of_mem_tau13 hM hE hpτ13

omit [Finite G] [IsMinCE G] in
private theorem CFSG.section13_centralizes_of_commutator_eq_bot
    {A B P : Subgroup G} (hcomm : ⁅A, B⁆ = ⊥) (hPB : P ≤ B) :
    P ≤ Subgroup.centralizer (A : Set G) := by
  have hB_le_centA : B ≤ Subgroup.centralizer (A : Set G) := by
    have hA_le_centB :
        A ≤ Subgroup.centralizer (B : Set G) :=
      (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := A) (H₂ := B)).mp hcomm
    exact (Subgroup.le_centralizer_iff (H := A) (K := B)).mp hA_le_centB
  exact hPB.trans hB_le_centA

omit [IsMinCE G] in
public theorem CFSG.section13_le_centralizer_of_sylow_images
    {K X : Subgroup G}
    (hSylowCent : ∀ q : Nat.Primes, q ∈ subgroupPrimeSet X →
      ∀ S : Sylow q.val X,
        (S : Subgroup X).map X.subtype ≤ Subgroup.centralizer (K : Set G)) :
    X ≤ Subgroup.centralizer (K : Set G) := by
  classical
  let C : Subgroup X := (Subgroup.centralizer (K : Set G)).comap X.subtype
  have htop_le_C : (⊤ : Subgroup X) ≤ C := by
    rw [← Sylow.iSup_sylow_eq_top (G := X)]
    refine iSup_le ?_
    intro r
    refine iSup_le ?_
    intro hr
    have hrprime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
    let q : Nat.Primes := ⟨r, hrprime⟩
    let _ : Fact q.val.Prime := ⟨q.property⟩
    let S : Sylow q.val X := default
    change (S : Subgroup X) ≤ C
    intro y hyS
    change ((y : X) : G) ∈ Subgroup.centralizer (K : Set G)
    have hy_map : ((y : X) : G) ∈ ((S : Subgroup X).map X.subtype : Subgroup G) :=
      Subgroup.mem_map_of_mem X.subtype hyS
    exact hSylowCent q
      (by
        change q.val ∣ Nat.card X
        exact Nat.dvd_of_mem_primeFactors hr) S hy_map
  intro x hxX
  let xX : X := ⟨x, hxX⟩
  have hxC : xX ∈ C := htop_le_C (show xX ∈ (⊤ : Subgroup X) by simp)
  change ((xX : X) : G) ∈ Subgroup.centralizer (K : Set G) at hxC
  exact hxC

omit [IsMinCE G] in
public theorem CFSG.section13_le_centralizer_of_exists_sylow_images
    {K X : Subgroup G}
    (hSylowCent : ∀ q : Nat.Primes, q ∈ subgroupPrimeSet X →
      ∃ S : Sylow q.val X,
        (S : Subgroup X).map X.subtype ≤ Subgroup.centralizer (K : Set G)) :
    X ≤ Subgroup.centralizer (K : Set G) := by
  classical
  let C : Subgroup X := (Subgroup.centralizer (K : Set G)).comap X.subtype
  have hC_top : C = ⊤ := by
    apply CFSG.eq_top_of_exists_sylow_le C
    intro p hpX hpFact
    let q : Nat.Primes := ⟨p, hpFact.out⟩
    let _ : Fact q.val.Prime := ⟨q.property⟩
    have hqX : q ∈ subgroupPrimeSet X := by
      change q.val ∣ Nat.card X
      exact Nat.dvd_of_mem_primeFactors hpX
    obtain ⟨S, hScent⟩ := hSylowCent q hqX
    refine ⟨S, ?_⟩
    change (S : Subgroup X) ≤ C
    intro y hyS
    change ((y : X) : G) ∈ Subgroup.centralizer (K : Set G)
    have hy_map : ((y : X) : G) ∈ ((S : Subgroup X).map X.subtype : Subgroup G) :=
      Subgroup.mem_map_of_mem X.subtype hyS
    exact hScent hy_map
  intro x hxX
  let xX : X := ⟨x, hxX⟩
  have hxC : xX ∈ C := by
    rw [hC_top]
    simp
  change ((xX : X) : G) ∈ Subgroup.centralizer (K : Set G) at hxC
  exact hxC

omit [Finite G] [IsMinCE G] in
public theorem CFSG.section13_ambient_sylow_is_cyclic {p : Nat.Primes}
    {E : Subgroup G} (P : Sylow p.val E)
    (hPcyc : IsCyclic (P : Subgroup E)) :
    IsCyclic (section10AmbientSylowSubgroup E P) := by
  let e : (P : Subgroup E) ≃* section10AmbientSylowSubgroup E P :=
    Subgroup.equivMapOfInjective (f := E.subtype) (P : Subgroup E) E.subtype_injective
  exact e.isCyclic.mp hPcyc

public theorem CFSG.section13_prime_mem_tau13_of_cyclic_sylow_E
    {M E E₁₂ E₁ E₂ E₃ : Subgroup G} {p : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (P : Sylow p.val E) (hPne : (P : Subgroup E) ≠ ⊥)
    (hPcyc : IsCyclic (P : Subgroup E)) :
    p ∈ section12Tau1Primes M ∪ section12Tau3Primes M := by
  classical
  have hpE : p ∈ subgroupPrimeSet E :=
    section8_prime_mem_subgroupPrimeSet_of_nontrivial_pSubgroup
      (A := E) (B := (P : Subgroup E)) P.isPGroup hPne
  have hpτ :
      p ∈ section12Tau1Primes M ∪ section12Tau2Primes M ∪
        section12Tau3Primes M :=
    section12_prime_mem_tau_union_of_mem_E hM hE.1 hpE
  have hp_notτ2 : p ∉ section12Tau2Primes M := by
    intro hpτ2
    have hrank_ge : 2 ≤ primeRank p.val E :=
      section12_primeRank_E_ge_two_of_tau2 hM hE.1 hpτ2
    let _ : IsCyclic (P : Subgroup E) := hPcyc
    have hrank_le : primeRank p.val E ≤ 1 :=
      (CFSG.section10_primeRank_le_groupRank_sylow_pre (G := E) P).trans
        (groupRank_le_one_of_isCyclic (P : Subgroup E))
    omega
  rcases hpτ with hpτ12 | hpτ3
  · rcases hpτ12 with hpτ1 | hpτ2
    · exact Or.inl hpτ1
    · exact False.elim (hp_notτ2 hpτ2)
  · exact Or.inr hpτ3

omit [Finite G] [IsMinCE G] in
public theorem CFSG.section13_isPGroup_of_le_pSubgroup
    {A X : Subgroup G} {p : Nat.Primes}
    (hAp : IsPGroup p.val A) (hXA : X ≤ A) :
    IsPGroup p.val X := by
  have hXsub_p : IsPGroup p.val (X.subgroupOf A) :=
    hAp.to_subgroup (X.subgroupOf A)
  let e : X.subgroupOf A ≃* X := Subgroup.subgroupOfEquivOfLe hXA
  exact hXsub_p.of_equiv e

omit [Finite G] [IsMinCE G] in
public theorem CFSG.section13_ne_bot_of_prime_order
    {X : Subgroup G} {q : Nat.Primes} (hXcard : Nat.card X = q.val) :
    X ≠ ⊥ := by
  intro hXbot
  have hcard_one : Nat.card X = 1 := by
    rw [hXbot]
    simp
  have hq_one : q.val = 1 := by omega
  exact q.property.ne_one hq_one

omit [IsMinCE G] in
public theorem CFSG.section13_ambient_sylow_le_normalizer_of_le_cyclic
    {A X : Subgroup G} (hXA : X ≤ A) (hAcyc : IsCyclic A) :
    A ≤ Subgroup.normalizer (X : Set G) := by
  classical
  let _ : IsCyclic A := hAcyc
  have hXchar : (X.subgroupOf A).Characteristic :=
    section12_subgroup_characteristic_of_cyclic (X.subgroupOf A)
  let _ : (X.subgroupOf A).Characteristic := hXchar
  have hnormA_le_normXmap :
      Subgroup.normalizer (A : Set G) ≤
        Subgroup.normalizer ((X.subgroupOf A).map A.subtype : Set G) :=
    section8_normalizer_map_subtype_le_of_characteristic
      (H := A) (K := X.subgroupOf A)
  have hXmap : (X.subgroupOf A).map A.subtype = X :=
    Subgroup.map_subgroupOf_eq_of_le hXA
  simpa [hXmap] using Subgroup.le_normalizer.trans hnormA_le_normXmap

/-- Corollary 13.2(a): for `p ∈ τ₁(M) ∪ τ₃(M)` and nonidentity
`p`-subgroup `P ≤ M`, every `p`-subgroup of `M ∩ M*` centralizes
`M_σ ∩ M*` when `M* ∈ 𝓜(N_G(P))`. -/
public theorem CFSG.corollary_13_2_a
    {M E E₁₂ E₁ E₂ E₃ P Mstar : Subgroup G} {p : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (hpτ13 : p ∈ section12Tau1Primes M ∪ section12Tau3Primes M)
    (hPp : IsPGroup p.val P) (hPne : P ≠ ⊥) (hPM : P ≤ M)
      (hMstar : Mstar ∈ section9MaximalSubgroupsContaining
        (Subgroup.normalizer (P : Set G))) :
      ∀ X : Subgroup G, X ≤ M ⊓ Mstar → IsPGroup p.val X →
        X ≤ Subgroup.centralizer (section10Msigma M ⊓ Mstar : Set G) := by
    classical
    intro X hXinf hXp
    by_cases hcomm : ⁅section10Msigma M ⊓ Mstar, M ⊓ Mstar⁆ = ⊥
    · exact section13_centralizes_of_commutator_eq_bot hcomm hXinf
    · have hp_alt :
          p ∈ section10SigmaPrimes Mstar ∪ section12Tau2Primes Mstar :=
        lemma_12_2_a (G := G) (M := M) (Mstar := Mstar) (X := P) (p := p)
          hM hPp hPne hPM hMstar
      have hnotconj : section12NotConjugate Mstar M :=
        lemma_12_2_b (G := G) (M := M) (Mstar := Mstar) (X := P) (p := p)
          hM hPp hPne hPM hMstar (Or.inr hpτ13)
      have hP_Mstar : P ≤ Mstar :=
        Subgroup.le_normalizer.trans hMstar.2
      have hpτ2star_not : p ∉ section12Tau2Primes Mstar := by
        intro hpτ2star
        have hpE : p ∈ subgroupPrimeSet E :=
          section13_prime_mem_E_of_tau13 hM hE hpτ13
        have hpMstar : p ∈ subgroupPrimeSet Mstar :=
          section8_prime_mem_subgroupPrimeSet_of_nontrivial_pSubgroup
            (A := Mstar) (B := P.subgroupOf Mstar)
            (hBp := hPp.of_equiv
              (Subgroup.subgroupOfEquivOfLe (H := P) (K := Mstar) hP_Mstar).symm)
            (hB_ne_bot := by
              intro hbot
              exact hPne ((Subgroup.subgroupOf_eq_bot.mp hbot).eq_bot_of_le hP_Mstar))
        have hpτ1star : p ∉ section12Tau1Primes Mstar := by
          intro hpτ1star
          rcases hp_alt with hpσstar | hpτ2star'
          · rcases (by simpa [section12Tau1Primes] using hpτ1star) with
              ⟨hp_notσ, _hpD, _hrank⟩
            exact hp_notσ hpσstar
          · rcases (by simpa [section12Tau1Primes] using hpτ1star) with
              ⟨_hp_notσ, _hpD, hrank1⟩
            rcases (by simpa [section12Tau2Primes] using hpτ2star') with
              ⟨_hp_notσ', hrank2⟩
            omega
        exact CFSG.lemma_13_1_b_core (G := G) hM hE hMstar.1 hpE hpMstar hpτ1star hcomm
          hnotconj hpτ2star
      have hpσstar : p ∈ section10SigmaPrimes Mstar := by
        rcases hp_alt with hpσstar | hpτ2star
        · exact hpσstar
        · exact False.elim (hpτ2star_not hpτ2star)
      have hpE : p ∈ subgroupPrimeSet E :=
        section13_prime_mem_E_of_tau13 hM hE hpτ13
      have hpMstar : p ∈ subgroupPrimeSet Mstar := hpσstar.1
      have hpτ1star : p ∉ section12Tau1Primes Mstar := by
        intro hpτ1star
        rcases (by simpa [section12Tau1Primes] using hpτ1star) with
          ⟨hp_notσ, _hpD, _hrank⟩
        exact hp_notσ hpσstar
      exact lemma_13_1_a (G := G) hM hE hMstar.1 hpE hpMstar hpτ1star hcomm hnotconj
        X hXinf hXp

/-- Corollary 13.2(b): every `τ₁(M*)'`-subgroup of `E ∩ M*` centralizes
`M_σ ∩ M*` under the hypotheses of Corollary 13.2. -/
public theorem CFSG.corollary_13_2_b
    {M E E₁₂ E₁ E₂ E₃ P Mstar : Subgroup G} {p : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (hpτ13 : p ∈ section12Tau1Primes M ∪ section12Tau3Primes M)
    (hPp : IsPGroup p.val P) (hPne : P ≠ ⊥) (hPM : P ≤ M)
    (hMstar : Mstar ∈ section9MaximalSubgroupsContaining
      (Subgroup.normalizer (P : Set G))) :
    ∀ X : Subgroup G, X ≤ E ⊓ Mstar →
      IsPiSubgroup (section12Tau1Primes Mstar)ᶜ X →
        X ≤ Subgroup.centralizer (section10Msigma M ⊓ Mstar : Set G) := by
  classical
  intro X hXinf hXπc
  have hE_le_M : E ≤ M := hE.1.2.1
  have hX_le_E : X ≤ E := hXinf.trans inf_le_left
  have hX_le_Mstar : X ≤ Mstar := hXinf.trans inf_le_right
  have hX_le_M : X ≤ M := hX_le_E.trans hE_le_M
  have hX_le_Minf : X ≤ M ⊓ Mstar := le_inf hX_le_M hX_le_Mstar
  by_cases hcomm_eq : ⁅section10Msigma M ⊓ Mstar, M ⊓ Mstar⁆ = ⊥
  · exact section13_centralizes_of_commutator_eq_bot hcomm_eq hX_le_Minf
  · have hcomm : ⁅section10Msigma M ⊓ Mstar, M ⊓ Mstar⁆ ≠ ⊥ := hcomm_eq
    have hnotconj : section12NotConjugate Mstar M :=
      lemma_12_2_b (G := G) (M := M) (Mstar := Mstar) (X := P) (p := p)
        hM hPp hPne hPM hMstar (Or.inr hpτ13)
    refine
      section13_le_centralizer_of_sylow_images
        (G := G) (K := section10Msigma M ⊓ Mstar) (X := X) ?_
    intro q hqX S
    let Q : Subgroup G := (S : Subgroup X).map X.subtype
    have hQ_le_X : Q ≤ X := by
      intro x hx
      rcases Subgroup.mem_map.mp hx with ⟨s, _hs, rfl⟩
      exact s.property
    have hQ_le_inf : Q ≤ M ⊓ Mstar :=
      hQ_le_X.trans hX_le_Minf
    have hQp : IsPGroup q.val Q := by
      simpa [Q] using
        IsPGroup.map (p := q.val) (H := (S : Subgroup X)) S.isPGroup X.subtype
    have hqE : q ∈ subgroupPrimeSet E :=
      section8_subgroupPrimeSet_mono hX_le_E hqX
    have hqMstar : q ∈ subgroupPrimeSet Mstar :=
      section8_subgroupPrimeSet_mono hX_le_Mstar hqX
    have hqτ1star : q ∉ section12Tau1Primes Mstar := by
      simpa using hXπc q hqX
    exact
      lemma_13_1_a (G := G) hM hE hMstar.1 hqE hqMstar hqτ1star
        hcomm hnotconj Q hQ_le_inf hQp

/-- Corollary 13.2(c): if `[M_σ ∩ M*, M ∩ M*] ≠ 1`, then
`p ∈ σ(M*)`, and if also `p ∈ τ₁(M)`, then `p ∈ β(M*)`. -/
public theorem CFSG.corollary_13_2_c
    {M E E₁₂ E₁ E₂ E₃ P Mstar : Subgroup G} {p : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (hpτ13 : p ∈ section12Tau1Primes M ∪ section12Tau3Primes M)
    (hPp : IsPGroup p.val P) (hPne : P ≠ ⊥) (hPM : P ≤ M)
    (hMstar : Mstar ∈ section9MaximalSubgroupsContaining
      (Subgroup.normalizer (P : Set G)))
    (hcomm : ⁅section10Msigma M ⊓ Mstar, M ⊓ Mstar⁆ ≠ ⊥) :
    p ∈ section10SigmaPrimes Mstar ∧
      (p ∈ section12Tau1Primes M → p ∈ section10BetaPrimes Mstar) := by
  classical
  have hp_alt :
      p ∈ section10SigmaPrimes Mstar ∪ section12Tau2Primes Mstar :=
    lemma_12_2_a (G := G) (M := M) (Mstar := Mstar) (X := P) (p := p)
      hM hPp hPne hPM hMstar
  have hnotconj : section12NotConjugate Mstar M :=
    lemma_12_2_b (G := G) (M := M) (Mstar := Mstar) (X := P) (p := p)
      hM hPp hPne hPM hMstar (Or.inr hpτ13)
  have hP_Mstar : P ≤ Mstar :=
    Subgroup.le_normalizer.trans hMstar.2
  have hpMstar : p ∈ subgroupPrimeSet Mstar :=
    section8_prime_mem_subgroupPrimeSet_of_nontrivial_pSubgroup
      (A := Mstar) (B := P.subgroupOf Mstar)
      (hBp := hPp.of_equiv
        (Subgroup.subgroupOfEquivOfLe (H := P) (K := Mstar) hP_Mstar).symm)
      (hB_ne_bot := by
        intro hbot
        exact hPne ((Subgroup.subgroupOf_eq_bot.mp hbot).eq_bot_of_le hP_Mstar))
  have hpE : p ∈ subgroupPrimeSet E :=
    section13_prime_mem_E_of_tau13 hM hE hpτ13
  have hpτ2star_not : p ∉ section12Tau2Primes Mstar := by
    intro hpτ2star
    have hpτ1star : p ∉ section12Tau1Primes Mstar := by
      intro hpτ1star
      rcases hp_alt with hpσstar | hpτ2star'
      · rcases (by simpa [section12Tau1Primes] using hpτ1star) with
          ⟨hp_notσ, _hpD, _hrank⟩
        exact hp_notσ hpσstar
      · rcases (by simpa [section12Tau1Primes] using hpτ1star) with
          ⟨_hp_notσ, _hpD, hrank1⟩
        rcases (by simpa [section12Tau2Primes] using hpτ2star') with
          ⟨_hp_notσ', hrank2⟩
        omega
    exact CFSG.lemma_13_1_b_core (G := G) hM hE hMstar.1 hpE hpMstar hpτ1star hcomm
      hnotconj hpτ2star
  have hpσstar : p ∈ section10SigmaPrimes Mstar := by
    rcases hp_alt with hpσstar | hpτ2star
    · exact hpσstar
    · exact False.elim (hpτ2star_not hpτ2star)
  refine ⟨hpσstar, ?_⟩
  intro hpτ1
  have hpτ1star : p ∉ section12Tau1Primes Mstar := by
    intro hpτ1star
    rcases (by simpa [section12Tau1Primes] using hpτ1star) with
      ⟨hp_notσ, _hpD, _hrank⟩
    exact hp_notσ hpσstar
  have hpβG : p ∈ section12BetaPrimesOfGroup G :=
    lemma_13_1_c (G := G) hM hE hMstar.1 hpE hpMstar hpτ1star hcomm hnotconj hpτ1
  exact section10_betaPrimes_of_idealPrime_of_sigma (G := G) hMstar.1
    (by simpa [section12BetaPrimesOfGroup] using hpβG) hpσstar

end Section13
