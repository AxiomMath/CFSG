module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.SE.Section7

namespace CFSG
end CFSG
open CFSG

/-!
# Lemma 7.3: invariant Sylow subgroups and swapping involutions

This module proves the full normalizing-swap assertion used in Proposition 7.4,
following the two branches of the source proof.
-/

noncomputable section

namespace CFSG.BenderSuzuki

open PFAppendixIII PFchapter1section1

universe u

/-- Conjugating a source triple stabilizer along a triple transport gives the
original Section 7 triple stabilizer. -/
public theorem lemma73_tripleStabilizer_conjBy_eq_E
    {X : Type u} [Group X] [Finite X] {M : Subgroup X}
    {z s g : X} {gamma delta beta : conjugateCosetSpace M}
    (hgamma : g • gamma =
      (QuotientGroup.mk 1 : conjugateCosetSpace M))
    (hdelta : g • delta = beta)
    (hsz : rightConjugateElem s g⁻¹ = z) :
    (((MulAction.stabilizer X gamma ⊓ MulAction.stabilizer X delta) ⊓
        MulAction.stabilizer X (s • delta)).conjBy g) =
      theorem4bSection7E M z beta := by
  have hgsdelta : g • (s • delta) = z • beta := by
    have hconj : g * s * g⁻¹ = z := by
      simpa [rightConjugateElem] using hsz
    calc
      g • (s • delta) = (g * s) • delta := by rw [mul_smul]
      _ = ((g * s * g⁻¹) * g) • delta := by simp
      _ = z • (g • delta) := by rw [hconj, mul_smul]
      _ = z • beta := by rw [hdelta]
  rw [theorem4bSection7E, theorem4bSection7D, Subgroup.conjBy]
  rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective]
  rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective]
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  rw [hgamma, hdelta, hgsdelta, MulAction.stabilizer_quotient]

/-- Full source-shaped Lemma 7.3, assembled in the disposable probe. -/
public theorem IsStronglyEmbedded.theorem4b_lemma73_exists_swap_normalizing
    {X : Type u} [Group X] [Finite X] {M : Subgroup X}
    (hM : IsStronglyEmbedded M)
    (hT2 : Theorem4bProposition63Theorem2 M (involutionsSet X))
    (d : Theorem4bSixD M)
    {beta : conjugateCosetSpace M}
    (hbetaK : beta ∈ d.data.kFixedPoints)
    (hbetaNe : beta ≠ (QuotientGroup.mk 1 : conjugateCosetSpace M))
    {P : Subgroup X}
    (hPsyl : theorem4bIsSylowSubgroupOf d.data.p P
      (theorem4bSection7E M d.data.z beta))
    (hzP : d.data.z ∈ Subgroup.normalizer (P : Set X)) :
    ∃ t : X,
      IsInvolution t ∧
      t ∈ Subgroup.normalizer (P : Set X) ∧
      t • (QuotientGroup.mk 1 : conjugateCosetSpace M) = beta ∧
      t • beta = (QuotientGroup.mk 1 : conjugateCosetSpace M) := by
  let alpha : conjugateCosetSpace M := QuotientGroup.mk 1
  let D : Subgroup X := theorem4bSection7D M beta
  let E : Subgroup X := theorem4bSection7E M d.data.z beta
  by_cases hEasy : ∃ Q : Subgroup X,
      theorem4bIsSylowSubgroupOf d.data.p Q D ∧
      d.data.z ∈ Subgroup.normalizer (Q : Set X)
  · rcases hEasy with ⟨Q, hQsylD, hzQ⟩
    have hQD : Q ≤ D := theorem4bIsSylowSubgroupOf_le_section7 hQsylD
    have hQD' : Q ≤ M ⊓ MulAction.stabilizer X beta := by
      simpa [D, theorem4bSection7D] using hQD
    have hQE : Q ≤ E := by
      simpa [E, theorem4bSection7E, theorem4bSection7D] using
        (theorem4b_le_triple_stabilizer_of_le_two_point_stabilizer hzQ hQD')
    have hED : E ≤ D := by
      change theorem4bSection7E M d.data.z beta ≤
        theorem4bSection7D M beta
      exact inf_le_left
    have hQsylE : theorem4bIsSylowSubgroupOf d.data.p Q E := by
      simpa [E] using
        (theorem4bIsSylowSubgroupOf_of_between d.data.hp hQsylD hQE hED)
    obtain ⟨t, ht, htNorm, htAlpha, htBeta⟩ :=
      hM.theorem4b_lemma73_exists_swap_normalizing_twoPoint_sylow
        d hbetaNe hQsylD
    have hEalpha : E ≤ MulAction.stabilizer X alpha := by
      have hDM : D ≤ M := by
        change theorem4bSection7D M beta ≤ M
        exact inf_le_left
      simpa [alpha, MulAction.stabilizer_quotient] using hED.trans hDM
    have hEbeta : E ≤ MulAction.stabilizer X beta := by
      have hDbeta : D ≤ MulAction.stabilizer X beta := by
        change theorem4bSection7D M beta ≤ MulAction.stabilizer X beta
        exact inf_le_right
      exact hED.trans hDbeta
    exact lemma73_transport_swap_between_sylows
      d.data.hp hPsyl hQsylE hEalpha hEbeta ht htNorm htAlpha htBeta
  · have htwo : MulAction.IsMultiplyPretransitive X
        (conjugateCosetSpace M) 2 := by
      by_contra hnot2
      apply hEasy
      exact (d.lemma62 hM hbetaK hbetaNe).2
        (d.card_eq_primeShare_of_not_twoTransitive hM hT2 hnot2)
    have hzbNe : d.data.z • beta ≠ beta := by
      intro hfix
      obtain ⟨gamma, hgamma, huniq⟩ :=
        hM.involution_fixed_coset_unique d.data.hz
      have hbaseFix : d.data.z • alpha = alpha := by
        dsimp [alpha]
        have hzStab : d.data.z ∈ MulAction.stabilizer X
            (QuotientGroup.mk 1 : conjugateCosetSpace M) := by
          rw [MulAction.stabilizer_quotient]
          exact d.data.hzM
        exact MulAction.mem_stabilizer_iff.mp hzStab
      have hba : beta = alpha := (huniq beta hfix).trans
        (huniq alpha hbaseFix).symm
      exact hbetaNe hba
    obtain ⟨a, ha0, hab⟩ :=
      (MulAction.is_two_pretransitive_iff.mp htwo)
        hbetaNe.symm hzbNe.symm
    have hDconj : D.conjBy a = theorem4bSection7F d.data.z beta := by
      simpa [D, theorem4bSection7D, theorem4bSection7F] using
        lemma73_D_conjBy_eq_F ha0 hab
    have hcardDF : Nat.card D =
        Nat.card (theorem4bSection7F d.data.z beta) := by
      calc
        Nat.card D = Nat.card (D.conjBy a) :=
          (Subgroup.card_map_of_injective (MulAut.conj a).injective).symm
        _ = Nat.card (theorem4bSection7F d.data.z beta) := by rw [hDconj]
    have hPnotF : ¬ theorem4bIsSylowSubgroupOf d.data.p P
        (theorem4bSection7F d.data.z beta) := by
      intro hPF
      have hPE : P ≤ E := theorem4bIsSylowSubgroupOf_le_section7 hPsyl
      have hED : E ≤ D := by
        change theorem4bSection7E M d.data.z beta ≤
          theorem4bSection7D M beta
        exact inf_le_left
      have hPD := theorem4bIsSylowSubgroupOf_of_card_eq_section7
        (D := D) (F := theorem4bSection7F d.data.z beta)
        d.data.hp hPF (hPE.trans hED) hcardDF
      apply hEasy
      exact ⟨P, by simpa [D] using hPD, hzP⟩
    have hNnot : ¬ Subgroup.normalizer (P : Set X) ≤ M :=
      lemma73_normalizer_not_le_of_not_sylow_F d.data.hp hPsyl hPnotF
    obtain ⟨s, u, hs, hsNotM, hsNorm, hu, huNorm, hzu⟩ :=
      lemma73_normalizer_outside_involution hM d.data.hzM d.data.hz
        hzP hNnot
    have hzAlpha : d.data.z • alpha = alpha := by
      dsimp [alpha]
      exact MulAction.mem_stabilizer_iff.mp (by
        rw [MulAction.stabilizer_quotient M]
        exact d.data.hzM)
    let gamma : conjugateCosetSpace M := u • alpha
    have hsGamma : s • gamma = gamma := by
      calc
        s • gamma = rightConjugateElem d.data.z u • (u • alpha) := by
          rw [hzu]
        _ = ((u⁻¹ * d.data.z * u) * u) • alpha := by
          simp [rightConjugateElem, mul_smul]
        _ = (u⁻¹ * d.data.z) • alpha := by
          congr 1
          have huu : u * u = 1 := by
            simpa [pow_two] using hu.sq_eq_one
          calc
            (u⁻¹ * d.data.z * u) * u =
                u⁻¹ * d.data.z * (u * u) := by group
            _ = u⁻¹ * d.data.z := by rw [huu]; simp
        _ = u⁻¹ • (d.data.z • alpha) := by rw [mul_smul]
        _ = u⁻¹ • alpha := by rw [hzAlpha]
        _ = u • alpha := by rw [hu.inv_eq_self]
        _ = gamma := rfl
    have hgammaNe : gamma ≠ alpha := by
      intro hgamma
      have huFix : u •
          (QuotientGroup.mk 1 : conjugateCosetSpace M) =
          QuotientGroup.mk 1 := by
        simpa [gamma, alpha] using hgamma
      have huM : u ∈ M := by
        rw [← MulAction.stabilizer_quotient M]
        exact MulAction.mem_stabilizer_iff.mpr huFix
      apply hsNotM
      rw [← hzu]
      exact M.mul_mem (M.mul_mem (M.inv_mem huM) d.data.hzM) huM
    have huu : u * u = 1 := by
      simpa [pow_two] using hu.sq_eq_one
    have huGamma : u • gamma = alpha := by
      change u • (u • alpha) = alpha
      rw [← mul_smul, huu, one_smul]
    have hPE : P ≤ E := theorem4bIsSylowSubgroupOf_le_section7 hPsyl
    have hED : E ≤ D := by
      change theorem4bSection7E M d.data.z beta ≤
        theorem4bSection7D M beta
      exact inf_le_left
    have hDM : D ≤ M := by
      change theorem4bSection7D M beta ≤ M
      exact inf_le_left
    have hPalpha : P ≤ MulAction.stabilizer X alpha := by
      change P ≤ MulAction.stabilizer X
        (QuotientGroup.mk 1 : conjugateCosetSpace M)
      rw [MulAction.stabilizer_quotient M]
      exact (hPE.trans hED).trans hDM
    have hPgamma : P ≤ MulAction.stabilizer X gamma := by
      simpa [gamma] using
        theorem4b_le_stabilizer_smul_of_le_stabilizer_of_mem_normalizer
          huNorm hPalpha
    have hPsAlpha : P ≤ MulAction.stabilizer X (s • alpha) :=
      theorem4b_le_stabilizer_smul_of_le_stabilizer_of_mem_normalizer
        hsNorm hPalpha
    let T : Subgroup X :=
      (MulAction.stabilizer X gamma ⊓ MulAction.stabilizer X alpha) ⊓
        MulAction.stabilizer X (s • alpha)
    have hPT : P ≤ T := le_inf (le_inf hPgamma hPalpha) hPsAlpha
    obtain ⟨g, hgGamma, hgAlpha, hsg⟩ :=
      lemma73_triple_transport hM htwo d.data.hzM d.data.hz hs
        hsGamma hgammaNe hbetaNe
    have hTE : T.conjBy g = E := by
      simpa [T, E] using
        lemma73_tripleStabilizer_conjBy_eq_E hgGamma hgAlpha hsg
    let Q : Subgroup X := P.conjBy g
    have hQE : Q ≤ E := by
      rw [← hTE]
      exact Subgroup.map_mono hPT
    have hQcard : Nat.card Q = Nat.card P := by
      simpa [Q, Subgroup.conjBy] using
        (Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective)
    have hQsylE : theorem4bIsSylowSubgroupOf d.data.p Q E :=
      theorem4bIsSylowSubgroupOf_of_subgroup_card_eq_section7
        d.data.hp (by simpa [E] using hPsyl) hQE hQcard
    let t : X := rightConjugateElem u g⁻¹
    have ht : IsInvolution t := isInvolution_rightConjugateElem hu
    have hconjNorm : (Subgroup.zpowers u).conjBy g ≤
        Subgroup.normalizer (Q : Set X) := by
      simpa [Q] using
        section11_conjBy_le_normalizer_conjBy_of_le_normalizer
          (Subgroup.zpowers_le.mpr huNorm) g
    have htMemConj : t ∈ (Subgroup.zpowers u).conjBy g := by
      rw [Subgroup.conjBy, Subgroup.mem_map]
      refine ⟨u, Subgroup.mem_zpowers u, ?_⟩
      simp [t, rightConjugateElem]
    have htNorm : t ∈ Subgroup.normalizer (Q : Set X) :=
      hconjNorm htMemConj
    have hgInvAlpha : g⁻¹ • alpha = gamma := by
      calc
        g⁻¹ • alpha = g⁻¹ • (g • gamma) := by rw [hgGamma]
        _ = gamma := inv_smul_smul g gamma
    have hgInvBeta : g⁻¹ • beta = alpha := by
      calc
        g⁻¹ • beta = g⁻¹ • (g • alpha) := by rw [hgAlpha]
        _ = alpha := inv_smul_smul g alpha
    have htAlpha : t • alpha = beta := by
      calc
        t • alpha = g • (u • (g⁻¹ • alpha)) := by
          simp [t, rightConjugateElem, mul_smul]
        _ = g • (u • gamma) := by rw [hgInvAlpha]
        _ = g • alpha := by rw [huGamma]
        _ = beta := hgAlpha
    have htBeta : t • beta = alpha := by
      calc
        t • beta = g • (u • (g⁻¹ • beta)) := by
          simp [t, rightConjugateElem, mul_smul]
        _ = g • (u • alpha) := by rw [hgInvBeta]
        _ = g • gamma := rfl
        _ = alpha := hgGamma
    have hEalpha : E ≤ MulAction.stabilizer X alpha := by
      change E ≤ MulAction.stabilizer X
        (QuotientGroup.mk 1 : conjugateCosetSpace M)
      rw [MulAction.stabilizer_quotient M]
      exact hED.trans hDM
    have hEbeta : E ≤ MulAction.stabilizer X beta := by
      have hDbeta : D ≤ MulAction.stabilizer X beta := by
        change theorem4bSection7D M beta ≤ MulAction.stabilizer X beta
        exact inf_le_right
      exact hED.trans hDbeta
    exact lemma73_transport_swap_between_sylows
      d.data.hp hPsyl hQsylE hEalpha hEbeta ht htNorm htAlpha htBeta

end CFSG.BenderSuzuki
