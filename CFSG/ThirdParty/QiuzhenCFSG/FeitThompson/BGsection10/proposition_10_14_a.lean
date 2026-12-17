module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection10.lemma_10_13_c
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection5.theorem_5_3
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Projectivization.Cardinality

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-!
# Statements from BG Section 10

This file records a statement-only scaffold for Section 10 of
`Local Analysis for the Odd Order Theorem`.

The local PDF extraction mangles the Greek letters used in the book. This
module imports the shared Section 10 notation from `FeitThompson.BGsection10.Defs`.
-/

section Section10

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]



/-- If `p ∉ β(M)` has rank two, then the normalizer in `M` of any
Sylow subgroup of `M'` has `p`-rank at least two. This is the
Frattini-normalizer rank bridge used in Lemma 13.1. -/
public theorem CFSG.section10_primeRank_normalizer_of_derived_sylow_ge_of_not_beta_primeRank
    {M : Subgroup G} {p q : Nat.Primes}
    (hM : M ∈ section9MaximalSubgroups G)
    (hpβ : p ∉ section10BetaPrimes M)
    (X : Sylow q.val (ambientDerivedSubgroup M))
    (hprank : primeRank p.val M = 2) :
    2 ≤ primeRank p.val
      (subgroupNormalizerIn M
        (section10AmbientSylowSubgroup (ambientDerivedSubgroup M) X : Set G)) := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  let Dg : Subgroup G := ambientDerivedSubgroup M
  let XG : Subgroup G := section10AmbientSylowSubgroup Dg X
  let U : Subgroup G := subgroupNormalizerIn M (XG : Set G)
  let Usub : Subgroup M := U.subgroupOf M
  have hU_le_M : U ≤ M := by
    simpa [U, XG] using section10_subgroupNormalizerIn_le M (XG : Set G)
  have hKU :
      section10MbetaSubgroup M ⊔ Usub = ⊤ := by
    simpa [Usub, U, XG, Dg] using
      section10_mbeta_sup_ambient_normalizer_of_derived_sylow
        (G := G) hM X
  have hUsub_not_index : ¬ p.val ∣ Usub.index :=
    BenderSuzuki.External.hkt_prime_not_dvd_index_of_sup_hall
      (G := M) (π := section10BetaPrimes M)
      ((lemma_10_8_a (G := G) hM).2) hpβ hKU
  let S : Sylow p.val Usub := Classical.choice (Sylow.nonempty (p := p.val) (G := Usub))
  let SMsub : Subgroup M := (S : Subgroup Usub).map Usub.subtype
  have hSMsub_p : IsPGroup p.val SMsub := by
    simpa [SMsub] using
      IsPGroup.map (p := p.val) (H := (S : Subgroup Usub)) S.isPGroup Usub.subtype
  have hSMsub_not_index : ¬ p.val ∣ SMsub.index := by
    have hidx :
        SMsub.index = (S : Subgroup Usub).index * Usub.index := by
      simpa [SMsub] using
        (Subgroup.index_map_subtype (H := Usub) (K := (S : Subgroup Usub)))
    rw [hidx]
    exact Nat.Prime.not_dvd_mul p.property S.not_dvd_index hUsub_not_index
  let SM : Sylow p.val M := hSMsub_p.toSylow hSMsub_not_index
  have hSM_eq : (SM : Subgroup M) = SMsub := by
    simp [SM, SMsub, IsPGroup.toSylow_coe]
  have hM_rank : 2 ≤ groupRank (SM : Subgroup M) := by
    have htwo : 2 ≤ primeRank p.val M := by omega
    exact htwo.trans (CFSG.section10_primeRank_le_groupRank_sylow_pre (G := M) SM)
  have hSMsub_rank : 2 ≤ groupRank SMsub := by
    rw [← hSM_eq]
    exact hM_rank
  have hS_rank : 2 ≤ groupRank (S : Subgroup Usub) := by
    let eS : (S : Subgroup Usub) ≃* SMsub :=
      Subgroup.equivMapOfInjective
        (f := Usub.subtype) (S : Subgroup Usub) Usub.subtype_injective
    exact hSMsub_rank.trans
      (CFSG.groupRank_le_of_equiv (R := (S : Subgroup Usub)) (S := SMsub) eS)
  have hUsub_rank : 2 ≤ primeRank p.val Usub :=
    hS_rank.trans <|
      (CFSG.groupRank_le_primeRank_of_isPGroup
        (R := (S : Subgroup Usub)) (p := p.val) S.isPGroup).trans
        (CFSG.primeRank_le_of_subgroup (R := Usub) (S : Subgroup Usub) p.val)
  let eU : Usub ≃* U :=
    Subgroup.subgroupOfEquivOfLe (H := U) (K := M) hU_le_M
  exact hUsub_rank.trans
    (CFSG.primeRank_le_of_equiv (R := U) (S := Usub) p.val eU.symm)

omit [Finite G] [IsMinCE G] in
private theorem CFSG.section10_isElementaryAbelian_of_le
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    [IsElementaryAbelian p K] (hHK : H ≤ K) :
    IsElementaryAbelian p H := by
  refine
    { toIsMulCommutative := by
        exact
          { is_comm := ⟨fun x y =>
              Subtype.ext <|
                setLike_mul_comm (s := K)
                  (hHK x.2) (hHK y.2)⟩ }
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  let xK : K := ⟨(x : G), hHK x.2⟩
  have hxpow : xK ^ p = 1 := by
    exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p K) xK
  simpa [xK] using congrArg Subtype.val hxpow

omit [IsMinCE G] in
public theorem CFSG.section10_exists_elementaryAbelian_rank_two_subgroup_of_pgroup_rank_two
    {p : ℕ} [Fact p.Prime] {R : Subgroup G}
    (hRp : IsPGroup p R) (hRrank : 2 ≤ groupRank R) :
    ∃ A : Subgroup G, A ≤ R ∧ A ∈ elementaryAbelianSubgroupsOfRank p 2 G := by
  classical
  obtain ⟨_q, A₀, _hA₀q, hA₀comm, hA₀gen⟩ :=
    CFSG.section9_c92_exists_pSubgroup_two_le_generatorRank_of_two_le_groupRank (R := R) hRrank
  have hA₀p : IsPGroup p A₀ := hRp.to_subgroup A₀
  let Ωsub : Subgroup A₀ := omega₁ (G := A₀) (p := p)
  have : Fact (IsPGroup p A₀) := ⟨hA₀p⟩
  have hΩelem : IsElementaryAbelian p Ωsub := by
    let : IsMulCommutative A₀ := hA₀comm
    simpa [Ωsub] using IsElementaryAbelian.omega₁_of_isMulCommutative (p := p) A₀
  have hΩcard :
      Nat.card Ωsub = Nat.card (A₀ ⧸ frattini A₀) := by
    let : IsMulCommutative A₀ := hA₀comm
    simpa [Ωsub] using
      CFSG.omega₁_card_eq_card_quotient_frattini_of_commutative_local (p := p) A₀
  have hquot_rank : 2 ≤ generatorRank (A₀ ⧸ frattini A₀) :=
    hA₀gen.trans (generatorRank_le_generatorRank_quotient_frattini (p := p) A₀)
  have hpow_le_quot : p ^ 2 ≤ Nat.card (A₀ ⧸ frattini A₀) := by
    let : IsElementaryAbelian p (A₀ ⧸ frattini A₀) :=
      isElementaryAbelian_quotient_frattini (R := A₀) (p := p)
    calc
      p ^ 2 ≤ p ^ generatorRank (A₀ ⧸ frattini A₀) := by
        exact Nat.pow_le_pow_right (Nat.Prime.pos (Fact.out : Nat.Prime p)) hquot_rank
      _ ≤ Nat.card (A₀ ⧸ frattini A₀) := by
        exact CFSG.elementaryAbelian_card_ge_pow_generatorRank_local
          (p := p) (A₀ ⧸ frattini A₀)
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
      simpa [Ωsub] using (omega₁_characteristic (G := A₀) (p := p))
    infer_instance
  obtain ⟨C, _hCnorm, hCΩ, hCcard⟩ :=
    lemma_1_22 (G := A₀) p Ωsub inferInstance k hk 2 hk2
  have hCelem : IsElementaryAbelian p C := by
    let : IsElementaryAbelian p Ωsub := hΩelem
    exact section10_isElementaryAbelian_of_le (p := p) hCΩ
  let f : A₀ →* G := R.subtype.comp A₀.subtype
  let B : Subgroup G := C.map f
  have hf_inj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext <| Subtype.ext <| by
      simpa [f] using hxy
  have hB_le_R : B ≤ R := by
    intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨c, _hc, rfl⟩
    exact ((c : A₀) : R).2
  have hBcard : Nat.card B = p ^ 2 := by
    simpa [B, f, hCcard] using
      Subgroup.card_map_of_injective (K := C) (f := f) hf_inj
  have hBelem : IsElementaryAbelian p B := by
    let : IsElementaryAbelian p C := hCelem
    simpa [B, f] using
      CFSG.section10_isElementaryAbelian_map_early (G := A₀) (p := p) (A := C) f
  exact ⟨B, hB_le_R, ⟨hBcard, hBelem⟩⟩

public theorem CFSG.section10_proposition_10_14_a_sylow
    {p : Nat.Primes} (hpβG : section10IdealPrime p G) (P : Sylow p.val G) :
    section10RankTwoMaximalElementaryAbelianSubgroups p P = ∅ := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  rcases hpβG with ⟨hprankG, hnotNarrow⟩
  have hprimeRank_le : 3 ≤ primeRank p.val G := Nat.succ_le_of_lt hprankG
  obtain ⟨A, hAp, hAcomm, hAgen⟩ :=
    CFSG.section9_c93_exists_pSubgroup_three_le_generatorRank_of_three_le_primeRank
      (R := G) hprimeRank_le
  have hpG : p.val ∣ Nat.card G :=
    CFSG.section9_prime_dvd_card_of_pSubgroup_two_le_generatorRank
      (p := p.val) hAp (le_trans (by decide : 2 ≤ 3) hAgen)
  have hpodd : p.val ≠ 2 := Odd.ne_two_of_dvd_nat IsMinCE.odd_order hpG
  have hPrank : 3 ≤ groupRank (P : Subgroup G) := by
    exact hprimeRank_le.trans (CFSG.section10_primeRank_le_groupRank_sylow_pre (G := G) P)
  ext X
  constructor
  · intro hX
    have hNarrowP : IsNarrowPGroup p.val P := by
      exact
        (theorem_5_3 (p := p.val) hpodd (R := P) P.isPGroup hPrank).2
          ⟨X, hX.1, hX.2⟩
    exact (hnotNarrow P) hNarrowP
  · intro hX
    exact False.elim hX

public theorem CFSG.section10_proposition_10_14_a_ambient
    {p : Nat.Primes} (hpβG : section10IdealPrime p G) :
    section10RankTwoMaximalElementaryAbelianSubgroups p G = ∅ := by
  classical
  ext A
  constructor
  · intro hA
    rcases hA with ⟨hArankTwo, hAmax⟩
    have hArankTwo' : A ∈ elementaryAbelianSubgroupsOfRank p.val 2 G := hArankTwo
    rcases hArankTwo with ⟨_hAcard, hAelem⟩
    have : IsElementaryAbelian p.val A := hAelem
    have hAp : IsPGroup p.val A := IsElementaryAbelian.isPGroup p.val A
    obtain ⟨S, hAS⟩ := IsPGroup.exists_le_sylow (G := G) (p := p.val) hAp
    have hASylow :
        A.subgroupOf (S : Subgroup G) ∈ section10RankTwoMaximalElementaryAbelianSubgroups p S :=
      CFSG.section10_rankTwoMaximal_subgroupOf_of_le_pre (G := G) hAS hArankTwo' hAmax
    have hEmpty : section10RankTwoMaximalElementaryAbelianSubgroups p S = ∅ :=
      section10_proposition_10_14_a_sylow (G := G) hpβG S
    simp [hEmpty] at hASylow
  · intro hA
    exact False.elim hA


end Section10

/-!
# Proposition 10.14(a) from BG Section 10

This file contains Proposition 10.14(a) from BG Section 10.
-/

section Section10

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]

/-- Proposition 10.14(a). -/
public theorem CFSG.proposition_10_14_a
    {p : Nat.Primes} (hpβG : section10IdealPrime p G) (P : Sylow p.val G) :
    section10RankTwoMaximalElementaryAbelianSubgroups p P = ∅ ∧
      section10RankTwoMaximalElementaryAbelianSubgroups p G = ∅ := by
  exact ⟨section10_proposition_10_14_a_sylow (G := G) hpβG P,
    section10_proposition_10_14_a_ambient (G := G) hpβG⟩

end Section10
