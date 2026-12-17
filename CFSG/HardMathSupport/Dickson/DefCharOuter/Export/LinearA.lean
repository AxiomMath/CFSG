module

public import CFSG.HardMathSupport.Dickson.DefCharOuter.Export.LinearModel
public import CFSG.HardMathSupport.Lang.UnitaryAutomorphisms.OuterFixedPSLDescent
public import CFSG.GH74.GLS.Stage2.Bender.Thm1.P67LnAut
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.Export

open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag

theorem exists_conj_fieldAut_of_outer {n p f : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : 1 ≤ f) {K : Type} [Field K] (hK : Nat.card K = p ^ f)
    {β : MulAut (projectiveSL n K)} (hβ : β ^ p = 1) (hout : β ∉ innerAut (projectiveSL n K)) :
    ∃ (τ : K ≃+* K) (h : MulAut (projectiveSL n K)), orderOf τ = p ∧
      β = h * fieldAut n K τ * h⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact pow_ne_zero _ hp.ne_zero)
  have : CharP K p := finite_field_prime_power_characteristic hp hf hK
  have hdesc := CFSG.RankThree.LinearDescent.higher_linear_prime_semilinear_field_descent
    (ℓ := p) (f := f) hp hf hn hK
  by_cases hlin : β ∈ LinearFlag.linearAutGroup n K
  · exfalso
    obtain ⟨A, rfl⟩ := LinearFlag.mem_linearAutGroup_iff.1 hlin
    have hAp : A ^ p ∈ (LinearFlag.conjAut n K).ker := by
      rw [MonoidHom.mem_ker, map_pow, hβ]
    rw [hdesc.1] at hAp
    obtain ⟨c, hc⟩ := hAp
    obtain ⟨g, hg⟩ := conjAut_eq_conj_proj_of_pow_eq_scalar hc.symm
    exact hout ⟨LinearFlag.proj n K g, hg.symm⟩
  · obtain ⟨A, σ, rfl⟩ := CFSG.GH74.GLS.Stage2.Bender.Thm1.Ln.exists_conj_field_of_odd hn
      (hp.odd_of_ne_two hp2) hβ
    have hmem : LinearFlag.conjAut n K A * LinearFlag.fieldAut n K σ ∈
        LinearFlag.semilinearAutGroup n K :=
      mul_mem (LinearFlag.linearAutGroup_le_semilinearAutGroup
        (LinearFlag.conjAut_mem_linearAutGroup A))
        (LinearFlag.fieldAut_mem_semilinearAutGroup σ)
    have hne : LinearFlag.conjAut n K A * LinearFlag.fieldAut n K σ ≠ 1 :=
      fun h => hlin (h ▸ one_mem _)
    have hord : orderOf (LinearFlag.conjAut n K A * LinearFlag.fieldAut n K σ) = p :=
      orderOf_eq_prime hβ hne
    obtain ⟨-, τ, hτ, ⟨h, -, hβτ⟩, -⟩ :=
      CFSG.HardMathSupport.Lang.UnitaryAutomorphisms.higher_linear_prime_semilinear_field_descent'
        hp hf hn hK hp _ hmem hlin hord
    exact ⟨τ, h, hτ, hβτ⟩

theorem outerCentData_projectiveSL_of_three_le {n p f : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hf : 1 ≤ f) {K : Type} [Field K] (hK : Nat.card K = p ^ f)
    {β : MulAut (projectiveSL n K)} (hβ : orderOf β = p) (hout : β ∉ innerAut (projectiveSL n K)) :
    OuterCentData p β := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact pow_ne_zero _ hp.ne_zero)
  have hβp : β ^ p = 1 := hβ ▸ pow_orderOf_eq_one β
  obtain ⟨τ, h, hτ, rfl⟩ := exists_conj_fieldAut_of_outer hn hp hp2 hf hK hβp hout
  refine OuterCentData.of_conj hp h⁻¹ _ ?_
  have hf' : h⁻¹ * (h * fieldAut n K τ * h⁻¹) * h⁻¹⁻¹ = fieldAut n K τ := by group
  rw [hf']
  refine outerCentData_fieldAut_of_three_le hn hp hp2 hf hK hτ ?_
  rintro ⟨a, ha⟩
  apply hout
  refine ⟨h a, ?_⟩
  rw [← mul_conj_mul_inv, ha]

theorem outerCentData_A_of_two_le {r : ℕ} (hr : 2 ≤ r) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid) {S : Type} [Group S] [Finite S]
    (e : S ≃* (TauCeti.CFSGIndex.lie ⟨.A r q, hv⟩).Group) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p = q.p) {β : MulAut S} (hβ : orderOf β = p) (hout : β ∉ innerAut S) :
    OuterCentData p β := by
  subst hpq
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  let e' : S ≃* projectiveSL (r + 1) (GaloisField q.p q.exponent) :=
    e.trans ((CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv).trans
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL (r + 1) _))
  have hK : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  refine OuterCentData.of_congr hp e' ?_
  refine outerCentData_projectiveSL_of_three_le (by omega) hp hp2 q.exponent_pos hK ?_ ?_
  · rw [MulEquiv.orderOf_eq]
    exact hβ
  · rintro ⟨g, hg⟩
    apply hout
    refine ⟨e'.symm g, ?_⟩
    apply (MulAut.congr e').injective
    rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj, e'.apply_symm_apply]
    exact hg

theorem carrier_A (r : ℕ) (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.A r q).Valid) :
    Finite (TauCeti.CFSGIndex.lie ⟨.A r q, hv⟩).Group ∧
      IsSimpleGroup (TauCeti.CFSGIndex.lie ⟨.A r q, hv⟩).Group ∧
      ∃ a b : (TauCeti.CFSGIndex.lie ⟨.A r q, hv⟩).Group, a * b ≠ b * a := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hr := (TauCeti.LieTypeIndex.inStandardRange_iff _).mp
    ((TauCeti.LieTypeIndex.valid_iff _).mp hv).1
  have hK : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hcond : 3 ≤ r + 1 ∨ ∃ s : Finset (GaloisField q.p q.exponent), s.card = 4 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · right
      have h1 : r = 1 := by omega
      have h4 : 4 ≤ q.card := hr.2 h1
      rw [TauCeti.PrimePower.card_def, ← hK] at h4
      have : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h4
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq h4
      exact ⟨t, ht⟩
    · left
      omega
  obtain ⟨hnt, hsimp, hfin⟩ := CFSG.LinearGroups.linear_projective_simple
    (K := GaloisField q.p q.exponent) (n := r + 1) (by omega) hcond
  have hperf := CFSG.LinearGroups.linear_projective_perfect (K := GaloisField q.p q.exponent)
    (n := r + 1) (by omega) hcond
  let e := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL r q hv
  have := hnt
  refine ⟨Finite.of_equiv _ e.symm.toEquiv, e.isSimpleGroup, ?_⟩
  obtain ⟨a, b, hab⟩ := exists_ne_comm_of_isPerfect hperf
  exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩

end CFSG.HardMathSupport.Dickson.DefCharOuter.Export
