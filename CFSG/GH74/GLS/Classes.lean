module

public import CFSG.GH74.GLS.Basic

public section

namespace CFSG.GH74.GLS

open Subgroup Blueprint Assembly.LowTwoRank

@[expose] def IsFM9 (q : ℕ) : Prop :=
  q = 9 ∨ (q.Prime ∧ ((∃ k : ℕ, q = 2 ^ 2 ^ k + 1) ∨ ∃ n : ℕ, q + 1 = 2 ^ n))

@[expose] def HasSL2Model (K : Type) [Group K] (P : ℕ → Prop) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F), P (Nat.card F) ∧ Nonempty (K ≃* StatedSL 2 F)

@[expose] def HasL2Model (K : Type) [Group K] (P : ℕ → Prop) : Prop :=
  ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ P (p ^ f) ∧ LieModel K .PSL 2 p f

@[expose] def IsDoubleCoverOfAlt (K : Type) [Group K] (n : ℕ) : Prop :=
  IsQuasisimple K ∧ Nat.card (center K) = 2 ∧
    Nonempty (K ⧸ center K ≃* alternatingGroup (Fin n))

@[expose] def IsL34Quotient (K : Type) [Group K] : Prop :=
  LieModel (K ⧸ center K) .PSL 3 2 2

@[expose] def InChev2 (S : Type) [Group S] : Prop :=
  EvenLieType S ∨ Nonempty (S ≃* alternatingGroup (Fin 6)) ∨ LieModel S .PSU 3 3 1

@[expose] def SimpleInC2 (S : Type) [Group S] : Prop :=
  IsSimpleGroup S ∧
    (InChev2 S ∨ HasL2Model S IsFM9 ∨
      LieModel S .PSL 3 3 1 ∨ LieModel S .PSL 4 3 1 ∨ LieModel S .PSU 4 3 1 ∨
      LieModel S .G2 0 3 1 ∨
      NativeSporadic.IsSporadic S .M11 ∨ NativeSporadic.IsSporadic S .M12 ∨
      NativeSporadic.IsSporadic S .M22 ∨ NativeSporadic.IsSporadic S .M23 ∨
      NativeSporadic.IsSporadic S .M24 ∨ NativeSporadic.IsSporadic S .J2 ∨
      NativeSporadic.IsSporadic S .J3 ∨ NativeSporadic.IsSporadic S .J4 ∨
      NativeSporadic.IsSporadic S .HS ∨ NativeSporadic.IsSporadic S .Suz ∨
      NativeSporadic.IsSporadic S .Ru ∨ NativeSporadic.IsSporadic S .Co1 ∨
      NativeSporadic.IsSporadic S .Co2 ∨ NativeSporadic.IsSporadic S .Fi22 ∨
      NativeSporadic.IsSporadic S .Fi23 ∨ NativeSporadic.IsSporadic S .Fi24Prime ∨
      NativeSporadic.IsSporadic S .Th ∨ NativeSporadic.IsSporadic S .B ∨
      NativeSporadic.IsSporadic S .M)

@[expose] def ExcludedFromC2 (K : Type) [Group K] : Prop :=
  HasSL2Model K IsFM9 ∨ IsDoubleCoverOfAlt K 8 ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 3 ∧ Nonempty (K ≃* StatedSL 4 F)) ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 9 ∧
      Nonempty (K ≃* StatedSU 4 3 F)) ∨
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 3 ∧ Nonempty (K ≃* StatedSp 2 F)) ∨
    (IsL34Quotient K ∧ Monoid.exponent ↥(center K) = 4)

@[expose] def InC2 (K : Type) [Group K] : Prop :=
  IsQuasisimple K ∧ center K = pCore 2 K ∧ SimpleInC2 (K ⧸ center K) ∧ ¬ ExcludedFromC2 K

@[expose] def InT2 (K : Type) [Group K] : Prop :=
  IsQuasisimple K ∧
    (HasL2Model K (fun q => Odd q ∧ ¬ IsFM9 q) ∨ HasSL2Model K Odd ∨
      Nonempty (K ≃* alternatingGroup (Fin 7)) ∨
      (∃ n : ℕ, 7 ≤ n ∧ n ≤ 11 ∧ IsDoubleCoverOfAlt K n) ∨
      (IsL34Quotient K ∧ Monoid.exponent ↥(center K) = 4))

@[expose] def InB2 (K : Type) [Group K] : Prop :=
  InT2 K ∧ center K ≠ ⊥

@[expose] def InCalK2 (K : Type) [Group K] : Prop :=
  IsQuasisimple K ∧ center K = pCore 2 K ∧ IsKGroupNative K

@[expose] def InG2 (K : Type) [Group K] : Prop :=
  InCalK2 K ∧ ¬ InC2 K ∧ ¬ InT2 K

@[expose] def InU2 (K : Type) [Group K] : Prop :=
  IsQuasisimple K ∧
    (HasL2Model K Odd ∨ Nonempty (K ≃* alternatingGroup (Fin 7)) ∨
      (IsL34Quotient K ∧ IsElementaryAbelian 2 ↥(center K) ∧ Nat.card (center K) ≤ 4))

@[expose] def InTarget2 (K : Type) [Group K] : Prop :=
  (∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ f ∧
    ((5 < p ^ f ∧ LieModel K .PSL 2 p f) ∨ LieModel K .PSL 3 p f ∨ LieModel K .PSU 3 p f ∨
      (3 < p ^ f ∧ LieModel K .PSp 2 p f) ∨
      (3 < p ^ f ∧ p ^ f % 8 ≠ 1 ∧ LieModel K .PSL 4 p f) ∨
      (3 < p ^ f ∧ p ^ f % 8 ≠ 7 ∧ LieModel K .PSU 4 p f) ∨
      (3 < p ^ f ∧ LieModel K .G2 0 p f) ∨ LieModel K .trialityD4 0 p f)) ∨
    (∃ f : ℕ, LieModel K .twistedG2 0 3 f) ∨
    Nonempty (K ≃* alternatingGroup (Fin 7)) ∨
    NativeSporadic.IsSporadic K .M11 ∨ NativeSporadic.IsSporadic K .M12 ∨
    NativeSporadic.IsSporadic K .McL ∨ NativeSporadic.IsSporadic K .Ly ∨
    NativeSporadic.IsSporadic K .ONan

@[expose] def InTarget2Star (K : Type) [Group K] : Prop :=
  InTarget2 K ∨ LieModel K .PSL 2 2 2 ∨ LieModel K .PSU 3 2 2 ∨ NativeSporadic.IsSporadic K .J1

end CFSG.GH74.GLS

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement

public theorem bc_card_eq {A B : Type} [Group A] [Group B] {n : ℕ}
    (hA : IsDoubleCoverOfAlt A n) (hB : IsDoubleCoverOfAlt B n) : Nat.card A = Nat.card B := by
  obtain ⟨-, hA2, ⟨eA⟩⟩ := hA
  obtain ⟨-, hB2, ⟨eB⟩⟩ := hB
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (center A),
    Subgroup.card_eq_card_quotient_mul_card_subgroup (center B), hA2, hB2,
    Nat.card_congr eA.toEquiv, Nat.card_congr eB.toEquiv]

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.GLS.Stage4.Rest

public theorem _root_.CFSG.GH74.GLS.Stage4.Rest.hasSL2Model_subgroupOf' {G : Type} [Group G] {X K : Subgroup G} (hKX : K ≤ X) {P : ℕ → Prop}
    (h : HasSL2Model ↥K P) : HasSL2Model ↥(K.subgroupOf X) P := by
  obtain ⟨F, iF, iFin, hF, ⟨e⟩⟩ := h
  exact ⟨F, iF, iFin, hF, ⟨(Subgroup.subgroupOfEquivOfLe hKX).trans e⟩⟩

end CFSG.GH74.GLS.Stage4.Rest

namespace CFSG.GH74.GLS.IVK.Lifted
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem card_of_double_cover_alt7 (h7 : IsDoubleCoverOfAlt Q 7) : Nat.card Q = 5040 := by
  obtain ⟨-, hZ, ⟨iso⟩⟩ := h7
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (center Q), Nat.card_congr iso.toEquiv, hZ,
    Nat.card_eq_fintype_card, card_alternatingGroup]
  simp [Nat.factorial]

end CFSG.GH74.GLS.IVK.Lifted

namespace CFSG.GH74.Generic.S1.Exo
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.Blueprint
open Subgroup

public theorem nb_hasL2Model_gt_three {K : Type} [Group K] (h : HasL2Model K Odd) :
    HasL2Model K (fun q => Odd q ∧ 3 < q) := by
  obtain ⟨p, f, hp, hf, hq, hL⟩ := h
  refine ⟨p, f, hp, hf, ⟨hq, ?_⟩, hL⟩
  rcases hL with ⟨-, hadm, F, hF, hFin, hcard, ⟨e⟩⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · have h1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
    have h2 : (2, p ^ f) ≠ (2, 3) := hadm.2.2.2.2
    have h3 : p ^ f ≠ 3 := fun h => h2 (by rw [h])
    have h4 : (p ^ f) % 2 = 1 := Nat.odd_iff.1 hq
    omega
  all_goals exact absurd h0 (by norm_num)

end CFSG.GH74.Generic.S1.Exo

namespace CFSG.GH74.GLS.Stage2.Final.ModelLUT

public theorem hasSL2Model_of_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B) {P : ℕ → Prop}
    (h : HasSL2Model A P) : HasSL2Model B P := by
  obtain ⟨F', iF, fF, hP, ⟨e'⟩⟩ := h
  exact ⟨F', iF, fF, hP, ⟨e.symm.trans e'⟩⟩

end CFSG.GH74.GLS.Stage2.Final.ModelLUT

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement

public theorem cn_card_of_dc {K : Type} [Group K] {m : ℕ} (hm : 2 ≤ m)
    (h : IsDoubleCoverOfAlt K m) : Nat.card K = m.factorial := by
  obtain ⟨-, hc, ⟨e⟩⟩ := h
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center K)
  rw [Nat.card_congr e.toEquiv, hc] at h1
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [h1, Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  exact Nat.div_mul_cancel (Nat.dvd_factorial (by norm_num) hm)

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.L52Two.odd_card_O (M : Subgroup G) : Odd (Nat.card ↥(pPrimeCoreOf 2 M)) := by
  have h1 : Nat.card ↥(pPrimeCoreOf 2 M) = Nat.card ↥(pPrimeCore 2 ↥M) :=
    Subgroup.card_map_of_injective M.subtype_injective
  rw [h1]
  exact Nat.coprime_two_left.mp (pPrimeCore_coprime_card (p := 2) (G := ↥M))

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS

public theorem pPrimeCore_eq_bot_of_doubleCover {K : Type} [Group K] [Finite K] {n : ℕ}
    (h : IsDoubleCoverOfAlt K n) : pPrimeCore 2 K = ⊥ := by
  obtain ⟨hq, hc, -⟩ := h
  have hn : (pPrimeCore 2 K).Normal := inferInstance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : Nat.Coprime 2 (Nat.card (pPrimeCore 2 K)) := pPrimeCore_coprime_card
  have hodd : Odd (Nat.card (pPrimeCore 2 K)) := Nat.coprime_two_left.mp hcop
  rcases LocalCores.quasisimple_normal_subgroups hq hn with h1 | h1
  · exfalso
    have h2 : 2 ∣ Nat.card K := by
      have := Subgroup.card_subgroup_dvd_card (center K)
      rwa [hc] at this
    have h3 : Nat.card (pPrimeCore 2 K) = Nat.card K := by
      rw [h1]; exact Subgroup.card_top
    rw [h3] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  · have h2 : Nat.card (pPrimeCore 2 K) ∣ 2 := by
      have := Subgroup.card_dvd_of_le h1
      rwa [hc] at this
    have h3 : Nat.card (pPrimeCore 2 K) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
      · exact h
      · rw [h] at hodd; exact absurd hodd (by decide)
    exact Subgroup.card_eq_one.mp h3

end CFSG.OddStandard.Solomon75

namespace CFSG.GH74.GLS.TwoThin
open Subgroup
variable {K : Type} {K' : Type} [Group K] [Group K']

public theorem isDoubleCoverOfAlt_of_mulEquiv {n : ℕ} (e : K ≃* K') (h : IsDoubleCoverOfAlt K n) :
    IsDoubleCoverOfAlt K' n := by
  obtain ⟨hq, hc, ⟨e'⟩⟩ := h
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq, ?_, ?_⟩
  · rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact hc
  · exact ⟨(QuotientGroup.congr (center K) (center K') e (Subgroup.map_center_eq e)).symm.trans e'⟩

end CFSG.GH74.GLS.TwoThin

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup
open CFSG
open CFSG.GH74.GLS

public theorem finite_of_doubleCover {K : Type} [Group K] {n : ℕ} (hK : IsDoubleCoverOfAlt K n) :
    Finite K := by
  obtain ⟨_, hc, ⟨e⟩⟩ := hK
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (center K)
  rw [Nat.card_congr e.toEquiv, hc] at h1
  have : Nat.card K ≠ 0 := by
    rw [h1]
    exact Nat.mul_ne_zero Nat.card_pos.ne' (by norm_num)
  exact Nat.finite_of_card_ne_zero this

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.GH74.GLS.IVK.Lifted32.Hyp
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement

public theorem isDoubleCoverOfAlt_of_equiv {Q Q' : Type} [Group Q] [Group Q'] (e : Q ≃* Q') {n : ℕ}
    (h : IsDoubleCoverOfAlt Q n) : IsDoubleCoverOfAlt Q' n := by
  obtain ⟨hq, hc, ⟨i⟩⟩ := h
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq, ?_, ?_⟩
  · rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact hc
  · have hc' : (center Q).map (e : Q →* Q') = center Q' := Subgroup.map_center_eq e
    let e' : Q ⧸ center Q ≃* Q' ⧸ center Q' := QuotientGroup.congr _ _ e hc'
    exact ⟨e'.symm.trans i⟩

end CFSG.GH74.GLS.IVK.Lifted32.Hyp
