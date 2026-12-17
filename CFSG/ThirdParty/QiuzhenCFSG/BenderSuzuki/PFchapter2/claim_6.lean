module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter2.claim_5
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section2.corollary
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFchapter1section2.proposition_1_b
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import CFSG.Mathlib.Data.Nat.Prime.Defs

namespace CFSG
end CFSG
open CFSG

namespace CFSG.BenderSuzuki
namespace PFchapter2

universe v

open PFchapter1section1 PFAppendixIII
open PFchapter1section3
open PFAppendixII
open scoped Matrix

/-!
# Peterfalvi, Part II, Chapter II, Claim (6)
-/


private theorem claim6_units_card_power_of_two
    {G F : Type*} [Group G] [Finite G]
    [PFAppendixII.RightNearField F] [Finite F]
    (Q S Q1 P : Subgroup G)
    (hS_sylow : ∃ P2 : Sylow 2 Q, S = (P2 : Subgroup Q).map Q.subtype)
    (hQ1 : Q1 = ⊥) (hsup : S ⊔ Q1 = Q)
    (unitEquiv : nearFieldStar Q P ≃* Fˣ) :
    ∃ b : ℕ, Nat.card Fˣ = 2 ^ b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hSQ : S = Q := by
    simpa [hQ1] using hsup
  rcases hS_sylow with ⟨P2, hS⟩
  have hSp : IsPGroup 2 S := by
    have hp := P2.isPGroup.map Q.subtype
    rw [← hS] at hp
    exact hp
  have hstar_le_S : nearFieldStar Q P ≤ S := by
    rw [hSQ]
    exact inf_le_left
  let starInS : Subgroup S :=
    (nearFieldStar Q P).subgroupOf S
  have hstarInSp : IsPGroup 2 starInS := hSp.to_subgroup starInS
  have hstarP : IsPGroup 2 (nearFieldStar Q P) :=
    hstarInSp.of_equiv (Subgroup.subgroupOfEquivOfLe hstar_le_S)
  obtain ⟨b, hb⟩ := hstarP.exists_card_eq
  exact ⟨b, (Nat.card_congr unitEquiv.toEquiv).symm.trans hb⟩

public theorem claim6_nearField_commutative_of_unitEquiv
    {G F : Type*} [Group G]
    [PFAppendixII.RightNearField F]
    (Q P : Subgroup G) (unitEquiv : nearFieldStar Q P ≃* Fˣ)
    (hstar : IsMulCommutative (nearFieldStar Q P)) :
    IsMulCommutative F := by
  have hUnits : IsMulCommutative Fˣ := by
    let : IsMulCommutative (nearFieldStar Q P) := hstar
    refine ⟨⟨fun x y => ?_⟩⟩
    apply unitEquiv.symm.injective
    rw [map_mul, map_mul]
    exact (IsMulCommutative.is_comm (M := nearFieldStar Q P)).comm _ _
  let : IsMulCommutative Fˣ := hUnits
  refine ⟨⟨fun x y => ?_⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let ux : Fˣ := Units.mk0 x hx
  let uy : Fˣ := Units.mk0 y hy
  exact congrArg Units.val
    ((IsMulCommutative.is_comm (M := Fˣ)).comm ux uy)

/- Claim (6), exceptional branch: the odd quotient automorphism factor has
order one or three when the actual near-field has eight units. -/
private theorem claim6_units_card_eight_sigma_card
    {X F : Type*} [Group X] [Finite X]
    [PFAppendixII.RightNearField F] [Finite F]
    (H Sigma Q : Subgroup X)
    (hPO : PFAppendixII.PropositionOneConclusion H Sigma Q F)
    (hSigmaOdd : Odd (Nat.card Sigma))
    (hUnitsCard : Nat.card Fˣ = 8) :
    Nat.card Sigma = 1 ∨ Nat.card Sigma = 3 := by
  classical
  have hFcard : Nat.card F = 9 := by
    rw [Nat.card_eq_card_units_add_one, hUnitsCard]
  have hCharPrime : Nat.Prime (addOrderOf (1 : F)) :=
    rightNearField_addOrderOf_one_prime
  have hCharDvdNine : addOrderOf (1 : F) ∣ 9 := by
    simpa [hFcard] using addOrderOf_dvd_natCard (1 : F)
  have hChar : addOrderOf (1 : F) = 3 :=
    Nat.prime_eq_prime_of_dvd_pow (m := 2) hCharPrime Nat.prime_three
      (by simpa using hCharDvdNine)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let moduleThree : Module (ZMod 3) F := by
    exact AddCommGroup.zmodModule (n := 3) (by
      intro x
      rw [← hChar]
      exact rightNearField_addOrderOf_one_nsmul_eq_zero x)
  let : Module (ZMod 3) F := moduleThree
  have hfinrank : Module.finrank (ZMod 3) F = 2 := by
    apply Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    calc
      3 ^ Module.finrank (ZMod 3) F = Nat.card F :=
        FiniteField.pow_finrank_eq_natCard 3 F
      _ = 3 ^ 2 := by norm_num [hFcard]
  rcases hPO with
    ⟨_addLift, _unitLift, sigmaAct, _hcoordinates, _haddZero, _hadd,
      _hunitOne, _hunitMul, _hunitRange, _hright, hsigmaMaps,
      hsigmaOne, hsigmaMul, hsigmaInjective, _hrightSigma,
      _hinvolutionUnique, _hinvolutionOrder⟩
  let sigmaAddEquiv (d : Sigma) : F ≃+ F :=
    { toFun := sigmaAct d⁻¹
      invFun := sigmaAct d
      left_inv := by
        intro x
        calc
          sigmaAct d (sigmaAct d⁻¹ x) = sigmaAct (d⁻¹ * d) x :=
            (hsigmaMul d⁻¹ d x).symm
          _ = x := by simpa using hsigmaOne x
      right_inv := by
        intro x
        calc
          sigmaAct d⁻¹ (sigmaAct d x) = sigmaAct (d * d⁻¹) x :=
            (hsigmaMul d d⁻¹ x).symm
          _ = x := by simpa using hsigmaOne x
      map_add' := by
        intro x y
        exact (hsigmaMaps d⁻¹ x y).1 }
  let sigmaLinearEquiv (d : Sigma) : F ≃ₗ[ZMod 3] F :=
    (sigmaAddEquiv d).toLinearEquiv (by
      intro c x
      exact
        (AddMonoidHom.toZModLinearMap 3
          (sigmaAddEquiv d).toAddMonoidHom).map_smul c x)
  let sigmaLinearHom : Sigma →* (F ≃ₗ[ZMod 3] F) :=
    { toFun := sigmaLinearEquiv
      map_one' := by
        apply LinearEquiv.ext
        intro x
        change sigmaAct (1 : Sigma)⁻¹ x = x
        simpa using hsigmaOne x
      map_mul' := by
        intro d e
        apply LinearEquiv.ext
        intro x
        change sigmaAct (d * e)⁻¹ x = sigmaAct d⁻¹ (sigmaAct e⁻¹ x)
        rw [mul_inv_rev]
        exact hsigmaMul e⁻¹ d⁻¹ x }
  have hsigmaLinearInjective : Function.Injective sigmaLinearHom := by
    intro d e hde
    have hfun : sigmaAct d⁻¹ = sigmaAct e⁻¹ := by
      funext x
      exact congrArg (fun f : F ≃ₗ[ZMod 3] F => f x) hde
    have hinv : d⁻¹ = e⁻¹ := hsigmaInjective hfun
    exact inv_injective hinv
  let basisTwo : Module.Basis (Fin 2) (ZMod 3) F := by
    rw [← hfinrank]
    exact Module.finBasis (ZMod 3) F
  let glEquiv : GL (Fin 2) (ZMod 3) ≃* (F ≃ₗ[ZMod 3] F) :=
    (Matrix.GeneralLinearGroup.toLin' basisTwo).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) F)
  have hLinearAutCard : Nat.card (F ≃ₗ[ZMod 3] F) = 48 := by
    calc
      Nat.card (F ≃ₗ[ZMod 3] F) = Nat.card (GL (Fin 2) (ZMod 3)) :=
        Nat.card_congr glEquiv.symm.toEquiv
      _ = 48 := by
        rw [Matrix.card_GL_field]
        norm_num [Fin.prod_univ_two]
  have hSigmaDvdFortyEight : Nat.card Sigma ∣ 48 := by
    simpa [hLinearAutCard] using
      Subgroup.card_dvd_of_injective sigmaLinearHom hsigmaLinearInjective
  have hSigmaCoprimeSixteen : (Nat.card Sigma).Coprime 16 := by
    simpa using hSigmaOdd.coprime_two_right.pow_right 4
  have hSigmaDvdThree : Nat.card Sigma ∣ 3 := by
    apply (hSigmaCoprimeSixteen.dvd_mul_right).mp
    exact hSigmaDvdFortyEight
  exact (Nat.dvd_prime Nat.prime_three).mp hSigmaDvdThree

/- Claim (6), field branch: the actual near-field order is its characteristic
or nine. -/
private theorem claim6_field_order_or_nine
    {F : Type*} [PFAppendixII.RightNearField F] [Finite F]
    (ell : ℕ) (_hcomm : IsMulCommutative F)
    (hchar : addOrderOf (1 : F) = ell)
    (hunits : ∃ b : ℕ, Nat.card Fˣ = 2 ^ b) :
    Nat.card F = ell ∨ Nat.card F = 9 := by
  have hellPrime : Nat.Prime ell := by
    rw [← hchar]
    exact rightNearField_addOrderOf_one_prime
  obtain ⟨a, hcard⟩ :=
    rightNearField_natCard_eq_addOrderOf_one_pow (F := F)
  rw [hchar] at hcard
  have ha : 0 < a := by
    by_contra ha
    have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    rw [ha0, pow_zero] at hcard
    exact (not_lt_of_ge (show Nat.card F ≤ 1 by omega))
      (Finite.one_lt_card (α := F))
  obtain ⟨b, hb⟩ := hunits
  have hsucc : ell ^ a = 2 ^ b + 1 := by
    rw [← hcard, Nat.card_eq_card_units_add_one, hb]
  by_cases hb0 : b = 0
  · have hpowTwo : ell ^ a = 2 := by simpa [hb0] using hsucc
    have hellDvdTwo : ell ∣ 2 := by
      rw [← hpowTwo]
      exact dvd_pow_self ell ha.ne'
    have hellTwo : ell = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hellDvdTwo with hellOne | hellTwo
      · exact False.elim (hellPrime.ne_one hellOne)
      · exact hellTwo
    have haOne : a = 1 := by
      apply Nat.pow_right_injective (by norm_num : 2 ≤ 2)
      simpa [hellTwo] using hpowTwo
    left
    simp [hcard, haOne]
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    rcases
        prime_power_successor_trichotomy
          hellPrime Nat.prime_two ha hbpos hsucc with
      hMersenne | hFermat | hNine
    · rcases hMersenne with ⟨hellTwo, _hbOne, haPrime, htwo⟩
      have hpowThree : 2 ^ a = 3 := by omega
      have hpowEven : Even (2 ^ a) :=
        Nat.even_pow.mpr ⟨even_two, ha.ne'⟩
      rw [hpowThree] at hpowEven
      rcases hpowEven with ⟨k, hk⟩
      omega
    · left
      rcases hFermat with ⟨_htwo, haOne, _⟩
      simp [hcard, haOne]
    · right
      exact hcard.trans hNine.1

/- Claim (6), field branch: the odd quotient automorphism factor is trivial. -/
private theorem claim6_field_sigma_bot
    {X F : Type*} [Group X] [Finite X]
    [PFAppendixII.RightNearField F] [Finite F]
    (H Sigma Q : Subgroup X) (ell : ℕ)
    (hPO : PFAppendixII.PropositionOneConclusion H Sigma Q F)
    (hSigmaOdd : Odd (Nat.card Sigma))
    (hcomm : IsMulCommutative F)
    (hchar : addOrderOf (1 : F) = ell)
    (horder : Nat.card F = ell ∨ Nat.card F = 9) :
    Sigma = ⊥ := by
  classical
  have hCharDvdCard : addOrderOf (1 : F) ∣ Nat.card F :=
    addOrderOf_dvd_natCard (1 : F)
  let : IsMulCommutative F := hcomm
  let fieldF : Field F :=
    Field.ofMinimalAxioms F add_assoc zero_add neg_add_cancel mul_assoc
      (IsMulCommutative.is_comm (M := F)).comm one_mul
      (fun a ha => mul_inv_cancel₀ ha) inv_zero
      (fun a b c => by
        calc
          a * (b + c) = (b + c) * a :=
            (IsMulCommutative.is_comm (M := F)).comm _ _
          _ = b * a + c * a := RightNearField.right_distrib b c a
          _ = a * b + a * c := by
            rw [(IsMulCommutative.is_comm (M := F)).comm b a,
              (IsMulCommutative.is_comm (M := F)).comm c a])
      ⟨0, 1, zero_ne_one⟩
  let : Field F := fieldF
  let : AddCommGroup F := fieldF.toAddCommGroup
  let : AddCommMonoid F := fieldF.toAddCommGroup.toAddCommMonoid
  have hellPrime : Nat.Prime ell := by
    rw [← hchar]
    exact rightNearField_addOrderOf_one_prime
  let : Fact (Nat.Prime ell) := ⟨hellPrime⟩
  let zmodField : Field (ZMod ell) := inferInstance
  let : Semiring (ZMod ell) :=
    zmodField.toSemifield.toDivisionSemiring.toSemiring
  let : CharP F ell := by
    rw [← hchar]
    exact CharP.addOrderOf_one F
  let : Module (ZMod ell) F :=
    { (ZMod.castHom dvd_rfl F : ZMod ell →+* _).toModule with }
  let : Algebra (ZMod ell) F := ZMod.algebraOfModule ell F
  let : Module (ZMod ell) F := Algebra.toModule
  rcases hPO with
    ⟨_addLift, _unitLift, sigmaAct, _hcoordinates, _haddZero, _hadd,
      _hunitOne, _hunitMul, _hunitRange, _hright, hsigmaMaps,
      hsigmaOne, hsigmaMul, hsigmaInjective, _hrightSigma,
      _hinvolutionUnique, _hinvolutionOrder⟩
  let sigmaRingEquiv (d : Sigma) : F ≃+* F :=
    { toFun := sigmaAct d⁻¹
      invFun := sigmaAct d
      left_inv := by
        intro x
        calc
          sigmaAct d (sigmaAct d⁻¹ x) = sigmaAct (d⁻¹ * d) x :=
            (hsigmaMul d⁻¹ d x).symm
          _ = x := by simpa using hsigmaOne x
      right_inv := by
        intro x
        calc
          sigmaAct d⁻¹ (sigmaAct d x) = sigmaAct (d * d⁻¹) x :=
            (hsigmaMul d d⁻¹ x).symm
          _ = x := by simpa using hsigmaOne x
      map_mul' := by
        intro x y
        exact (hsigmaMaps d⁻¹ x y).2.1
      map_add' := by
        intro x y
        exact (hsigmaMaps d⁻¹ x y).1 }
  let sigmaRingHom : Sigma →* (F ≃+* F) :=
    { toFun := sigmaRingEquiv
      map_one' := by
        ext x
        change sigmaAct (1 : Sigma)⁻¹ x = x
        simpa using hsigmaOne x
      map_mul' := by
        intro d e
        ext x
        change sigmaAct (d * e)⁻¹ x = sigmaAct d⁻¹ (sigmaAct e⁻¹ x)
        rw [mul_inv_rev]
        exact hsigmaMul e⁻¹ d⁻¹ x }
  have hsigmaRingInjective : Function.Injective sigmaRingHom := by
    intro d e hde
    have hfun : sigmaAct d⁻¹ = sigmaAct e⁻¹ := by
      funext x
      exact congrArg (fun f : F ≃+* F => f x) hde
    have hinv : d⁻¹ = e⁻¹ := hsigmaInjective hfun
    exact inv_injective hinv
  let toAlg : (F ≃+* F) → (F ≃ₐ[ZMod ell] F) := fun e =>
    AlgEquiv.ofCommutes (R := ZMod ell) (A₁ := F) (A₂ := F) (e := e) (by
      intro x
      have h :
          (e.toRingHom.comp (algebraMap (ZMod ell) F) :
              ZMod ell →+* F) = algebraMap (ZMod ell) F :=
        RingHom.ext_zmod _ _
      exact DFunLike.congr_fun h x)
  have htoAlgInjective : Function.Injective toAlg := by
    intro e₁ e₂ h
    ext x
    have hRing : e₁ = e₂ := by
      apply RingEquiv.ext
      intro y
      exact DFunLike.congr_fun (congrArg (fun f : F ≃ₐ[ZMod ell] F => f.toRingEquiv) h) y
    exact congrArg (fun e : F ≃+* F => e x) hRing
  have hRingAutCardLe :
      Nat.card (F ≃+* F) ≤ Module.finrank (ZMod ell) F := by
    calc
      Nat.card (F ≃+* F) ≤ Nat.card (F ≃ₐ[ZMod ell] F) :=
        Nat.card_le_card_of_injective toAlg htoAlgInjective
      _ ≤ Module.finrank (ZMod ell) F := by
        simpa [Nat.card_eq_fintype_card] using
          (AlgEquiv.card_le (F := ZMod ell) (K := F))
  have : Finite (F ≃+* F) :=
    Finite.of_injective (fun e : F ≃+* F => (e : F → F)) (by
      intro e₁ e₂ h
      ext x
      exact congr_fun h x)
  have hSigmaCardLe :
      Nat.card Sigma ≤ Module.finrank (ZMod ell) F :=
    (Nat.card_le_card_of_injective sigmaRingHom hsigmaRingInjective).trans
      hRingAutCardLe
  have hpowCard :
      ell ^ Module.finrank (ZMod ell) F = Nat.card F :=
    FiniteField.pow_finrank_eq_natCard ell F
  have hSigmaCardOne : Nat.card Sigma = 1 := by
    rcases horder with hFieldPrime | hFieldNine
    · have hfinrank : Module.finrank (ZMod ell) F = 1 := by
        apply Nat.pow_right_injective hellPrime.two_le
        calc
          ell ^ Module.finrank (ZMod ell) F = Nat.card F := hpowCard
          _ = ell := hFieldPrime
          _ = ell ^ 1 := (pow_one ell).symm
      rw [hfinrank] at hSigmaCardLe
      rcases hSigmaOdd with ⟨k, hk⟩
      omega
    · have hellThree : ell = 3 := by
        have hCharDvdNine : ell ∣ 9 := by
          rw [← hchar, ← hFieldNine]
          exact hCharDvdCard
        exact Nat.prime_eq_prime_of_dvd_pow
          (m := 2) hellPrime Nat.prime_three (by simpa using hCharDvdNine)
      have hfinrank : Module.finrank (ZMod ell) F = 2 := by
        apply Nat.pow_right_injective hellPrime.two_le
        calc
          ell ^ Module.finrank (ZMod ell) F = Nat.card F := hpowCard
          _ = 9 := hFieldNine
          _ = ell ^ 2 := by norm_num [hellThree]
      rw [hfinrank] at hSigmaCardLe
      rcases hSigmaOdd with ⟨k, hk⟩
      omega
  exact Subgroup.card_eq_one.mp hSigmaCardOne

public theorem claim_6
    {G : Type*} {Omega : Type v}
    [Group G] [Finite G] [MulAction G Omega] [Finite Omega]
    (H D Q K V W Q0 S Q1 P : Subgroup G) (t s : G) (p ell : ℕ)
    (hch : (((_root_.CFSG.BenderSuzuki.PFchapter1section1.HypothesisA G Omega H D Q t ∧
  K ≤ D ∧
    (∀ x : G, x ∈ K ↔ x ∈ D ∧ _root_.CFSG.BenderSuzuki.PFAppendixIII.rightConjugateElem x t = x⁻¹) ∧
      V = _root_.CFSG.BenderSuzuki.PFchapter1section1.peterfalviV D t ∧
        W ≤ V ∧
          W = _root_.CFSG.BenderSuzuki.PFchapter1section1.peterfalviW V (K : Set G) ∧
            Q0 ≤ Q ∧
              (∀ x : G, x ∈ Q0 ↔ x = 1 ∨ (x ∈ H ∧ _root_.CFSG.BenderSuzuki.PFAppendixIII.IsInvolution x)) ∧
                S ≤ Q ∧
                  Q1 ≤ Q ∧
                    (∃ P : Sylow 2 Q, S = (P : Subgroup Q).map Q.subtype) ∧
                      Odd (Nat.card Q1) ∧
                        Disjoint S Q1 ∧
                          (∀ s : G, s ∈ S → ∀ q1 : G, q1 ∈ Q1 → s * q1 = q1 * s) ∧
                            S ⊔ Q1 = Q) ∧
  s ∈ H ∧ _root_.CFSG.BenderSuzuki.PFAppendixIII.IsInvolution s ∧
    ∃ r : G, r ∈ Q ∧ t * s * t = r⁻¹ * t * r) ∧
  _root_.CFSG.BenderSuzuki.PFchapter2.HypothesisB1 G V P p ∧
    _root_.CFSG.BenderSuzuki.PFchapter2.HypothesisB2 G p))
    (hQ1 : Q1 = ⊥) (hell : orderOf (s * t) = ell) :
    let C : Subgroup G := Subgroup.centralizer (P : Set G)
    let OmegaP : Type _ := {w : Omega // w ∈ fixedPointsOfSubgroup G Omega P}
    letI : MulAction C OmegaP := fixedPointCentralizerAction G Omega P
    let _HP : Subgroup C := H.comap C.subtype
    let DP : Subgroup C := D.comap C.subtype
    let _QP : Subgroup C := Q.comap C.subtype
    let core : Subgroup C := pointStabilizerCore C OmegaP
    ∃ hnormal : core.Normal,
      letI : core.Normal := hnormal
      let pi : C →* C ⧸ core := QuotientGroup.mk' core
      let SigmaBar : Subgroup (C ⧸ core) := DP.map pi
      (¬ IsMulCommutative (nearFieldStar Q P) →
          Nat.card SigmaBar = 1 ∨ Nat.card SigmaBar = 3) ∧
        (IsMulCommutative (nearFieldStar Q P) →
          (Nat.card (nearFieldStar Q P) + 1 = ell ∨
            Nat.card (nearFieldStar Q P) + 1 = 9) ∧ SigmaBar = ⊥) := by
  classical
  let C : Subgroup G := Subgroup.centralizer (P : Set G)
  let OmegaP : Type _ := {w : Omega // w ∈ fixedPointsOfSubgroup G Omega P}
  let : MulAction C OmegaP := fixedPointCentralizerAction G Omega P
  let HP : Subgroup C := H.comap C.subtype
  let DP : Subgroup C := D.comap C.subtype
  let QP : Subgroup C := Q.comap C.subtype
  let core : Subgroup C := pointStabilizerCore C OmegaP
  have h2b := claim_2_b H D Q K V W Q0 S Q1 P t s p hch
  dsimp only at h2b
  rcases h2b with
    ⟨_hNcore, hnormal, _quotientAction, _hsmul, hAbar,
      F, hF, hFfinite, hFnontrivial, unitEquiv, hPO, hcharacteristic⟩
  let : core.Normal := hnormal
  let : PFAppendixII.RightNearField F := hF
  let : Finite F := hFfinite
  let : Nontrivial F := hFnontrivial
  let pi : C →* C ⧸ core := QuotientGroup.mk' core
  have hQnil : Group.IsNilpotent Q :=
    PFchapter1section2.proposition_1_b H D Q K V W Q0 S Q1 t
      hch.section3.section2
  have hSclass : IsMulCommutative S ∨ PFAppendixIII.IsSuzukiTwoGroup S :=
    PFchapter1section2.corollary H D Q K V W Q0 S Q1 t
      hch.section3.section2
  have hunits : ∃ b : ℕ, Nat.card Fˣ = 2 ^ b :=
    claim6_units_card_power_of_two Q S Q1 P
      hch.section3.section2.S_sylow_in_Q hQ1
      hch.section3.section2.Q_decomp unitEquiv
  have hcharEll : addOrderOf (1 : F) = ell :=
    hcharacteristic.trans hell
  refine ⟨hnormal, ?_⟩
  dsimp only
  constructor
  · intro hstarNoncomm
    obtain ⟨_hFnoncomm, hUnitsCard, _hmodel⟩ :=
      claim_5_classify_nearFieldWitness Q S P hQnil
        hch.section3.section2.S_sylow_in_Q hSclass unitEquiv hstarNoncomm
    exact claim6_units_card_eight_sigma_card
      (HP.map pi) (DP.map pi) (QP.map pi) hPO hAbar.D_odd hUnitsCard
  · intro hstarComm
    have hFcomm : IsMulCommutative F :=
      claim6_nearField_commutative_of_unitEquiv Q P unitEquiv hstarComm
    have hForder : Nat.card F = ell ∨ Nat.card F = 9 :=
      claim6_field_order_or_nine ell hFcomm hcharEll hunits
    have hcardBridge :
        Nat.card (nearFieldStar Q P) + 1 = Nat.card F := by
      calc
        Nat.card (nearFieldStar Q P) + 1 = Nat.card Fˣ + 1 := by
          rw [Nat.card_congr unitEquiv.toEquiv]
        _ = Nat.card F := (Nat.card_eq_card_units_add_one F).symm
    refine ⟨?_, claim6_field_sigma_bot
      (HP.map pi) (DP.map pi) (QP.map pi) ell hPO hAbar.D_odd
        hFcomm hcharEll hForder⟩
    exact hForder.imp (hcardBridge.trans ·) (hcardBridge.trans ·)

end PFchapter2
end CFSG.BenderSuzuki
