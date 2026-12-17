module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
public import CFSG.GroupTheory.Fitting.WholeGroupConstruction
public import Mathlib.Tactic.Eqns
public import CFSG.GroupTheory.PCore.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore
public import CFSG.Foundations.MaxOrderThompsonDefs
public import CFSG.Foundations.FullStandardCore

public section

namespace CFSG

open Subgroup

universe u

variable {G : Type*} [Group G]

@[expose] def inSubgroup {G : Type u} [Group G] (F : ∀ (K : Type u) [Group K], Subgroup K)
    (H : Subgroup G) : Subgroup G :=
  (F H).map H.subtype

@[expose] def conjugate (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g⁻¹).toMonoidHom

variable (G) in
@[expose] def IsQuasisimple (Q : Type*) [Group Q] : Prop :=
  Group.IsPerfect Q ∧ IsSimpleGroup (Q ⧸ center Q) ∧
    ∃ a b : Q ⧸ center Q, a * b ≠ b * a

@[expose] def IsComponent (K : Subgroup G) : Prop :=
  IsQuasisimple K ∧ K.IsSubnormal

variable (G) in
@[expose] def layer : Subgroup G :=
  WholeGroup.layerOf (IsComponent (G := G))

variable (G) in
theorem layer.eq_sSup : layer G = sSup {K : Subgroup G | IsComponent K} :=
  rfl

attribute [eqns layer.eq_sSup] layer

variable (G) in
@[expose] def generalizedFitting : Subgroup G :=
  WholeGroup.fstarOf (layer G)

variable (G) in
theorem generalizedFitting.eq_sup : generalizedFitting G = fittingSubgroup G ⊔ layer G :=
  rfl

attribute [eqns generalizedFitting.eq_sup] generalizedFitting

@[expose] def IsCComponent (L : Subgroup G) : Prop :=
  L ≠ ⊥ ∧ ⁅L, L⁆ = L ∧ L.IsSubnormal ∧
    ∀ K : Subgroup G, K < L → K ≠ ⊥ → ⁅K, K⁆ = K → ¬ K.IsSubnormal

@[expose] def IsPComponent {X : Type*} [Group X] (p : ℕ) (L : Subgroup X) : Prop :=
  ∃ K : Subgroup (X ⧸ pPrimeCore p X), IsComponent K ∧ L.IsSubnormal ∧
    L.map (QuotientGroup.mk' (pPrimeCore p X)) = K ∧
    ∀ J : Subgroup X, J < L → J.IsSubnormal → J.map (QuotientGroup.mk' (pPrimeCore p X)) ≠ K

variable (G) in
@[expose] def pLayer (p : ℕ) : Subgroup G :=
  sSup {L : Subgroup G | IsPComponent p L}

variable (G) in
@[expose] def solvableRadical : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

variable (G) in
@[expose] def perfectResidual : Subgroup G :=
  ⨅ n : ℕ, Subgroup.derivedSeries G n

@[expose] noncomputable def pRank (p : ℕ) (H : Type*) [Group H] : ℕ :=
  sSup {r : ℕ | ∃ A : Subgroup H, IsElementaryAbelian p A ∧ Nat.card A = p ^ r}

@[expose] def IsPLocal (p : ℕ) (H : Subgroup G) : Prop :=
  ∃ P : Subgroup G, P ≠ ⊥ ∧ IsPGroup p P ∧ H = normalizer (P : Set G)

@[expose] def IsMaximalTwoLocal (M : Subgroup G) : Prop :=
  IsPLocal 2 M ∧ ∀ H : Subgroup G, M < H → ¬ IsPLocal 2 H

@[expose] def maximalTwoLocalsContaining (X : Set G) : Set (Subgroup G) :=
  {M | IsMaximalTwoLocal M ∧ X ⊆ M}

variable (G) in
@[expose] noncomputable def twoLocalOddRank : ℕ :=
  sSup {r : ℕ | ∃ H : Subgroup G, IsPLocal 2 H ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card G ∧ r = pRank p H}

@[expose] def IsCharacteristicP (p : ℕ) (H : Type*) [Group H] : Prop :=
  centralizer (pCore p H : Set H) ≤ pCore p H

variable (G) in
@[expose] def IsCharacteristicPType (p : ℕ) : Prop :=
  ∀ H : Subgroup G, IsPLocal p H → IsCharacteristicP p H

variable (G) in
@[expose] def IsEvenCharacteristic : Prop :=
  ∀ H : Subgroup G, IsPLocal 2 H → (∃ S : Sylow 2 G, (S : Subgroup G) ≤ H) →
    IsCharacteristicP 2 H

@[expose] def IsStronglyQuasithin (H : Type*) [Group H] : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → pRank p H ≤ 2

@[expose] def IsStronglyEmbedded (M : Subgroup G) : Prop :=
  M ≠ ⊤ ∧ Even (Nat.card M) ∧ ∀ g : G, g ∉ M → Odd (Nat.card ↥(M ⊓ conjugate M g))

@[expose] def IsStronglyClosedIn (S : Subgroup G) (A : Set G) : Prop :=
  A ⊆ S ∧ ∀ a ∈ A, ∀ g : G, g⁻¹ * a * g ∈ S → g⁻¹ * a * g ∈ A

@[expose] def IsTISubset (D : Set G) (L : Subgroup G) : Prop :=
  D.Nonempty ∧ (1 : G) ∉ D ∧ normalizer D = L ∧
    ∀ g : G, g ∉ L → D ∩ (fun x => g⁻¹ * x * g) '' D = ∅

@[expose] def IsStandardSubgroup (L : Subgroup G) : Prop :=
  full_standard% FullStandardCore (IsQuasisimple L) conjugate L

theorem isStandardSubgroup_eq_fullStandardCore (L : Subgroup G) :
    IsStandardSubgroup L = FullStandardCore (IsQuasisimple L) conjugate L :=
  rfl

@[expose] def IsExtraspecialPGroup (p : ℕ) (P : Type*) [Group P] : Prop :=
  IsPGroup p P ∧ commutator P = center P ∧ frattini P = center P ∧ Nat.card (center P) = p

variable (G) in
@[expose] def elemThompsonFamily (p : ℕ) : Set (Subgroup G) :=
  {A | IsElementaryAbelian p A ∧ Nat.card A = p ^ pRank p G}

variable (G) in
@[expose] def elemThompson (p : ℕ) : Subgroup G :=
  sSup (elemThompsonFamily G p)

variable (G) in
@[expose] def elemThompsonCenterTorsion (p : ℕ) : Subgroup G where
  carrier := {z | z ∈ (center (elemThompson G p)).map (elemThompson G p).subtype ∧ z ^ p = 1}
  one_mem' := ⟨one_mem _, one_pow p⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a, ha, rfl⟩, hap⟩ ⟨⟨b, hb, rfl⟩, hbp⟩
    refine ⟨mul_mem (mem_map_of_mem _ ha) (mem_map_of_mem _ hb), ?_⟩
    have hab : Commute (a : G) b :=
      (show Commute b a from mem_center_iff.mp ha b).symm.map (elemThompson G p).subtype
    change (a : G) ^ p = 1 at hap
    change (b : G) ^ p = 1 at hbp
    change ((a : G) * b) ^ p = 1
    rw [hab.mul_pow, hap, hbp, one_mul]
  inv_mem' := by
    rintro _ ⟨hz, hzp⟩
    exact ⟨inv_mem hz, by rw [inv_pow, hzp, inv_one]⟩

section Cores

variable (G)

theorem pCore_eq_piCore [Finite G] (p : ℕ) [Fact p.Prime] :
    pCore p G = piCore {q : Nat.Primes | q.val = p} G := by
  unfold pCore piCore IsPiSubgroup
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [IsPGroup.iff_card]
  constructor
  · rintro ⟨n, hn⟩ q hqN
    rw [hn] at hqN
    exact (Nat.prime_dvd_prime_iff_eq q.2 Fact.out).mp (q.2.dvd_of_dvd_pow hqN)
  · intro h
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      fun {d} hd hdN => h ⟨d, hd⟩ hdN⟩

theorem pPrimeCore_eq_piCore (p : ℕ) [Fact p.Prime] :
    pPrimeCore p G = piCore {q : Nat.Primes | q.val ≠ p} G := by
  unfold pPrimeCore piCore IsPiSubgroup
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  constructor
  · rintro h q hqN rfl
    exact h hqN
  · intro h hp
    exact h ⟨p, Fact.out⟩ hp rfl

theorem oddCore_eq_piCore : oddCore G = piCore {q : Nat.Primes | q.val ≠ 2} G := by
  rw [← pPrimeCore_eq_piCore]
  unfold oddCore pPrimeCore
  congr 1
  ext N
  simp [Nat.coprime_two_left]

end Cores

end CFSG

end

namespace CFSG.QuasithinUnique.Ch1
open scoped MatrixGroups commutatorElement

public theorem isQuasisimple_of_perfect_simple {Q : Type*} [Group Q] (hperf : commutator Q = ⊤)
    (hsimple : IsSimpleGroup (Q ⧸ Subgroup.center Q)) : CFSG.IsQuasisimple Q := by
  refine ⟨Group.isPerfect_def.mpr hperf, hsimple, ?_⟩
  by_contra hab
  push Not at hab
  have hle : commutator Q ≤ Subgroup.center Q := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' (Subgroup.center Q)) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_def,
      hab ((QuotientGroup.mk' (Subgroup.center Q)) x), mul_inv_cancel_right,
      mul_inv_cancel]
  rw [hperf] at hle
  obtain ⟨a, b, hne⟩ := exists_pair_ne (Q ⧸ Subgroup.center Q)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact hne (QuotientGroup.eq.mpr (hle (Subgroup.mem_top _)))

end CFSG.QuasithinUnique.Ch1

namespace CFSG.RankThree.PartOne.S11d

public theorem _root_.CFSG.ComponentClassification.GrSLit.isQuasisimple_of_perfect_of_simple_quot {Q : Type*} [Group Q] (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) : CFSG.IsQuasisimple Q := by
  refine ⟨hperf, hs, ?_⟩
  by_contra hno
  push Not at hno
  have hle : commutator Q ≤ Subgroup.center Q := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def, ← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [← commutatorElement_def, commutatorElement_eq_one_iff_mul_comm]
    exact hno _ _
  rw [hperf.commutator_eq_top, top_le_iff] at hle
  have := hs
  obtain ⟨y, hy⟩ := exists_ne (1 : Q ⧸ Subgroup.center Q)
  obtain ⟨y0, rfl⟩ := QuotientGroup.mk_surjective y
  apply hy
  rw [QuotientGroup.eq_one_iff, hle]
  exact Subgroup.mem_top y0

end CFSG.RankThree.PartOne.S11d

namespace CFSG.Quasithin.H13.L14324
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.ChIJK.burnsideI2BN_mem_conjugate {X : Subgroup G} {g x : G} : x ∈ CFSG.conjugate X g ↔ g * x * g⁻¹ ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    exact ⟨g * x * g⁻¹, hx, by simp [mul_assoc]⟩

end CFSG.Quasithin.H13.L14324

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isCoatom_conjugate {M : Subgroup G} (hM : IsCoatom M) (g : G) : IsCoatom (conjugate M g) :=
  (OrderIso.isCoatom_iff (MulEquiv.mapSubgroup (MulAut.conj g⁻¹)) M).2 hM

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.ComponentClassification.RestrictedStd
open CFSG
open Subgroup
variable {H : Type*} [Group H]

public theorem _root_.CFSG.GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv {X : Subgroup H} {g x : H} :
    x ∈ conjugate X g ↔ g * x * g⁻¹ ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    refine ⟨g * x * g⁻¹, h, ?_⟩
    simp [mul_assoc]

end CFSG.ComponentClassification.RestrictedStd

namespace CFSG.EvenSporadicStandard.Solomon78
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

end CFSG.EvenSporadicStandard.Solomon78

namespace CFSG.LocalCores
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.H13.A7.conjugate_conjugate_eq_conjugate_mul (H : Subgroup G) (a b : G) :
    conjugate (conjugate H a) b = conjugate H (a * b) := by
  unfold conjugate
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.LocalCores

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.conjugate_conjugate_inv' (L : Subgroup G) (g : G) :
    CFSG.conjugate (CFSG.conjugate L g) g⁻¹ = L := by
  have h : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id G := by
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  simp only [CFSG.conjugate, inv_inv, Subgroup.map_map, h, Subgroup.map_id]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.RankThree.PartTwo.Sec13.F135Last

public theorem _root_.CFSG.EvenSporadicStandard.Induction.fi24out_center_bot {I : Type} [Group I] (hQ : IsQuasisimple I) :
    Subgroup.center (I ⧸ Subgroup.center I) = ⊥ := by
  obtain ⟨-, hsimple, a, b, hab⟩ := hQ
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center (I ⧸ Subgroup.center I)) with h | h
  · exact h
  · exfalso
    have hb : b ∈ Subgroup.center (I ⧸ Subgroup.center I) := by
      rw [h]
      exact Subgroup.mem_top b
    exact hab (Subgroup.mem_center_iff.mp hb a)

end CFSG.RankThree.PartTwo.Sec13.F135Last

namespace CFSG.Quasithin.SteinbergBS

public theorem _root_.CFSG.RankThree.GroupTheory.SteinbergBY.le_pRank_of_elementaryAbelian_card {p : ℕ} (hp : 1 < p) {X : Type*} [Group X] [Finite X]
    {E : Subgroup X} (hE : IsElementaryAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) :
    k ≤ pRank p X := by
  refine le_csSup ⟨Nat.card X, ?_⟩ ⟨E, hE, hk⟩
  rintro r ⟨B, -, hB⟩
  calc r ≤ p ^ r := (Nat.lt_pow_self hp).le
    _ = Nat.card B := hB.symm
    _ ≤ Nat.card X := Subgroup.card_le_card_group B

end CFSG.Quasithin.SteinbergBS

namespace CFSG.Quasithin
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Timmesfeld.Bridge.le_solvableRadical' {N : Subgroup G} (hN : N.Normal) (hs : Group.IsSolvable N) :
    N ≤ CFSG.solvableRadical G :=
  le_sSup ⟨hN, hs⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.H13

public theorem pCore_two_le_solvableRadical_828N (X : Type) [Group X] [Finite X] :
    CFSG.pCore 2 X ≤ CFSG.solvableRadical X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (CFSG.pCore 2 X).Normal := CFSG.pCore_normal
  have hp : IsPGroup 2 ↥(CFSG.pCore 2 X) := CFSG.pCore_isPGroup
  have : Group.IsNilpotent ↥(CFSG.pCore 2 X) := hp.isNilpotent
  exact le_sSup ⟨inferInstance, inferInstance⟩

end CFSG.Quasithin.H13

namespace CFSG.RankThree.PartTwo.Sec14.Res6Order
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.SteinbergBS.conjugate_of_mem_normalizer {H : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) : conjugate H g = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (inv_mem hg)

end CFSG.RankThree.PartTwo.Sec14.Res6Order

namespace CFSG.CGT.PushingUpLit.CGT6.Diag.Reduce
open CFSG
open scoped commutatorElement
variable {M : Type} [Group M]

public theorem _root_.CFSG.Quasithin.not_commute_of_isQuasisimple1527d {Y : Subgroup M} (hYq : IsQuasisimple Y)
    (h : ∀ a ∈ Y, ∀ b ∈ Y, a * b = b * a) : False := by
  obtain ⟨-, -, a, b, hab⟩ := hYq
  apply hab
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (h a' a'.2 b' b'.2)

end CFSG.CGT.PushingUpLit.CGT6.Diag.Reduce

namespace CFSG.ClassicalInvolution.Asc77.Lemma52Proof

public theorem not_isComponent_of_comm {Q : Type} [Group Q] (hQ : ∀ x y : Q, x * y = y * x)
    {L : Subgroup Q} : ¬ IsComponent L := by
  rintro ⟨⟨-, -, a, b, hab⟩, -⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext (hQ x y))

end CFSG.ClassicalInvolution.Asc77.Lemma52Proof

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613
open CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.AGL81C.exists_not_comm_of_isComponent_center_eq_bot {K : Subgroup Y} (hK : IsComponent K)
    (hc : Subgroup.center ↥K = ⊥) : ∃ a b : ↥K, a * b ≠ b * a := by
  let e : ↥K ⧸ Subgroup.center ↥K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans (QuotientGroup.quotientBot (G := ↥K))
  obtain ⟨a, b, hab⟩ := hK.1.2.2
  refine ⟨e a, e b, fun h => hab (e.injective ?_)⟩
  rw [map_mul, map_mul]
  exact h

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613

namespace CFSG.LocalCores
open Subgroup

public theorem quasisimple_normal_subgroups {Q : Type*} [Group Q] (hQ : IsQuasisimple Q)
    {N : Subgroup Q} (hN : N.Normal) : N = ⊤ ∨ N ≤ center Q := by
  obtain ⟨hp, hs, -⟩ := hQ
  have := hN.map (QuotientGroup.mk' (center Q)) (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map (QuotientGroup.mk' (center Q))) with
    h | h
  · right
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  · left
    have hsup : N ⊔ center Q = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (center Q)) N
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hZ : ⁅center Q, center Q⁆ = ⊥ :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Subgroup.center_le_centralizer _)
    have hmap : (⊤ : Subgroup Q).map (QuotientGroup.mk' N) =
        (center Q).map (QuotientGroup.mk' N) := by
      rw [← hsup, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
    have hcomm : commutator Q ≤ N := by
      rw [_root_.commutator_def, ← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff,
        Subgroup.map_commutator, hmap, ← Subgroup.map_commutator, hZ, Subgroup.map_bot]
    rw [Group.isPerfect_def] at hp
    exact eq_top_iff.mpr (hp ▸ hcomm)

end CFSG.LocalCores

namespace CFSG.LocalCores

public theorem isQuasisimple_nontrivial {Q : Type*} [Group Q] (hQ : IsQuasisimple Q) : Nontrivial Q := by
  obtain ⟨-, -, a, b, hab⟩ := hQ
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨a * b, b * a, fun h => hab ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h]

end CFSG.LocalCores

namespace CFSG.ComponentClassification.CatFactsL4U4.OutInv

public theorem _root_.CFSG.Quasithin.H13.A5.false_of_isQuasisimple_isSolvable {Q : Type*} [Group Q] (hQ : IsQuasisimple Q)
    (hs : Group.IsSolvable Q) : False := by
  obtain ⟨hperf, -, a, b, hab⟩ := hQ
  have : Nontrivial Q := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim x y]
  exact Group.IsPerfect.not_isSolvable Q hs

end CFSG.ComponentClassification.CatFactsL4U4.OutInv

namespace CFSG.Sporadic.Recognition.LyonsSims

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy {K : Type*} [Group K] (hq : IsQuasisimple K)
    (M : Subgroup K) [M.Normal] : M ≤ Subgroup.center K ∨ M = ⊤ := by
  obtain ⟨hperf, hs, -⟩ := hq
  have hnorm : (M.map (QuotientGroup.mk' (Subgroup.center K))).Normal :=
    Subgroup.Normal.map ‹M.Normal› (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have := hnorm
  rcases hs.eq_bot_or_eq_top_of_normal (M.map (QuotientGroup.mk' (Subgroup.center K))) with h | h
  · left
    intro m hm
    have h1 : QuotientGroup.mk' (Subgroup.center K) m ∈
        M.map (QuotientGroup.mk' (Subgroup.center K)) := Subgroup.mem_map_of_mem _ hm
    rw [h, Subgroup.mem_bot] at h1
    exact (QuotientGroup.eq_one_iff m).mp h1
  · right
    have hsup : M ⊔ Subgroup.center K = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center K)) M
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hle : commutator K ≤ M :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top (N := M)
        (H := Subgroup.center K) hsup
    rw [Group.isPerfect_def.mp hperf] at hle
    exact top_le_iff.mp hle

end CFSG.Sporadic.Recognition.LyonsSims

namespace CFSG.RankThree.PartTwo.Sec11

public theorem fieldCent_not_isSolvable {Q : Type*} [Group Q] (hQ : IsQuasisimple Q) :
    ¬ Group.IsSolvable Q := by
  obtain ⟨-, hs, a, b, hab⟩ := hQ
  intro hsol
  have : Group.IsSolvable (Q ⧸ Subgroup.center Q) := inferInstance
  exact hab ((IsSimpleGroup.comm_iff_isSolvable).mpr this a b)

end CFSG.RankThree.PartTwo.Sec11

namespace CFSG.EvenSporadicStandard.Induction
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.IVK.Proofs2.Ivk95Sp4.not_forall_comm_of_isQuasisimple {L : Subgroup G} (hq : CFSG.IsQuasisimple ↥L) :
    ¬ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := by
  intro h
  obtain ⟨a, b, hab⟩ := hq.2.2
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext (h a' a'.2 b' b'.2))

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.Quasithin.R3c3
variable {X : Type} [Group X]

public theorem _root_.CFSG.w183_center_eq_bot_of_simple_perfect (hs : IsSimpleGroup X) (hp : Group.IsPerfect X) :
    Subgroup.center X = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
  · exact h
  · exfalso
    have hcomm : ∀ a b : X, a * b = b * a := fun a b => by
      have : b ∈ Subgroup.center X := by rw [h]; exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.mp this a
    have : Nontrivial X := hs.toNontrivial
    have : Group.IsPerfect X := hp
    exact Group.IsPerfect.not_isSolvable (G := X) (Group.isSolvable_of_comm hcomm)

end CFSG.Quasithin.R3c3

namespace CFSG.ComponentClassification.GSThmB.Catalog82A10

public theorem ne_bot_of_isPComp {X : Type*} [Group X] {L : Subgroup X} (hL : IsPComponent 2 L) :
    L ≠ ⊥ := by
  obtain ⟨K, hK, -, hLK, -⟩ := hL
  intro h
  rw [h, Subgroup.map_bot] at hLK
  subst hLK
  obtain ⟨a, b, hab⟩ := hK.1.2.2
  apply hab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have : a = b := Subsingleton.elim _ _
  rw [this]

end CFSG.ComponentClassification.GSThmB.Catalog82A10

namespace CFSG.CGT.PushingUpLit.SolK
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ASVolI.burnsideIc_ti_exists_maximal {H : Subgroup G} (hH : IsPLocal 2 H) :
    ∃ M, IsMaximalTwoLocal M ∧ H ≤ M := by
  classical
  obtain ⟨K, hK, hmax⟩ := Set.exists_max_image {K : Subgroup G | IsPLocal 2 K ∧ H ≤ K}
    (fun K => Nat.card K) (Set.toFinite _) ⟨H, hH, le_rfl⟩
  refine ⟨K, ⟨hK.1, fun H' hKH' hH'loc => ?_⟩, hK.2⟩
  have h1 := hmax H' ⟨hH'loc, hK.2.trans hKH'.le⟩
  exact absurd (Subgroup.card_lt_of_lt hKH') (not_lt.2 h1)

end CFSG.CGT.PushingUpLit.SolK

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup

public theorem _root_.CFSG.CGT.PushingUpLit.Glue.mem_normalizer_of_conjugate_eq' {A : Type} [Group A] {S : Subgroup A} {x : A}
    (h : CFSG.conjugate S x = S) : x ∈ normalizer (S : Set A) := by
  have h' : x⁻¹ ∈ normalizer (S : Set A) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    show CFSG.conjugate S x = S
    exact h
  simpa using (Subgroup.inv_mem _ h')

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.Vol2.Ch11.O10
open scoped IsMulCommutative commutatorElement

end CFSG.Quasithin.Vol2.Ch11.O10

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup

public theorem conjugate_eq_normalizer_iff {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    CFSG.conjugate H g = H ↔ g ∈ normalizer (H : Set G) := by
  have hmem : ∀ x : G, x ∈ CFSG.conjugate H g ↔ g * x * g⁻¹ ∈ H := by
    intro x
    unfold CFSG.conjugate
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨h, hh, rfl⟩
      have e : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
      rw [e]
      exact hh
    · intro hx
      exact ⟨g * x * g⁻¹, hx, by group⟩
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    rw [← hmem, h]
  · intro h
    ext x
    rw [hmem, ← h x]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.GSThmB.B5a
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.conjugate_mono_wc {X Y : Subgroup G} (hXY : X ≤ Y) (g : G) :
    conjugate X g ≤ conjugate Y g :=
  map_mono hXY

end CFSG.ComponentClassification.GSThmB.B5a

namespace CFSG
variable {G : Type*} [Group G]

public theorem strong_embedding_involution_centralizers [Finite G] {M : Subgroup G}
    (hM : IsStronglyEmbedded M) {t : G} (htM : t ∈ M) (ht : orderOf t = 2) :
    Subgroup.centralizer {t} ≤ M := by
  intro c hc
  by_contra hcM
  have hodd := hM.2.2 c hcM
  have hct : t * c = c * t := (Subgroup.mem_centralizer_singleton_iff.1 hc).symm
  have htc : t ∈ M ⊓ conjugate M c := by
    refine Subgroup.mem_inf.2 ⟨htM, t, htM, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [mul_assoc, hct, inv_mul_cancel_left]
  have hdvd : orderOf (⟨t, htc⟩ : ↥(M ⊓ conjugate M c)) ∣ Nat.card ↥(M ⊓ conjugate M c) :=
    orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk, ht] at hdvd
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)

end CFSG

namespace CFSG.ClassicalInvolution.Q3.TL4.Vtx
open CFSG
open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem _root_.CFSG.OddStandard.AltStdSec.exists_not_comm_of_isComponent {L : Subgroup Q} (hL : IsComponent L) :
    ∃ a ∈ L, ∃ b ∈ L, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := hL.1.2.2
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨a, a.2, b, b.2, fun h => hab ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext h

end CFSG.ClassicalInvolution.Q3.TL4.Vtx

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod
open Subgroup
open CFSG

public theorem isCharacteristicP_two_centralizer_of_le {F : Type*} [Group F] {z : F} {Q : Subgroup F}
    (hQC : Q ≤ centralizer ({z} : Set F)) (hQp : IsPGroup 2 Q)
    (hnorm : ∀ c ∈ centralizer ({z} : Set F), ∀ q ∈ Q, c * q * c⁻¹ ∈ Q)
    (hcen : ∀ c ∈ centralizer ({z} : Set F), (∀ q ∈ Q, c * q = q * c) → c ∈ Q) :
    IsCharacteristicP 2 ↥(centralizer ({z} : Set F)) := by
  set C := centralizer ({z} : Set F) with hC
  set R : Subgroup C := Q.subgroupOf C with hR
  have hRn : R.Normal := by
    refine ⟨fun r hr g => ?_⟩
    rw [hR, mem_subgroupOf] at hr ⊢
    exact hnorm g g.2 r hr
  have hRp : IsPGroup 2 R := hQp.comap_of_injective C.subtype C.subtype_injective
  have hRle : R ≤ pCore 2 C := le_sSup ⟨hRn, hRp⟩
  intro x hx
  have hxQ : (x : F) ∈ Q := by
    refine hcen x x.2 fun q hq => ?_
    have hmem : (⟨q, hQC hq⟩ : C) ∈ R := by rw [hR, mem_subgroupOf]; exact hq
    have h := mem_centralizer_iff.mp hx _ (hRle hmem)
    exact (congrArg Subtype.val h).symm
  exact hRle (by rw [hR, mem_subgroupOf]; exact hxQ)

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open scoped commutatorElement
variable {W : Type*} [Group W]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.Quasithin.H13.A5.ConfAB

public theorem _root_.CFSG.GH74.L5U5.center_eq_bot_of_isQuasisimple_of_isSimpleGroup {X : Type*} [Group X] (hq : CFSG.IsQuasisimple X)
    (hs : IsSimpleGroup X) : Subgroup.center X = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
  · exact h
  · exfalso
    obtain ⟨-, -, a, b, hab⟩ := hq
    apply hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, h]
    exact Subgroup.mem_top _

end CFSG.Quasithin.H13.A5.ConfAB

namespace CFSG.RankThree.PartTwo.Sec16.ProofDeltaSz166
open CFSG
open scoped commutatorElement
variable {H : Type*} [Group H] [Finite H]

end CFSG.RankThree.PartTwo.Sec16.ProofDeltaSz166

namespace CFSG.Quasithin.RonanF95
open scoped commutatorElement

public theorem isExtraspecial_of_pairing {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    {Z : Subgroup Q} (hZ : Nat.card Z = 2) (hZc : Z ≤ Subgroup.center Q)
    (hcomm : ∀ x y : Q, ⁅x, y⁆ ∈ Z) (hsq : ∀ x : Q, x ^ 2 ∈ Z)
    (hcent : ∀ x : Q, (∀ y : Q, x * y = y * x) → x ∈ Z) (hnab : ∃ x : Q, x ∉ Z) :
    CFSG.IsExtraspecialPGroup 2 Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (IsPGroup 2 Q) := ⟨hQ⟩
  have hcenter : Subgroup.center Q = Z := by
    refine le_antisymm (fun x hx => hcent x fun y => ?_) hZc
    exact (Subgroup.mem_center_iff.mp hx y).symm
  have hcom_le : _root_.commutator Q ≤ Z := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_le.mpr fun x _ y _ => hcomm x y
  have hcom : _root_.commutator Q = Z := by
    refine le_antisymm hcom_le ?_
    obtain ⟨x, hx⟩ := hnab
    have hnc : ¬ ∀ y : Q, x * y = y * x := fun h => hx (hcent x h)
    push Not at hnc
    obtain ⟨y, hy⟩ := hnc
    have hg1 : ⁅x, y⁆ ≠ 1 := fun h => hy (commutatorElement_eq_one_iff_mul_comm.mp h)
    have hgZ : ⁅x, y⁆ ∈ Z := hcomm x y
    have hgc : ⁅x, y⁆ ∈ _root_.commutator Q := by
      rw [_root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hzp : Subgroup.zpowers ⁅x, y⁆ = Z := by
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgZ) ?_
      rw [hZ, Nat.card_zpowers]
      have h2 : orderOf ⁅x, y⁆ ∣ 2 := by
        have := orderOf_dvd_natCard (⟨_, hgZ⟩ : Z)
        rwa [hZ, Subgroup.orderOf_mk] at this
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hg1
      · exact h.ge
    rw [← hzp]
    exact (Subgroup.zpowers_le).mpr hgc
  have hfr : frattini Q = Z := by
    refine le_antisymm ?_ (hcom ▸ CFSG.commutator_le_frattini_of_isPGroup (R := Q) (p := 2))
    rw [CFSG.frattini_eq_closure_commutator_union_powers (p := 2)]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ (hx | ⟨y, rfl⟩)
    · exact hcom_le hx
    · exact hsq y
  refine ⟨hQ, ?_, ?_, ?_⟩
  · rw [hcom, hcenter]
  · rw [hfr, hcenter]
  · rw [hcenter]
    exact hZ

end CFSG.Quasithin.RonanF95

namespace CFSG.LocalAnalysis.SteinbergBV.OneOrTwoLayer
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple [IsSimpleGroup G] (hna : ∃ x y : G, x * y ≠ y * x) :
    CFSG.IsQuasisimple G := by
  obtain ⟨x, y, hxy⟩ := hna
  have hZ : center G = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G) with h | h
    · exact h
    · exact absurd (mem_center_iff.1 (h ▸ mem_top y) x) hxy
  have hperf : Group.IsPerfect G := by
    rw [Group.isPerfect_def]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · exfalso
      have hm : ⁅x, y⁆ ∈ commutator G := commutator_mem_commutator (mem_top x) (mem_top y)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
      exact hxy hm
    · exact h
  let e : G ≃* G ⧸ center G :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZ.symm)
  have : IsSimpleGroup (G ⧸ center G) := e.symm.isSimpleGroup
  refine ⟨hperf, this, e x, e y, fun h => hxy (e.injective ?_)⟩
  rw [map_mul, map_mul, h]

end CFSG.LocalAnalysis.SteinbergBV.OneOrTwoLayer

namespace CFSG.StandardType.KGL

public lemma _root_.CFSG.Quasithin.H13.isQuasisimple_of_mulEquiv_kz3 {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hG : CFSG.IsQuasisimple G) : CFSG.IsQuasisimple H := by
  have he : Subgroup.map (e.toMonoidHom : G →* H) (Subgroup.center G) = Subgroup.center H :=
    Subgroup.map_center_eq e
  have hq : G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H :=
    QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e he
  refine ⟨?_, ?_, ?_⟩
  · have : Group.IsPerfect G := hG.1
    exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  · exact (MulEquiv.isSimpleGroup_congr hq).mp hG.2.1
  · obtain ⟨a, b, hab⟩ := hG.2.2
    refine ⟨hq a, hq b, fun hcon => hab ?_⟩
    exact hq.injective (by rw [map_mul hq a b, map_mul hq b a, hcon])

end CFSG.StandardType.KGL

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement Pointwise
variable {G : Type} [Group G]

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.C116Three
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.Quasithin.C116Three.case3_ne_bot_of_qs {L : Subgroup (MulAut V)} (hq : CFSG.IsQuasisimple ↥L) :
    L ≠ ⊥ := by
  rintro rfl
  obtain ⟨a, b, hab⟩ := hq.2.2
  apply hab
  have hs : ∀ x : (↥(⊥ : Subgroup (MulAut V)) ⧸ Subgroup.center ↥(⊥ : Subgroup (MulAut V))),
      x = 1 := by
    intro x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    have hq1 : q = 1 := Subtype.ext (Subgroup.mem_bot.1 q.2)
    rw [hq1]
    rfl
  rw [hs a, hs b]

end CFSG.Quasithin.C116Three

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp.OmegaAux

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec63PT_not_le_center_of_isQuasisimple {G : Type} [Group G] {L : Subgroup G}
    (hL : CFSG.IsQuasisimple ↥L) : ¬ L ≤ Subgroup.center G := by
  intro h
  obtain ⟨a, b, hab⟩ := hL.2.2
  induction a using QuotientGroup.induction_on with | H x => ?_
  induction b using QuotientGroup.induction_on with | H y => ?_
  apply hab
  have : (x : G) * y = y * (x : G) := (Subgroup.mem_center_iff.mp (h x.2) y).symm
  have h' : x * y = y * x := Subtype.ext this
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h']

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp.OmegaAux

namespace CFSG.Quasithin.E1

public theorem perfect_of_isComponent {P : Type*} [Group P] {L : Subgroup P} (hL : CFSG.IsComponent L) :
    ⁅L, L⁆ = L :=
  Subgroup.isPerfect_iff.mp hL.1.1

end CFSG.Quasithin.E1

namespace CFSG.Quasithin.E1

public theorem _root_.CFSG.Quasithin.E3.component_not_isSolvable {P : Type*} [Group P] {L : Subgroup P}
    (hL : CFSG.IsComponent L) : ¬ Group.IsSolvable L := by
  intro hsolv
  obtain ⟨⟨hperf, -, a, b, hab⟩, -⟩ := hL
  have hnt : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (↥L ⧸ Subgroup.center ↥L) := by
      show Subsingleton (Quotient (QuotientGroup.leftRel (Subgroup.center ↥L)))
      infer_instance
    exact hab (Subsingleton.elim _ _)
  have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial (↥L)
  rw [hperf.commutator_eq_top] at h1
  exact lt_irrefl _ h1

end CFSG.Quasithin.E1

namespace CFSG.RankThree.Classical2

public theorem le_map_perfectResidual {G : Type*} [Group G] {P Y : Subgroup G}
    (hP : Group.IsPerfect P) (hPY : P ≤ Y) : P ≤ (CFSG.perfectResidual Y).map Y.subtype := by
  have hint : Group.IsPerfect (P.subgroupOf Y) := by
    apply Subgroup.isPerfect_iff.mpr
    have hmap := Subgroup.map_commutator (P.subgroupOf Y) (P.subgroupOf Y) Y.subtype
    rw [Subgroup.map_subgroupOf_eq_of_le hPY, Subgroup.isPerfect_iff.mp hP] at hmap
    apply Subgroup.map_injective Y.subtype_injective
    exact hmap.trans (Subgroup.map_subgroupOf_eq_of_le hPY).symm
  have hle : P.subgroupOf Y ≤ CFSG.perfectResidual Y := by
    apply le_iInf
    intro m
    induction m with
    | zero => exact le_top
    | succ m ih =>
      rw [Subgroup.derivedSeries_succ, ← Subgroup.isPerfect_iff.mp hint]
      exact Subgroup.commutator_mono ih ih
  have h2 := Subgroup.map_mono (f := Y.subtype) hle
  rwa [Subgroup.map_subgroupOf_eq_of_le hPY] at h2

end CFSG.RankThree.Classical2

namespace CFSG

public theorem map_eq_one_of_isPerfect_of_commute {P Γ : Type*} [Group P] [Group Γ] [Group.IsPerfect P]
    (f : P →* Γ) (hf : ∀ x y : P, f x * f y = f y * f x) (x : P) : f x = 1 := by
  have hker : commutator P ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hf a b
  exact MonoidHom.mem_ker.mp (hker (Group.IsPerfect.mem_commutator (g := x)))

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA.S2019

public theorem not_isQuasisimple_bot' {G : Type*} [Group G] :
    ¬ CFSG.IsQuasisimple ↥(⊥ : Subgroup G) := by
  rintro ⟨-, -, a, b, hab⟩
  apply hab
  have : Subsingleton (↥(⊥ : Subgroup G) ⧸ Subgroup.center ↥(⊥ : Subgroup G)) :=
    Quotient.instSubsingletonQuotient _
  exact Subsingleton.elim _ _

end CFSG.LocalAnalysis.GLTheoremA.S2019

namespace CFSG.ComponentClassification.HarrisLit

public theorem perfectResidual_map_subtype_eq {Y : Type*} [Group Y] {A B : Subgroup Y} (h : A = B) :
    (perfectResidual ↥A).map A.subtype = (perfectResidual ↥B).map B.subtype := by
  subst h
  rfl

end CFSG.ComponentClassification.HarrisLit

namespace CFSG.SeitzReduction.EPilot
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.mem_conjugate_of_mem_wc {L : Subgroup G} {l : G} (hl : l ∈ L) (g : G) :
    g⁻¹ * l * g ∈ CFSG.conjugate L g :=
  ⟨l, hl, by simp⟩

end CFSG.SeitzReduction.EPilot

namespace CFSG.ComponentClassification.UnbalancedLayer
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type*} [Group H]

public theorem _root_.CFSG.StandardSubgroupAPI.map_conj_eq_conjugate_inv (K : Subgroup H) (g : H) :
    K.map (MulAut.conj g).toMonoidHom = conjugate K g⁻¹ := by
  unfold conjugate
  rw [inv_inv]

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.Quasithin.SmithD37.ClsSz

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.PumpCalc.exists_noncomm_of_isQuasisimple' {X : Type} [Group X] (hq : CFSG.IsQuasisimple X) :
    ∃ x y : X, x * y ≠ y * x := by
  obtain ⟨a, b, hab⟩ := hq.2.2
  induction a using QuotientGroup.induction_on with | H x => ?_
  induction b using QuotientGroup.induction_on with | H y => ?_
  exact ⟨x, y, fun hxy => hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxy])⟩

end CFSG.Quasithin.SmithD37.ClsSz

namespace CFSG.OddStandard.Solomon75.Sec6L51B
open Subgroup
open CFSG
open scoped commutatorElement

public theorem _root_.CFSG.EvenSporadicStandard.Induction.center_eq_bot_of_simple_isQuasisimple_row {Q : Type} [Group Q] [IsSimpleGroup Q] (hq : IsQuasisimple Q) :
    center Q = ⊥ := by
  rcases (inferInstance : (center Q).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hq.2.2
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    apply hab
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, h]
    exact Subgroup.mem_top _

end CFSG.OddStandard.Solomon75.Sec6L51B

namespace CFSG.Quasithin.Insp9
variable {Q : Type*} [Group Q]

public theorem qs_not_commutative (hq : CFSG.IsQuasisimple Q) : ¬ ∀ a b : Q, a * b = b * a := by
  intro h
  obtain ⟨-, -, a, b, hab⟩ := hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h])

end CFSG.Quasithin.Insp9

namespace CFSG.StandardType.TwoThreeOrth

public theorem center_ne_top_of_isQuasisimple {Q : Type*} [Group Q] (hQ : CFSG.IsQuasisimple Q) :
    Subgroup.center Q ≠ ⊤ := by
  intro htop
  obtain ⟨-, -, a, b, hab⟩ := hQ
  apply hab
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y =>
      have hx : x ∈ Subgroup.center Q := htop ▸ Subgroup.mem_top x
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, (Subgroup.mem_center_iff.mp hx y)]

end CFSG.StandardType.TwoThreeOrth

namespace CFSG.GH74.Generic.BProg.B3.KG531Red
open Subgroup
open CFSG
open scoped MatrixGroups

public theorem _root_.CFSG.RankThree.PartOne.not_le_center_of_isQuasisimple' {X : Type*} [Group X] {J : Subgroup X}
    (hJ : IsQuasisimple J) : ¬ J ≤ center X := by
  intro hJZ
  obtain ⟨-, -, a, b, hab⟩ := hJ
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  have h : a * b = b * a := Subtype.ext (mem_center_iff.mp (hJZ a.2) b).symm
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h]

end CFSG.GH74.Generic.BProg.B3.KG531Red

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section12.KbarListThree
open Subgroup

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Item434CharThree.center_eq_bot_of_quasisimple_quotient {K S : Type} [Group K] [Group S] (hq : CFSG.IsQuasisimple K)
    (e : K ⧸ center K ≃* S) : center S = ⊥ := by
  obtain ⟨-, hs, a, b, hab⟩ := hq
  have h : center (K ⧸ center K) = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right fun ht =>
      hab (mem_center_iff.mp (ht ▸ mem_top b) a)
  rw [← Subgroup.map_center_eq e, h, Subgroup.map_bot]

end CFSG.LocalAnalysis.AGL81TheoremCD.Section12.KbarListThree

namespace CFSG.GH74.AS16
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ASVolI.burnsideI8h_conjugate_eq_iff (H : Subgroup G) (g : G) :
    conjugate H g = H ↔ g ∈ normalizer (H : Set G) := by
  change H.map (MulAut.conj g⁻¹) = H ↔ g ∈ normalizer (H : Set G)
  rw [← Subgroup.mem_normalizer_iff_map_conj_eq]
  exact (normalizer (H : Set G)).inv_mem_iff

end CFSG.GH74.AS16

namespace CFSG.GH74.Uniqueness.SU.K.R6
open Subgroup
open CFSG
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s13_Layer13_component_not_commutative {L : Subgroup H} (hL : IsComponent L) :
    ∃ a b : ↥L, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := hL.1.2.2
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨a, b, fun h => hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h])⟩

end CFSG.GH74.Uniqueness.SU.K.R6

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem e34_comp_ne_bot {C : Subgroup H} (hC : IsComponent C) : C ≠ ⊥ := by
  intro h
  obtain ⟨a, b, hab⟩ := hC.1.2.2
  apply hab
  subst h
  have : Subsingleton (↥(⊥ : Subgroup H) ⧸ Subgroup.center ↥(⊥ : Subgroup H)) :=
    Quotient.instSubsingletonQuotient _
  exact Subsingleton.elim _ _

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.ClassicalInvolution.Q3.TL4
open CFSG
variable {W : Type} [Group W]

public theorem _root_.CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.Ad.not_comm_of_isComponent {Q : Subgroup W} (hQ : CFSG.IsComponent Q) :
    ¬ ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x := by
  intro h
  obtain ⟨a, b, hab⟩ := hQ.1.2.2
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  have hxy : x * y = y * x := Subtype.ext (h x x.2 y y.2)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxy]

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.ASVolI

public theorem burnsideJ4_conjugate_bot {G : Type*} [Group G] (g : G) :
    CFSG.conjugate (⊥ : Subgroup G) g = ⊥ := by
  unfold CFSG.conjugate
  exact Subgroup.map_bot _

end CFSG.ASVolI

namespace CFSG.Quasithin

public theorem isQuasisimple_of_perfect_of_isSimpleGroup {Q : Type*} [Group Q] (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup Q) : CFSG.IsQuasisimple Q := by
  have := hs
  have hnt : Nontrivial Q := hs.toNontrivial
  have hnc : ∃ a b : Q, a * b ≠ b * a := by
    by_contra hcon
    push Not at hcon
    have hc : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      exact Subgroup.mem_centralizer_iff.2 fun y _ => hcon y x
    have h1 : ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ = ⊤ := by
      have := hperf.commutator_eq_top
      rwa [_root_.commutator_def] at this
    rw [h1] at hc
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    exact hx (Subgroup.mem_bot.1 (hc ▸ Subgroup.mem_top x))
  have hZ : Subgroup.center Q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      exact hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)
  let e : (Q ⧸ Subgroup.center Q) ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨hperf, ?_, ?_⟩
  · exact MulEquiv.isSimpleGroup e
  · obtain ⟨a, b, hab⟩ := hnc
    exact ⟨e.symm a, e.symm b, fun h => hab (by
      have := congrArg e h
      simpa using this)⟩

end CFSG.Quasithin

namespace CFSG.CGT.PushingUpLit.CGT6.Diag.Reduce
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem exists_component_noncomm {Y : Subgroup X} (hYq : IsQuasisimple Y) (hYL : Y ≤ layer X) :
    ∃ K : Subgroup X, IsComponent K ∧ ⁅Y, K⁆ ≠ ⊥ := by
  by_contra h
  push Not at h
  have hle : layer X ≤ Subgroup.centralizer (Y : Set X) := by
    refine sSup_le fun K hK => ?_
    have := h K hK
    rw [Subgroup.commutator_comm] at this
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp this
  have hYC : Y ≤ Subgroup.centralizer (Y : Set X) := hYL.trans hle
  obtain ⟨-, -, a, b, hab⟩ := hYq
  apply hab
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  exact (Subgroup.mem_centralizer_iff.mp (hYC a'.2) b' b'.2).symm

end CFSG.CGT.PushingUpLit.CGT6.Diag.Reduce

namespace CFSG.RankThree.PartTwo.Sec10

public theorem ks_perfectResidual_le_ker {G A : Type*} [Group G] [CommGroup A] (φ : G →* A) :
    perfectResidual G ≤ φ.ker := by
  refine (iInf_le _ 1).trans ?_
  rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  rw [MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)]

end CFSG.RankThree.PartTwo.Sec10

namespace CFSG.RankThree.PartOne.FixedRank36

public theorem isExtraspecialPGroup_of_equiv {p : ℕ} {M N : Type*} [Group M] [Group N] (e : M ≃* N)
    (h : IsExtraspecialPGroup p M) : IsExtraspecialPGroup p N := by
  obtain ⟨hp, hcomm, hfrat, hcard⟩ := h
  have hcen : (Subgroup.center M).map e.toMonoidHom = Subgroup.center N := by
    ext x
    rw [Subgroup.mem_map_equiv, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro hx g
      apply e.symm.injective
      rw [map_mul, map_mul]
      exact hx (e.symm g)
    · intro hx g
      apply e.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
      exact hx (e g)
  have hc : (commutator M).map e.toMonoidHom = commutator N := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hf : (frattini M).map e.toMonoidHom = frattini N :=
    OrderIso.map_radical (MulEquiv.mapSubgroup e)
  refine ⟨hp.of_equiv e, ?_, ?_, ?_⟩
  · rw [← hc, hcomm, hcen]
  · rw [← hf, hfrat, hcen]
  · rw [← hcen, Subgroup.card_map_of_injective e.injective, hcard]

end CFSG.RankThree.PartOne.FixedRank36

namespace CFSG.GH74.Generic.S1.Exo
open CFSG
open Subgroup
open scoped commutatorElement
variable {H : Type*} [Group H]

public theorem nb_false_of_comm_self {K : Subgroup H} (hK : IsQuasisimple ↥K)
    (h : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) : False := by
  obtain ⟨_, _, a, b, hab⟩ := hK
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (h a' a'.2 b' b'.2)

end CFSG.GH74.Generic.S1.Exo

namespace CFSG.CGT.PushingUpLit.SolK
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isPLocal_two_conj {H : Subgroup G} (hH : IsPLocal 2 H) (g : G) :
    IsPLocal 2 (H.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨P, hP, hP2, hHP⟩ := hH
  refine ⟨P.map (MulAut.conj g).toMonoidHom,
    fun h => hP ((Subgroup.map_eq_bot_iff_of_injective P (MulAut.conj g).injective).mp h),
    hP2.map _, ?_⟩
  rw [hHP, Subgroup.map_equiv_normalizer_eq]

end CFSG.CGT.PushingUpLit.SolK

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage1.Thm3.Sec8.conjugate_card (H : Subgroup G) (g : G) :
    Nat.card (CFSG.conjugate H g) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g⁻¹).toMonoidHom
    (MulEquiv.injective _)).toEquiv).symm

end CFSG.GF2Type.CenterFour

namespace CFSG.RankThree.PartTwo.Sec14
open CFSG
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem conjugate_ne_bot_of_ne_bot {H : Subgroup X} (hH : H ≠ ⊥) (x : X) : conjugate H x ≠ ⊥ :=
  fun h => hH ((Subgroup.map_eq_bot_iff_of_injective H (MulAut.conj x⁻¹).injective).mp h)

end CFSG.RankThree.PartTwo.Sec14

namespace CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs

public theorem exists_max_rank_elemAbelian (S : Type*) [Group S] [Finite S] :
    ∃ A : Subgroup S, IsElementaryAbelian 2 A ∧ Nat.card A = 2 ^ pRank 2 S := by
  have hne : {r : ℕ | ∃ A : Subgroup S, IsElementaryAbelian 2 A ∧ Nat.card A = 2 ^ r}.Nonempty :=
    ⟨0, Subgroup.zpowers (1 : S), IsElementaryAbelian.zpowers_of_pow_eq_one (one_pow 2), by
      rw [Nat.card_zpowers, orderOf_one, pow_zero]⟩
  have hbdd : BddAbove {r : ℕ | ∃ A : Subgroup S, IsElementaryAbelian 2 A ∧ Nat.card A = 2 ^ r} := by
    refine ⟨Nat.card S, ?_⟩
    rintro r ⟨B, -, hB⟩
    have h1 : Nat.card B ≤ Nat.card S := Subgroup.card_le_card_group B
    rw [hB] at h1
    exact le_trans (Nat.lt_two_pow_self).le h1
  obtain ⟨A, hA, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, hA, hcard⟩

end CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs

namespace CFSG.QuasithinUnique.Setup.X1

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.a10t1_sub_quasi_ne_bot {G : Type*} [Group G] {L : Subgroup G}
    (hq : CFSG.IsQuasisimple ↥L) : L ≠ ⊥ := by
  intro h
  have hsub : Subsingleton ↥L := ⟨fun x y => Subtype.ext
    ((Subgroup.mem_bot.1 (h ▸ x.2)).trans (Subgroup.mem_bot.1 (h ▸ y.2)).symm)⟩
  obtain ⟨a, b, hab⟩ := hq.2.2
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (congrArg QuotientGroup.mk (Subsingleton.elim _ _))

end CFSG.QuasithinUnique.Setup.X1

namespace CFSG.GH74.Uniqueness.SU.K.R4
open Subgroup
open CFSG
variable {H : Type} [Group H]

public theorem _root_.CFSG.OddStandard.AltStdSec.le_layer_of_isComponent {K : Subgroup H} (hK : IsComponent K) : K ≤ layer H :=
  le_sSup (show K ∈ {K : Subgroup H | IsComponent K} from hK)

end CFSG.GH74.Uniqueness.SU.K.R4

namespace CFSG.ComponentClassification.OutcomeLocal
open Subgroup
variable {F : Type*} {A : Type*} [Group F] [Group A]

public theorem _root_.CFSG.GH74.GLS.Stage1.Thm2.Recip.IG327B.map_conjugate' (η : F →* A) (H : Subgroup F) (g : F) :
    (CFSG.conjugate H g).map η = CFSG.conjugate (H.map η) (η g) := by
  unfold CFSG.conjugate
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end CFSG.ComponentClassification.OutcomeLocal

namespace CFSG.ComponentClassification.CatFactsSp4
open Subgroup
variable {G : Type*} [Group G]

end CFSG.ComponentClassification.CatFactsSp4

namespace CFSG.RankThree.PartTwo.Sec20.Res4

public theorem _root_.CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.pRank_congr_transport {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (p : ℕ) [Fact p.Prime] :
    CFSG.pRank p X = CFSG.pRank p Y := by
  unfold CFSG.pRank
  congr 1
  ext r
  constructor
  · rintro ⟨B, hB, hcard⟩
    have := hB
    exact ⟨B.map e.toMonoidHom, CFSG.IsElementaryAbelian.map (p := p) (A := B) e.toMonoidHom,
      by rw [Subgroup.card_map_of_injective e.injective, hcard]⟩
  · rintro ⟨B, hB, hcard⟩
    have := hB
    exact ⟨B.map e.symm.toMonoidHom,
      CFSG.IsElementaryAbelian.map (p := p) (A := B) e.symm.toMonoidHom,
      by rw [Subgroup.card_map_of_injective e.symm.injective, hcard]⟩

end CFSG.RankThree.PartTwo.Sec20.Res4

namespace CFSG.LocalAnalysis.ComponentInitial.CentralQuotientLift

public theorem exists_mul_ne_of_isComponent {G : Type*} [Group G] {B : Subgroup G}
    (hB : CFSG.IsComponent B) : ∃ x y : B, x * y ≠ y * x := by
  obtain ⟨-, -, a, b, hab⟩ := hB.1
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨x, y, fun h => hab (by rw [← QuotientGroup.mk_mul, h, QuotientGroup.mk_mul])⟩

end CFSG.LocalAnalysis.ComponentInitial.CentralQuotientLift

namespace CFSG.GF2Type.Aschbacher1976Full.HS.BL
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Back.conjugate_le_conjugate' {A B : Subgroup G} (h : A ≤ B) (g : G) : conjugate A g ≤ conjugate B g :=
  Subgroup.map_mono h

end CFSG.GF2Type.Aschbacher1976Full.HS.BL

namespace CFSG.OddStandard.SmallF3.Omega

public lemma s888_conjugate_injective {Y : Type*} [Group Y] (g : Y) :
    Function.Injective fun H : Subgroup Y => CFSG.conjugate H g := by
  intro A B h
  exact Subgroup.map_injective (MulAut.conj g⁻¹).injective h

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.GSLit
open CFSG
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.card_conjugate_wc (X : Subgroup G) (g : G) : Nat.card (conjugate X g) = Nat.card X :=
  card_map_of_injective (MulAut.conj g⁻¹).injective

end CFSG.ComponentClassification.GSLit

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Back.isPGroup_conjugate' {p : ℕ} {H : Subgroup G} (h : IsPGroup p ↥H) (g : G) : IsPGroup p ↥(conjugate H g) :=
  h.map _

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.ASVolI

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5b517_conjugate_inf {G : Type} [Group G] (A B : Subgroup G) (t : G) :
    CFSG.conjugate (A ⊓ B) t = CFSG.conjugate A t ⊓ CFSG.conjugate B t := by
  unfold CFSG.conjugate
  exact Subgroup.map_inf _ _ _ (MulAut.conj t⁻¹).injective

end CFSG.ASVolI

namespace CFSG.Quasithin.H13.A6.A6Gen
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Prop51Ns.normal_le_center_or_eq_top_aux {Q : Type*} [Group Q] (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) (N : Subgroup Q) (hN : N.Normal) :
    N ≤ Subgroup.center Q ∨ N = ⊤ := by
  let qt := QuotientGroup.mk' (Subgroup.center Q)
  have hnormal : (N.map qt).Normal := Subgroup.Normal.map hN qt (QuotientGroup.mk'_surjective _)
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · left
    have hkernel : N ≤ qt.ker := N.map_eq_bot_iff.mp hbot
    change N ≤ (QuotientGroup.mk' (Subgroup.center Q)).ker at hkernel
    simpa only [QuotientGroup.ker_mk'] using hkernel
  · right
    have hsup : N ⊔ Subgroup.center Q = ⊤ := by
      have hcomap := Subgroup.comap_map_eq qt N
      rw [htop, Subgroup.comap_top, QuotientGroup.ker_mk'] at hcomap
      exact hcomap.symm
    have hderived : commutator Q ≤ N :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup
    rw [Group.IsPerfect.commutator_eq_top] at hderived
    exact top_unique hderived

end CFSG.Quasithin.H13.A6.A6Gen

namespace CFSG.RankThree.PartTwo.Sec15.ThmC

public theorem thmc_center_eq_bot {Q : Type} [Group Q] (hq : CFSG.IsQuasisimple Q)
    (hs : IsSimpleGroup Q) : Subgroup.center Q = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
  · exact h
  · exfalso
    obtain ⟨-, hsq, -⟩ := hq
    have hnt : Nontrivial (Q ⧸ Subgroup.center Q) := hsq.toNontrivial
    have hsub : Subsingleton (Q ⧸ Subgroup.center Q) := by
      rw [h]; exact QuotientGroup.subsingleton_quotient_top
    exact (not_nontrivial_iff_subsingleton.mpr hsub) hnt

end CFSG.RankThree.PartTwo.Sec15.ThmC

namespace CFSG.ComponentClassification.Foote5.SolMax
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ComponentClassification.SolMax.ne_bot_of_isQuasisimple_coreQuot {V : Subgroup G} (hVq : IsQuasisimple (↥V ⧸ pPrimeCore 2 ↥V)) :
    V ≠ ⊥ := by
  rintro rfl
  obtain ⟨-, -, a, b, hab⟩ := hVq
  apply hab
  have : Subsingleton (↥(⊥ : Subgroup G) ⧸ pPrimeCore 2 ↥(⊥ : Subgroup G)) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
    rw [Subsingleton.elim x y]
  have : Subsingleton ((↥(⊥ : Subgroup G) ⧸ pPrimeCore 2 ↥(⊥ : Subgroup G)) ⧸
      center (↥(⊥ : Subgroup G) ⧸ pPrimeCore 2 ↥(⊥ : Subgroup G))) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
    rw [Subsingleton.elim x y]
  exact Subsingleton.elim _ _

end CFSG.ComponentClassification.Foote5.SolMax

namespace CFSG.ComponentClassification.GHarris
open CFSG
open Subgroup

public theorem isCharacteristicP_of_normal_le {Y : Type*} [Group Y] {Q : Subgroup Y} (hQn : Q.Normal)
    (hQ : IsPGroup 2 Q) (hC : centralizer (Q : Set Y) ≤ Q) : IsCharacteristicP 2 Y := by
  unfold IsCharacteristicP
  have hQP : Q ≤ pCore 2 Y := le_sSup ⟨hQn, hQ⟩
  exact (centralizer_le hQP).trans (hC.trans hQP)

end CFSG.ComponentClassification.GHarris

namespace CFSG.ComponentClassification.GHarris
open CFSG
open Subgroup

public theorem isCharacteristicP_two_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsCharacteristicP 2 A) : IsCharacteristicP 2 B := by
  unfold IsCharacteristicP at h ⊢
  intro b hb
  rw [← pCore_map_iso 2 e] at hb ⊢
  refine ⟨e.symm b, h ?_, by simp⟩
  rw [mem_centralizer_iff] at hb ⊢
  intro a ha
  have h1 := hb (e a) ⟨a, ha, rfl⟩
  apply e.injective
  simpa using h1

end CFSG.ComponentClassification.GHarris

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput
open scoped commutatorElement

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.ff_isQuasisimple_of_simple {S : Type} [Group S] (hs : IsSimpleGroup S)
    (hnc : ∃ a b : S, a * b ≠ b * a) : CFSG.IsQuasisimple S := by
  have hcomm : commutator S = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      apply hab
      have : ⁅a, b⁆ ∈ commutator S := Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
        (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp this
    · exact h
  have hcenter : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      apply hab
      have : a ∈ Subgroup.center S := by rw [h]; exact Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp this b).symm
  have e : S ⧸ Subgroup.center S ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans QuotientGroup.quotientBot
  refine ⟨Group.isPerfect_def.mpr hcomm, (MulEquiv.isSimpleGroup_congr e).mpr hs, ?_⟩
  obtain ⟨a, b, hab⟩ := hnc
  exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩

end CFSG.HardMathSupport.Cooperstein.Coordinator.LieInput

namespace CFSG.LocalAnalysis.RankThreeUC.S15.R1511C
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.EvenSporadicStandard.Co3Std.CentT.isQuasisimple_of_isSimpleGroup_nonab {S : Type} [Group S] [IsSimpleGroup S]
    (h : ∃ a b : S, a * b ≠ b * a) : CFSG.IsQuasisimple S := by
  have hZ : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h' | h'
    · exact h'
    · obtain ⟨a, b, hab⟩ := h
      exact absurd ((Subgroup.mem_center_iff.mp (h' ▸ Subgroup.mem_top b)) a) hab
  have e : S ⧸ Subgroup.center S ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨?_, e.isSimpleGroup, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with h' | h'
    · obtain ⟨a, b, hab⟩ := h
      have h1 : ⁅a, b⁆ = 1 := by
        rw [← Subgroup.mem_bot, ← h']
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact absurd (commutatorElement_eq_one_iff_mul_comm.mp h1) hab
    · exact ⟨h'⟩
  · obtain ⟨a, b, hab⟩ := h
    exact ⟨e.symm a, e.symm b, fun hh => hab (e.symm.injective (by rw [map_mul, map_mul, hh]))⟩

end CFSG.LocalAnalysis.RankThreeUC.S15.R1511C

namespace CFSG.ComponentClassification.CatFC.DS81

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S2019.not_isQuasisimple_of_comm' {Q : Type*} [Group Q] (h : ∀ a b : Q, a * b = b * a) :
    ¬ IsQuasisimple Q := by
  rintro ⟨-, -, a, b, hab⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h a b])

end CFSG.ComponentClassification.CatFC.DS81

namespace CFSG.GH74.GLS.Balance

public theorem commute_of_mem_conjugate {H : Type*} [Group H] {A : Subgroup H} (g : H)
    (hA : ∀ s ∈ A, ∀ t ∈ A, s * t = t * s) :
    ∀ x ∈ conjugate A g, ∀ y ∈ conjugate A g, x * y = y * x := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [← map_mul, ← map_mul, hA s hs t ht]

end CFSG.GH74.GLS.Balance

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613
open CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613

namespace CFSG.RankThree.PartTwo.Sec20
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.normalizer_eq_of_maximal {M V : Subgroup G} (hM : IsMaximalTwoLocal M) (hV1 : V ≠ ⊥)
    (hV2 : IsPGroup 2 V) (hMV : M ≤ Subgroup.normalizer (V : Set G)) :
    Subgroup.normalizer (V : Set G) = M := by
  by_contra hne
  exact hM.2 _ (lt_of_le_of_ne hMV (Ne.symm hne)) ⟨V, hV1, hV2, rfl⟩

end CFSG.RankThree.PartTwo.Sec20

namespace CFSG.ComponentClassification.UnbalancedCorr
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ComponentClassification.GSThmB.conjugate_zpowers' (x g : G) : conjugate (zpowers x) g = zpowers (g⁻¹ * x * g) := by
  show (zpowers x).map (MulAut.conj g⁻¹).toMonoidHom = _
  rw [MonoidHom.map_zpowers]
  congr 1
  show g⁻¹ * x * g⁻¹⁻¹ = _
  rw [inv_inv]

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.ComponentClassification.UnbalancedCorr
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_normalizer (A : Subgroup G) (g : G) :
    conjugate (normalizer (A : Set G)) g = normalizer (conjugate A g : Set G) :=
  map_equiv_normalizer_eq A (MulAut.conj g⁻¹)

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.ComponentClassification.UnbalancedCorr
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5b_conjugate_sup (A B : Subgroup G) (g : G) :
    conjugate (A ⊔ B) g = conjugate A g ⊔ conjugate B g :=
  Subgroup.map_sup A B _

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.ComponentClassification.UnbalancedCorr
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_pPrimeCore (K : Subgroup G) (g : G) :
    conjugate ((pPrimeCore 2 ↥K).map K.subtype) g =
      (pPrimeCore 2 ↥(conjugate K g)).map (conjugate K g).subtype := by
  let φ := MulAut.conj g⁻¹
  let e : K ≃* K.map φ.toMonoidHom := K.equivMapOfInjective φ.toMonoidHom φ.injective
  have hcomm : φ.toMonoidHom.comp K.subtype = (K.map φ.toMonoidHom).subtype.comp e.toMonoidHom := by
    ext j
    rfl
  show ((pPrimeCore 2 ↥K).map K.subtype).map φ.toMonoidHom = _
  rw [map_map, hcomm, ← map_map, pPrimeCore_map_iso 2 e]
  rfl

end CFSG.ComponentClassification.UnbalancedCorr

namespace CFSG.ComponentClassification.UnbalancedLayer
open CFSG
open Subgroup
variable {H : Type*} [Group H]

public theorem _root_.CFSG.SeitzReduction.F4Pilot.conjugate_sup_eq_sup_conjugate (A B : Subgroup H) (g : H) :
    conjugate (A ⊔ B) g = conjugate A g ⊔ conjugate B g := by
  unfold conjugate
  exact map_sup A B _

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.Goldschmidt.G75

public theorem _root_.CFSG.Quasithin.E2.E22N.E111R.ne_bot_of_isComponent' {Q : Type*} [Group Q] {L : Subgroup Q}
    (hL : CFSG.IsComponent L) : L ≠ ⊥ := by
  intro h
  obtain ⟨a, b, hab⟩ := hL.1.2.2
  apply hab
  have : Subsingleton (L ⧸ Subgroup.center L) := by
    have : Subsingleton L := by
      rw [h]; infer_instance
    exact Quotient.instSubsingletonQuotient _
  exact Subsingleton.elim _ _

end CFSG.Goldschmidt.G75

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K136

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.exists_isPComponent_of_isComponent {X : Type*} [Group X] [Finite X] (p : ℕ)
    {K : Subgroup (X ⧸ CFSG.pPrimeCore p X)} (hK : CFSG.IsComponent K) :
    ∃ L : Subgroup X, CFSG.IsPComponent p L ∧
      L.map (QuotientGroup.mk' (CFSG.pPrimeCore p X)) = K := by
  set π := QuotientGroup.mk' (CFSG.pPrimeCore p X)
  set S : Set (Subgroup X) := {L | L.IsSubnormal ∧ L.map π = K}
  have hS : S.Nonempty := ⟨K.comap π, hK.2.comap π,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K⟩
  obtain ⟨L, hL⟩ := (Set.toFinite S).exists_minimal hS
  refine ⟨L, ⟨K, hK, hL.1.1, hL.1.2, fun J hJL hJsub hJmap => ?_⟩, hL.1.2⟩
  exact not_le_of_gt hJL (hL.2 ⟨hJsub, hJmap⟩ hJL.le)

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K136

namespace CFSG.Asc75
open CFSG
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.H13.A7.relIndex_conjugate_conjugate (P K : Subgroup G) (c : G) :
    (conjugate P c).relIndex (conjugate K c) = P.relIndex K := by
  unfold conjugate
  exact Subgroup.relIndex_map_map_of_injective P K (MulAut.conj c⁻¹).injective

end CFSG.Asc75

namespace CFSG.ComponentClassification.HarrisLit.L35
open Subgroup

public theorem subsingleton_of_isPerfect_of_isSolvable {A : Type*} [Group A] (hA : Group.IsPerfect A)
    (hs : Group.IsSolvable A) : Subsingleton A := by
  have htop : ∀ k, Subgroup.derivedSeries A k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Subgroup.derivedSeries_succ, ih, ← _root_.commutator_def,
        hA.commutator_eq_top]
  obtain ⟨n, hn⟩ := hs.solvable
  rw [htop] at hn
  exact ⟨fun a b => by
    have ha : a ∈ (⊥ : Subgroup A) := hn ▸ mem_top a
    have hb : b ∈ (⊥ : Subgroup A) := hn ▸ mem_top b
    rw [mem_bot] at ha hb
    rw [ha, hb]⟩

end CFSG.ComponentClassification.HarrisLit.L35

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.Ad
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S2.layer_eq_of_forall_eq {Q : Subgroup X} (hQ : IsComponent Q)
    (hone : ∀ Q' : Subgroup X, IsComponent Q' → Q' = Q) : layer X = Q :=
  le_antisymm (sSup_le fun K hK => (hone K hK).le) (le_sSup hQ)

end CFSG.GH74.GLS.Stage2.Final.Thm6.L2011.Ad

namespace CFSG.OddTranspositions.PartThree.EightOne

public theorem _root_.CFSG.OddTranspositions.oddCore_odd_cfsg {X : Type} [Group X] [Finite X] :
    Odd (Nat.card (CFSG.oddCore X)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : CFSG.oddCore X = CFSG.pPrimeCore 2 X :=
    (CFSG.oddCore_eq_piCore X).trans (CFSG.pPrimeCore_eq_piCore X 2).symm
  rw [h]
  exact Nat.coprime_two_left.mp CFSG.pPrimeCore_coprime_card

end CFSG.OddTranspositions.PartThree.EightOne

namespace CFSG.LocalAnalysis.GorensteinLyons
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.Item211Lie2Proof.le_inSubgroup_pCore_of_normal' {p : ℕ} {Y T : Subgroup G} (hTY : T ≤ Y)
    (hTn : (T.subgroupOf Y).Normal) (hT : IsPGroup p T) :
    T ≤ CFSG.inSubgroup (CFSG.pCore p) Y := by
  have hle : T.subgroupOf Y ≤ CFSG.pCore p Y :=
    le_sSup ⟨hTn, hT.comap_of_injective Y.subtype Y.subtype_injective⟩
  have h := map_mono (f := Y.subtype) hle
  rwa [subgroupOf_map_subtype, inf_of_le_left hTY] at h

end CFSG.LocalAnalysis.GorensteinLyons

namespace CFSG.ComponentClassification.CatalogueU

public theorem oddCore_eq_bot_of_pPrimeCore_two {G : Type*} [Group G]
    (h : CFSG.pPrimeCore 2 G = ⊥) : CFSG.oddCore G = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ((CFSG.oddCore_eq_piCore G).trans (CFSG.pPrimeCore_eq_piCore G 2).symm).trans h

end CFSG.ComponentClassification.CatalogueU

namespace CFSG.EvenSporadicStandard.Induction.Closing
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem nonabelian_quotient_of_quasisimple (hq : CFSG.IsQuasisimple X) :
    ∃ a b : X ⧸ center X, a * b ≠ b * a := hq.2.2

end CFSG.EvenSporadicStandard.Induction.Closing

namespace CFSG.EvenSporadicStandard.Induction.Fi.V3

public theorem _root_.CFSG.GH74.GLS.Stage1.Main.g2_not_solvable_of_quasisimple {Q : Type} [Group Q] (hQ : CFSG.IsQuasisimple Q) :
    ¬ Group.IsSolvable Q := by
  intro hs
  have : Group.IsPerfect Q := hQ.1
  have hsub : Subsingleton Q := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact Group.IsPerfect.not_isSolvable Q hs
  obtain ⟨a, b, hab⟩ := hQ.2.2
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  exact hab (by rw [Subsingleton.elim a' b'])

end CFSG.EvenSporadicStandard.Induction.Fi.V3

namespace CFSG.EvenSporadicStandard.Induction.Hyp
open Subgroup

public theorem not_isSolvable_cq_of_isQuasisimple {X : Type} [Group X] (hq : CFSG.IsQuasisimple X) :
    ¬ Group.IsSolvable (X ⧸ center X) := by
  intro hs
  have : Group.IsPerfect X := hq.1
  have : Group.IsPerfect (X ⧸ center X) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (center X)) QuotientGroup.mk_surjective
  have : IsSimpleGroup (X ⧸ center X) := hq.2.1
  exact Group.IsPerfect.not_isSolvable (X ⧸ center X) hs

end CFSG.EvenSporadicStandard.Induction.Hyp

namespace CFSG.LargeExtraspecial.RepresentationSupport.ExtraspecialTwoQuotientLinearAction
open scoped commutatorElement
variable {E : Type*} [Group E] [Finite E]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.extraspecial_two_sq_mem_center (hE : CFSG.IsExtraspecialPGroup 2 E) (a : E) :
    a ^ 2 ∈ Subgroup.center E := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (IsPGroup 2 E) := ⟨hE.1⟩
  rw [← hE.2.2.1]
  exact CFSG.pth_power_mem_frattini_of_isPGroup (R := E) (p := 2) a

end CFSG.LargeExtraspecial.RepresentationSupport.ExtraspecialTwoQuotientLinearAction

namespace CFSG.RankThree.PartOne.FixedRank36
open scoped commutatorElement
open CFSG
variable {S : Type*} [Group S]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.extraspecial_two_commutatorElement_mem_center (hS : IsExtraspecialPGroup 2 S) (x y : S) :
    ⁅x, y⁆ ∈ Subgroup.center S := by
  rw [← hS.2.1, commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end CFSG.RankThree.PartOne.FixedRank36

namespace CFSG.ASVolI

public theorem RuChoice.fx_conjugate_zpowers {G : Type*} [Group G] (x g : G) :
    CFSG.conjugate (Subgroup.zpowers x) g = Subgroup.zpowers (g⁻¹ * x * g) := by
  unfold CFSG.conjugate
  rw [MonoidHom.map_zpowers]
  simp

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.CentralQuotientLift

public theorem _root_.CFSG.Quasithin.C2Push.commutator_ne_bot_of_isComponent {C : Type*} [Group C] {L : Subgroup C} (hL : IsComponent L) :
    ⁅L, L⁆ ≠ ⊥ := by
  intro hLL
  obtain ⟨hperf, -, a, b, hab⟩ := hL.1
  have hL' : ⁅L, L⁆ = L := Subgroup.isPerfect_iff.mp hperf
  rw [hLL] at hL'
  apply hab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have h1 : ∀ x : L, x = 1 := fun x =>
    Subtype.ext ((Subgroup.eq_bot_iff_forall L).mp hL'.symm (x : C) x.2)
  rw [h1 a, h1 b]

end CFSG.LocalAnalysis.CentralQuotientLift

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open CFSG

public theorem hat_not_isSolvable_of_isQuasisimple {G : Type} [Group G] {X : Subgroup G}
    (hq : IsQuasisimple (↥X ⧸ pPrimeCore 2 ↥X)) : ¬ Group.IsSolvable ↥X := by
  intro hsol
  obtain ⟨hperf, hsimp, -⟩ := hq
  have hsolQ : Group.IsSolvable (↥X ⧸ pPrimeCore 2 ↥X) :=
    Group.isSolvable_of_surjective (f := QuotientGroup.mk' (pPrimeCore 2 ↥X))
      (QuotientGroup.mk'_surjective _)
  have : IsSimpleGroup ((↥X ⧸ pPrimeCore 2 ↥X) ⧸ center (↥X ⧸ pPrimeCore 2 ↥X)) := hsimp
  have hnt : Nontrivial (↥X ⧸ pPrimeCore 2 ↥X) :=
    (QuotientGroup.mk_surjective (s := center (↥X ⧸ pPrimeCore 2 ↥X))).nontrivial
  have := hperf
  exact Group.IsPerfect.not_isSolvable (↥X ⧸ pPrimeCore 2 ↥X) hsolQ

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec11_conjugate_swap {K K' : Subgroup G} {a : G} (haa : a * a = 1)
    (h : CFSG.conjugate K a = K') : CFSG.conjugate K' a = K := by
  rw [← h]
  unfold CFSG.conjugate
  rw [Subgroup.map_map]
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  have hid : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a⁻¹).toMonoidHom =
      MonoidHom.id G := by
    ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hainv,
      MonoidHom.id_apply]
    calc a * (a * x * a) * a = (a * a) * x * (a * a) := by group
      _ = x := by rw [haa]; group
  rw [hid, Subgroup.map_id]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.K3

public theorem perfect_of_quasisimple {Y : Type} [Group Y] {L : Subgroup Y} (h : IsQuasisimple ↥L) :
    ⁅L, L⁆ = L :=
  Subgroup.isPerfect_iff.mp h.1

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.K3

namespace CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore

public theorem _root_.CFSG.RankThree.PartTwo.isCharacteristicP_congr_mulEquiv {A B : Type*} [Group A] [Group B] {p : ℕ} (e : A ≃* B)
    (h : CFSG.IsCharacteristicP p A) : CFSG.IsCharacteristicP p B := by
  unfold CFSG.IsCharacteristicP at h ⊢
  intro b hb
  rw [← CFSG.pCore_map_iso p e] at hb ⊢
  refine ⟨e.symm b, h ?_, by simp⟩
  rw [Subgroup.mem_centralizer_iff] at hb ⊢
  intro a ha
  have h1 := hb (e a) ⟨a, ha, rfl⟩
  apply e.injective
  simpa using h1

end CFSG.ProperTwoGeneratedCore.Lemma37.QuasisimpleCore

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open scoped commutatorElement
variable {X : Type*} {T : Type*} [Group X] [Group T]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433.not_le_ker_of_isQuasisimple_aux (π : X →* T) (hker : π.ker ≤ Subgroup.center X)
    {K : Subgroup X} (hK : CFSG.IsQuasisimple K) : ¬ K ≤ π.ker := by
  intro hKπ
  obtain ⟨-, -, a, b, hab⟩ := hK
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  refine hab ?_
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (Subgroup.mem_center_iff.1 (hker (hKπ x.2)) y).symm

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

namespace CFSG.Quasithin.SmithD37
variable {W : Type} [CommGroup W]

omit [CommGroup W] in
public theorem center_eq_bot_b {Q : Type*} [Group Q] [IsSimpleGroup Q]
    (hq : CFSG.IsQuasisimple Q) : Subgroup.center Q = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
  · exact h
  · exfalso
    obtain ⟨-, -, a, b, hab⟩ := hq
    apply hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have ha : a ∈ Subgroup.center Q := by rw [h]; exact Subgroup.mem_top a
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, (Subgroup.mem_center_iff.mp ha b).symm]

end CFSG.Quasithin.SmithD37

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem w16f_not_abelian_of_isQuasisimple {G : Type*} [Group G] {X : Subgroup G}
    (hX : IsQuasisimple ↥X) : ¬ ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := by
  intro h
  have hc : Subgroup.center ↥X = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (h _ y.2 _ x.2)
  obtain ⟨a, b, hab⟩ := hX.2.1.toNontrivial.exists_pair_ne
  apply hab
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      rw [QuotientGroup.eq, hc]
      trivial

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.H13.Ch4.FFG2

public theorem isSimpleGroup_of_quasisimple {X : Type} [Group X] (hX : CFSG.IsQuasisimple X)
    (hZ : Subgroup.center X = ⊥) : IsSimpleGroup X := by
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hX.2.1
  have : Nontrivial X := by
    obtain ⟨a, b, hab⟩ := hX.2.2
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [Subsingleton.elim a' b'])
  let ι : X ⧸ Subgroup.center X ≃* X :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  exact IsSimpleGroup.isSimpleGroup_of_surjective ι.toMonoidHom ι.surjective

end CFSG.Quasithin.H13.Ch4.FFG2

namespace CFSG.OddStandard.HigherRank.F3

public theorem _root_.CFSG.ComponentClassification.SolMax.FiveFHe.pPrimeCore_two_eq_bot_of_oddCore {Q : Type*} [Group Q] (h : CFSG.oddCore Q = ⊥) :
    pPrimeCore 2 Q = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [CFSG.oddCore_eq_piCore] at h
  rwa [CFSG.pPrimeCore_eq_piCore]

end CFSG.OddStandard.HigherRank.F3

namespace CFSG.Quasithin.H13.U3.P2

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.A312A.not_isPGroup_two_of_quasisimple {Q : Type*} [Group Q] [Finite Q]
    (hq : CFSG.IsQuasisimple Q) : ¬ IsPGroup 2 Q := by
  intro hp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial Q := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨a, b, hab⟩ := hq.2.2
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [Subsingleton.elim a b])
  have := hq.1
  exact Group.IsPerfect.not_isNilpotent Q hp.isNilpotent

end CFSG.Quasithin.H13.U3.P2

namespace CFSG.CGT.PushingUpLit.ThreeFromEight
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.conjugate_inv_eq_map_conj (H : Subgroup G) (g : G) :
    conjugate H g⁻¹ = H.map (MulAut.conj g).toMonoidHom := by
  unfold conjugate
  rw [inv_inv]

end CFSG.CGT.PushingUpLit.ThreeFromEight

namespace CFSG.GH74.GLS.C3.Layer1.U1a
open Subgroup
variable {G : Type} [Group G] [Finite G] {Q : Subgroup G}

omit [Finite G] in
public theorem conj_mul_mem_of_mem_conjugate {g y : G} (hy : y ∈ CFSG.conjugate Q g) :
    g * y * g⁻¹ ∈ Q := by
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hy
  simpa [MulAut.conj_apply, mul_assoc] using hq

end CFSG.GH74.GLS.C3.Layer1.U1a

namespace CFSG.Quasithin.H13

public theorem conjugate_eq_self_of_mem {G : Type} [Group G] {L : Subgroup G} {l : G} (hl : l ∈ L) :
    CFSG.conjugate L l = L :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer (L.inv_mem hl))

end CFSG.Quasithin.H13

namespace CFSG.ComponentClassification.GrSLit.GrS5
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49.Ctx49.irred_conjugate_comm (A B : Subgroup G) (x : G) :
    conjugate ⁅A, B⁆ x = ⁅conjugate A x, conjugate B x⁆ :=
  map_commutator _ _ _

end CFSG.ComponentClassification.GrSLit.GrS5

namespace CFSG.RankThree.PartTwo.Sec4.Census

public theorem _root_.CFSG.Quasithin.S153G93D.isSimpleGroup_of_quasisimple_center {X : Type*} [Group X] (hq : IsQuasisimple X)
    (hZ : Subgroup.center X = ⊥) : IsSimpleGroup X := by
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hq.2.1
  exact ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.RankThree.PartTwo.Sec4.Census

namespace CFSG.LocalAnalysis.UniquenessCase.UC6
open Subgroup
open scoped commutatorElement

public theorem isQuasisimple_of_simple_uc6b {Q : Type*} [Group Q] (hQ : IsSimpleGroup Q) {x y : Q}
    (hxy : x * y ≠ y * x) : CFSG.IsQuasisimple Q := by
  have hZ : center Q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Q) with h | h
    · exact h
    · exact absurd ((mem_center_iff.1 (h ▸ mem_top y)) x) hxy
  have hperf : Group.IsPerfect Q := by
    rw [Group.isPerfect_def]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator Q) with h | h
    · exfalso
      have h1 : ⁅x, y⁆ ∈ commutator Q := Subgroup.commutator_mem_commutator (mem_top x) (mem_top y)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact hxy h1
    · exact h
  let e : Q ⧸ center Q ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨hperf, e.isSimpleGroup, e.symm x, e.symm y, fun h => hxy ?_⟩
  have := congrArg e h
  simpa using this

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.K62BSplit
open CFSG
open Subgroup

public theorem simple_of_centre {K : Type*} [Group K] (hq : CFSG.IsQuasisimple K) (hZ : center K = ⊥) :
    IsSimpleGroup K ∧ ∃ a b : K, a * b ≠ b * a := by
  obtain ⟨-, hs, a, b, hab⟩ := hq
  let e : K ⧸ center K ≃* K :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨e.symm.isSimpleGroup, e a, e b, fun h' => hab (e.injective ?_)⟩
  rw [map_mul, map_mul, h']

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.K62BSplit

namespace CFSG.Quasithin.B5
open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V] {L : Subgroup (MulAut V)}

omit [Finite V] in
public theorem commutator_L_perfect (hLq : CFSG.IsQuasisimple ↥L) : ⁅L, L⁆ = L := by
  have : Group.IsPerfect ↥L := hLq.1
  exact Subgroup.commutator_eq_self

end CFSG.Quasithin.B5

namespace CFSG.ClassicalInvolution.Q3.TL4.S289
open CFSG
open scoped commutatorElement
variable {Q : Type} [Group Q]

public theorem isQuasisimple_of_perfect (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) : CFSG.IsQuasisimple Q := by
  refine ⟨hperf, hs, ?_⟩
  by_contra hno
  push Not at hno
  have hle : commutator Q ≤ Subgroup.center Q := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def, ← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [← commutatorElement_def, commutatorElement_eq_one_iff_mul_comm]
    exact hno _ _
  rw [hperf.commutator_eq_top, top_le_iff] at hle
  obtain ⟨y, hy⟩ := exists_ne (1 : Q ⧸ Subgroup.center Q)
  obtain ⟨y0, rfl⟩ := QuotientGroup.mk_surjective y
  apply hy
  rw [QuotientGroup.eq_one_iff, hle]
  exact Subgroup.mem_top y0

end CFSG.ClassicalInvolution.Q3.TL4.S289

namespace CFSG.GroupTheory
open Subgroup
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.ComponentClassification.LiteratureLocal.conjugate_mono' {A B : Subgroup G} (x : G) (h : A ≤ B) :
    CFSG.conjugate A x ≤ CFSG.conjugate B x :=
  Subgroup.map_mono h

end CFSG.GroupTheory

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1LayerAux

public theorem perfectResidual_eq_top_of_perfect {X : Type*} [Group X] (hX : Group.IsPerfect X) :
    CFSG.perfectResidual X = ⊤ := by
  have := hX
  unfold CFSG.perfectResidual
  simp [Group.IsPerfect.derivedSeries_eq_top]

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductN1LayerAux

namespace CFSG.LargeExtraspecial.S8
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem exists_mul_ne_of_extraspecial {N : Subgroup X} (hN : CFSG.IsExtraspecialPGroup 2 N) :
    ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x := by
  by_contra h
  push Not at h
  have hcomm : commutator N = ⊥ := by
    rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [mem_centralizer_iff]
    intro y _
    exact Subtype.ext (h y y.2 x x.2)
  have hc := hN.2.2.2
  rw [← hN.2.1, hcomm, card_bot] at hc
  exact absurd hc (by norm_num)

end CFSG.LargeExtraspecial.S8

namespace CFSG.GH74.E2.Box

public theorem exists_ne_one_of_quasisimple {Q : Type*} [Group Q] (h : CFSG.IsQuasisimple Q) :
    ∃ x : Q, x ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, b, hab⟩ := h.2.2
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [hcon a', hcon b']

end CFSG.GH74.E2.Box

namespace CFSG.RankThree.PartTwo.Sec4.Item4443SL
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_perfectResidual_of_commutator_eq {Y : Type*} [Group Y] {K : Subgroup Y}
    (hK : ⁅K, K⁆ = K) : K ≤ CFSG.perfectResidual Y := by
  refine le_iInf fun n => ?_
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, ← hK]
    exact commutator_mono ih ih

end CFSG.RankThree.PartTwo.Sec4.Item4443SL

namespace CFSG.LocalAnalysis.SteinbergBV.ConstantRank
open Subgroup
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.conjugate_inf_wc (H K : Subgroup G) (g : G) :
    CFSG.conjugate (H ⊓ K) g = CFSG.conjugate H g ⊓ CFSG.conjugate K g :=
  Subgroup.map_inf _ _ _ (MulAut.conj g⁻¹).injective

end CFSG.LocalAnalysis.SteinbergBV.ConstantRank

namespace CFSG.RankThree.PartTwo.Sec21.Item211Lie2Proof
open CFSG
open scoped commutatorElement
variable {M : Type} {M' : Type} [Group M] [Group M'] (Ψ : M ≃* M')

public theorem map_inSubgroup_pCore_mulEquiv (H : Subgroup M) :
    (inSubgroup (CFSG.pCore 2) H).map Ψ.toMonoidHom =
      inSubgroup (CFSG.pCore 2) (H.map Ψ.toMonoidHom) := by
  unfold inSubgroup
  have e : Ψ.toMonoidHom = (Ψ : M →* M') := rfl
  rw [e, ← CFSG.pCore_map_iso 2 (Ψ.subgroupMap H), Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.RankThree.PartTwo.Sec21.Item211Lie2Proof

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L20

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Thm1.exists_pComponent_of_quotient_component {X : Type} [Group X] [Finite X]
    {K : Subgroup (X ⧸ pPrimeCore 2 X)} (hK : IsComponent K) :
    ∃ J : Subgroup X, IsPComponent 2 J ∧ J.map (QuotientGroup.mk' (pPrimeCore 2 X)) = K := by
  set π := QuotientGroup.mk' (pPrimeCore 2 X) with hπ
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  let 𝒮 : Set (Subgroup X) := {J | J.IsSubnormal ∧ J.map π = K}
  have hne : (K.comap π) ∈ 𝒮 :=
    ⟨hK.2.comap π, Subgroup.map_comap_eq_self_of_surjective hsurj K⟩
  obtain ⟨J, hJ, hmin⟩ := (wellFounded_lt (α := Subgroup X)).has_min 𝒮 ⟨_, hne⟩
  refine ⟨J, ⟨K, hK, hJ.1, hJ.2, fun J' hJ' hsub hmap => hmin J' ⟨hsub, hmap⟩ hJ'⟩, hJ.2⟩

end CFSG.GH74.GLS.Stage2.Final.Thm6.L20

namespace CFSG.ComponentClassification.GrSLit.L34Tw
open CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_le_uu {M K : Subgroup G} {t : G} (hK : K ≤ M) (ht : t ∈ M) :
    conjugate K t ≤ M := by
  rintro _ ⟨k, hk, rfl⟩
  have h1 : t⁻¹ * k * t ∈ M := M.mul_mem (M.mul_mem (M.inv_mem ht) (hK hk)) ht
  simpa using h1

end CFSG.ComponentClassification.GrSLit.L34Tw

namespace CFSG.RankThree.PartTwo.Sec8.Item812Res8

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p21c_perfectResidual_le_commutator (H : Type*) [Group H] :
    perfectResidual H ≤ commutator H := by
  have h := iInf_le (fun i => Subgroup.derivedSeries H i) 1
  rwa [Subgroup.derivedSeries_one] at h

end CFSG.RankThree.PartTwo.Sec8.Item812Res8

namespace CFSG.RankThree.PartOne
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartOne.FieldFix.inSubgroup_perfectResidual_le_self (X : Subgroup G) : inSubgroup perfectResidual X ≤ X :=
  Subgroup.map_subtype_le _

end CFSG.RankThree.PartOne

namespace CFSG.RankThree.GF2n.Stroth80

public theorem map_inSubgroup_pCore_two_equiv {X X' : Type*} [Group X] [Group X'] (e : X ≃* X')
    (H : Subgroup X) :
    (inSubgroup (pCore 2) H).map e.toMonoidHom = inSubgroup (pCore 2) (H.map e.toMonoidHom) := by
  have hH : (pCore 2 ↥H).map (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective).toMonoidHom
      = pCore 2 ↥(H.map e.toMonoidHom) :=
    pCore_map_iso 2 (Subgroup.equivMapOfInjective H e.toMonoidHom e.injective)
  unfold inSubgroup
  rw [Subgroup.map_map, ← hH, Subgroup.map_map]
  rfl

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.PartTwo.Sec4.Item434CharThree

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.false_of_isQuasisimple_of_isSolvable_quotient {X : Type} [Group X] (hq : IsQuasisimple X)
    (hs : Group.IsSolvable (X ⧸ Subgroup.center X)) : False := by
  have : Group.IsPerfect X := hq.1
  have : Group.IsPerfect (X ⧸ Subgroup.center X) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center X))
      (QuotientGroup.mk'_surjective _)
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hq.2.1
  have : Nontrivial (X ⧸ Subgroup.center X) := IsSimpleGroup.toNontrivial
  exact Group.IsPerfect.not_isSolvable (X ⧸ Subgroup.center X) hs

end CFSG.RankThree.PartTwo.Sec4.Item434CharThree

namespace CFSG.ABGDGroups

end CFSG.ABGDGroups

namespace CFSG.Monster.B.CTIB
open Subgroup
variable {E : Type*} [Group E]

public theorem commutator_le_of_isQuasisimple {K : Subgroup E} (hK : CFSG.IsQuasisimple K) :
    K ≤ commutator E := by
  have h := congrArg (Subgroup.map K.subtype) (Group.isPerfect_def.1 hK.1)
  rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  rw [← h, _root_.commutator_def]
  exact Subgroup.commutator_mono le_top le_top

end CFSG.Monster.B.CTIB

namespace CFSG.Quasithin.H13.A5.KGF618

public theorem _root_.CFSG.LocalCores.isQuasisimple_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : CFSG.IsQuasisimple X) : CFSG.IsQuasisimple Y := by
  obtain ⟨hp, hs, a, b, hab⟩ := h
  have hc : (Subgroup.center X).map (e : X →* Y) = Subgroup.center Y := Subgroup.map_center_eq e
  let e' : X ⧸ Subgroup.center X ≃* Y ⧸ Subgroup.center Y := QuotientGroup.congr _ _ e hc
  refine ⟨?_, ?_, e' a, e' b, fun h => hab (e'.injective ?_)⟩
  · rw [Group.isPerfect_def, _root_.commutator_def] at hp ⊢
    rw [← Subgroup.map_top_of_surjective (e : X →* Y) e.surjective, ← Subgroup.map_commutator,
      hp]
  · have := hs
    exact e'.symm.isSimpleGroup
  · rw [map_mul, map_mul, h]

end CFSG.Quasithin.H13.A5.KGF618

namespace CFSG.Monster.B.CTIB
open Subgroup

public theorem subnormal_eq_top_or_le_center {Q : Type*} [Group Q] (hQ : CFSG.IsQuasisimple Q)
    {H : Subgroup Q} (hH : H.IsSubnormal) : H = ⊤ ∨ H ≤ center Q := by
  induction hH with
  | top => exact .inl rfl
  | step H K hHK _ hHn ih =>
    rcases ih with rfl | hK
    · have hN : H.Normal := by
        constructor
        intro n hn g
        have := hHn.conj_mem ⟨n, Subgroup.mem_top n⟩ hn ⟨g, Subgroup.mem_top g⟩
        exact this
      exact CFSG.LocalCores.quasisimple_normal_subgroups hQ hN
    · exact .inr (hHK.trans hK)

end CFSG.Monster.B.CTIB

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem sec5b_mem_of_conjugate_eq {H : Subgroup G} {x : G} (hx : CFSG.conjugate H x = H)
    {a : G} (ha : a ∈ H) : x * a * x⁻¹ ∈ H :=
  ASVolI.ChIJK.burnsideI2BN_mem_conjugate.mp (hx.symm ▸ ha)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open scoped commutatorElement

public theorem not_solvable_of_quasisimple {K : Type} [Group K] [Finite K] (hK : CFSG.IsQuasisimple K) :
    ¬ Group.IsSolvable K := by
  obtain ⟨hperf, hsimple, -⟩ := hK
  have : Group.IsPerfect K := hperf
  have : Nontrivial (K ⧸ center K) := hsimple.toNontrivial
  have : Nontrivial K := Function.Surjective.nontrivial (QuotientGroup.mk'_surjective (center K))
  exact Group.IsPerfect.not_isSolvable K

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.Quasithin.G64

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_exists_noncomm {X : Type*} [Group X] (h : CFSG.IsQuasisimple X) :
    ∃ x y : X, x * y ≠ y * x := by
  obtain ⟨-, -, a, b, hab⟩ := h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨x, y, fun hxy => hab ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxy]

end CFSG.Quasithin.G64

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cj_centralizer_sub (H : Subgroup G) (g : G) :
    centralizer (CFSG.conjugate H g : Set G) = CFSG.conjugate (centralizer (H : Set G)) g := by
  ext x
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro hyp h' hh'
    have hm' : g * (g⁻¹ * h' * g) * g⁻¹ ∈ H := by
      rw [show g * (g⁻¹ * h' * g) * g⁻¹ = h' by group]
      exact hh'
    have hm : g⁻¹ * h' * g ∈ CFSG.conjugate H g := ASVolI.ChIJK.burnsideI2BN_mem_conjugate.mpr hm'
    have h1 := hyp (g⁻¹ * h' * g) hm
    calc h' * (g * x * g⁻¹) = g * ((g⁻¹ * h' * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * h' * g)) * g⁻¹ := by rw [h1]
      _ = g * x * g⁻¹ * h' := by group
  · intro hyp h hh
    have hh2 : h ∈ CFSG.conjugate H g := hh
    have hh' : g * h * g⁻¹ ∈ H := ASVolI.ChIJK.burnsideI2BN_mem_conjugate.mp hh2
    have e := hyp (g * h * g⁻¹) hh'
    calc h * x = g⁻¹ * ((g * h * g⁻¹) * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * (g * h * g⁻¹)) * g := by rw [e]
      _ = x * h := by group

end CFSG.GF2Type.CenterFour

namespace CFSG.GH74.Generic.BProg.B2.WeakSigCaseB
open CFSG
open Subgroup
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec63P_conjugate_eq_iff {L : Subgroup Y} {g : Y} :
    conjugate L g = L ↔ g ∈ normalizer (L : Set Y) := by
  rw [mem_normalizer_iff]
  constructor
  · intro h y
    rw [← ASVolI.ChIJK.burnsideI2BN_mem_conjugate, h]
  · intro h
    ext y
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, ← h y]

end CFSG.GH74.Generic.BProg.B2.WeakSigCaseB

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cj_conj_conj (H : Subgroup G) (g k : G) :
    CFSG.conjugate (CFSG.conjugate H g) k = CFSG.conjugate H (g * k) := by
  ext x
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, ASVolI.ChIJK.burnsideI2BN_mem_conjugate, ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  simp only [mul_assoc, mul_inv_rev]

end CFSG.GF2Type.CenterFour

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ}

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG.Quasithin.SteinbergBS
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.H13.NQRigid.map_conjugate_hom {G' : Type*} [Group G'] (f : G →* G') (A : Subgroup G) (g : G) :
    (conjugate A g).map f = conjugate (A.map f) (f g) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g⁻¹ * a * g, ⟨a, ha, by simp⟩, by simp⟩

end CFSG.Quasithin.SteinbergBS

namespace CFSG.Quasithin.S151TB

public theorem _root_.CFSG.Quasithin.H13.A5.center_eq_bot_of_isSimple_of_isQuasisimple {Q : Type} [Group Q] (hs : IsSimpleGroup Q)
    (hq : CFSG.IsQuasisimple Q) : Subgroup.center Q = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
  · exact h
  · exfalso
    have hsub : Subsingleton (Q ⧸ Subgroup.center Q) := by
      rw [h]
      exact QuotientGroup.subsingleton_quotient_top
    exact (not_nontrivial_iff_subsingleton.mpr hsub) hq.2.1.toNontrivial

end CFSG.Quasithin.S151TB

namespace CFSG.Quasithin.S152V

public theorem ne_bot_of_quasisimple {G : Type} [Group G] {L : Subgroup G} (hq : CFSG.IsQuasisimple ↥L) : L ≠ ⊥ := by
  intro hL
  obtain ⟨-, -, a, b, hab⟩ := hq
  apply hab
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  have hx : x = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall L).1 hL x.1 x.2)
  have hy : y = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall L).1 hL y.1 y.2)
  rw [hx, hy]

end CFSG.Quasithin.S152V

namespace CFSG.LieType.SteinbergBR

public theorem _root_.CFSG.RankThree.PartOne.le_pRank_of_elementaryAbelian {p : ℕ} (hp : 1 < p) {H : Type*} [Group H] [Finite H] (E : Subgroup H)
    (hE : IsElementaryAbelian p E) {k : ℕ} (hk : Nat.card E = p ^ k) : k ≤ CFSG.pRank p H := by
  refine le_csSup ⟨Nat.card H, ?_⟩ ⟨E, hE, hk⟩
  rintro r ⟨B, -, hB⟩
  calc r ≤ p ^ r := (Nat.lt_pow_self hp).le
    _ = Nat.card B := hB.symm
    _ ≤ Nat.card H := Subgroup.card_le_card_group B

end CFSG.LieType.SteinbergBR

namespace CFSG.Quasithin.H13

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Back.conjugate_mul' {G : Type} [Group G] (L : Subgroup G) (g h : G) :
    CFSG.conjugate L (g * h) = CFSG.conjugate (CFSG.conjugate L g) h := by
  unfold CFSG.conjugate
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.Quasithin.H13

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5b517_centralizer_conj (z g : G) :
    centralizer ({g⁻¹ * z * g} : Set G) = CFSG.conjugate (centralizer ({z} : Set G)) g := by
  ext x
  rw [mem_centralizer_singleton_iff, ASVolI.ChIJK.burnsideI2BN_mem_conjugate, mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc g * x * g⁻¹ * z = g * (x * (g⁻¹ * z * g)) * g⁻¹ := by group
      _ = g * (g⁻¹ * z * g * x) * g⁻¹ := by rw [h]
      _ = z * (g * x * g⁻¹) := by group
  · intro h
    calc x * (g⁻¹ * z * g) = g⁻¹ * (g * x * g⁻¹ * z) * g := by group
      _ = g⁻¹ * (z * (g * x * g⁻¹)) * g := by rw [h]
      _ = g⁻¹ * z * g * x := by group

end CFSG.GF2Type.CenterFour

namespace CFSG

public theorem isPerfect_of_simple_nonab {F : Type} [Group F] (hs : IsSimpleGroup F) (hnab : ∃ a b : F, a * b ≠ b * a) :
    Group.IsPerfect F := by
  refine ⟨?_⟩
  rcases hs.eq_bot_or_eq_top_of_normal (commutator F) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    exact hab (((commutator_eq_bot_iff F).1 h).is_comm.comm a b)
  · exact h

end CFSG

namespace CFSG.GH74.Uniqueness.Bender
open Subgroup
open scoped commutatorElement Pointwise
variable {K : Type*} [Group K] {K' : Type*} [Group K']

public theorem _root_.CFSG.ComponentClassification.Sol76.map_conjugate_mulEquiv (φ : K ≃* K') (A : Subgroup K) (g : K) :
    (conjugate A g).map φ.toMonoidHom = conjugate (A.map φ.toMonoidHom) (φ g) := by
  ext x
  rw [Subgroup.mem_map_equiv, mem_conjugate_iff_mul_inv, mem_conjugate_iff_mul_inv,
    Subgroup.mem_map_equiv]
  simp

end CFSG.GH74.Uniqueness.Bender

namespace CFSG.ComponentClassification.OutcomeLocal

public theorem isComponent_eq_top_of_isSimpleGroup {D : Type*} [Group D] [IsSimpleGroup D]
    {M : Subgroup D} (hM : CFSG.IsComponent M) : M = ⊤ := by
  have hnt : Nontrivial M := CFSG.LocalCores.isQuasisimple_nontrivial hM.1
  rcases hM.2.eq_bot_or_top_of_isSimpleGroup ‹IsSimpleGroup D› with h | h
  · exact absurd h (M.nontrivial_iff_ne_bot.mp hnt)
  · exact h

end CFSG.ComponentClassification.OutcomeLocal

namespace CFSG.OddStandard.Solomon75
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.ComponentClassification.Sol78.F514.conj_inv_mem_conjugate {L : Subgroup G} {g x : G} (hx : x ∈ L) :
    g⁻¹ * x * g ∈ CFSG.conjugate L g := by
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  simpa [mul_assoc] using hx

end CFSG.OddStandard.Solomon75

namespace CFSG.Quasithin.MS93
open CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem _root_.CFSG.RankThree.PartTwo.Sec14.Proof1413Res2.le_center_of_isQuasisimple' (hQ : CFSG.IsQuasisimple Q) {K : Subgroup Q} [hK : K.Normal]
    (hne : K ≠ ⊤) : K ≤ Subgroup.center Q := by
  obtain ⟨hperf, hsimple, -⟩ := hQ
  have hmap : (K.map (QuotientGroup.mk' (Subgroup.center Q))).Normal :=
    hK.map _ (QuotientGroup.mk'_surjective _)
  rcases hmap.eq_bot_or_eq_top with h | h
  · intro x hx
    have hx' := Subgroup.mem_map_of_mem (QuotientGroup.mk' (Subgroup.center Q)) hx
    rw [h, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx'
    exact hx'
  · exfalso
    apply hne
    have hdecomp : ∀ x : Q, ∃ z ∈ Subgroup.center Q,
        (QuotientGroup.mk x : Q ⧸ K) = QuotientGroup.mk z := by
      intro x
      have hx : QuotientGroup.mk' (Subgroup.center Q) x ∈
          K.map (QuotientGroup.mk' (Subgroup.center Q)) := by
        rw [h]
        exact Subgroup.mem_top _
      obtain ⟨k, hk, hkx⟩ := hx
      refine ⟨k⁻¹ * x, ?_, ?_⟩
      · rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hkx
        exact hkx
      · rw [QuotientGroup.eq]
        have := hK.conj_mem k⁻¹ (inv_mem hk) x⁻¹
        rwa [inv_inv, mul_assoc] at this
    have hcomm : commutator Q ≤ K := by
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [← QuotientGroup.eq_one_iff]
      obtain ⟨z, hz, hxz⟩ := hdecomp x
      obtain ⟨z', -, hyz⟩ := hdecomp y
      have hc : ⁅z, z'⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 hz z').symm
      have hmk : (QuotientGroup.mk ⁅x, y⁆ : Q ⧸ K) =
          ⁅(QuotientGroup.mk x : Q ⧸ K), QuotientGroup.mk y⁆ :=
        map_commutatorElement (QuotientGroup.mk' K) x y
      have hmk' : (QuotientGroup.mk ⁅z, z'⁆ : Q ⧸ K) =
          ⁅(QuotientGroup.mk z : Q ⧸ K), QuotientGroup.mk z'⁆ :=
        map_commutatorElement (QuotientGroup.mk' K) z z'
      rw [hmk, hxz, hyz, ← hmk', hc, QuotientGroup.mk_one]
    rw [hperf.commutator_eq_top] at hcomm
    exact top_le_iff.1 hcomm

end CFSG.Quasithin.MS93

namespace CFSG.RankThree.GF2n.Parrott
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_eq_self_of_mem_centralizer_derivedJ {Q : Subgroup G} {c : G}
    (hc : c ∈ Subgroup.centralizer (Q : Set G)) : CFSG.conjugate Q c = Q := by
  have hc' : ∀ q ∈ Q, q * c = c * q := fun q hq => Subgroup.mem_centralizer_iff.mp hc q hq
  have hcinv : ∀ q ∈ Q, c⁻¹ * q * c = q := by
    intro q hq
    calc c⁻¹ * q * c = c⁻¹ * (q * c) := by group
      _ = c⁻¹ * (c * q) := by rw [hc' q hq]
      _ = q := by group
  ext x
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  constructor
  · intro hx
    have h2 := hcinv _ hx
    have h3 : c⁻¹ * (c * x * c⁻¹) * c = x := by group
    rw [h3] at h2
    rwa [← h2] at hx
  · intro hx
    have h2 : c * x * c⁻¹ = x := by
      have := hcinv x hx
      calc c * x * c⁻¹ = c * (c⁻¹ * x * c) * c⁻¹ := by rw [this]
        _ = x := by group
    rwa [h2]

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem conjugate_le_of_le {X S : Subgroup G} (hXS : X ≤ S) {t : G}
    (ht : t ∈ Subgroup.normalizer (S : Set G)) : conjugate X t ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  have := (Subgroup.mem_normalizer_iff.mp (inv_mem ht) x).mp (hXS hx)
  simpa [MulAut.conj_apply] using this

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.StandardType.StdSubRestThree
variable {G : Type} [Group G]

public theorem exists_ne_comm_of_isQuasisimple {D : Subgroup G} (hD : CFSG.IsQuasisimple D) :
    ∃ a ∈ D, ∃ b ∈ D, a * b ≠ b * a := by
  obtain ⟨-, -, a, b, hab⟩ := hD
  obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨a', a'.2, b', b'.2, fun h => hab ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext h

end CFSG.StandardType.StdSubRestThree

namespace CFSG

public theorem fj_isSubnormal_subgroupOf_trans {G : Type*} [Group G] {E Y X : Subgroup G} (hEY : E ≤ Y)
    (hYX : Y ≤ X) (hE : (E.subgroupOf Y).IsSubnormal) (hY : (Y.subgroupOf X).IsSubnormal) :
    (E.subgroupOf X).IsSubnormal := by
  let ι : ↥(Y.subgroupOf X) →* ↥Y := (Subgroup.subgroupOfEquivOfLe hYX).toMonoidHom
  have hcomap : (E.subgroupOf Y).comap ι = (E.subgroupOf X).subgroupOf (Y.subgroupOf X) := by
    ext g
    exact Iff.rfl
  have h1 : ((E.subgroupOf X).subgroupOf (Y.subgroupOf X)).IsSubnormal := by
    rw [← hcomap]
    exact hE.comap ι
  exact Subgroup.IsSubnormal.trans (fun x hx => hEY hx) h1 hY

end CFSG

namespace CFSG.GroupTheory
open Subgroup
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.ASVolI.burnsideJ4_conjugate_le {B U : Subgroup G} {g : G} (hB : B ≤ U) (hg : g ∈ U) :
    CFSG.conjugate B g ≤ U := by
  rintro _ ⟨b, hb, rfl⟩
  change g⁻¹ * b * g⁻¹⁻¹ ∈ U
  exact U.mul_mem (U.mul_mem (U.inv_mem hg) (hB hb)) (U.inv_mem (U.inv_mem hg))

end CFSG.GroupTheory

namespace CFSG

public theorem eq_top_of_perfect_of_pow_mem {Γ : Type*} [Group Γ] [Finite Γ] [Group.IsPerfect Γ]
    (N : Subgroup Γ) [N.Normal] (hq : ∀ g : Γ, ∃ k : ℕ, g ^ 2 ^ k ∈ N) : N = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Γ ⧸ N) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := hq g
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  by_contra hne
  have : Nontrivial (Γ ⧸ N) := QuotientGroup.nontrivial_iff.mpr hne
  exact Group.IsPerfect.not_isNilpotent (Γ ⧸ N) hp.isNilpotent

end CFSG

namespace CFSG.RankThree.PartTwo.Sec4.HeringOF

public theorem scalar_gl_injective {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : Type}
    [Field E] : Function.Injective (Matrix.GeneralLinearGroup.scalar ι (R := E)) := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : ((Matrix.GeneralLinearGroup.scalar ι a : GL ι E) : Matrix ι ι E) =
      ((Matrix.GeneralLinearGroup.scalar ι b : GL ι E) : Matrix ι ι E) := by rw [h]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar] at h1
  have h2 := congrFun (congrFun h1 i) i
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h2
  exact Units.ext h2

end CFSG.RankThree.PartTwo.Sec4.HeringOF

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.burnsideI25b_conjugate_inj {X Y : Subgroup G} {s : G}
    (h : CFSG.conjugate X s = CFSG.conjugate Y s) : X = Y := by
  rw [← conjugate_conjugate_inv' X s, h, conjugate_conjugate_inv']

end CFSG.Quasithin.H13

namespace CFSG.OddStandard.SmallF3.Omega

public lemma s888_conjugate_subgroupOf {X : Type*} [Group X] (Hc : Subgroup X) (x : Hc)
    (A : Subgroup X) :
    CFSG.conjugate (A.subgroupOf Hc) x = (CFSG.conjugate A (x : X)).subgroupOf Hc := by
  ext u
  rw [Subgroup.mem_subgroupOf, GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv,
    Subgroup.mem_subgroupOf]
  simp

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem conjugate_bot (g : G) : conjugate (⊥ : Subgroup G) g = ⊥ :=
  Subgroup.map_bot _

end CFSG.ComponentClassification.FooteLit

namespace CFSG.Quasithin.SteinbergCD
open Subgroup
open scoped commutatorElement Pointwise
variable {H : Type*} [Group H]

public theorem _root_.CFSG.Quasithin.SteinbergBN.conjugate_commutator' (A B : Subgroup H) (g : H) :
    conjugate ⁅A, B⁆ g = ⁅conjugate A g, conjugate B g⁆ :=
  Subgroup.map_commutator A B _

end CFSG.Quasithin.SteinbergCD

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.SL2Bound
open Subgroup
open CFSG
open scoped Pointwise
variable {G : Type} [Group G]

public theorem bar_mem_normalizer_iff_conjugate_eq {H : Subgroup G} {g : G} :
    g ∈ normalizer (H : Set G) ↔ conjugate H g = H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    ext x
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
    exact (h x).symm
  · intro h x
    have := Subgroup.ext_iff.1 h x
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate] at this
    exact this.symm

end CFSG.GH74.GLS.Stage2.Final.Thm6.SL2Bound

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.RankP
open CFSG
open Subgroup

public theorem center_eq_bot_of_simple {V : Type*} [Group V] {C : Subgroup V} (hC : IsComponent C)
    (hs : IsSimpleGroup C) : center C = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center C) with h | h
  · exact h
  · exfalso
    have : IsSimpleGroup (C ⧸ center C) := hC.1.2.1
    have hsub : Subsingleton (C ⧸ center C) := QuotientGroup.subsingleton_iff.mpr h
    exact not_subsingleton _ hsub

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.RankP

namespace CFSG.LocalCores
open Subgroup
variable {G : Type*} [Group G]

public theorem isComponent_map_mulEquiv {H : Type*} [Group H] (f : G ≃* H) {K : Subgroup G}
    (hK : IsComponent K) : IsComponent (K.map f.toMonoidHom) :=
  ⟨isQuasisimple_of_mulEquiv (K.equivMapOfInjective f.toMonoidHom f.injective) hK.1,
    hK.2.map f.surjective⟩

end CFSG.LocalCores

namespace CFSG.RankThree.PartOne.S15K
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPerfect_subgroupOf {X C : Subgroup G} (hXC : X ≤ C) (h : Group.IsPerfect ↥X) :
    Group.IsPerfect ↥(X.subgroupOf C) :=
  Group.IsPerfect.ofSurjective (f := (Subgroup.subgroupOfEquivOfLe hXC).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hXC).symm.surjective

end CFSG.RankThree.PartOne.S15K

namespace CFSG.Quasithin.E6
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_le_of_mem_normalizer {X V : Subgroup G} {g : G} (hXV : X ≤ V)
    (hg : g ∈ Subgroup.normalizer (V : Set G)) : CFSG.conjugate X g ≤ V :=
  (LocalAnalysis.GorensteinLyons.conjugate_mono_wc hXV g).trans
    (OddStandard.SmallF3.Omega.conjugate_eq_normalizer_iff.2 hg).le

end CFSG.Quasithin.E6

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar

public theorem isQuasisimple_of_simple_nonabelian {J : Type*} [Group J] [IsSimpleGroup J]
    (hnc : ¬ ∀ a b : J, a * b = b * a) : CFSG.IsQuasisimple J := by
  have hZ : Subgroup.center J = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center J) with h | h
    · exact h
    · exfalso
      refine hnc fun a b => ?_
      exact (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b)) a
  have hperf : Group.IsPerfect J := by
    rw [Group.isPerfect_def]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator J) with h | h
    · exfalso
      refine hnc fun a b => ?_
      have h1 : a * b * a⁻¹ * b⁻¹ ∈ commutator J := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
    · exact h
  let e : J ⧸ Subgroup.center J ≃* J :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨hperf, e.isSimpleGroup, ?_⟩
  obtain ⟨a, b, hab⟩ := Classical.not_forall.1 hnc |>.imp fun _ h => Classical.not_forall.1 h
  exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.Quasithin.H13.A5.ConfAB
variable {G : Type} [Group G]

public theorem pCore_two_le_center [Finite G] {K : Subgroup G} (hqs : CFSG.IsQuasisimple ↥K) :
    CFSG.pCore 2 ↥K ≤ Subgroup.center ↥K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hqs (N := CFSG.pCore 2 ↥K)
      CFSG.pCore_normal with hN | hN
  · exfalso
    have : Group.IsPerfect ↥K := hqs.1
    have : Nontrivial ↥K := CFSG.LocalCores.isQuasisimple_nontrivial hqs
    have hp : IsPGroup 2 ↥K := by
      have h1 : IsPGroup 2 ↥(CFSG.pCore 2 ↥K) := CFSG.pCore_isPGroup
      rw [hN] at h1
      exact h1.of_equiv Subgroup.topEquiv
    exact Group.IsPerfect.not_isNilpotent ↥K hp.isNilpotent
  · exact hN

end CFSG.Quasithin.H13.A5.ConfAB

namespace CFSG.GH74.Uniqueness.SU.SU0

public theorem not_isComponent_of_isSolvable {H : Type*} [Group H] [Group.IsSolvable H]
    (K : Subgroup H) : ¬ CFSG.IsComponent K := by
  intro hK
  have hq := hK.1
  have : Nontrivial ↥K := CFSG.LocalCores.isQuasisimple_nontrivial hq
  have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial ↥K
  have : Group.IsPerfect ↥K := hq.1
  have h2 : commutator ↥K = ⊤ := Group.IsPerfect.commutator_eq_top
  rw [h2] at h1
  exact lt_irrefl _ h1

end CFSG.GH74.Uniqueness.SU.SU0

namespace CFSG.Asc75
open CFSG
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ComponentClassification.LiteratureLocal.conjugate_one' (X : Subgroup G) : conjugate X 1 = X := by
  ext x
  rw [GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv, one_mul, inv_one, mul_one]

end CFSG.Asc75

namespace CFSG.Quasithin.H13.QRC
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem conjugate_ne_bot {X : Subgroup G} (hX : X ≠ ⊥) (g : G) : conjugate X g ≠ ⊥ := fun h =>
  hX ((map_eq_bot_iff_of_injective X (f := (MulAut.conj g⁻¹).toMonoidHom)
    (fun _ _ hab => (MulAut.conj g⁻¹).injective hab)).1 h)

end CFSG.Quasithin.H13.QRC

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem mem_conjugate_iff (H : Subgroup G) (g x : G) :
    x ∈ CFSG.conjugate H g ↔ g * x * g⁻¹ ∈ H := by
  unfold CFSG.conjugate
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using ha
  · intro hx
    exact ⟨g * x * g⁻¹, hx, by simp [mul_assoc]⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.RankThree.GroupTheory

public theorem eq_bot_of_isPerfect_of_isSolvable {X : Type*} [Group X] {K : Subgroup X}
    (hP : Group.IsPerfect K) (hS : Group.IsSolvable K) : K = ⊥ := by
  by_contra hne
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hne
  exact Group.IsPerfect.not_isSolvable K hS

end CFSG.RankThree.GroupTheory

namespace CFSG.GF2Type.CenterFour
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cj_normalizer (H : Subgroup G) (g : G) :
    Subgroup.normalizer (CFSG.conjugate H g : Set G) =
      CFSG.conjugate (Subgroup.normalizer (H : Set G)) g :=
  (Subgroup.map_normalizer_eq_of_bijective H
    (f := (MulAut.conj g⁻¹).toMonoidHom) (MulEquiv.bijective _)).symm

end CFSG.GF2Type.CenterFour

namespace CFSG.Quasithin.Vol2.Ch11.O10
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_conjugate {K I : Subgroup G} {t : G}
    (hKI : K ≤ Subgroup.normalizer (I : Set G)) (htK : t ∈ Subgroup.normalizer (K : Set G)) :
    K ≤ Subgroup.normalizer (CFSG.conjugate I t : Set G) := by
  intro k hk
  have hk' : t * k * t⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.1 htK k).1 hk
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  unfold CFSG.conjugate
  rw [Subgroup.map_map]
  have h1 : I.map (MulAut.conj (t * k * t⁻¹)).toMonoidHom = I :=
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (hKI hk')
  calc I.map (((MulAut.conj k).toMonoidHom).comp (MulAut.conj t⁻¹).toMonoidHom)
      = (I.map (MulAut.conj (t * k * t⁻¹)).toMonoidHom).map (MulAut.conj t⁻¹).toMonoidHom := by
        rw [Subgroup.map_map]
        congr 1
        ext x
        simp [mul_assoc]
    _ = I.map (MulAut.conj t⁻¹).toMonoidHom := by rw [h1]

end CFSG.Quasithin.Vol2.Ch11.O10

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjugate_eq_of_mem_normalizer {X : Subgroup G} {g : G}
    (h : g ∈ Subgroup.normalizer (X : Set G)) : conjugate X g = X := by
  ext x
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
  exact (Subgroup.mem_normalizer_iff.1 h x).symm

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.CGT.PushingUpLit.ThreeFromEight
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5b517_conjugate_one (H : Subgroup G) : conjugate H 1 = H := by
  ext x
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, one_mul, inv_one, mul_one]

end CFSG.CGT.PushingUpLit.ThreeFromEight

namespace CFSG.Timmesfeld.Bridge

public theorem pCore_le_solvableRadical {H : Type*} [Group H] [Finite H] :
    CFSG.pCore 2 H ≤ CFSG.solvableRadical H := by
  have : Group.IsNilpotent (CFSG.pCore 2 H) :=
    (CFSG.pCore_isPGroup : IsPGroup 2 (CFSG.pCore 2 H)).isNilpotent
  exact le_solvableRadical' CFSG.pCore_normal inferInstance

end CFSG.Timmesfeld.Bridge

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3

public theorem le_pRank_of_card {p : ℕ} (hp : 1 < p) {H : Type} [Group H] [Finite H] (E : Subgroup H)
    (hE : IsElementaryAbelian p ↥E) {k : ℕ} (hk : Nat.card ↥E = p ^ k) : k ≤ pRank p H := by
  refine le_csSup ⟨Nat.card H, ?_⟩ ⟨E, hE, hk⟩
  rintro r ⟨B, -, hB⟩
  calc r ≤ p ^ r := (Nat.lt_pow_self hp).le
    _ = Nat.card B := hB.symm
    _ ≤ Nat.card H := Subgroup.card_le_card_group B

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3

namespace CFSG.RankThree.PartTwo.Sec4.Sporadic
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjugate_le_of_mem_normalizer {P B : Subgroup G} {t : G}
    (ht : t ∈ normalizer (P : Set G)) (hB : B ≤ P) : conjugate B t ≤ P := by
  rintro _ ⟨b, hb, rfl⟩
  have := (mem_normalizer_iff.mp (inv_mem ht) b).mp (hB hb)
  simpa [conjugate] using this

end CFSG.RankThree.PartTwo.Sec4.Sporadic

namespace CFSG.ComponentClassification.GSThmB.B5a
open CFSG
open Subgroup
open scoped commutatorElement

public theorem two_dvd_card_of_isQuasisimple {L : Type*} [Group L] [Finite L]
    (hq : IsQuasisimple (L ⧸ pPrimeCore 2 L)) : 2 ∣ Nat.card L := by
  by_contra hodd
  have htop : pPrimeCore 2 L = ⊤ := by
    refine eq_top_iff.mpr (le_sSup ⟨inferInstance, ?_⟩)
    rw [card_top]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have h1 : ∀ w : L, (w : L ⧸ pPrimeCore 2 L) = 1 := fun w =>
    (QuotientGroup.eq_one_iff w).mpr (htop ▸ mem_top w)
  obtain ⟨-, -, u, v, huv⟩ := hq
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
  rw [h1 u, h1 v] at huv
  exact huv rfl

end CFSG.ComponentClassification.GSThmB.B5a

namespace CFSG.QuasithinUnique.A5.G3
variable {G : Type} [Group G] [Finite G] {K : Subgroup G}

omit [Finite G] in
public theorem center_eq_bot_of_simple (hq : CFSG.IsQuasisimple ↥K) (hs : IsSimpleGroup ↥K) :
    Subgroup.center ↥K = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥K) with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hq.2.2
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    apply hab
    have hx : x ∈ Subgroup.center ↥K := h ▸ Subgroup.mem_top x
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact (Subgroup.mem_center_iff.mp hx y).symm

end CFSG.QuasithinUnique.A5.G3

namespace CFSG.LocalAnalysis.SteinbergBV.ConstantRank
open Subgroup
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_conjugate_eq {X : Subgroup G} {g : G}
    (h : CFSG.conjugate X g = X) : g ∈ normalizer (X : Set G) := by
  rw [mem_normalizer_iff]
  intro y
  have h1 := GH74.Uniqueness.Bender.mem_conjugate_iff_mul_inv (X := X) (g := g) (x := y)
  rwa [h] at h1

end CFSG.LocalAnalysis.SteinbergBV.ConstantRank

namespace CFSG.ComponentClassification.UnbalancedLayer
open CFSG
open Subgroup
variable {H : Type*} [Group H]

public theorem map_mem_normalizer {G' : Type*} [Group G'] (f : H →* G') {L : Subgroup H} {g : H}
    (hg : g ∈ normalizer (L : Set H)) : f g ∈ normalizer ((L.map f : Subgroup G') : Set G') := by
  apply mem_normalizer_iff_map_conj_eq.mpr
  change (L.map f).map (MulAut.conj (f g)).toMonoidHom = L.map f
  rw [StandardSubgroupAPI.map_conj_eq_conjugate_inv, ← map_inv, ← Quasithin.H13.NQRigid.map_conjugate_hom, ← StandardSubgroupAPI.map_conj_eq_conjugate_inv]
  congr 1
  exact mem_normalizer_iff_map_conj_eq.mp hg

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup

public theorem pCore_le_center_of_quasisimple {K : Type*} [Group K] [Finite K]
    (hK : CFSG.IsQuasisimple K) : CFSG.pCore 2 K ≤ center K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hK CFSG.pCore_normal with h | h
  · exfalso
    apply RankThree.PartTwo.Sec11.fieldCent_not_isSolvable hK
    have h2 : IsPGroup 2 (CFSG.pCore 2 K) := CFSG.pCore_isPGroup
    have : IsPGroup 2 K := by
      intro g
      have hg : g ∈ CFSG.pCore 2 K := h ▸ mem_top g
      obtain ⟨n, hn⟩ := h2 ⟨g, hg⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    have : Group.IsNilpotent K := this.isNilpotent
    infer_instance
  · exact h

end CFSG.Quasithin.H13.NQRigid

namespace CFSG.ComponentClassification.LiteratureLocal
universe u
variable {G : Type u} [Group G]

public theorem mem_conjugate_iff' (H : Subgroup G) (g x : G) :
    x ∈ CFSG.conjugate H g ↔ g * x * g⁻¹ ∈ H := by
  simpa [CFSG.conjugate, MulAut.conj_apply] using
    (Subgroup.mem_map_equiv (f := MulAut.conj g⁻¹) (K := H) (x := x))

end CFSG.ComponentClassification.LiteratureLocal

namespace CFSG.OddStandard.ChengHeld
open Subgroup
variable {G : Type} [Group G]

public theorem conjugate_centralizer (H : Subgroup G) (g : G) :
    CFSG.conjugate (centralizer (H : Set G)) g =
      centralizer ((CFSG.conjugate H g : Subgroup G) : Set G) :=
  (GF2Type.CenterFour.cj_centralizer_sub H g).symm

end CFSG.OddStandard.ChengHeld

namespace CFSG.OddStandard.SmallF3.Omega.LayerS6

public theorem layer_eq_of_normal_quasisimple {Y : Type*} [Group Y] (E : Subgroup Y) [E.Normal]
    (hE : CFSG.IsQuasisimple ↥E) (hsolv : Group.IsSolvable (Y ⧸ E)) : CFSG.layer Y = E := by
  refine le_antisymm (sSup_le fun K hK => ?_)
    (le_sSup ⟨hE, Subgroup.Normal.isSubnormal inferInstance⟩)
  have : Group.IsPerfect ↥K := hK.1.1
  let f : ↥K →* Y ⧸ E := (QuotientGroup.mk' E).comp K.subtype
  have : Group.IsPerfect ↥f.range := Group.IsPerfect.range f
  have := hsolv
  intro x hx
  by_contra hxE
  have hnt : Nontrivial ↥f.range := by
    refine ⟨⟨⟨f ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, 1, fun h => hxE ?_⟩⟩
    have h1 : f ⟨x, hx⟩ = 1 := congrArg Subtype.val h
    exact (QuotientGroup.eq_one_iff x).mp h1
  exact Group.IsPerfect.not_isSolvable ↥f.range inferInstance

end CFSG.OddStandard.SmallF3.Omega.LayerS6

namespace CFSG.RankThree.GroupTheory.SteinbergBY
open CFSG
variable {G : Type*} [Group G]

public theorem le_inSubgroup_pCore {p : ℕ} {Q X : Subgroup G} (hQ : IsPGroup p Q) (hQX : Q ≤ X)
    (hXQ : X ≤ Subgroup.normalizer (Q : Set G)) : Q ≤ inSubgroup (pCore p) X := by
  have hn : (Q.subgroupOf X).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQX).mpr hXQ
  have hp : IsPGroup p (Q.subgroupOf X) := hQ.of_equiv (Subgroup.subgroupOfEquivOfLe hQX).symm
  have hle : Q.subgroupOf X ≤ pCore p X := le_sSup ⟨hn, hp⟩
  intro x hx
  exact ⟨⟨x, hQX hx⟩, hle hx, rfl⟩

end CFSG.RankThree.GroupTheory.SteinbergBY

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
public theorem l34g_conj_pow_of_conj {S : Subgroup A} {g : A}
    (h : CFSG.conjugate S g = S) (k : ℕ) : CFSG.conjugate S (g ^ k) = S := by
  rw [sec63P_conjugate_eq_iff] at h ⊢
  exact (normalizer (S : Set A)).pow_mem h k

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.CGT.PushingUpLit.CGT6
variable {Γ : Type*} [Group Γ]

public theorem isComponent_map_conj {L : Subgroup Γ} (hL : CFSG.IsComponent L) (g : Γ) :
    CFSG.IsComponent (L.map (MulAut.conj g).toMonoidHom) :=
  ⟨LocalCores.isQuasisimple_of_mulEquiv (L.equivMapOfInjective _ (MulAut.conj g).injective) hL.1,
    hL.2.map (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).surjective⟩

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjugate_commutator (X Y : Subgroup G) (g : G) :
    ⁅conjugate X g, conjugate Y g⁆ = conjugate ⁅X, Y⁆ g :=
  (Subgroup.map_commutator _ _ _).symm

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.SubAbs
open Subgroup
open CFSG
open CFSG.LocalCores
open scoped commutatorElement
variable {Q : Type} [Group Q] [Finite Q]

public theorem pCore_le_center_of_quasisimple (hq : IsQuasisimple Q) : pCore 2 Q ≤ center Q := by
  rcases quasisimple_normal_subgroups hq (pCore_normal (p := 2) (G := Q)) with h | h
  · exfalso
    have hpg : IsPGroup 2 ↥(pCore 2 Q) := pCore_isPGroup
    rw [h] at hpg
    have hpg' : IsPGroup 2 Q := hpg.of_equiv Subgroup.topEquiv
    have : Group.IsNilpotent Q := hpg'.isNilpotent
    have : Nontrivial Q := isQuasisimple_nontrivial hq
    have := hq.1
    exact Group.IsPerfect.not_isSolvable Q inferInstance
  · exact h

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.SubAbs

namespace CFSG.RankThree.PartTwo.Sec16.Proof1619K

public theorem isCharacteristicP_of_mulEquiv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) {p : ℕ}
    (h : IsCharacteristicP p P) : IsCharacteristicP p Q := by
  unfold IsCharacteristicP at h ⊢
  intro b hb
  rw [← CFSG.pCore_map_iso p e] at hb ⊢
  refine ⟨e.symm b, h ?_, by simp⟩
  rw [Subgroup.mem_centralizer_iff] at hb ⊢
  intro a ha
  have h1 := hb (e a) ⟨a, ha, rfl⟩
  apply e.injective
  simpa using h1

end CFSG.RankThree.PartTwo.Sec16.Proof1619K

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_subtype_conjugate {H : Subgroup G} (L : Subgroup H) (a : H) :
    (conjugate L a).map H.subtype = conjugate (L.map H.subtype) (a : G) := by
  have hcomp : H.subtype.comp (MulAut.conj a⁻¹).toMonoidHom =
      (MulAut.conj (a : G)⁻¹).toMonoidHom.comp H.subtype := by
    ext x
    rfl
  change (L.map (MulAut.conj a⁻¹).toMonoidHom).map H.subtype =
    (L.map H.subtype).map (MulAut.conj (a : G)⁻¹).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map, hcomp]

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.GH74.GLS.TwoThin
open Subgroup

public theorem ker_le_center_of_surjective {L K₀ : Type*} [Group L] [Group K₀] (hq : IsQuasisimple L)
    (ψ : L →* K₀) (hψ : Function.Surjective ψ) [Nontrivial K₀] : ψ.ker ≤ center L := by
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hq (MonoidHom.normal_ker ψ) with htop | hle
  · exfalso
    obtain ⟨k, hk⟩ := exists_ne (1 : K₀)
    obtain ⟨l, rfl⟩ := hψ k
    apply hk
    exact (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top l))
  · exact hle

end CFSG.GH74.GLS.TwoThin

namespace CFSG.ComponentClassification.GMS78.GoldExcl
open Subgroup

public theorem not_isPGroup_of_isComponent {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hK : CFSG.IsComponent K) : ¬ IsPGroup 2 K := by
  intro hp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hperf, hsimp, -⟩ := hK.1
  have : Group.IsPerfect K := hperf
  have : Nontrivial (K ⧸ center K) := hsimp.toNontrivial
  have : Nontrivial K := (QuotientGroup.mk'_surjective (center K)).nontrivial
  exact Group.IsPerfect.not_isNilpotent K hp.isNilpotent

end CFSG.ComponentClassification.GMS78.GoldExcl

namespace CFSG.LocalAnalysis.SteinbergBV.OneOrTwoLayer
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isSimpleGroup_of_isComponent {K : Subgroup G} (hK : CFSG.IsComponent K)
    (hZ : center K = ⊥) : IsSimpleGroup K ∧ ∃ x y : K, x * y ≠ y * x := by
  obtain ⟨-, hs, a, b, hab⟩ := hK.1
  let e : K ≃* K ⧸ center K :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZ.symm)
  refine ⟨e.isSimpleGroup, e.symm a, e.symm b, fun h => hab ?_⟩
  have h' := congrArg e h
  rwa [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h'

end CFSG.LocalAnalysis.SteinbergBV.OneOrTwoLayer

namespace CFSG.GH74.GLS.Balance.SolvComp
open Subgroup
open CFSG
open scoped MatrixGroups commutatorElement

public theorem map_pCore_le_pCore_of_isSubnormal {H : Type*} [Group H] (p : ℕ) {K : Subgroup H}
    (hK : K.IsSubnormal) : (pCore p K).map K.subtype ≤ pCore p H := by
  have key : ∀ {X Y : Subgroup H}, X ≤ Y → Y ≤ normalizer (X : Set H) →
      (pCore p X).map X.subtype ≤ (pCore p Y).map Y.subtype := by
    intro X Y hXY hYN
    have hLY : (pCore p X).map X.subtype ≤ Y := (Subgroup.map_subtype_le _).trans hXY
    have hle : ((pCore p X).map X.subtype).subgroupOf Y ≤ pCore p Y := by
      apply le_sSup
      refine ⟨⟨fun l hl y => ?_⟩, ?_⟩
      · rw [Subgroup.mem_subgroupOf] at hl ⊢
        simpa using conj_mem_map_of_characteristic' (hYN y.2) hl
      · exact ((pCore_isPGroup (p := p) (G := X)).map X.subtype).of_equiv
          (Subgroup.subgroupOfEquivOfLe hLY).symm
    calc (pCore p X).map X.subtype
        = (((pCore p X).map X.subtype).subgroupOf Y).map Y.subtype :=
          (Subgroup.map_subgroupOf_eq_of_le hLY).symm
      _ ≤ (pCore p Y).map Y.subtype := Subgroup.map_mono hle
  induction hK with
  | top =>
    apply le_sSup
    refine ⟨⟨fun l hl g => conj_mem_map_of_characteristic' ?_ hl⟩,
      (pCore_isPGroup (p := p) (G := (⊤ : Subgroup H))).map _⟩
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top g
  | step X Y hXY hY hN ih =>
    exact (key hXY ((Subgroup.normal_subgroupOf_iff_le_normalizer hXY).mp hN)).trans ih

end CFSG.GH74.GLS.Balance.SolvComp

namespace CFSG.GH74.Generic.BProg.B2.T4.T4Basic
open CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem isElementaryAbelian_conjugate {U : Subgroup G} (h : CFSG.IsElementaryAbelian 2 ↥U) (g : G) :
    CFSG.IsElementaryAbelian 2 ↥(conjugate U g) := by
  have : CFSG.IsElementaryAbelian 2 ↥U := h
  exact CFSG.IsElementaryAbelian.map (A := U) (MulAut.conj g⁻¹).toMonoidHom

end CFSG.GH74.Generic.BProg.B2.T4.T4Basic

namespace CFSG.GH74.GLS.LU.Local

public theorem isSimpleGroup_of_center_bot {X : Type*} [Group X] {L : Subgroup X}
    (hL : CFSG.IsQuasisimple L) (hc : Subgroup.center ↥L = ⊥) : IsSimpleGroup ↥L := by
  obtain ⟨-, hs, -⟩ := hL
  let e : (↥L ⧸ Subgroup.center ↥L) ≃* ↥L :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  have := hs
  exact e.symm.isSimpleGroup

end CFSG.GH74.GLS.LU.Local

namespace CFSG.RankThree.PartTwo.Sec4.HeringUnitarySpor

public theorem ker_eq_center {L S : Type*} [Group L] [Group S] (hL : CFSG.IsQuasisimple L)
    [IsSimpleGroup S] (hS : ∃ x y : S, x * y ≠ y * x) (π : L →* S)
    (hπ : Function.Surjective π) : π.ker = Subgroup.center L := by
  obtain ⟨-, hsimp, -⟩ := hL
  have hZS : Subgroup.center S = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
    · exact h
    · exfalso
      obtain ⟨x, y, hxy⟩ := hS
      apply hxy
      have hx : x ∈ Subgroup.center S := by
        rw [h]
        exact Subgroup.mem_top x
      exact ((Subgroup.mem_center_iff.mp hx) y).symm
  have hle : Subgroup.center L ≤ π.ker := by
    intro z hz
    rw [MonoidHom.mem_ker]
    have hπz : π z ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro s
      obtain ⟨g, rfl⟩ := hπ s
      have key : g * z = z * g := (Subgroup.mem_center_iff.mp hz) g
      calc π g * π z = π (g * z) := (map_mul π g z).symm
        _ = π (z * g) := by rw [key]
        _ = π z * π g := map_mul π z g
    rw [hZS] at hπz
    exact Subgroup.mem_bot.mp hπz
  have hK : π.ker ≤ Subgroup.center L := by
    have hMn : (Subgroup.map (QuotientGroup.mk' (Subgroup.center L)) π.ker).Normal :=
      Subgroup.Normal.map (MonoidHom.normal_ker π) (QuotientGroup.mk' (Subgroup.center L))
        (QuotientGroup.mk'_surjective (Subgroup.center L))
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        (Subgroup.map (QuotientGroup.mk' (Subgroup.center L)) π.ker) with hbot | htop
    · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
      exact hbot
    · exfalso
      obtain ⟨x, y, hxy⟩ := hS
      apply hxy
      have hcov : ∀ g : L, ∃ z ∈ Subgroup.center L, π g = π z := by
        intro g
        have hmem : QuotientGroup.mk' (Subgroup.center L) g ∈
            Subgroup.map (QuotientGroup.mk' (Subgroup.center L)) π.ker := by
          rw [htop]
          exact Subgroup.mem_top _
        obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp hmem
        obtain ⟨z, hz, hkz⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center L)).mp hkg
        refine ⟨z, hz, ?_⟩
        rw [← hkz, map_mul, MonoidHom.mem_ker.mp hk, one_mul]
      obtain ⟨g, rfl⟩ := hπ x
      obtain ⟨h, rfl⟩ := hπ y
      obtain ⟨z, hz, hgz⟩ := hcov g
      obtain ⟨z', -, hhz'⟩ := hcov h
      have hcomm : z * z' = z' * z := ((Subgroup.mem_center_iff.mp hz) z').symm
      have e1 : π g * π h = π (z * z') := by rw [hgz, hhz', map_mul]
      have e2 : π h * π g = π (z' * z) := by rw [hgz, hhz', map_mul]
      rw [e1, e2, hcomm]
  exact le_antisymm hK hle

end CFSG.RankThree.PartTwo.Sec4.HeringUnitarySpor

namespace CFSG.LocalAnalysis.GLTheoremA.YS04Lift

public theorem isQuasisimple_of_perfect_cover {C X : Type*} [Group C] [Group X]
    (hC : Group.IsPerfect C) (ρ : C →* X) (hρ : Function.Surjective ρ) (hX : IsSimpleGroup X)
    (hXn : ∃ a b : X, a * b ≠ b * a) (hker : ρ.ker ≤ Subgroup.center C) :
    CFSG.IsQuasisimple C := by
  have hZX : Subgroup.center X = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
    · exact h
    · obtain ⟨a, b, hab⟩ := hXn
      exact absurd ((Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b)) a) hab
  have hcen : Subgroup.center C ≤ ρ.ker := by
    intro x hx
    have : ρ x ∈ Subgroup.center X := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨c, rfl⟩ := hρ y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx c]
    rw [hZX, Subgroup.mem_bot] at this
    exact this
  have heq : Subgroup.center C = ρ.ker := le_antisymm hcen hker
  let e : (C ⧸ Subgroup.center C) ≃* X :=
    (QuotientGroup.quotientMulEquivOfEq heq).trans (QuotientGroup.quotientKerEquivOfSurjective ρ hρ)
  refine ⟨hC, e.isSimpleGroup_congr.2 hX, ?_⟩
  obtain ⟨a, b, hab⟩ := hXn
  exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩

end CFSG.LocalAnalysis.GLTheoremA.YS04Lift

namespace CFSG.GH74.GLS.Stage2.Local.P34
open Subgroup
open CFSG

public theorem mem_center_of_commutators_central {Q : Type*} [Group Q] (hQ : IsQuasisimple Q) {x : Q}
    (h : ∀ y : Q, x * y * x⁻¹ * y⁻¹ ∈ center Q) : x ∈ center Q := by
  obtain ⟨-, hs, a, b, hab⟩ := hQ
  have hx : (QuotientGroup.mk' (center Q)) x ∈ center (Q ⧸ center Q) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (center Q) g
    have h1 : (QuotientGroup.mk' (center Q)) (x * y * x⁻¹ * y⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (h y)
    simp only [map_mul, map_inv] at h1
    have h2 : (QuotientGroup.mk' (center Q)) x * (QuotientGroup.mk' (center Q)) y =
        (QuotientGroup.mk' (center Q)) y * (QuotientGroup.mk' (center Q)) x :=
      mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)
    exact h2.symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (Q ⧸ center Q)) with h0 | h0
  · rw [h0, Subgroup.mem_bot] at hx
    exact (QuotientGroup.eq_one_iff x).1 hx
  · exfalso
    have : a ∈ center (Q ⧸ center Q) := h0 ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.1 this b).symm

end CFSG.GH74.GLS.Stage2.Local.P34

namespace CFSG.RankThree.PartTwo.Sec14.Res6Order
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem conjugate_injective {H K : Subgroup G} {g : G} (h : conjugate H g = conjugate K g) :
    H = K := by
  have h1 := congrArg (fun L => conjugate L g⁻¹) h
  simp only [Quasithin.H13.A7.conjugate_conjugate_eq_conjugate_mul, mul_inv_cancel] at h1
  have e : ∀ L : Subgroup G, conjugate L 1 = L := fun L => by
    ext x
    simp [conjugate]
  rwa [e, e] at h1

end CFSG.RankThree.PartTwo.Sec14.Res6Order

namespace CFSG.Walter
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem isSubnormal_subgroupOf_trans {A B C : Subgroup G} (hAB : A ≤ B)
    (hA : (A.subgroupOf B).IsSubnormal) (hB : (B.subgroupOf C).IsSubnormal) :
    (A.subgroupOf C).IsSubnormal := by
  let ψ : (B.subgroupOf C) →* B :=
    { toFun := fun x => ⟨((x : C) : G), x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hA' : ((A.subgroupOf C).subgroupOf (B.subgroupOf C)).IsSubnormal := by
    convert hA.comap ψ using 1
    ext x
    exact Iff.rfl
  exact Subgroup.IsSubnormal.trans (fun x hx => hAB hx) hA' hB

end CFSG.Walter

namespace CFSG.LocalAnalysis.GorensteinLyons
open Subgroup
variable {G : Type*} [Group G]

public theorem isPGroup_inSubgroup_pCore (p : ℕ) (Y : Subgroup G) :
    IsPGroup p (CFSG.inSubgroup (CFSG.pCore p) Y) :=
  CFSG.pCore_isPGroup.map Y.subtype

end CFSG.LocalAnalysis.GorensteinLyons

namespace CFSG.LocalAnalysis.GorensteinLyons
open Subgroup
variable {G : Type*} [Group G]

public theorem le_normalizer_inSubgroup_pCore (p : ℕ) (Y : Subgroup G) :
    Y ≤ normalizer (CFSG.inSubgroup (CFSG.pCore p) Y : Set G) := by
  have h := le_normalizer_map (H := CFSG.pCore p Y) Y.subtype
  rw [normalizer_eq_top, ← MonoidHom.range_eq_map, range_subtype] at h
  exact h

end CFSG.LocalAnalysis.GorensteinLyons

namespace CFSG.ComponentClassification.GSThmB

public theorem exists_involution_lift_oddCore {Y : Type*} [Group Y] [Finite Y]
    {zb : Y ⧸ CFSG.oddCore Y} (hzb : orderOf zb = 2) :
    ∃ t : Y, orderOf t = 2 ∧ (t : Y ⧸ CFSG.oddCore Y) = zb := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective zb
  have hz2 : (k : Y ⧸ CFSG.oddCore Y) ^ 2 = 1 := by
    rw [← hzb]
    exact pow_orderOf_eq_one _
  have hk2 : k ^ 2 ∈ CFSG.oddCore Y := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hz2
  have hm : Odd (orderOf (k ^ 2)) := by
    have hd : orderOf (k ^ 2) ∣ Nat.card (CFSG.oddCore Y) := Subgroup.orderOf_dvd_natCard _ hk2
    have hc : Nat.Coprime 2 (Nat.card (CFSG.oddCore Y)) := by
      rw [BMCase.gmat_oddCore_eq_pPrimeCore_two]
      exact pPrimeCore_coprime_card (p := 2)
    exact Nat.coprime_two_left.mp (Nat.Coprime.coprime_dvd_right hd hc)
  have hzm : ((k ^ orderOf (k ^ 2) : Y) : Y ⧸ CFSG.oddCore Y) = k := by
    obtain ⟨j, hj⟩ := hm
    rw [QuotientGroup.mk_pow, hj, pow_succ, pow_mul, hz2, one_pow, one_mul]
  refine ⟨k ^ orderOf (k ^ 2), orderOf_eq_prime ?_ ?_, hzm⟩
  · rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one]
  · intro h1
    have h2 : ((k : Y) : Y ⧸ CFSG.oddCore Y) = 1 := by rw [← hzm, h1, QuotientGroup.mk_one]
    rw [h2, orderOf_one] at hzb
    exact absurd hzb (by norm_num)

end CFSG.ComponentClassification.GSThmB

namespace CFSG.RankThree.GF2n.Stroth80.HS9
open CFSG
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_pCoreIn (X : Subgroup G) : IsPGroup 2 ↥(inSubgroup (pCore 2) X) :=
  (CFSG.pCore_isPGroup (p := 2) (G := ↥X)).map X.subtype

end CFSG.RankThree.GF2n.Stroth80.HS9

namespace CFSG.QuasithinUnique.Ch1

public theorem isQuasisimple_quotient {L : Type} [Group L] (hq : CFSG.IsQuasisimple L) :
    CFSG.IsQuasisimple (L ⧸ Subgroup.center L) := by
  have hbot := EvenSporadicStandard.Induction.fi24out_center_bot hq
  have e : (L ⧸ Subgroup.center L) ⧸ Subgroup.center (L ⧸ Subgroup.center L) ≃*
      (L ⧸ Subgroup.center L) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  refine ⟨?_, e.isSimpleGroup_congr.mpr hq.2.1, ?_⟩
  · have := hq.1
    exact Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center L))
      (QuotientGroup.mk'_surjective _)
  · obtain ⟨a, b, hab⟩ := hq.2.2
    exact ⟨e.symm a, e.symm b, fun h =>
      hab (e.symm.injective (by rw [map_mul, map_mul]; exact h))⟩

end CFSG.QuasithinUnique.Ch1

namespace CFSG.EvenSporadicStandard.HSStd.Prop13
open Subgroup
variable {H : Type} [Group H]

public theorem isSimpleGroup_of_center_eq_bot {M : Subgroup H} (hq : CFSG.IsQuasisimple ↥M)
    (hc : center ↥M = ⊥) : IsSimpleGroup ↥M := by
  let e : (↥M ⧸ center ↥M) ≃* ↥M :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  have := hq.2.1
  exact e.symm.isSimpleGroup

end CFSG.EvenSporadicStandard.HSStd.Prop13

namespace CFSG.RankThree.PartTwo.Sec14.Main148

public theorem eq_of_le_of_isSubnormal_of_isQuasisimple {Γ : Type*} [Group Γ] {K J : Subgroup Γ}
    (hKJ : K ≤ J) (hJ : IsQuasisimple ↥J) (hKp : Group.IsPerfect ↥K) (hK1 : Nontrivial ↥K)
    (hKs : (K.subgroupOf J).IsSubnormal) : K = J := by
  rcases Monster.B.CTIB.subnormal_eq_top_or_le_center hJ hKs with htop | hcen
  · exact le_antisymm hKJ (Subgroup.subgroupOf_eq_top.mp htop)
  · exfalso
    have hcomm : ∀ a b : ↥K, a * b = b * a := by
      intro a b
      have ha : (⟨a, hKJ a.2⟩ : ↥J) ∈ Subgroup.center ↥J := hcen a.2
      have h := Subgroup.mem_center_iff.mp ha ⟨b, hKJ b.2⟩
      exact Subtype.ext (congrArg Subtype.val h).symm
    exact Group.IsPerfect.not_isSolvable ↥K (Group.isSolvable_of_comm hcomm)

end CFSG.RankThree.PartTwo.Sec14.Main148

namespace CFSG.HardMathSupport.Timmesfeld.LocalTwo

public theorem isQuasisimple_of_simple_perfect {G : Type*} [Group G] (hs : IsSimpleGroup G)
    (hperf : Group.IsPerfect G) (hnc : ∃ x y : G, x * y ≠ y * x) : CFSG.IsQuasisimple G := by
  have hc : Subgroup.center G = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · exact h
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnc
      have : y ∈ Subgroup.center G := h ▸ Subgroup.mem_top y
      exact hxy ((Subgroup.mem_center_iff.1 this x))
  let e : (G ⧸ Subgroup.center G) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  refine ⟨hperf, MulEquiv.isSimpleGroup e, ?_⟩
  obtain ⟨x, y, hxy⟩ := hnc
  exact ⟨e.symm x, e.symm y, fun h => hxy (by
    have := congrArg e h
    simpa using this)⟩

end CFSG.HardMathSupport.Timmesfeld.LocalTwo

namespace CFSG.Quasithin.H13.A5
variable {Q : Type*} [Group Q]

public theorem le_center_of_isSolvable_of_isQuasisimple (hQ : CFSG.IsQuasisimple Q) {N : Subgroup Q}
    [N.Normal] (hN : Group.IsSolvable ↥N) : N ≤ Subgroup.center Q := by
  rcases Monster.B.CTIB.subnormal_eq_top_or_le_center hQ (Subgroup.Normal.isSubnormal ‹_›) with h | h
  · exfalso
    obtain ⟨hperf, -, a, b, hab⟩ := hQ
    have : Group.IsSolvable Q := by
      rw [h] at hN
      exact Group.isSolvable_of_surjective
        (f := (Subgroup.topEquiv : ↥(⊤ : Subgroup Q) ≃* Q).toMonoidHom) Subgroup.topEquiv.surjective
    have hnt : Nontrivial Q := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      apply hab
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      rw [Subsingleton.elim a 1, Subsingleton.elim b 1]
    exact Group.IsPerfect.not_isSolvable Q this
  · exact h

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin
variable {X : Type*} [Group X]

public theorem _root_.CFSG.Quasithin.H13.NQBlock.le_center_of_isSolvable_of_isQuasisimple (hq : CFSG.IsQuasisimple X) (D : Subgroup X) [D.Normal]
    (hDs : Group.IsSolvable D) : D ≤ Subgroup.center X := by
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hq D with h | h
  · exact h
  · exfalso
    have e : ↥D ≃* X := (MulEquiv.subgroupCongr h).trans Subgroup.topEquiv
    have hsolv : Group.IsSolvable X :=
      Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    obtain ⟨a, b, hab⟩ := hq.2.2
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hne : x * y ≠ y * x := fun h' => hab (by rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h'])
    have : Nontrivial X := ⟨⟨x * y, y * x, hne⟩⟩
    have := hq.1
    exact Group.IsPerfect.not_isSolvable X hsolv

end CFSG.Quasithin

namespace CFSG.LieType.SteinbergBR.BlockPar

public theorem isPerfect_subgroupOf {G : Type*} [Group G] {J Q : Subgroup G} (hJQ : J ≤ Q)
    (hJ : ⁅J, J⁆ = J) : Group.IsPerfect (J.subgroupOf Q) := by
  rw [Subgroup.isPerfect_iff]
  apply Subgroup.map_injective Q.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left hJQ, hJ]

end CFSG.LieType.SteinbergBR.BlockPar

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem map_conj_eq_conjugate (X : Subgroup G) (h : G) :
    X.map (MulAut.conj h).toMonoidHom = conjugate X h⁻¹ := by
  unfold conjugate
  rw [inv_inv]

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.Quasithin.SteinbergCC
open Subgroup
open scoped commutatorElement

public theorem eq_bot_of_isPerfect_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {K : Subgroup G} (hK : Group.IsPerfect K) (hKp : IsPGroup p K) : K = ⊥ := by
  have : Group.IsNilpotent K := hKp.isNilpotent
  by_contra hne
  have : Nontrivial K := (nontrivial_iff_ne_bot K).mpr hne
  exact Group.IsPerfect.not_isNilpotent K ‹_›

end CFSG.Quasithin.SteinbergCC

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem isComponent_subgroupOf_of_le {L K H : Subgroup G} (hLK : L ≤ K) (hKH : K ≤ H)
    (h : IsComponent (L.subgroupOf H)) : IsComponent (L.subgroupOf K) := by
  refine ⟨?_, ?_⟩
  · exact CFSG.LocalCores.isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hLK).symm
      (CFSG.LocalCores.isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe (hLK.trans hKH)) h.1)
  · have := h.2.comap (Subgroup.inclusion hKH)
    convert this using 1
    ext x
    simp [Subgroup.mem_subgroupOf]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.GH74.GLS.Th2.P72c
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem not_isSolvable_of_isQuasisimple {J : Subgroup G} (hJ : CFSG.IsQuasisimple ↥J) :
    ¬ Group.IsSolvable ↥J := by
  intro hsolv
  obtain ⟨-, hsimple, a, b, hab⟩ := hJ
  have hsolv' : Group.IsSolvable (↥J ⧸ center ↥J) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective (center ↥J))
  have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsolv'
  exact hab (hcomm a b)

end CFSG.GH74.GLS.Th2.P72c

namespace CFSG.RankThree.GF2n.Tim78
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_inSubgroup_pCore {M B : Subgroup G} (hBM : B ≤ M)
    (hMB : M ≤ Subgroup.normalizer (B : Set G)) (hB2 : IsPGroup 2 B) :
    B ≤ inSubgroup (pCore 2) M := by
  have hn : (B.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hBM).mpr hMB
  have hp : IsPGroup 2 (B.subgroupOf M) :=
    hB2.of_equiv (Subgroup.subgroupOfEquivOfLe hBM).symm
  have hle : B.subgroupOf M ≤ pCore 2 M := le_sSup ⟨hn, hp⟩
  intro b hb
  exact ⟨⟨b, hBM hb⟩, hle (Subgroup.mem_subgroupOf.mpr hb), rfl⟩

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.RankThree.PartTwo.Sec4.Res4Seven

public theorem le_perfectResidual_of_isPerfect {Γ : Type} [Group Γ] {L : Subgroup Γ}
    (hL : Group.IsPerfect L) : L ≤ perfectResidual Γ := by
  have h : ∀ n : ℕ, L ≤ Subgroup.derivedSeries Γ n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      calc L = ⁅L, L⁆ := Subgroup.commutator_eq_self.symm
        _ ≤ ⁅Subgroup.derivedSeries Γ n, Subgroup.derivedSeries Γ n⁆ :=
            Subgroup.commutator_mono ih ih
  exact le_iInf h

end CFSG.RankThree.PartTwo.Sec4.Res4Seven

namespace CFSG.RankThree.PartTwo.Sec4.Item462Proof
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_inSubgroup_pCore (H : Subgroup G) :
    H ≤ Subgroup.normalizer ((inSubgroup (CFSG.pCore 2) H : Subgroup G) : Set G) := by
  have hle : inSubgroup (CFSG.pCore 2) H ≤ H := Subgroup.map_subtype_le _
  have hn : ((inSubgroup (CFSG.pCore 2) H).subgroupOf H).Normal := by
    rw [show (inSubgroup (CFSG.pCore 2) H).subgroupOf H = CFSG.pCore 2 H from
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _]
    exact CFSG.pCore_normal
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hn

end CFSG.RankThree.PartTwo.Sec4.Item462Proof

namespace CFSG.Quasithin.H13

public theorem isQuasisimple_of_isSimpleGroup_of_isPerfect {Q : Type*} [Group Q] [hs : IsSimpleGroup Q]
    [hp : Group.IsPerfect Q] : CFSG.IsQuasisimple Q := by
  have hnc : ¬ IsMulCommutative Q := Group.IsPerfect.not_isMulCommutative Q
  have hZ : Subgroup.center Q = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
    · exact h
    · exact absurd (Subgroup.center_eq_top_iff.mp h) hnc
  let e : Q ⧸ Subgroup.center Q ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have : Nontrivial (Q ⧸ Subgroup.center Q) := e.toEquiv.nontrivial
  refine ⟨hp, IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective, ?_⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : Q, a * b ≠ b * a := by
    by_contra hall
    exact hnc ⟨⟨fun a b => by_contra fun h => hall ⟨a, b, h⟩⟩⟩
  exact ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective (by rw [map_mul, map_mul]; exact h))⟩

end CFSG.Quasithin.H13

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148A

public theorem isQuasisimple_of_simple_perfect {Q : Type*} [Group Q] (hs : IsSimpleGroup Q)
    (hp : Group.IsPerfect Q) : CFSG.IsQuasisimple Q := by
  have := hs
  have hnc : ∃ a b : Q, a * b ≠ b * a := by
    by_contra hcon
    push Not at hcon
    have hcent : (⊤ : Subgroup Q) ≤ Subgroup.centralizer ((⊤ : Subgroup Q) : Set Q) := by
      intro x _
      rw [Subgroup.mem_centralizer_iff]
      intro h _
      exact hcon h x
    have h2 : commutator Q = ⊥ := Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hcent
    rw [hp.commutator_eq_top] at h2
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    have hx' : x ∈ (⊤ : Subgroup Q) := Subgroup.mem_top x
    rw [h2, Subgroup.mem_bot] at hx'
    exact hx hx'
  have hZ : Subgroup.center Q = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Q) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnc
      have ha : a ∈ Subgroup.center Q := h ▸ Subgroup.mem_top a
      exact hab ((Subgroup.mem_center_iff.1 ha) b).symm
  let eQ : Q ⧸ Subgroup.center Q ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  obtain ⟨a, b, hab⟩ := hnc
  refine ⟨hp, eQ.isSimpleGroup, eQ.symm a, eQ.symm b, fun h => hab ?_⟩
  simpa using congrArg eQ h

end CFSG.RankThree.PartTwo.Sec14.Ronan148A

namespace CFSG.RankThree.PartTwo.Sec3
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isComponent_map_of_normal {H : Subgroup G} (hH : H.Normal) {C : Subgroup H}
    (hC : CFSG.IsComponent C) : CFSG.IsComponent (C.map H.subtype) := by
  obtain ⟨hq, hsn⟩ := hC
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv
    (C.equivMapOfInjective H.subtype Subtype.val_injective) hq, ?_⟩
  have hXH : C.map H.subtype ≤ H := Subgroup.map_subtype_le C
  have hsub : (C.map H.subtype).subgroupOf H = C := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have hcx' : c = x := Subtype.ext hcx
      exact hcx' ▸ hc
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hX : ((C.map H.subtype).subgroupOf H).IsSubnormal := by
    rw [hsub]
    exact hsn
  exact Subgroup.IsSubnormal.trans hXH hX hH.isSubnormal

end CFSG.RankThree.PartTwo.Sec3

namespace CFSG.AGLEmbeddingD2.Wilson.Proving

public theorem not_isSolvable_of_isPerfect {K : Type*} [Group K] [Nontrivial K] [Group.IsPerfect K] :
    ¬ Group.IsSolvable K :=
  Group.IsPerfect.not_isSolvable K

end CFSG.AGLEmbeddingD2.Wilson.Proving

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L203

public theorem isPerfect_of_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B) (h : Group.IsPerfect A) :
    Group.IsPerfect B :=
  Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

end CFSG.GH74.GLS.Stage2.Final.Thm6.L203
