module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Interface

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

abbrev Gx (x : G) : Subgroup G := centralizer ({x} : Set G)

abbrev Gxy (x y : G) : Subgroup G := centralizer ({x, y} : Set G)

abbrev Gxyz (x y w : G) : Subgroup G := centralizer ({x, y, w} : Set G)

theorem mem_Gx {x g : G} : g ∈ Gx x ↔ x * g = g * x :=
  Subgroup.mem_centralizer_singleton_iff.trans eq_comm

theorem mem_Gxy {x y g : G} : g ∈ Gxy x y ↔ g ∈ Gx x ∧ g ∈ Gx y := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    forall_eq_or_imp, forall_eq]

theorem Gxy_eq_inf (x y : G) : Gxy x y = Gx x ⊓ Gx y := by
  ext g
  simp only [mem_Gxy, Subgroup.mem_inf]

theorem mem_Gxyz {x y w g : G} : g ∈ Gxyz x y w ↔ g ∈ Gx x ∧ g ∈ Gx y ∧ g ∈ Gx w := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    forall_eq_or_imp, forall_eq]

theorem Gxyz_eq_inf (x y w : G) : Gxyz x y w = Gxy x y ⊓ Gx w := by
  ext g
  simp only [mem_Gxyz, mem_Gxy, Subgroup.mem_inf, and_assoc]

theorem self_mem_Gx (x : G) : x ∈ Gx x := mem_Gx.2 rfl

@[expose] def GxSelf (x : G) : ↥(Gx x) := ⟨x, self_mem_Gx x⟩

@[expose] def derivedOf (H : Subgroup G) : Subgroup G :=
  (_root_.commutator ↥H).map H.subtype

abbrev Qz (z : G) : Subgroup G := CFSG.Open.pCoreOf 2 (Gx z)

abbrev Gbar (z : G) : Type := ↥(Gx z) ⧸ CFSG.pCore 2 ↥(Gx z)

@[expose] def ConjIn (K : Subgroup G) (x y : G) : Prop := ∃ k ∈ K, k * x * k⁻¹ = y

structure IsConjOrbit (K : Subgroup G) (S : Set G) : Prop where
  conj_mem : ∀ k ∈ K, ∀ c ∈ S, k * c * k⁻¹ ∈ S
  nonempty : S.Nonempty
  transitive : ∀ c ∈ S, ∀ c' ∈ S, ∃ k ∈ K, k * c * k⁻¹ = c'

structure IsOrbitPartition {ι : Type} (K : Subgroup G) (S : Set G) (P : ι → Set G) : Prop where
  subset : ∀ i, P i ⊆ S
  cover : ∀ c ∈ S, ∃ i, c ∈ P i
  disjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  orbit : ∀ i, IsConjOrbit K (P i)

@[expose] def StabCard {ι : Type} (K : Subgroup G) (P : ι → Set G) (n : ι → ℕ) : Prop :=
  ∀ i, ∀ c ∈ P i, Nat.card ↥(K ⊓ Gx c) = n i

@[expose] def orb2A (a x : G) : Set G := {b | IsConj a b ∧ IsConj a (x * b)}

@[expose] def orb2AB (a z x : G) : Set G := {w | IsConj z w ∧ IsConj a (x * w)}

@[expose] def orb2B (a z x : G) : Set G := {b | IsConj a b ∧ IsConj z (x * b)}

@[expose] def orb2BB (_a z x : G) : Set G := {w | IsConj z w ∧ IsConj z (x * w)}

@[expose] def orb3A (a x : G) : Set G :=
  {c | IsConj a c ∧ orderOf (x * c) = 3 ∧ (orb2A a x ∩ orb2A a c).Nonempty}

@[expose] def orb4A (a z x : G) : Set G := {c | IsConj a c ∧ IsConj z ((x * c) ^ 2)}

@[expose] def orb4B (a x : G) : Set G := {c | IsConj a c ∧ IsConj a ((x * c) ^ 2)}

@[expose] def orb6A (a x : G) : Set G :=
  {c | IsConj a c ∧ orderOf (x * c) = 6 ∧ IsConj a ((x * c) ^ 3)}

@[expose] def oddSet (a x : G) : Set G :=
  {c | IsConj a c ∧ c ≠ x ∧ Odd (orderOf (x * c)) ∧ ∃ t, IsConj a t ∧ t ∈ Gxy x c}

@[expose] def orb5A (a x : G) : Set G :=
  {c | c ∈ oddSet a x ∧ orderOf (x * c) = 5 ∧
    ∀ t, IsConj a t → t ∈ Gxy x c → IsNonsplitDoubleCoverOfS5 ↥(Gxyz x t c)}

@[expose] def orb5E (a x : G) : Set G :=
  {c | c ∈ oddSet a x ∧ orderOf (x * c) = 5 ∧
    ∀ t, IsConj a t → t ∈ Gxy x c →
      Nonempty (↥(Gxyz x t c) ≃* Multiplicative (ZMod 2) × DihedralGroup 5)}

@[expose] def gammaSet (a z x : G) : Set G :=
  {x} ∪ orb2A a x ∪ orb2B a z x ∪ orb3A a x ∪ orb4A a z x ∪ orb4B a x ∪ orb5A a x ∪
    orb5E a x ∪ orb6A a x

@[expose] def IsConjOrbitStab (K : Subgroup G) (S : Set G) (n : ℕ) : Prop :=
  IsConjOrbit K S ∧ ∀ c ∈ S, Nat.card ↥(K ⊓ Gx c) = n

@[expose] def IsElemTwo (n : ℕ) (E : Subgroup G) : Prop :=
  CFSG.Open.IsElemAbelian 2 E ∧ Nat.card E = 2 ^ n

@[expose] def IsMinusExtraspecial (m : ℕ) (D : Subgroup G) : Prop :=
  CFSG.IsExtraspecial 2 ↥D ∧ Nat.card D = 2 ^ (1 + 2 * m) ∧
    ¬ ∃ E : Subgroup G, E ≤ D ∧ CFSG.Open.IsElemAbelian 2 E ∧ Nat.card E = 2 ^ (m + 1)

abbrev barOf (w : G) (x : ↥(Gx w)) : Gbar w := QuotientGroup.mk x

@[expose] def centQtilde (w x : G) : Set G :=
  {q | q ∈ Qz w ∧ ⁅q, x⁆ ∈ Subgroup.zpowers w}

inductive OrbitKind
  | k2A | k2B | k3A | k4A | k4B | k5A | k5E | k6A
  deriving DecidableEq

@[expose] def orbitOf (a z x : G) : OrbitKind → Set G
  | .k2A => orb2A a x
  | .k2B => orb2B a z x
  | .k3A => orb3A a x
  | .k4A => orb4A a z x
  | .k4B => orb4B a x
  | .k5A => orb5A a x
  | .k5E => orb5E a x
  | .k6A => orb6A a x

end CFSG.EvenSporadicStandard.HNRecog.Section3

end

namespace CFSG.EvenSporadicStandard.HNRecog.Section4
open Section3

end CFSG.EvenSporadicStandard.HNRecog.Section4

namespace CFSG.EvenSporadicStandard.HNRecog.Section3Model
open Subgroup
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G]

public theorem derivedOf_le_commutator (X : Subgroup G) : derivedOf X ≤ _root_.commutator G := by
  have h : (_root_.commutator ↥X).map X.subtype ≤ _root_.commutator G := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact h

end CFSG.EvenSporadicStandard.HNRecog.Section3Model

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G] [Finite G] {a : G}

omit [Finite G] in
public lemma invFourACount_inf_leq (a b y t : G) :
    Gxy a y ⊓ Gxyz b y t ≤ Gxyz a y t := by
  intro g hg
  rw [Subgroup.mem_inf] at hg
  rw [mem_Gxyz] at hg ⊢
  exact ⟨(mem_Gxy.mp hg.1).1, hg.2.2⟩

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem exists_labelled_facts (hI : TwoHSInterface) {G : Type} [Group G] {a z : G}
    (h : IsF5Type a z) : ∃ z' b' u' : ↥(Gx a), TwoHSFacts ↥(Gx a) (GxSelf a) z' b' u' := by
  obtain ⟨E, hE⟩ := h.cent_a
  obtain ⟨a', z', b', u', haf⟩ := hI.facts ↥(Gx a) E hE
  have hself_center : GxSelf a ∈ Subgroup.center ↥(Gx a) := by
    refine Subgroup.mem_center_iff.mpr fun x => ?_
    apply Subtype.ext
    exact (mem_Gx.mp x.2).symm
  have hself_ord : orderOf (GxSelf a) = 2 := by
    simpa [GxSelf] using h.orderOf_a
  have hself_ne_one : GxSelf a ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hself_ord
    exact (by decide : (1 : ℕ) ≠ 2) hself_ord
  have hself_zpow : GxSelf a ∈ Subgroup.zpowers a' := by
    rw [← haf.center_eq]
    exact hself_center
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hself_zpow
  have hkmod : a' ^ (k % 2) = GxSelf a := by
    have h' := zpow_mod_orderOf a' k
    rw [haf.orderOf_a] at h'
    exact h'.trans hk
  have haeq : a' = GxSelf a := by
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · exfalso
      have h1' : GxSelf a = 1 := by rw [← hkmod, h0, zpow_zero]
      exact hself_ne_one h1'
    · rw [← hkmod, h1, zpow_one]
  exact ⟨z', b', u', by rw [haeq] at haf; exact haf⟩

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public lemma Gxy_le_Gx_mul (x y : G) : Gxy x y ≤ Gx (x * y) := by
  intro g hg
  obtain ⟨hx, hy⟩ := mem_Gxy.mp hg
  rw [mem_Gx] at hx hy ⊢
  calc (x * y) * g = x * (y * g) := mul_assoc x y g
    _ = x * (g * y) := by rw [hy]
    _ = (x * g) * y := (mul_assoc x g y).symm
    _ = (g * x) * y := by rw [hx]
    _ = g * (x * y) := mul_assoc g x y

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G] {a : G}

public theorem oddSet_rep {b : G} (h : IsConj a b) (x : G) : oddSet b x = oddSet a x := by
  ext c
  simp only [oddSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, t, ht, htm⟩
    exact ⟨h.trans h1, h2, h3, t, h.trans ht, htm⟩
  · rintro ⟨h1, h2, h3, t, ht, htm⟩
    exact ⟨h.symm.trans h1, h2, h3, t, h.symm.trans ht, htm⟩

end CFSG.EvenSporadicStandard.HNRecog.AutGamma

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G] {a : G}

public theorem orb2A_rep {b : G} (h : IsConj a b) (x : G) : orb2A b x = orb2A a x := by
  ext c
  simp only [orb2A, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h.trans h1, h.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h.symm.trans h1, h.symm.trans h2⟩

end CFSG.EvenSporadicStandard.HNRecog.AutGamma

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Gxy_comm (x y : G) : Gxy x y = Gxy y x := by
  show Subgroup.centralizer ({x, y} : Set G) = Subgroup.centralizer ({y, x} : Set G)
  rw [Set.pair_comm x y]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section4
open Section3
open scoped commutatorElement

public lemma barOf_sq_eq_one {G : Type} [Group G] {z c : G} (hc : c ∈ Gx z)
    (hc2 : c ^ 2 = 1) : (barOf z (⟨c, hc⟩ : ↥(Gx z))) ^ 2 = 1 := by
  have hc' : (⟨c, hc⟩ : ↥(Gx z)) ^ 2 = 1 := by
    apply Subtype.ext
    simpa using hc2
  change (QuotientGroup.mk (⟨c, hc⟩ : ↥(Gx z))) ^ 2 = 1
  rw [← QuotientGroup.mk_pow, hc', QuotientGroup.mk_one]

end CFSG.EvenSporadicStandard.HNRecog.Section4

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem gzNo_Qz_le (z : G) : Qz z ≤ Gx z :=
  Subgroup.map_subtype_le _

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem s7_shape_Gxyz_inf (a d x : G) : Gxyz a d x = Gxy a x ⊓ Gx d := by
  ext g
  simp only [Gxyz_eq_inf, Gxy_eq_inf, Subgroup.mem_inf]
  tauto

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G] {a : G}

public theorem orb5A_rep {b : G} (h : IsConj a b) (x : G) : orb5A b x = orb5A a x := by
  have hx : oddSet b x = oddSet a x := oddSet_rep h x
  ext c
  simp only [orb5A, Set.mem_ofPred_eq, hx]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht htm => h3 t (h.symm.trans ht) htm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht htm => h3 t (h.trans ht) htm⟩

end CFSG.EvenSporadicStandard.HNRecog.AutGamma

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G] {a : G}

public theorem orb5E_rep {b : G} (h : IsConj a b) (x : G) : orb5E b x = orb5E a x := by
  have hx : oddSet b x = oddSet a x := oddSet_rep h x
  ext c
  simp only [orb5E, Set.mem_ofPred_eq, hx]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht htm => h3 t (h.symm.trans ht) htm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun t ht htm => h3 t (h.trans ht) htm⟩

end CFSG.EvenSporadicStandard.HNRecog.AutGamma

namespace CFSG.EvenSporadicStandard.HNRecog.AutGamma
open CFSG.EvenSporadicStandard.HNRecog
open CFSG.EvenSporadicStandard.HNRecog.Section3
variable {G : Type} [Group G] {a : G}

public theorem orb3A_rep {b : G} (h : IsConj a b) (x : G) : orb3A b x = orb3A a x := by
  ext c
  have hx : orb2A b x = orb2A a x := orb2A_rep h x
  have hc : orb2A b c = orb2A a c := orb2A_rep h c
  simp only [orb3A, Set.mem_ofPred_eq, hx, hc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h.trans h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h.symm.trans h1, h2, h3⟩

end CFSG.EvenSporadicStandard.HNRecog.AutGamma

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem gamma_orb6A_eq {a x : G} (hx : IsConj a x) (y : G) : orb6A x y = orb6A a y := by
  ext c
  simp only [orb6A, Set.mem_ofPred_eq, gamma_isConj_iff hx]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem gamma_orb4B_eq {a x : G} (hx : IsConj a x) (y : G) : orb4B x y = orb4B a y := by
  ext c
  simp only [orb4B, Set.mem_ofPred_eq, gamma_isConj_iff hx]

end CFSG.EvenSporadicStandard.HNRecog.Section3
