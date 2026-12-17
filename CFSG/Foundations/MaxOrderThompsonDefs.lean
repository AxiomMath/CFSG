module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Order.Lattice.Nat

public section

namespace CFSG

open Subgroup

variable {G : Type*} [Group G]

variable (G) in
@[expose] noncomputable def maxAbelianOrder : ℕ :=
  sSup {n : ℕ | ∃ A : Subgroup G, IsMulCommutative A ∧ Nat.card A = n}

variable (G) in
@[expose] def maxOrderAbelianFamily : Set (Subgroup G) :=
  {A | IsMulCommutative A ∧ Nat.card A = maxAbelianOrder G}

variable (G) in
@[expose] def orderThompson : Subgroup G :=
  sSup (maxOrderAbelianFamily G)

variable (G) in
@[expose] def orderZJ : Subgroup G :=
  (center (orderThompson G)).map (orderThompson G).subtype

@[expose] def ambientOrderThompson (S : Subgroup G) : Subgroup G :=
  (orderThompson S).map S.subtype

@[expose] def ambientOrderZJ (S : Subgroup G) : Subgroup G :=
  (orderZJ S).map S.subtype

end CFSG

end

namespace CFSG.StandardType.TwE6MaxEleven
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.s81f_card_map {Y : Type} [Group Y] (e : X ≃* Y) (A : Subgroup X) :
    Nat.card (A.map e.toMonoidHom) = Nat.card A :=
  (Nat.card_congr (Subgroup.equivMapOfInjective A e.toMonoidHom e.injective).toEquiv).symm

end CFSG.StandardType.TwE6MaxEleven

namespace CFSG

public theorem card_sup_le_mul627 {G : Type} [CommGroup G] [Finite G] (A B : Subgroup G) :
    Nat.card ↥(A ⊔ B) ≤ Nat.card ↥A * Nat.card ↥B := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_surjective
    (fun p : ↥A × ↥B => (⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩ : ↥(A ⊔ B))) ?_
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

end CFSG

namespace CFSG

public theorem card_two_subgroup {X : Type*} [Group X] {P : Subgroup X} (hP : Nat.card P = 2) {s : X}
    (hs : s ∈ P) (hs1 : s ≠ 1) : ∀ a ∈ P, a = 1 ∨ a = s := by
  obtain ⟨x, y, hxy, hset⟩ := Nat.card_eq_two_iff.mp hP
  have hx : ∀ e : P, e = x ∨ e = y := fun e => by
    have : e ∈ ({x, y} : Set P) := hset ▸ Set.mem_univ e
    simpa using this
  intro a ha
  have hs1' : (⟨s, hs⟩ : P) ≠ 1 := fun h => hs1 (congrArg Subtype.val h)
  by_contra hcon
  push Not at hcon
  have ha1 : (⟨a, ha⟩ : P) ≠ 1 := fun h => hcon.1 (congrArg Subtype.val h)
  have has : (⟨a, ha⟩ : P) ≠ ⟨s, hs⟩ := fun h => hcon.2 (congrArg Subtype.val h)
  rcases hx 1 with h1 | h1 <;> rcases hx ⟨s, hs⟩ with h2 | h2 <;> rcases hx ⟨a, ha⟩ with h3 | h3 <;>
    simp_all

end CFSG

namespace CFSG.CGT.PushingUpLit.SolKNA.C4Aux
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

end CFSG.CGT.PushingUpLit.SolKNA.C4Aux

namespace CFSG.HardMathSupport.Timmesfeld.LieRank.O7

public theorem _root_.CFSG.StandardType.ggQ2s08y_card_sup_le_mul {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (hK : K ≤ Subgroup.normalizer (H : Set G)) : Nat.card ↥(H ⊔ K) ≤ Nat.card H * Nat.card K := by
  classical
  let f : H × K → G := fun x => (x.1 : G) * x.2
  let T : Subgroup G :=
    { carrier := Set.range f
      mul_mem' := by
        rintro _ _ ⟨⟨a, q⟩, rfl⟩ ⟨⟨a', q'⟩, rfl⟩
        have hq : (q : G) * a' * (q : G)⁻¹ ∈ H := by
          have := (Subgroup.mem_normalizer_iff.mp (hK q.2) (a' : G)).1 a'.2
          simpa using this
        refine ⟨⟨a * ⟨_, hq⟩, q * q'⟩, ?_⟩
        simp [f, mul_assoc]
      one_mem' := ⟨⟨1, 1⟩, by simp [f]⟩
      inv_mem' := by
        rintro _ ⟨⟨a, q⟩, rfl⟩
        have hq : (q : G)⁻¹ * (a : G)⁻¹ * (q : G) ∈ H := by
          have := (Subgroup.mem_normalizer_iff.mp (hK (inv_mem q.2)) ((a : G)⁻¹)).1 (inv_mem a.2)
          simpa using this
        refine ⟨⟨⟨_, hq⟩, q⁻¹⟩, ?_⟩
        simp [f, mul_assoc] }
  have hHT : H ≤ T := fun a ha => ⟨⟨⟨a, ha⟩, 1⟩, by simp [f]⟩
  have hKT : K ≤ T := fun q hq => ⟨⟨1, ⟨q, hq⟩⟩, by simp [f]⟩
  calc Nat.card ↥(H ⊔ K) ≤ Nat.card T := Subgroup.card_le_of_le (sup_le hHT hKT)
    _ ≤ Nat.card (H × K) := by
        refine Nat.card_le_card_of_surjective (fun x : H × K => (⟨f x, x, rfl⟩ : T)) ?_
        rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩
    _ = Nat.card H * Nat.card K := Nat.card_prod _ _

end CFSG.HardMathSupport.Timmesfeld.LieRank.O7

namespace CFSG.ComponentClassification.SymmetricLocal

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec12W_card_subgroupOf {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card (H.subgroupOf K) = Nat.card ↥(K ⊓ H) := by
  rw [← Subgroup.card_map_of_injective K.subtype_injective, Subgroup.subgroupOf_map_subtype,
    inf_comm]

end CFSG.ComponentClassification.SymmetricLocal

namespace CFSG.StandardType.FrameBs

end CFSG.StandardType.FrameBs

namespace CFSG.Quasithin.S146zU.UC2

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22r3e5c_card_prod {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    Nat.card ↥(A.prod B) = Nat.card ↥A * Nat.card ↥B := by
  rw [Nat.card_congr (Subgroup.prodEquiv A B).toEquiv, Nat.card_prod]

end CFSG.Quasithin.S146zU.UC2

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral

public theorem _root_.CFSG.GH74.GLS.Stage4.Rest.t2_omega1_mem_of_card_four {Y : Type} [Group Y] [Finite Y] {S : Subgroup Y}
    (hS : Nat.card S = 4) {a b c e : Y} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∀ x ∈ S, x = a ∨ x = b ∨ x = c ∨ x = e := by
  classical
  intro x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  have hsub : ({x, a, b, c, e} : Set Y) ⊆ (S : Set Y) := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({x, a, b, c, e} : Set Y).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (by simp [h1, h2, h3, h4]),
      Set.ncard_insert_of_notMem (by simp [hab, hac, hae]),
      Set.ncard_insert_of_notMem (by simp [hbc, hbe]),
      Set.ncard_insert_of_notMem (by simp [hce]), Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h5, ← Nat.card_coe_set_eq] at this
  change 5 ≤ Nat.card S at this
  omega

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG.StandardType.KG87B

public theorem _root_.CFSG.prod_zpow_eq_zpow_finsetSum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (y : G)
    (e : ι → ℤ) : ∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

end CFSG.StandardType.KG87B

namespace CFSG

public theorem ggKGTr_card_multiplicative {p r : ℕ} :
    Nat.card (Multiplicative (Fin r → ZMod p)) = p ^ r := by
  change Nat.card (Fin r → ZMod p) = p ^ r
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CFSG

namespace CFSG.StandardType

public lemma _root_.CFSG.StandardType.ggTBJSpC_card_subtype_notMem {n : ℕ} (I : Finset (Fin n)) :
    Nat.card {i : Fin n // i ∉ I} = n - I.card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin]

end CFSG.StandardType

namespace CFSG.LocalAnalysis.RankThreeTheoremC
variable {M : Type*} [Group M]

public theorem uni_mem_normalizer_of_conj [Finite M] {g a b : M}
    (ha : g * a * g⁻¹ ∈ Subgroup.closure ({a, b} : Set M))
    (hb : g * b * g⁻¹ ∈ Subgroup.closure ({a, b} : Set M)) :
    g ∈ Subgroup.normalizer (Subgroup.closure ({a, b} : Set M) : Set M) := by
  set X := Subgroup.closure ({a, b} : Set M)
  have hle : X.map (MulAut.conj g).toMonoidHom ≤ X := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, (rfl | rfl), rfl⟩
    · exact ha
    · exact hb
  have heq : X.map (MulAut.conj g).toMonoidHom = X :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])
  rw [Subgroup.mem_normalizer_iff]
  intro s
  refine ⟨fun hs => hle ⟨s, hs, rfl⟩, fun hs => ?_⟩
  rw [← heq] at hs
  obtain ⟨t, ht, hts⟩ := hs
  have : t = s := by simpa [MulAut.conj_apply] using hts
  rwa [← this]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02
open CFSG
open Subgroup
variable {K : Type} [Group K]

end CFSG.ComponentClassification.Sol76.Sig.GSYard02

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral

public theorem _root_.CFSG.RankThree.GF2n.Tim77.sec53t_card_le_two {Y : Type} [Group Y] [Finite Y] {S : Subgroup Y} {a b : Y}
    (h : ∀ x ∈ S, x = a ∨ x = b) : Nat.card S ≤ 2 := by
  classical
  have hsub : (S : Set Y) ⊆ ({a, b} : Set Y) := fun x hx => by
    rcases h x hx with h | h <;> simp [h]
  calc Nat.card S = (S : Set Y).ncard := (Nat.card_coe_set_eq _)
    _ ≤ ({a, b} : Set Y).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG

public theorem quotFiniteMulAut (X : Type) [Group X] [Finite X] : Finite (MulAut X) :=
  Finite.of_injective (fun f : MulAut X => (f : X → X)) fun _ _ h => MulEquiv.ext (congrFun h)

end CFSG

namespace CFSG.RankThree.PartTwo.Sec14.Wales1411W
open CFSG
variable {M : Type} [Group M] [Finite M]

end CFSG.RankThree.PartTwo.Sec14.Wales1411W

namespace CFSG.AGLEmbedding.KFactProofs.TargetTwo

public theorem _root_.CFSG.ggIE_finite_mulAut {L : Type} [Group L] [Finite L] : Finite (MulAut L) :=
  Finite.of_injective (fun f : MulAut L => (f : L → L)) (fun _ _ h => MulEquiv.ext (congrFun h))

end CFSG.AGLEmbedding.KFactProofs.TargetTwo

namespace CFSG.ClassicalInvolution.Q3.TC.Thin
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem card_le_two_mul_of_mem_or {K C : Subgroup G} {k₀ : G}
    (h : ∀ k ∈ K, k ∈ C ∨ k₀⁻¹ * k ∈ C) : Nat.card K ≤ 2 * Nat.card C := by
  classical
  let f : ↥K → Bool × ↥C := fun k =>
    if hk : (k : G) ∈ C then (false, ⟨k, hk⟩) else (true, ⟨k₀⁻¹ * k, (h k k.2).resolve_left hk⟩)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : (a : G) ∈ C <;> by_cases hb : (b : G) ∈ C <;>
      simp only [f, ha, hb, dite_true, dite_false, Prod.mk.injEq, Subtype.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at hab
    · exact Subtype.ext hab
    · exact Subtype.ext (mul_left_cancel hab)
  calc Nat.card K ≤ Nat.card (Bool × ↥C) := Nat.card_le_card_of_injective f hf
    _ = 2 * Nat.card C := by rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool]

end CFSG.ClassicalInvolution.Q3.TC.Thin

namespace CFSG.Quasithin.H13
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_of_pow_mem_of_coprime_5113 {H : Subgroup G} {x : G} {a b : ℕ} (ha : x ^ a ∈ H)
    (hb : x ^ b ∈ H) (hab : Nat.Coprime a b) : x ∈ H := by
  have h1 : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h1
  have e : x = (x ^ a) ^ Nat.gcdA a b * (x ^ b) ^ Nat.gcdB a b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h1, zpow_one]
  rw [e]
  exact H.mul_mem (H.zpow_mem ha _) (H.zpow_mem hb _)

end CFSG.Quasithin.H13

namespace CFSG.EvenSporadicStandard.HNRecog.Section3.FieldRankTwoAux
open CFSG.EvenSporadicStandard.HNRecog
open Subgroup
variable {H : Type} [Group H]

public theorem natCard_toAddSubgroup (S : Subgroup H) :
    Nat.card (S.toAddSubgroup) = Nat.card S :=
  Nat.card_congr
    { toFun := fun x => ⟨Additive.toMul x.1, (Additive.mem_toAddSubgroup S x.1).1 x.2⟩
      invFun := fun x => ⟨Additive.ofMul x.1,
        (Additive.mem_toAddSubgroup S (Additive.ofMul x.1)).2 (by simp)⟩
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp }

end CFSG.EvenSporadicStandard.HNRecog.Section3.FieldRankTwoAux

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b
variable {G : Type} [Group G]

public theorem exists_ne_one_of_card_three {U : Subgroup G} (hU3 : Nat.card U = 3) :
    ∃ x ∈ U, x ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hbot : U = ⊥ := (Subgroup.eq_bot_iff_forall U).2 hcon
  rw [hbot] at hU3
  simp at hU3

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b

namespace CFSG.RankThree.PartTwo.Sec21.Item2113Proof
variable {G : Type} [Group G]

public theorem mem_normalizer_of_map_le [Finite G] {w : G} {X : Subgroup G}
    (h : X.map (MulAut.conj w).toMonoidHom ≤ X) : w ∈ Subgroup.normalizer (X : Set G) := by
  have heq : X.map (MulAut.conj w).toMonoidHom = X :=
    Subgroup.eq_of_le_of_card_ge h
      (by rw [Subgroup.card_map_of_injective (MulAut.conj w).injective])
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact h ⟨x, hx, rfl⟩
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
      exact mul_left_cancel (mul_right_cancel hyx)
    exact this ▸ hy

end CFSG.RankThree.PartTwo.Sec21.Item2113Proof

namespace CFSG.Quasithin.H13.Sec77
variable {G : Type} [Group G] [Finite G]

public theorem le_normalizer_sup_of {A B C : Subgroup G}
    (hB : A ≤ Subgroup.normalizer (B : Set G)) (hC : A ≤ Subgroup.normalizer (C : Set G)) :
    A ≤ Subgroup.normalizer ((B ⊔ C : Subgroup G) : Set G) := by
  intro a ha
  refine Subgroup.mem_normalizer_fintype fun x hx => ?_
  have hle : (B ⊔ C).map (MulAut.conj a).toMonoidHom ≤ B ⊔ C := by
    rw [Subgroup.map_sup]
    refine sup_le_sup ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 (hB ha) b).1 hb
    · rintro _ ⟨c, hc, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 (hC ha) c).1 hc
  exact hle ⟨x, hx, rfl⟩

end CFSG.Quasithin.H13.Sec77

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem card_subgroupOf_of_le {R B : Subgroup G} (h : B ≤ R) :
    Nat.card (B.subgroupOf R) = Nat.card B :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G]

public theorem card_map_subtype {K : Subgroup G} (H' : Subgroup K) :
    Nat.card (H'.map K.subtype) = Nat.card H' :=
  Subgroup.card_map_of_injective K.subtype_injective

end CFSG.LocalAnalysis.GLTheoremA.Y10F

namespace CFSG.RankThree.PartTwo.Sec21.Item211LieProof

public theorem mem_normalizer_sup_of {M : Type*} [Group M] [Finite M] {H₁ H₂ : Subgroup M} {g : M}
    (h₁ : ∀ x ∈ H₁, g * x * g⁻¹ ∈ H₁ ⊔ H₂) (h₂ : ∀ x ∈ H₂, g * x * g⁻¹ ∈ H₁ ⊔ H₂) :
    g ∈ Subgroup.normalizer ((H₁ ⊔ H₂ : Subgroup M) : Set M) := by
  have hle : H₁ ⊔ H₂ ≤ (H₁ ⊔ H₂).comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
  exact Subgroup.mem_normalizer_fintype fun x hx => hle hx

end CFSG.RankThree.PartTwo.Sec21.Item211LieProof

namespace CFSG.Sporadic.Co1Patterson.TwistNative

public theorem card_zmod_two : Nat.card (ZMod 2) = 2 := by simp

end CFSG.Sporadic.Co1Patterson.TwistNative

namespace CFSG.ComponentClassification.CatFactsSmall
open Subgroup
variable {G : Type*} [Group G]

public theorem card_le_length {E : Subgroup G} {L : List G} (h : ∀ x ∈ E, x ∈ L) :
    Nat.card E ≤ L.length := by
  classical
  calc Nat.card E ≤ Nat.card ↥L.toFinset :=
        Nat.card_le_card_of_injective (fun x : E => ⟨x, List.mem_toFinset.2 (h x x.2)⟩)
          (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
    _ = L.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ L.length := List.toFinset_card_le L

end CFSG.ComponentClassification.CatFactsSmall

namespace CFSG.ComponentClassification.GMS78.Sec3.SzR
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GF2Type.CenterFour.CaseB.card_le_two_of_subset {F : Subgroup G} {b : G} (h : ∀ x ∈ F, x = 1 ∨ x = b) :
    Nat.card F ≤ 2 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun x : G => x ∈ F).card ≤ ({1, b} : Finset G).card :=
        Finset.card_le_card fun x hx => by
          rcases h x (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

end CFSG.ComponentClassification.GMS78.Sec3.SzR

namespace CFSG.Quasithin.RonanE43

public theorem card_map_of_injOn {G Γ : Type*} [Group G] [Group Γ] (π : G →* Γ) {C : Subgroup G}
    (hinj : ∀ x ∈ C, π x = 1 → x = 1) : Nat.card (C.map π) = Nat.card C := by
  have hinj' : Function.Injective (π.comp C.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    have h1 : π (x : G) = 1 := hx
    exact Subtype.ext (hinj x x.2 h1)
  have hrange : (π.comp C.subtype).range = C.map π := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← hrange]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj').toEquiv).symm

end CFSG.Quasithin.RonanE43

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {tau : G}

public lemma mem_normalizer_closure_pair_of_conj_mem {g : G}
    (ht : g * t * g⁻¹ ∈ closure ({t, tau} : Set G))
    (htau : g * tau * g⁻¹ ∈ closure ({t, tau} : Set G)) :
    g ∈ normalizer ((closure ({t, tau} : Set G) : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply Subgroup.eq_of_le_of_card_ge
  · rw [MonoidHom.map_closure, closure_le]
    rintro x hx
    rw [Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · simpa [MulAut.conj_apply] using ht
    · simpa [MulAut.conj_apply] using htau
  · exact le_of_eq (Subgroup.card_map_of_injective (K := closure ({t, tau} : Set G))
      (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).symm

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.RankThree.PartTwo.Sec16.Step163Alt

public theorem eq_one_of_pow_eq_one_of_coprime {X : Type*} [Monoid X] {x : X} {m n : ℕ}
    (hmn : Nat.Coprime m n) (hm : x ^ m = 1) (hn : x ^ n = 1) : x = 1 := by
  have h := pow_gcd_eq_one.mpr ⟨hm, hn⟩
  rwa [Nat.Coprime.gcd_eq_one hmn, pow_one] at h

end CFSG.RankThree.PartTwo.Sec16.Step163Alt

namespace CFSG.LieType.SeitzGeneration
variable {K : Type*} {P : Type*} [Group K] [Group P]

public theorem card_map_congr (e : K ≃* P) (E : Subgroup (MulAut K)) :
    Nat.card (E.map (MulAut.congr e).toMonoidHom) = Nat.card E :=
  Subgroup.card_map_of_injective (f := (MulAut.congr e).toMonoidHom) (MulAut.congr e).injective

end CFSG.LieType.SeitzGeneration

namespace CFSG.Quasithin.SimsE2.Dih
variable {N : Type*} [Group N]

public theorem card_mul_card_le {H K U : Subgroup N} [Finite U] (hHU : H ≤ U) (hKU : K ≤ U)
    (hHK : H ⊓ K = ⊥) : Nat.card H * Nat.card K ≤ Nat.card U := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun x : ↥H × ↥K => (⟨(x.1 : N) * x.2, U.mul_mem (hHU x.1.2) (hKU x.2.2)⟩ : U)) ?_
  rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
  have heq' : (h₁ : N) * k₁ = h₂ * k₂ := congrArg Subtype.val heq
  have hmem : (h₂ : N)⁻¹ * h₁ ∈ H ⊓ K := by
    refine ⟨H.mul_mem (H.inv_mem h₂.2) h₁.2, ?_⟩
    have e : (h₂ : N)⁻¹ * h₁ = k₂ * (k₁ : N)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← heq', mul_inv_cancel_right]
    rw [e]
    exact K.mul_mem k₂.2 (K.inv_mem k₁.2)
  rw [hHK, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  have hk : (k₁ : N) = k₂ := by
    rw [hmem] at heq'
    exact mul_left_cancel heq'
  exact Prod.ext (Subtype.ext hmem.symm) (Subtype.ext hk)

end CFSG.Quasithin.SimsE2.Dih

namespace CFSG.EvenSmallLie.UnitarySix.YamadaN2

public theorem card_map_of_injOn {A B : Type*} [Group A] [Group B] (f : A →* B) (H : Subgroup A)
    (hf : ∀ a ∈ H, ∀ b ∈ H, f a = f b → a = b) : Nat.card (H.map f) = Nat.card H := by
  have hb : Function.Bijective
      (fun x : H => (⟨f x, Subgroup.mem_map_of_mem f x.2⟩ : H.map f)) := by
    refine ⟨fun x y hxy => Subtype.ext (hf _ x.2 _ y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm

end CFSG.EvenSmallLie.UnitarySix.YamadaN2

namespace CFSG.GroupTheory
variable {G : Type*} [Group G]

public theorem mem_normalizer_closure [Finite G] {s : Set G} {g : G}
    (h : ∀ x ∈ s, g * x * g⁻¹ ∈ Subgroup.closure s) :
    g ∈ Subgroup.normalizer ((Subgroup.closure s : Subgroup G) : Set G) := by
  have hle : (Subgroup.closure s).map (MulAut.conj g).toMonoidHom ≤ Subgroup.closure s := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact h x hx
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  exact Subgroup.eq_of_le_of_card_ge hle
    (Subgroup.card_map_of_injective (MulAut.conj g).injective).ge

end CFSG.GroupTheory

namespace CFSG.GH74.GLS.C3.Layer1.Thm1L32.M12O
open Subgroup
open CFSG.ComponentClassification

public theorem mem_normalizer_of_forall {Z : Type} [Group Z] [Finite Z] (L : Subgroup Z) (g : Z)
    (hg : ∀ l ∈ L, g * l * g⁻¹ ∈ L) : g ∈ normalizer (L : Set Z) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hle : L.map (MulAut.conj g).toMonoidHom ≤ L := by
    rintro _ ⟨l, hl, rfl⟩
    exact hg l hl
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [Subgroup.card_map_of_injective (MulAut.conj g).injective])

end CFSG.GH74.GLS.C3.Layer1.Thm1L32.M12O

namespace CFSG.OddStandard.HigherRank.YamadaG23

public lemma exists_ne_three {F : Type} [Finite F] (hcard : 4 ≤ Nat.card F) (x y z : F) :
    ∃ w : F, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hcard' : 4 ≤ Fintype.card F := by rwa [Fintype.card_eq_nat_card]
  have h3 : ({x, y, z} : Finset F).card ≤ 3 := Finset.card_le_three
  have hsne : ({x, y, z} : Finset F) ≠ ⊤ := by
    intro h
    have hc : ({x, y, z} : Finset F).card = Fintype.card F := by rw [h]; simp
    omega
  obtain ⟨w, hw⟩ := SetLike.exists_notMem_of_ne_top ({x, y, z} : Finset F) hsne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.LocalAnalysis.GLTheoremB
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem card_center_congr (e : X ≃* Y) :
    Nat.card (Subgroup.center Y) = Nat.card (Subgroup.center X) := by
  rw [← Subgroup.map_center_eq e]
  exact Subgroup.card_map_of_injective e.injective

end CFSG.LocalAnalysis.GLTheoremA.Y10F

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.card_map_eq_of_inf_ker_eq_bot {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    {H : Subgroup X} (h : H ⊓ f.ker = ⊥) : Nat.card (H.map f) = Nat.card H := by
  have hinj : Function.Injective (f.comp H.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hmem : (x : X) ∈ H ⊓ f.ker := ⟨x.2, hx⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, MonoidHom.range_comp,
    Subgroup.range_subtype]

end CFSG

namespace CFSG.ComponentClassification.CatFactsSp4

public theorem card_le_two_of_forall {G : Type*} [Group G] [Finite G] {Z : Subgroup G} {u : G}
    (h : ∀ z ∈ Z, z = 1 ∨ z = u) : Nat.card Z ≤ 2 := by
  have hsub : (Z : Set G) ⊆ {1, u} := fun z hz => by
    rcases h z hz with h | h <;> simp [h]
  calc Nat.card Z = (Z : Set G).ncard := Nat.card_coe_set_eq _
    _ ≤ ({1, u} : Set G).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({u} : Set G).ncard + 1 := Set.ncard_insert_le 1 {u}
    _ = 2 := by rw [Set.ncard_singleton]

end CFSG.ComponentClassification.CatFactsSp4

namespace CFSG.Quasithin.H13.S125Fin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_of_pow_mem_of_coprime {X : Subgroup G} {x : G} {m n : ℕ} (hcop : Nat.Coprime m n)
    (hx : x ^ n = 1) (hxm : x ^ m ∈ X) : x ∈ X := by
  have h := Nat.gcd_eq_gcd_ab m n
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  have e : x = (x ^ m) ^ Nat.gcdA m n * (x ^ n) ^ Nat.gcdB m n := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [e, hx, one_zpow, mul_one]
  exact X.zpow_mem hxm _

end CFSG.Quasithin.H13.S125Fin

namespace CFSG.ComponentClassification.GrSLit.L34Sec5S

public theorem card_map_of_injOn {H K : Type*} [Group H] [Group K] {f : H →* K} {A : Subgroup H}
    (hf : Set.InjOn f A) : Nat.card ↥(A.map f) = Nat.card ↥A := by
  have hbij : Function.Bijective
      (fun a : ↥A => (⟨f a, Subgroup.mem_map_of_mem f a.2⟩ : ↥(A.map f))) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Subtype.ext (hf ha hb (Subtype.ext_iff.mp hab))
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

end CFSG.ComponentClassification.GrSLit.L34Sec5S

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84

public theorem card_map_of_injOn {K G' : Type} [Group K] [Group G'] (f : K →* G') {S : Subgroup K}
    (hf : Set.InjOn f S) : Nat.card (S.map f) = Nat.card S := by
  have hinj : Function.Injective (f.comp S.subtype) := by
    intro a b hab
    apply Subtype.ext
    exact hf a.2 b.2 hab
  have hrange : (⊤ : Subgroup S).map (f.comp S.subtype) = S.map f := by
    ext x
    constructor
    · rintro ⟨s, -, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, trivial, rfl⟩
  rw [← hrange, Subgroup.card_map_of_injective hinj, Subgroup.card_top]

end CFSG.LocalAnalysis.GLTheoremA.S8.L84

namespace CFSG.RankThree.PartTwo.Sec16.ProofKSL3Two

public theorem mem_of_pow_mem_of_coprime {M : Type*} [Group M] (H : Subgroup M) {x : M} {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : x ^ a ∈ H) (hb : x ^ b ∈ H) : x ∈ H := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab, Nat.cast_one] at h
  have hx : x = (x ^ a) ^ (Nat.gcdA a b) * (x ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
      ← h, zpow_one]
  rw [hx]
  exact mul_mem (zpow_mem ha _) (zpow_mem hb _)

end CFSG.RankThree.PartTwo.Sec16.ProofKSL3Two

namespace CFSG.Goldschmidt

public theorem eq_one_or_eq_of_card_eq_two {G : Type} [Group G] [Finite G] {X : Subgroup G}
    (hX : Nat.card X = 2) {a : G} (ha : a ∈ X) (ha1 : a ≠ 1) {c : G} (hc : c ∈ X) :
    c = 1 ∨ c = a := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hc1, hca⟩ := h
  have : Fintype X := Fintype.ofFinite _
  have h3 : 3 ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    let s : Finset X := {1, ⟨a, ha⟩, ⟨c, hc⟩}
    have hs : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h
        exact hca (congrArg Subtype.val h).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => ha1 (congrArg Subtype.val h).symm,
          fun h => hc1 (congrArg Subtype.val h).symm⟩
    rw [← hs]
    exact Finset.card_le_univ s
  omega

end CFSG.Goldschmidt

namespace CFSG.CGT.A8S
variable {G : Type} [Group G]

public theorem card_center_le_two {S : Subgroup G} {z : G}
    (hZ : ∀ x ∈ S, ((∀ y ∈ S, x * y = y * x) ↔ (x = 1 ∨ x = z))) :
    Nat.card (Subgroup.center S) ≤ 2 := by
  classical
  have hmem : ∀ c : Subgroup.center S, ((c : S) : G) = 1 ∨ ((c : S) : G) = z := fun c =>
    (hZ _ (c : S).2).mp fun y hy => by
      have := Subgroup.mem_center_iff.mp c.2 ⟨y, hy⟩
      exact (congrArg Subtype.val this).symm
  let f : Subgroup.center S → Bool := fun c => decide (((c : S) : G) = 1)
  have hf : Function.Injective f := by
    intro a b hab
    have hab' : ((a : S) : G) = 1 ↔ ((b : S) : G) = 1 := by simpa [f] using hab
    apply Subtype.ext
    apply Subtype.ext
    by_cases ha1 : ((a : S) : G) = 1
    · rw [ha1, hab'.mp ha1]
    · rw [(hmem a).resolve_left ha1, (hmem b).resolve_left fun h => ha1 (hab'.mpr h)]
  calc Nat.card (Subgroup.center S) ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by simp

end CFSG.CGT.A8S

namespace CFSG.Monster.GMS
variable {G : Type} [Group G]

public theorem exists_mem_notMem_finset (E : Subgroup G) (S : Finset G)
    (h : S.card < Nat.card E) : ∃ x ∈ E, x ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : (E : Set G) ⊆ (S : Set G) := fun x hx => by exact_mod_cast hall x hx
  have h1 := Set.ncard_le_ncard hsub S.finite_toSet
  rw [Set.ncard_coe_finset] at h1
  have h2 : Nat.card E = (E : Set G).ncard := Nat.card_coe_set_eq (E : Set G)
  omega

end CFSG.Monster.GMS

namespace CFSG.Goldschmidt.G37
variable {G : Type*} [Group G]

public theorem normal_subgroupOf_sup {W N : Subgroup G} (hWN : W ≤ Subgroup.normalizer (N : Set G)) :
    (N.subgroupOf (W ⊔ N)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).mpr
    (sup_le hWN Subgroup.le_normalizer)

end CFSG.Goldschmidt.G37

namespace CFSG.SeitzReduction

public theorem _root_.CFSG.StandardType.LayerCycCoroot.prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

end CFSG.SeitzReduction

namespace CFSG.SectionRank.OddCover
variable {r : ℕ} [NeZero r]

omit [NeZero r] in
public theorem card_multiplicative_zmod (k : ℕ) :
    Nat.card (Multiplicative (Fin k → ZMod r)) = r ^ k := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end CFSG.SectionRank.OddCover
