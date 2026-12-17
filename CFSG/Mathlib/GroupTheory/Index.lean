module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.Commutator.Finite
import CFSG.Shared.Mathlib.GroupTheory.Index

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Index`

Lemmas about notions from `Mathlib.GroupTheory.Index` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideC5x_TH_conj_mem {G : Type} [Group G] {M₀ TH : Subgroup G}
    (hTH : TH ≤ M₀) (hidx : TH.relIndex M₀ = 2) {m : G} (hm : m ∈ M₀) :
    m ∈ Subgroup.normalizer (TH : Set G) := by
  have hN : (TH.subgroupOf M₀).Normal := Subgroup.normal_of_index_eq_two hidx
  have hfwd : ∀ m ∈ M₀, ∀ t ∈ TH, m * t * m⁻¹ ∈ TH := fun m hm t ht => by
    have h1 : (⟨m, hm⟩ : M₀) * ⟨t, hTH ht⟩ * (⟨m, hm⟩ : M₀)⁻¹ ∈ TH.subgroupOf M₀ :=
      hN.conj_mem ⟨t, hTH ht⟩ (Subgroup.mem_subgroupOf.mpr ht) ⟨m, hm⟩
    exact Subgroup.mem_subgroupOf.mp h1
  rw [Subgroup.mem_normalizer_iff]
  intro t
  refine ⟨fun ht => hfwd m hm t ht, fun ht => ?_⟩
  have := hfwd m⁻¹ (M₀.inv_mem hm) _ ht
  simpa [mul_assoc] using this

theorem card_conjClass_eq_index {G : Type*} [Group G] [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index := by
  have e : (ConjClasses.mk g).carrier ≃ G ⧸ Subgroup.centralizer {g} :=
    (Set.equivOfEq (ConjAct.orbit_eq_carrier_conjClasses g).symm).trans
      ((MulAction.orbitEquivQuotientStabilizer (ConjAct G) g).trans
        (Subgroup.quotientEquivOfEq (ConjAct.stabilizer_eq_centralizer g)))
  rw [Nat.card_congr e]
  rfl

theorem card_eq_relIndex_mul_card {Γ : Type*} [Group Γ] {S U : Subgroup Γ} (h : S ≤ U) :
    Nat.card U = S.relIndex U * Nat.card S := by
  rw [← Subgroup.relIndex_mul_card (H := S) (K := U), inf_of_le_left h]

theorem card_inf_mul_relIndex {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card ↥(H ⊓ K) * H.relIndex K = Nat.card K := by
  rw [Subgroup.relIndex, ← Subgroup.inf_subgroupOf_right,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ K ≤ K)).toEquiv,
    Subgroup.card_mul_index]

theorem card_map_mk'_eq_relIndex {G : Type*} [Group G] (N T : Subgroup G) [N.Normal] :
    Nat.card (T.map (QuotientGroup.mk' N)) = N.relIndex T := by
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

theorem card_range_eq_index {H X : Type*} [Group H] (f : H → X) (K : Subgroup H)
    (hK : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ K) : Nat.card (Set.range f) = K.index := by
  rw [Subgroup.index]
  refine Nat.card_congr (Equiv.ofBijective (fun q : H ⧸ K => (⟨Quotient.liftOn' q f
    (fun a b hab => (hK a b).mpr (QuotientGroup.leftRel_apply.mp hab)), by
      induction q using QuotientGroup.induction_on with | H a => exact ⟨a, rfl⟩⟩ :
      Set.range f)) ⟨fun q q' hqq => ?_, fun y => ?_⟩).symm
  · induction q using QuotientGroup.induction_on with | H a => ?_
    induction q' using QuotientGroup.induction_on with | H b => ?_
    have e : f a = f b := congrArg Subtype.val hqq
    exact QuotientGroup.eq.mpr ((hK a b).mp e)
  · obtain ⟨_, a, rfl⟩ := y
    exact ⟨QuotientGroup.mk a, rfl⟩

theorem card_range_le_index_mul {W : Type*} [Group W] [Finite W] (f : W →* W) (D : Subgroup W) :
    Nat.card f.range ≤ D.index * Nat.card (D.map f) := by
  have h1 := Subgroup.card_mul_index (D.map f.rangeRestrict)
  have h2 : (D.map f.rangeRestrict).index ∣ D.index :=
    Subgroup.index_map_dvd D f.rangeRestrict_surjective
  have h3 : Nat.card (D.map f.rangeRestrict) = Nat.card (D.map f) := by
    rw [← Subgroup.card_map_of_injective f.range.subtype_injective, Subgroup.map_map]
    rfl
  rw [h3] at h1
  rw [← h1, mul_comm]
  exact Nat.mul_le_mul_right _
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h2)

theorem cbo_perfect_le_of_index_two {Γ : Type*} [Group Γ] {X₀ P : Subgroup Γ}
    (hX₀ : X₀.index = 2) (hP : ⁅P, P⁆ = P) : P ≤ X₀ := by
  have hcomm : ∀ g h : Γ, g * h * g⁻¹ * h⁻¹ ∈ X₀ := by
    intro g h
    have e1 := Subgroup.mul_mem_iff_of_index_two hX₀ (a := g * h) (b := g⁻¹ * h⁻¹)
    have e2 := Subgroup.mul_mem_iff_of_index_two hX₀ (a := g) (b := h)
    have e3 := Subgroup.mul_mem_iff_of_index_two hX₀ (a := g⁻¹) (b := h⁻¹)
    have e4 : g⁻¹ ∈ X₀ ↔ g ∈ X₀ := ⟨fun h' => by simpa using X₀.inv_mem h', X₀.inv_mem_iff.mpr⟩
    have e5 : h⁻¹ ∈ X₀ ↔ h ∈ X₀ := ⟨fun h' => by simpa using X₀.inv_mem h', X₀.inv_mem_iff.mpr⟩
    have : g * h * (g⁻¹ * h⁻¹) ∈ X₀ := by
      rw [e1, e2, e3, e4, e5]
    simpa [mul_assoc] using this
  have h1 : ⁅P, P⁆ ≤ X₀ := by
    rw [Subgroup.commutator_le]
    intro g _ h _
    exact hcomm g h
  rwa [hP] at h1

theorem commutator_le_of_relIndex_le_two {G : Type*} [Group G] [Finite G] {Γ O : Subgroup G}
    (hidx : Γ.relIndex O ≤ 2) : ⁅O, O⁆ ≤ Γ := by
  have h0 : (Γ.subgroupOf O).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hle : (Γ.subgroupOf O).index ≤ 2 := hidx
  have hsq : ∀ x ∈ O, x ^ 2 ∈ Γ := by
    intro x hx
    rcases (by omega : (Γ.subgroupOf O).index = 1 ∨ (Γ.subgroupOf O).index = 2) with h1 | h2
    · have hmem : (⟨x ^ 2, O.pow_mem hx 2⟩ : O) ∈ Γ.subgroupOf O := by
        rw [Subgroup.index_eq_one.1 h1]
        exact Subgroup.mem_top _
      exact Subgroup.mem_subgroupOf.1 hmem
    · have h4 := Subgroup.sq_mem_of_index_two h2 (⟨x, hx⟩ : O)
      rw [Subgroup.mem_subgroupOf] at h4
      simpa using h4
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  have e : a * b * a⁻¹ * b⁻¹ = a ^ 2 * (a⁻¹ * b) ^ 2 * (b⁻¹) ^ 2 := by
    simp only [pow_two]
    group
  rw [e]
  exact Γ.mul_mem (Γ.mul_mem (hsq a ha) (hsq _ (O.mul_mem (O.inv_mem ha) hb)))
    (hsq _ (O.inv_mem hb))

theorem commutator_mem_of_index_le_two {S : Type*} [Group S] [Finite S] (B : Subgroup S)
    (hB : B.index ≤ 2) (a b : S) : a * b * a⁻¹ * b⁻¹ ∈ B := by
  have h0 : B.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h12 : B.index = 1 ∨ B.index = 2 := by omega
  rcases h12 with h | h
  · rw [Subgroup.index_eq_one.mp h]; exact Subgroup.mem_top _
  · have : B.Normal := Subgroup.normal_of_index_eq_two h
    have : Fact (Nat.Prime (Nat.card (S ⧸ B))) := ⟨by rw [← Subgroup.index, h]; exact Nat.prime_two⟩
    have : IsCyclic (S ⧸ B) := isCyclic_of_prime_card (p := Nat.card (S ⧸ B)) rfl
    let := IsCyclic.commGroup (α := S ⧸ B)
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_comm (a : S ⧸ B) b]
    group

theorem commutator_mem_of_index_two {K : Type*} [Group K] {N : Subgroup K} (h : N.index = 2)
    (a b : K) : a * b * a⁻¹ * b⁻¹ ∈ N := by
  simp only [Subgroup.mul_mem_iff_of_index_two h, inv_mem_iff]
  tauto

theorem conj_mem_of_relIndex_eq_two {G : Type*} [Group G] {U K : Subgroup G}
    (hUK : U.relIndex K = 2) (hle : U ≤ K) {k x : G} (hk : k ∈ K) (hx : x ∈ U) :
    k * x * k⁻¹ ∈ U := by
  have hn : (U.subgroupOf K).Normal := Subgroup.normal_of_index_eq_two hUK
  exact Subgroup.mem_subgroupOf.1
    (hn.conj_mem ⟨x, hle hx⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨k, hk⟩)

theorem eq_or_eq_of_index_two {X : Type} [Group X] {D M T : Subgroup X} (hDM : D ≤ M) (hMT : M ≤ T)
    (hidx : (D.subgroupOf T).index = 2) : M = D ∨ M = T := by
  by_cases hMD : M ≤ D
  · exact Or.inl (le_antisymm hMD hDM)
  · right
    have hex : ∃ m ∈ M, m ∉ D := by
      by_contra hcon
      push Not at hcon
      exact hMD fun m hm => hcon m hm
    obtain ⟨m, hmM, hmD⟩ := hex
    apply le_antisymm hMT
    intro y hy
    by_cases hyD : y ∈ D
    · exact hDM hyD
    · have key := Subgroup.mul_mem_iff_of_index_two hidx (a := (⟨y, hy⟩ : T))
        (b := (⟨m⁻¹, T.inv_mem (hMT hmM)⟩ : T))
      have h1 : (⟨y, hy⟩ : T) ∉ D.subgroupOf T := hyD
      have h2 : (⟨m⁻¹, T.inv_mem (hMT hmM)⟩ : T) ∉ D.subgroupOf T := fun hh =>
        hmD (by simpa using D.inv_mem (Subgroup.mem_subgroupOf.1 hh))
      have h3 := key.2 (iff_of_false h1 h2)
      have h4 : y * m⁻¹ ∈ D := Subgroup.mem_subgroupOf.1 h3
      have : y = (y * m⁻¹) * m := by group
      rw [this]
      exact M.mul_mem (hDM h4) hmM

open Subgroup in
theorem eq_or_eq_of_relIndex_eq_two {G : Type*} [Group G] {B A S₀ : Subgroup G} (hBA : B ≤ A)
    (hAS : A ≤ S₀) (h2 : B.relIndex S₀ = 2) : A = B ∨ A = S₀ := by
  have h := Subgroup.relIndex_mul_relIndex _ _ _ hBA hAS
  rw [h2] at h
  rcases Nat.prime_two.eq_one_or_self_of_dvd (B.relIndex A) ⟨_, h.symm⟩ with h1 | h1
  · left
    exact le_antisymm (relIndex_eq_one.mp h1) hBA
  · right
    rw [h1] at h
    have : A.relIndex S₀ = 1 := by omega
    exact le_antisymm hAS (relIndex_eq_one.mp this)

theorem eq_top_of_index_two {G : Type*} [Group G] {H K : Subgroup G} (hH : H.index = 2)
    (hHK : H ≤ K) {x : G} (hxK : x ∈ K) (hxH : x ∉ H) : K = ⊤ := by
  have hmul := Subgroup.relIndex_mul_index hHK
  rw [hH] at hmul
  have hdvd : K.index ∣ 2 := Dvd.intro_left _ hmul
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    rw [h2] at hmul
    have hrel : H.relIndex K = 1 := by omega
    exact hxH (Subgroup.relIndex_eq_one.mp hrel hxK)

theorem evenb_inv_mul_mem_of_index_two {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2)
    {a b : G} (ha : a ∉ H) (hb : b ∉ H) : a⁻¹ * b ∈ H :=
  (Subgroup.mul_mem_iff_of_index_two hH).mpr (iff_of_false (fun h' => ha (inv_mem_iff.mp h')) hb)

theorem exists_mem_diff_of_relIndex_two {G : Type} [Group G] {Q S : Subgroup G}
    (h : Q.relIndex S = 2) : ∃ s ∈ S, s ∉ Q := by
  by_contra hcon
  have hle : S ≤ Q := fun s hs => by_contra fun hn => hcon ⟨s, hs, hn⟩
  have h1 : Q.relIndex S = 1 := Subgroup.relIndex_eq_one.mpr hle
  omega

theorem exists_mem_of_index_two {A : Type*} [Group A] [Finite A] {N B : Subgroup A}
    (hN : N.index ≤ 2) (hB : 4 ≤ Nat.card B) : ∃ x ∈ B, x ≠ 1 ∧ x ∈ N := by
  by_contra hcon
  push Not at hcon
  have hbot : B ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx1
    exact hcon x hx.1 hx1 hx.2
  have hinj : Function.Injective (fun x : B => (QuotientGroup.mk (x : A) : A ⧸ N)) := by
    intro x y hxy
    have h1 : (x : A)⁻¹ * (y : A) ∈ N := by
      have := QuotientGroup.eq.1 hxy
      exact this
    have h2 : (x : A)⁻¹ * (y : A) ∈ B := B.mul_mem (B.inv_mem x.2) y.2
    have h3 : (x : A)⁻¹ * (y : A) ∈ B ⊓ N := ⟨h2, h1⟩
    rw [hbot, Subgroup.mem_bot, inv_mul_eq_one] at h3
    exact Subtype.ext h3
  have hle := Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card (A ⧸ N) = N.index := rfl
  rw [hcard] at hle
  omega

theorem index_centralizer_eq_ncard' {G : Type*} [Group G] (x : G) :
    (Subgroup.centralizer {x}).index = {y | IsConj x y}.ncard := by
  have h1 : (Subgroup.centralizer {x}).index = (MulAction.stabilizer (ConjAct G) x).index := by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    exact Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  rw [h1, MulAction.index_stabilizer]
  congr 1
  ext y
  simp only [ConjAct.mem_orbit_conjAct, Set.mem_ofPred_eq]
  exact isConj_comm

theorem index_eq_relIndex_of_sup_eq_top {G : Type*} [Group G] [Finite G] {H L : Subgroup G}
    [L.Normal] (h : H ⊔ L = ⊤) : H.index = (H ⊓ L).relIndex L := by
  have h1 : (H ⊓ L).relIndex H * H.index = (H ⊓ L).index :=
    Subgroup.relIndex_mul_index inf_le_left
  have h2 : (H ⊓ L).relIndex L * L.index = (H ⊓ L).index :=
    Subgroup.relIndex_mul_index inf_le_right
  have h3 : L.index = (H ⊓ L).relIndex H := by
    rw [← Subgroup.relIndex_top_right, ← h, Subgroup.relIndex_sup_right, inf_comm,
      Subgroup.inf_relIndex_right]
  have : (H ⊓ L).IsFiniteRelIndex H := Subgroup.isFiniteRelIndex_of_finiteIndex
  have hne : (H ⊓ L).relIndex H ≠ 0 := Subgroup.relIndex_ne_zero
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) ?_
  rw [h1, ← h2, h3, mul_comm]

theorem index_le_two_of_cover {A : Type} [Group A] (H : Subgroup A) (b₀ : A)
    (h : ∀ b : A, b ∈ H ∨ b * b₀ ∈ H) : H.index ≤ 2 := by
  by_cases hb : b₀ ∈ H
  · have : H = ⊤ := eq_top_iff.2 fun b _ => (h b).elim id fun hb' => by
      simpa using H.mul_mem hb' (H.inv_mem hb)
    rw [this, Subgroup.index_top]
    omega
  · have : H.index = 2 := by
      refine Subgroup.index_eq_two_iff.2 ⟨b₀, fun b => ?_⟩
      by_cases hbH : b ∈ H
      · exact Or.inr ⟨hbH, fun hh => hb (by simpa using H.mul_mem (H.inv_mem hbH) hh)⟩
      · exact Or.inl ⟨(h b).resolve_left hbH, hbH⟩
    omega

theorem index_le_two_of_forall {H : Type*} [Group H] {K : Subgroup H}
    (h : ∀ v₁ v₂ : H, v₁ ∉ K → v₂ ∉ K → v₁⁻¹ * v₂ ∈ K) : K.index ≤ 2 := by
  classical
  let f : H ⧸ K → Bool := fun q => decide (q = ((1 : H) : H ⧸ K))
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with | H v₁ => ?_
    induction q₂ using QuotientGroup.induction_on with | H v₂ => ?_
    have e : ∀ v : H, ((v : H ⧸ K) = ((1 : H) : H ⧸ K)) ↔ v ∈ K := fun v => by
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
    simp only [f, decide_eq_decide, e] at hq
    rw [QuotientGroup.eq]
    by_cases h1 : v₁ ∈ K
    · exact K.mul_mem (K.inv_mem h1) (hq.1 h1)
    · exact h v₁ v₂ h1 (fun h2 => h1 (hq.2 h2))
  calc K.index = Nat.card (H ⧸ K) := rfl
    _ ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf
    _ = 2 := by simp

theorem index_map_aut {G : Type} [Group G] (β : MulAut G) (H : Subgroup G) :
    (H.map β.toMonoidHom).index = H.index :=
  Subgroup.index_map_eq (f := β.toMonoidHom) H β.surjective
    (by rw [(MonoidHom.ker_eq_bot_iff _).mpr β.injective]; exact bot_le)

theorem index_map_mk_dvd {X : Type*} [Group X] (S N : Subgroup X) [N.Normal] :
    (S.map (QuotientGroup.mk' N)).index ∣ S.index :=
  Subgroup.index_map_dvd S (QuotientGroup.mk'_surjective N)

theorem index_map_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).index = H.index :=
  Subgroup.index_map_of_bijective e.bijective H

theorem index_ne_two_of_commutator_eq_top {X : Type*} [Group X] (hX : commutator X = ⊤)
    (H : Subgroup X) : H.index ≠ 2 := by
  intro hidx
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (X ⧸ H) := isCyclic_of_prime_card (p := 2) (by
    rw [← Subgroup.index_eq_card, hidx])
  have hle : commutator X ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro u _ v _
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    exact hcyc.commGroup.mul_comm _ _
  rw [hX, top_le_iff] at hle
  rw [hle, Subgroup.index_top] at hidx
  omega

theorem index_ne_two_of_perfect {X : Type} [Group X] (hperf : commutator X = ⊤) :
    ∀ N : Subgroup X, N.Normal → N.index ≠ 2 := by
  intro N hN h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (X ⧸ N) :=
    isCyclic_of_prime_card (p := 2) (by rw [← Subgroup.index_eq_card, h2])
  have h1 := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' N)
  rw [QuotientGroup.ker_mk', hperf, top_le_iff] at h1
  rw [h1, Subgroup.index_top] at h2
  omega

theorem index_two_pow {W : Type*} [CommGroup W] [Finite W] (hW : ∀ w : W, w ^ 2 = 1)
    (H : Subgroup W) : ∃ k, H.index = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N, hN⟩ := IsPGroup.iff_card.mp (show IsPGroup 2 W from
    fun w => ⟨1, by rw [pow_one]; exact hW w⟩)
  have hdvd : H.index ∣ 2 ^ N := by
    rw [← hN]
    exact H.index_dvd_card
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

theorem invAutD_mem_or_mem {G : Type} [Group G] {A L : Subgroup G}
    (hq : L.relIndex A = 2) {a x : G} (ha : a ∈ A) (haL : a ∉ L) (hx : x ∈ A) :
    x ∈ L ∨ a⁻¹ * x ∈ L := by
  by_cases hxL : x ∈ L
  · exact Or.inl hxL
  · refine Or.inr ?_
    have h := (Subgroup.mul_mem_iff_of_index_two (H := L.subgroupOf A) hq
      (a := (⟨a, ha⟩ : ↥A)⁻¹) (b := ⟨x, hx⟩)).mpr (by
        simp [Subgroup.mem_subgroupOf, haL, hxL])
    simpa [Subgroup.mem_subgroupOf] using h

theorem k32_relIndex_map_dvd {G Y : Type} [Group G] [Group Y] (f : G →* Y)
    {H K : Subgroup G} (hHK : H ≤ K) : (H.map f).relIndex (K.map f) ∣ H.relIndex K := by
  let fK : ↥K →* ↥(K.map f) :=
    (f.comp K.subtype).codRestrict (K.map f) (fun k => ⟨k, k.2, rfl⟩)
  have hfK : Function.Surjective fK := by
    rintro ⟨_, k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩
  have h1 : (H.map f).subgroupOf (K.map f) = (H.subgroupOf K).map fK := by
    ext ⟨y, hy⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hHK hx⟩, Subgroup.mem_subgroupOf.mpr hx, rfl⟩
    · rintro ⟨⟨x, hxK⟩, hx, hxy⟩
      exact ⟨x, Subgroup.mem_subgroupOf.mp hx, congrArg Subtype.val hxy⟩
  show ((H.map f).subgroupOf (K.map f)).index ∣ (H.subgroupOf K).index
  rw [h1]
  exact Subgroup.index_map_dvd _ hfK

theorem le_of_relIndex_two_of_odd {G : Type*} [Group G] [Finite G] {C D O : Subgroup G}
    (hOC : O ≤ C) (hD : D.relIndex C = 2) (hO : Odd (Nat.card O)) : O ≤ D := by
  intro o ho
  have hi : (D.subgroupOf C).index = 2 := hD
  have hsq : (⟨o, hOC ho⟩ : ↥C) ^ 2 ∈ D.subgroupOf C := Subgroup.sq_mem_of_index_two hi _
  have hsq' : o ^ 2 ∈ D := by
    rw [Subgroup.mem_subgroupOf] at hsq
    simpa using hsq
  obtain ⟨k, hk⟩ := hO
  have hm : orderOf o ∣ 2 * k + 1 := by
    rw [← hk]
    exact Subgroup.orderOf_dvd_natCard O ho
  have hpow : o ^ (2 * k + 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hm
  have : o = (o ^ 2) ^ (k + 1) := by
    calc o = o ^ (2 * k + 1) * o := by rw [hpow, one_mul]
      _ = (o ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_succ]; ring_nf
  rw [this]
  exact D.pow_mem hsq' _

theorem le_relIndex_centralizer_of_conj {G : Type*} [Group G] [Finite G] (K : Subgroup G) (y : G)
    {n : ℕ} (q : Fin n → G) (hq : ∀ i, q i ∈ K)
    (hinj : Function.Injective fun i => q i * y * (q i)⁻¹) :
    n ≤ (Subgroup.centralizer ({y} : Set G)).relIndex K := by
  let H := (Subgroup.centralizer ({y} : Set G)).subgroupOf K
  let f : Fin n → K ⧸ H := fun i => QuotientGroup.mk ⟨q i, hq i⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hinj
    have h1 : (⟨q i, hq i⟩ : K)⁻¹ * ⟨q j, hq j⟩ ∈ H := QuotientGroup.eq.1 hij
    rw [Subgroup.mem_subgroupOf] at h1
    have h2 := Subgroup.mem_centralizer_iff.1 h1 y rfl
    have h3 : q i * y * (q i)⁻¹ * q j = q j * y := by
      have h4 : y * ((q i)⁻¹ * q j) = (q i)⁻¹ * q j * y := h2
      calc q i * y * (q i)⁻¹ * q j = q i * (y * ((q i)⁻¹ * q j)) := by group
        _ = q i * ((q i)⁻¹ * q j * y) := by rw [h4]
        _ = q j * y := by group
    show q i * y * (q i)⁻¹ = q j * y * (q j)⁻¹
    calc q i * y * (q i)⁻¹ = (q i * y * (q i)⁻¹ * q j) * (q j)⁻¹ := by group
      _ = q j * y * (q j)⁻¹ := by rw [h3]
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at h
  exact h

theorem mem_of_index_two_of_pow_odd {Γ : Type*} [Group Γ] {H : Subgroup Γ} (hH : H.index = 2)
    {g : Γ} {n : ℕ} (hg : g ^ (2 * n + 1) = 1) : g ∈ H := by
  have e : g = (g ^ n)⁻¹ * (g ^ n)⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← pow_add, ← pow_succ', ← two_mul]
    exact hg
  rw [e]
  exact Subgroup.mul_self_mem_of_index_two hH _

theorem mem_of_odd_pow_eq_one {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) {x : G}
    {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) : x ∈ H := by
  obtain ⟨m, rfl⟩ := hn
  have h1 : x = (x ^ 2) ^ (m + 1) := by
    rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, hx, one_mul]
  have h2 : (x ^ 2) ^ (m + 1) ∈ H := H.pow_mem (Subgroup.sq_mem_of_index_two hH x) (m + 1)
  rwa [← h1] at h2

theorem mem_of_pow_eq_one_of_index_dvd_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index ∣ 2) {m : ℕ} (hm : Odd m) {g : G} (hg : g ^ m = 1) : g ∈ H := by
  rcases (Nat.dvd_prime Nat.prime_two).1 hH with h1 | h2
  · rw [Subgroup.index_eq_one.1 h1]
    exact Subgroup.mem_top g
  · have : H.Normal := Subgroup.normal_of_index_eq_two h2
    have hq : (QuotientGroup.mk g : G ⧸ H) ^ m = 1 := by
      rw [← QuotientGroup.mk_pow, hg, QuotientGroup.mk_one]
    have h3 : orderOf (QuotientGroup.mk g : G ⧸ H) ∣ m := orderOf_dvd_of_pow_eq_one hq
    have h4 : orderOf (QuotientGroup.mk g : G ⧸ H) ∣ 2 := by
      have := orderOf_dvd_natCard (QuotientGroup.mk g : G ⧸ H)
      rwa [show Nat.card (G ⧸ H) = 2 from h2] at this
    have h5 : orderOf (QuotientGroup.mk g : G ⧸ H) = 1 := by
      have hcop : Nat.Coprime m 2 := by
        have : ¬ 2 ∣ m := by
          have := Nat.odd_iff.1 hm
          omega
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 this).symm
      exact Nat.eq_one_of_dvd_coprimes hcop h3 h4
    exact (QuotientGroup.eq_one_iff g).1 (orderOf_eq_one_iff.1 h5)

theorem mem_of_pow_mem_of_index_eq_two_pow {A : Type*} [Group A] {I : Subgroup A} [I.Normal]
    {m : ℕ} (hI : I.index = 2 ^ m) {a : A} {k : ℕ} (hk : Odd k) (ha : a ^ k ∈ I) : a ∈ I := by
  have hc : Nat.card (A ⧸ I) = 2 ^ m := hI
  have : Finite (A ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  set b : A ⧸ I := (a : A ⧸ I)
  have hb : b ^ k = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ha
  have h1 : orderOf b ∣ k := orderOf_dvd_of_pow_eq_one hb
  have h2 : orderOf b ∣ 2 ^ m := hc ▸ orderOf_dvd_natCard b
  have hcop : Nat.Coprime k (2 ^ m) := Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hk)
  have h3 : orderOf b = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  rw [orderOf_eq_one_iff] at h3
  exact (QuotientGroup.eq_one_iff a).mp h3

theorem mem_of_sq_eq_one {H : Type*} [Group H] [Finite H] {E : Subgroup H}
    [E.Normal] (hE : Odd E.index) {x : H} (hx : x ^ 2 = 1) : x ∈ E := by
  have h1 : orderOf (x : H ⧸ E) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow,
    hx, QuotientGroup.mk_one])
  have h2 : orderOf (x : H ⧸ E) ∣ E.index := by
    rw [Subgroup.index]
    exact orderOf_dvd_natCard _
  have h3 : orderOf (x : H ⧸ E) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
    · exact h
    · rw [h] at h2
      exact absurd (even_iff_two_dvd.mpr h2) (Nat.not_even_iff_odd.mpr hE)
  rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3
  exact h3

theorem mem_of_two_pow_of_odd_index {X : Type*} [Group X] (N : Subgroup X) [N.Normal]
    (hN : Odd N.index) {x : X} (hx : ∃ n : ℕ, x ^ 2 ^ n = 1) : x ∈ N := by
  obtain ⟨n, hn⟩ := hx
  have h1 : orderOf (QuotientGroup.mk x : X ⧸ N) ∣ 2 ^ n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, hn, QuotientGroup.mk_one]
  have h2 : orderOf (QuotientGroup.mk x : X ⧸ N) ∣ N.index := orderOf_dvd_natCard _
  have hcop : Nat.Coprime (2 ^ n) N.index := Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hN)
  have h3 : orderOf (QuotientGroup.mk x : X ⧸ N) = 1 :=
    (hcop.coprime_dvd_left h1).eq_one_of_dvd h2
  exact (QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h3)

theorem mem_or_inv_mul_mem {𝔾 : Type*} [Group 𝔾] {H K : Subgroup 𝔾}
    (h2 : H.relIndex K = 2) {k₀ k : 𝔾} (hk₀ : k₀ ∈ K) (hk₀H : k₀ ∉ H) (hk : k ∈ K) :
    k ∈ H ∨ k₀⁻¹ * k ∈ H := by
  have hi : (H.subgroupOf K).index = 2 := h2
  have h := Subgroup.mul_mem_iff_of_index_two hi (a := (⟨k₀, hk₀⟩ : K)⁻¹) (b := ⟨k, hk⟩)
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.inv_mem_iff] at h
  by_cases hkH : k ∈ H
  · exact Or.inl hkH
  · exact Or.inr (h.mpr (iff_of_false hk₀H hkH))

open Subgroup in
theorem mul_inv_mem_of_relIndex_eq_two {G : Type*} [Group G] {W P : Subgroup G}
    (h : W.relIndex P = 2) {a b : G} (ha : a ∈ P) (hb : b ∈ P) (haW : a ∉ W) (hbW : b ∉ W) :
    a * b⁻¹ ∈ W := by
  have h2 : (W.subgroupOf P).index = 2 := h
  have := (Subgroup.mul_mem_iff_of_index_two h2 (a := (⟨a, ha⟩ : P)) (b := (⟨b, hb⟩ : P)⁻¹)).2
  have h3 : (⟨a, ha⟩ : P) * (⟨b, hb⟩ : P)⁻¹ ∈ W.subgroupOf P := by
    apply this
    constructor
    · intro h4
      exact absurd (mem_subgroupOf.1 h4) haW
    · intro h4
      exact absurd (mem_subgroupOf.1 (by simpa using h4)) hbW
  exact mem_subgroupOf.1 h3

theorem mul_mem_iff_relIndex_two {G : Type} [Group G] {Q R : Subgroup G}
    (h2 : Q.relIndex R = 2) {a b : G} (ha : a ∈ R) (hb : b ∈ R) :
    a * b ∈ Q ↔ (a ∈ Q ↔ b ∈ Q) := by
  have := Subgroup.mul_mem_iff_of_index_two (H := Q.subgroupOf R) h2 (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
  simpa [Subgroup.mem_subgroupOf] using this

open Subgroup in
theorem mul_mem_of_relIndex_two {Y : Type*} [Group Y] {H K : Subgroup Y}
    (h : H.relIndex K = 2) {a b : Y} (ha : a ∈ K) (hb : b ∈ K) (haH : a ∉ H) (hbH : b ∉ H) :
    a * b ∈ H := by
  have h2 : (H.subgroupOf K).index = 2 := h
  have := (Subgroup.mul_mem_iff_of_index_two h2 (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)).mpr
    ⟨fun h' => absurd (mem_subgroupOf.mp h') haH, fun h' => absurd (mem_subgroupOf.mp h') hbH⟩
  exact mem_subgroupOf.mp this

theorem mul_self_mem_S {G : Type} [Group G] {M₀ TH : Subgroup G}
    (hidx : TH.relIndex M₀ = 2) {x : G} (hx : x ∈ M₀) : x * x ∈ TH := by
  have := Subgroup.mul_self_mem_of_index_two (H := TH.subgroupOf M₀) hidx ⟨x, hx⟩
  exact Subgroup.mem_subgroupOf.mp this

theorem mul_self_mem_of_relIndex_le_two {X : Type*} [Group X] [Finite X] {H K : Subgroup X}
    (h : H.relIndex K ≤ 2) {r : X} (hr : r ∈ K) : r * r ∈ H := by
  have hne : H.relIndex K ≠ 0 := by
    intro h0
    have h1 := Subgroup.relIndex_mul_card H K
    rw [h0, zero_mul] at h1
    exact (Nat.card_pos (α := K)).ne h1
  obtain h1 | h2 : H.relIndex K = 1 ∨ H.relIndex K = 2 := by omega
  · exact Subgroup.relIndex_eq_one.mp h1 (mul_mem hr hr)
  · have h2' : (H.subgroupOf K).index = 2 := h2
    have := (Subgroup.mul_mem_iff_of_index_two h2' (a := ⟨r, hr⟩) (b := ⟨r, hr⟩)).mpr Iff.rfl
    exact Subgroup.mem_subgroupOf.mp this

theorem ncard_orbit_mul_card_inf {X α : Type*} [Group X] [MulAction X α] (K : Subgroup X)
    (a : α) : (MulAction.orbit ↥K a).ncard * Nat.card ↥(K ⊓ MulAction.stabilizer X a) =
      Nat.card K := by
  rw [← MulAction.index_stabilizer]
  have : Nat.card ↥(MulAction.stabilizer ↥K a) = Nat.card ↥(K ⊓ MulAction.stabilizer X a) :=
    Nat.card_congr
      { toFun := fun n => ⟨n.1.1, n.1.2, n.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← this]
  exact Subgroup.index_mul_card _

theorem normal_of_index_le_two {P : Type} [Group P] [Finite P] {C : Subgroup P}
    (hi : C.index ≤ 2) : C.Normal := by
  have hne : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  by_cases h1 : C.index = 1
  · rw [Subgroup.index_eq_one.mp h1]
    exact Subgroup.normal_top
  · exact Subgroup.normal_of_index_eq_two (by omega)

open Equiv Equiv.Perm in
theorem not_three_dvd_index_of_card_nine {P : Subgroup (Perm (Fin 7))} (hP : Nat.card P = 9) : ¬ 3 ∣ P.index := by
  intro h
  have e := Subgroup.card_mul_index P
  rw [hP, Nat.card_perm, Nat.card_fin] at e
  have h7 : Nat.factorial 7 = 5040 := by decide
  rw [h7] at e
  omega

theorem not_two_dvd_index_map_of_surjective {G P : Type*} [Group G] [Group P] {φ : G →* P}
    (hφ : Function.Surjective φ) {T : Subgroup G} (hT : ¬ 2 ∣ T.index) :
    ¬ 2 ∣ (T.map φ).index := by
  rw [← Subgroup.index_comap_of_surjective _ hφ, Subgroup.comap_map_eq]
  exact fun h => hT (h.trans (Subgroup.index_dvd_of_le le_sup_left))

open scoped commutatorElement in
theorem perfect_le_of_index_two {A : Type*} [Group A] {D : Subgroup A} (hD : D.index = 2)
    {U : Subgroup A} (hU : ⁅U, U⁆ = U) : U ≤ D := by
  have hn : D.Normal := Subgroup.normal_of_index_eq_two hD
  have hcard : Nat.card (A ⧸ D) = 2 := by rw [← Subgroup.index_eq_card, hD]
  have hcomm : ∀ a b : A ⧸ D, a * b = b * a := by
    have : Finite (A ⧸ D) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    have : Nontrivial (A ⧸ D) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
    obtain ⟨x, hx⟩ : ∃ x : A ⧸ D, x ≠ 1 := exists_ne 1
    have hxgen : ∀ g : A ⧸ D, ∃ k : ℤ, x ^ k = g := by
      intro g
      have hcardz : Nat.card ↥(Subgroup.zpowers x) = Nat.card (A ⧸ D) := by
        have hdvd : Nat.card ↥(Subgroup.zpowers x) ∣ 2 := by
          rw [← hcard]
          exact Subgroup.card_subgroup_dvd_card _
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exfalso
          have : Subsingleton ↥(Subgroup.zpowers x) := (Nat.card_eq_one_iff_unique.mp h1).1
          have hx1 : x = 1 := congrArg Subtype.val
            (Subsingleton.elim (⟨x, Subgroup.mem_zpowers x⟩ : ↥(Subgroup.zpowers x))
              (⟨1, Subgroup.one_mem _⟩ : ↥(Subgroup.zpowers x)))
          exact hx hx1
        · rw [h2, hcard]
      have htop : Subgroup.zpowers x = ⊤ := Subgroup.eq_top_of_card_eq _ hcardz
      exact Subgroup.mem_zpowers_iff.mp (by rw [htop]; exact Subgroup.mem_top g)
    intro a b
    obtain ⟨k, hk⟩ := hxgen a
    obtain ⟨l, hl⟩ := hxgen b
    rw [← hk, ← hl, zpow_mul_comm]
  rw [← hU]
  refine Subgroup.commutator_le.mpr fun u₁ _ u₂ _ => ?_
  rw [← QuotientGroup.eq_one_iff]
  have : (QuotientGroup.mk' D) ⁅u₁, u₂⁆ = 1 := by
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm _ _)
  exact this

theorem pow_three_mem {G : Type*} [Group G] {N C : Subgroup G}
    (hn : (C.subgroupOf N).Normal) (hidx : C.relIndex N ∣ 3) {s : G} (hs : s ∈ N) :
    s ^ 3 ∈ C := by
  have hcard : Nat.card (↥N ⧸ C.subgroupOf N) ∣ 3 := by
    rw [← Subgroup.index_eq_card]
    exact hidx
  have hfin : Finite (↥N ⧸ C.subgroupOf N) := by
    refine Nat.finite_of_card_ne_zero ?_
    intro h0
    rw [h0] at hcard
    norm_num at hcard
  have h1 : ((⟨s, hs⟩ : ↥N) : ↥N ⧸ C.subgroupOf N) ^ 3 = 1 := by
    obtain ⟨m, hm⟩ := hcard
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  exact Subgroup.mem_subgroupOf.mp h1

open Subgroup in
theorem relIndex_dvd_index_of_normal_right {G : Type*} [Group G] [Finite G] (A N : Subgroup G)
    [N.Normal] : A.relIndex N ∣ A.index := by
  have h1 : (A ⊓ N).relIndex A * A.relIndex (A ⊔ N) =
      (A ⊓ N).relIndex N * N.relIndex (A ⊔ N) := by
    rw [relIndex_mul_relIndex _ _ _ inf_le_left le_sup_left,
      relIndex_mul_relIndex _ _ _ inf_le_right le_sup_right]
  have h2 : (A ⊓ N).relIndex A = N.relIndex A := by rw [inf_comm, inf_relIndex_right]
  rw [h2, relIndex_sup_right, inf_relIndex_right, mul_comm (A.relIndex N)] at h1
  have h0 : N.relIndex A ≠ 0 := by
    rw [relIndex]
    exact index_ne_zero_of_finite
  have h3 : A.relIndex (A ⊔ N) = A.relIndex N :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) h1
  rw [← h3]
  exact relIndex_dvd_index_of_le le_sup_left

theorem relIndex_eq_card_map {X : Type*} [Group X] (N O : Subgroup X) [N.Normal] :
    N.relIndex O = Nat.card (O.map (QuotientGroup.mk' N)) := by
  have h := Subgroup.relIndex_ker (QuotientGroup.mk' N) (K := O)
  rwa [QuotientGroup.ker_mk'] at h

theorem relIndex_eq_map {H S : Type*} [Group H] [Group S] (ρ : H →* S)
    {T₀ K : Subgroup H} (hTK : T₀ ≤ K) (hker : ∀ k ∈ K, ρ k = 1 → k ∈ T₀) :
    T₀.relIndex K = (T₀.map ρ).relIndex (K.map ρ) := by
  have h1 : ((T₀.map ρ).comap ρ).relIndex K = (T₀.map ρ).relIndex (K.map ρ) :=
    Subgroup.relIndex_comap (T₀.map ρ) ρ K
  rw [← h1]
  have h2 : ((T₀.map ρ).comap ρ) ⊓ K = T₀ := by
    apply le_antisymm
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨t, htT, htx⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hx1)
      have : t⁻¹ * x ∈ T₀ := hker _ (K.mul_mem (K.inv_mem (hTK htT)) hx2) (by
        rw [map_mul, map_inv, htx, inv_mul_cancel])
      simpa using T₀.mul_mem htT this
    · intro x hx
      exact ⟨Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem ρ hx), hTK hx⟩
  conv_rhs => rw [← Subgroup.inf_relIndex_right, h2]

theorem relIndex_eq_two_of_card {S : Type} [Group S] [Finite S] {K H : Subgroup S} (hKH : K ≤ H)
    (h : Nat.card H = 2 * Nat.card K) : K.relIndex H = 2 := by
  have h1 := Subgroup.relIndex_mul_card (H := K) (K := H)
  rw [inf_eq_left.mpr hKH, h] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

theorem relIndex_inf_of_le {G : Type*} [Group G] {S K J : Subgroup G} (hJK : J ≤ K) :
    (S ⊓ K).relIndex J = S.relIndex J := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_of_le_right hJK,
    Subgroup.relIndex_eq_one.mpr hJK, mul_one]

theorem relIndex_ker_eq {G Q : Type*} [Group G] [Group Q] (φ : G →* Q) (H : Subgroup G) :
    φ.ker.relIndex H = Nat.card (H.map φ) := by
  rw [Subgroup.relIndex, ← MonoidHom.ker_domRestrict, Subgroup.index_ker,
    MonoidHom.domRestrict_range]

theorem relIndex_le_index_of_finite {G : Type*} [Group G] [Finite G] (K L : Subgroup G) :
    K.relIndex L ≤ K.index := by
  have h1 := Subgroup.index_inf (H := K) (K := L)
  have h2 := Subgroup.index_inf_le (H := K) (K := L)
  have hL : 0 < L.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [h1] at h2
  exact Nat.le_of_mul_le_mul_right h2 hL

theorem relIndex_map_dvd {Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ) {H K : Subgroup Γ}
    (hHK : H ≤ K) : (H.map f).relIndex (K.map f) ∣ H.relIndex K := by
  have heq : (H.map f).subgroupOf (K.map f) = (H.subgroupOf K).map (f.subgroupMap K) := by
    ext y
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, hhy⟩
      exact ⟨⟨h, hHK hh⟩, hh, Subtype.ext hhy⟩
    · rintro ⟨k, hk, hky⟩
      exact ⟨k, hk, congrArg Subtype.val hky⟩
  rw [Subgroup.relIndex, heq]
  exact Subgroup.index_map_dvd _ (f.subgroupMap_surjective K)

theorem relIndex_map_dvd_relIndex {G G' : Type*} [Group G] [Group G'] (φ : G →* G')
    (H K : Subgroup G) : (H.map φ).relIndex (K.map φ) ∣ H.relIndex K := by
  have hK : K.map φ = (φ.comp K.subtype).range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [hK, ← Subgroup.index_comap]
  exact Subgroup.index_dvd_of_le fun k hk =>
    Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨k, hk, rfl⟩)

theorem relIndex_map_le {Γ Γ' : Type*} [Group Γ] [Group Γ'] [Finite Γ] (f : Γ →* Γ')
    (A B : Subgroup Γ) : (A.map f).relIndex (B.map f) ≤ A.relIndex B := by
  rw [← Subgroup.relIndex_comap]
  exact Subgroup.relIndex_le_of_le_left (Subgroup.le_comap_map f A)
    (Subgroup.index_ne_zero_of_finite (H := A.subgroupOf B))

theorem relIndex_map_range_dvd {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (M : Subgroup G) : (M.map f).relIndex f.range ∣ M.index := by
  have h : (M.map f).subgroupOf f.range = M.map f.rangeRestrict := by
    ext ⟨y, hy⟩
    constructor
    · intro h1
      obtain ⟨m, hm, hmy⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 h1)
      exact ⟨m, hm, Subtype.ext hmy⟩
    · rintro ⟨m, hm, h2⟩
      rw [Subgroup.mem_subgroupOf]
      exact ⟨m, hm, congrArg Subtype.val h2⟩
  rw [Subgroup.relIndex, h]
  exact Subgroup.index_map_dvd (H := M) f.rangeRestrict_surjective

theorem relIndex_mul_natCard {Ω : Type*} [Group Ω] {C D : Subgroup Ω} (h : C ≤ D) :
    C.relIndex D * Nat.card C = Nat.card D := by
  have := Subgroup.relIndex_mul_card (H := C) (K := D)
  rwa [inf_eq_left.2 h] at this

theorem relIndex_pos_of_finite {G : Type*} [Group G] [Finite G] (H K : Subgroup G) : 0 < H.relIndex K :=
  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

open Matrix in
theorem relIndex_sup_dvd_card {Y : Type} [Group Y] {N X : Subgroup Y}
    (hX : X ≤ Subgroup.normalizer (N : Set Y)) : N.relIndex (N ⊔ X) ∣ Nat.card X := by
  have hNX : N ≤ N ⊔ X := le_sup_left
  have hXX : X ≤ N ⊔ X := le_sup_right
  have : (N.subgroupOf (N ⊔ X)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNX).mpr (sup_le Subgroup.le_normalizer hX)
  have htop : X.subgroupOf (N ⊔ X) ⊔ N.subgroupOf (N ⊔ X) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hXX hNX, sup_comm, Subgroup.subgroupOf_self]
  have h2 : (N.subgroupOf (N ⊔ X)).index =
      (N.subgroupOf (N ⊔ X)).relIndex (X.subgroupOf (N ⊔ X)) := by
    rw [← Subgroup.relIndex_sup_right, htop, Subgroup.relIndex_top_right]
  have hcX : Nat.card ↥(X.subgroupOf (N ⊔ X)) = Nat.card X :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXX).toEquiv
  show (N.subgroupOf (N ⊔ X)).index ∣ Nat.card X
  rw [h2, ← hcX]
  exact Subgroup.relIndex_dvd_card _ _

theorem relIndex_sup_eq_relIndex {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) :
    A.relIndex (A ⊔ B) = A.relIndex B := by
  set N := Subgroup.normalizer (B : Set G) with hN
  have hBN : B ≤ N := Subgroup.le_normalizer
  have : (B.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  have h1 : (B.subgroupOf N).relIndex (A.subgroupOf N ⊔ B.subgroupOf N) =
      (B.subgroupOf N).relIndex (A.subgroupOf N) := Subgroup.relIndex_sup_right _ _
  rw [← Subgroup.subgroupOf_sup hAB hBN, Subgroup.relIndex_subgroupOf (sup_le hAB hBN),
    Subgroup.relIndex_subgroupOf hAB] at h1
  have c1 := Subgroup.relIndex_mul_relIndex (A ⊓ B) A (A ⊔ B) inf_le_left le_sup_left
  have c2 := Subgroup.relIndex_mul_relIndex (A ⊓ B) B (A ⊔ B) inf_le_right le_sup_right
  have e1 : (A ⊓ B).relIndex A = B.relIndex A := by
    rw [inf_comm]
    exact Subgroup.inf_relIndex_right B A
  have e2 : (A ⊓ B).relIndex B = A.relIndex B := Subgroup.inf_relIndex_right A B
  rw [e1] at c1
  rw [e2, h1] at c2
  have hpos : B.relIndex A ≠ 0 := Subgroup.index_ne_zero_of_finite
  have := c1.trans c2.symm
  rw [mul_comm (A.relIndex B)] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hpos) this

theorem relIndex_sup_of_le_of_comm {Γ : Type*} [Group Γ] {A B H K : Subgroup Γ}
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hH : H ≤ A) (hK : K ≤ A)
    (hKB : K ≤ B) : B.relIndex (H ⊔ K) = B.relIndex H := by
  have hn : (B.subgroupOf A).Normal := ⟨fun n hn g => by
    have e : g * n * g⁻¹ = n := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hcomm g g.2 n n.2, mul_inv_cancel_right]
    rw [e]
    exact hn⟩
  rw [← Subgroup.relIndex_subgroupOf (sup_le hH hK), ← Subgroup.relIndex_subgroupOf hH,
    Subgroup.subgroupOf_sup hH hK,
    ← Subgroup.relIndex_sup_right (H := H.subgroupOf A ⊔ K.subgroupOf A) (K := B.subgroupOf A),
    ← Subgroup.relIndex_sup_right (H := H.subgroupOf A) (K := B.subgroupOf A)]
  congr 1
  rw [sup_assoc, sup_eq_right.mpr (show K.subgroupOf A ≤ B.subgroupOf A from fun x hx =>
    Subgroup.mem_subgroupOf.mpr (hKB (Subgroup.mem_subgroupOf.mp hx)))]

theorem relIndex_two_pigeon {G : Type*} [Group G] {S H : Subgroup G}
    (h2 : H.relIndex S = 2) {d₁ d₂ : G} (h1 : d₁ ∈ S) (h2' : d₂ ∈ S) :
    d₁ ∈ H ∨ d₂ ∈ H ∨ d₁⁻¹ * d₂ ∈ H := by
  have hidx : (H.subgroupOf S).index = 2 := h2
  by_cases hd1 : d₁ ∈ H
  · exact Or.inl hd1
  by_cases hd2 : d₂ ∈ H
  · exact Or.inr (Or.inl hd2)
  right; right
  have hn1 : (⟨d₁, h1⟩ : S) ∉ H.subgroupOf S := hd1
  have hn2 : (⟨d₂, h2'⟩ : S) ∉ H.subgroupOf S := hd2
  have hn1' : (⟨d₁, h1⟩ : S)⁻¹ ∉ H.subgroupOf S := fun h => hn1 ((H.subgroupOf S).inv_mem_iff.1 h)
  have := (Subgroup.mul_mem_iff_of_index_two hidx (a := (⟨d₁, h1⟩ : S)⁻¹)
    (b := ⟨d₂, h2'⟩)).2 (iff_of_false hn1' hn2)
  exact this

theorem sq_mem_of_index_dvd_six {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (h6 : N.index ∣ 6) {g : G} (hg : g ^ 4 = 1) : g * g ∈ N := by
  set π := QuotientGroup.mk' N with hπ
  have h1 : orderOf (π g) ∣ 4 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hg, map_one])
  have h2 : orderOf (π g) ∣ 6 := (orderOf_dvd_natCard (π g)).trans h6
  have h3 : orderOf (π g) ∣ 2 := by
    have := Nat.dvd_gcd h1 h2
    norm_num at this
    exact this
  have h4 : π (g * g) = 1 := by
    rw [map_mul, ← pow_two]
    exact orderOf_dvd_iff_pow_eq_one.mp h3
  exact (QuotientGroup.eq_one_iff (g * g)).mp h4

theorem sup_zpowers_eq_top_of_index_two {G : Type*} [Group G] {Y : Subgroup G}
    (hY : Y.index = 2) {x : G} (hx : x ∉ Y) : Y ⊔ Subgroup.zpowers x = ⊤ := by
  set M := Y ⊔ Subgroup.zpowers x with hM
  have hYM : Y ≤ M := le_sup_left
  have h := Subgroup.relIndex_mul_index hYM
  rw [hY] at h
  have hne : Y.relIndex M ≠ 1 := by
    intro h1
    exact hx (Subgroup.relIndex_eq_one.mp h1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
  have hM1 : M.index = 1 := by
    have hdvd : Y.relIndex M ∣ 2 := ⟨M.index, h.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne
    · rw [h2] at h
      omega
  exact Subgroup.index_eq_one.mp hM1

theorem torus_commutator_index_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).index = (commutator H).index := by
  have hmap : (commutator G).map e.toMonoidHom = commutator H := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr e.surjective]
    rfl
  rw [← hmap, Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective]

section

open Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem relIndex_inf_centralizer_conj {V : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) (s : G) :
    (V ⊓ Subgroup.centralizer ({g * s * g⁻¹} : Set G)).relIndex V =
      (V ⊓ Subgroup.centralizer ({s} : Set G)).relIndex V := by
  set f : G →* G := (MulAut.conj g).toMonoidHom with hf
  have hfinj : Function.Injective f := (MulAut.conj g).injective
  have hfx : ∀ x, f x = g * x * g⁻¹ := fun x => rfl
  have hginv : g⁻¹ ∈ Subgroup.normalizer (V : Set G) := Subgroup.inv_mem _ hg
  have hV : V.map f = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hfx]
      exact (Subgroup.mem_normalizer_iff.mp hg y).mp hy
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · have := (Subgroup.mem_normalizer_iff.mp hginv x).mp hx
        simpa using this
      · rw [hfx]; group
  have hC : (V ⊓ Subgroup.centralizer ({s} : Set G)).map f =
      V ⊓ Subgroup.centralizer ({g * s * g⁻¹} : Set G) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyV, hys⟩ := Subgroup.mem_inf.mp hy
      rw [hfx]
      refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_normalizer_iff.mp hg y).mp hyV, ?_⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Commute.conj (Subgroup.mem_centralizer_singleton_iff.mp hys) g)
    · intro hx
      obtain ⟨hxV, hxs⟩ := Subgroup.mem_inf.mp hx
      refine ⟨g⁻¹ * x * g, Subgroup.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
      · have := (Subgroup.mem_normalizer_iff.mp hginv x).mp hxV
        simpa using this
      · have hc : Commute x (g * s * g⁻¹) := Subgroup.mem_centralizer_singleton_iff.mp hxs
        have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        rw [e] at hc
        exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.conj_iff g).mp hc)
      · rw [hfx]; group
  calc (V ⊓ Subgroup.centralizer ({g * s * g⁻¹} : Set G)).relIndex V
      = ((V ⊓ Subgroup.centralizer ({s} : Set G)).map f).relIndex (V.map f) := by rw [hC, hV]
    _ = (V ⊓ Subgroup.centralizer ({s} : Set G)).relIndex V :=
      Subgroup.relIndex_map_map_of_injective _ _ hfinj

theorem relIndex_le_two_of_card {E K : Subgroup G} (hEK : E ≤ K)
    (h : Nat.card K ≤ 2 * Nat.card E) : E.relIndex K ≤ 2 := by
  have hm := Subgroup.relIndex_mul_card E K
  rw [inf_eq_left.mpr hEK] at hm
  have hpos : 0 < Nat.card E := Nat.card_pos
  exact Nat.le_of_mul_le_mul_right (hm.le.trans h) hpos

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem card_of_relIndex_two {A B : Subgroup G} (hAB : A ≤ B) (h : A.relIndex B = 2) :
    Nat.card ↥B = 2 * Nat.card ↥A := by
  have := Subgroup.relIndex_mul_card A B
  rw [inf_eq_left.2 hAB, h] at this
  omega

theorem mul_self_mem_of_relIndex {X H : Subgroup G} (hH : H.relIndex X = 2) {x : G} (hx : x ∈ X) :
    x * x ∈ H := by
  have h2 : (H.subgroupOf X).index = 2 := hH
  have := Subgroup.mul_self_mem_of_index_two h2 ⟨x, hx⟩
  exact this

theorem mul_self_mem_of_relIndex_eq_two {K M : Subgroup G} (h : K.relIndex M = 2) {g : G}
    (hg : g ∈ M) : g * g ∈ K :=
  Subgroup.mul_self_mem_of_index_two h (⟨g, hg⟩ : M)

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem natCard_mul_relIndex [Finite G] {H M : Subgroup G} (h : H ≤ M) :
    Nat.card ↥H * H.relIndex M = Nat.card ↥M := by
  rw [Subgroup.relIndex, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv,
    Subgroup.card_mul_index]

theorem sq_mem_of_relIndex_eq_two {H K : Subgroup G} (h : H.relIndex K = 2) {a : G} (ha : a ∈ K) :
    a ^ 2 ∈ H := by
  have := Subgroup.sq_mem_of_index_two (H := H.subgroupOf K) h ⟨a, ha⟩
  simpa [Subgroup.mem_subgroupOf] using this

end

section

open Subgroup
variable {G : Type*} [Group G] {H : Subgroup G} {K : Subgroup G}

theorem ovg_mul_self_mem (h2 : (K.subgroupOf H).index = 2) {a : G} (ha : a ∈ H) :
    a * a ∈ K :=
  mul_self_mem_of_index_two h2 ⟨a, ha⟩

end

section

open Subgroup
variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

theorem card_eq_ncard_orbit_mul (H : Subgroup G) (b : X) :
    Nat.card H = (MulAction.orbit H b).ncard * Nat.card ↥(H ⊓ MulAction.stabilizer G b) := by
  have h := Subgroup.index_mul_card (MulAction.stabilizer (↥H) b)
  rw [MulAction.index_stabilizer] at h
  have e : ↥(H ⊓ MulAction.stabilizer G b) ≃ ↥(MulAction.stabilizer (↥H) b) :=
    { toFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun := fun g => ⟨g.1.1, g.1.2, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact h.symm

end

section

open Subgroup
variable {G : Type} [Group G]

theorem mul_inv_mem_of_relIndex_two {K C : Subgroup G} (h : K.relIndex C = 2) {a b : G} (ha : a ∈ C)
    (hb : b ∈ C) (hak : a ∉ K) (hbk : b ∉ K) : a * b⁻¹ ∈ K := by
  obtain ⟨c, hcC, hcK, hall⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.1 h
  have h1 : a * c ∈ K := (hall a ha).resolve_right hak
  have h2 : b * c ∈ K := (hall b hb).resolve_right hbk
  have := K.mul_mem h1 (K.inv_mem h2)
  simpa [mul_assoc] using this

theorem sec5p510_E_normal {K C : Subgroup G} (hKC : K ≤ C) (h : K.relIndex C = 2) :
    ∀ c ∈ C, ∀ k ∈ K, c * k * c⁻¹ ∈ K := by
  intro c hc k hk
  have hn : (K.subgroupOf C).Normal := Subgroup.normal_of_index_eq_two h
  have := hn.conj_mem ⟨k, hKC hk⟩ (Subgroup.mem_subgroupOf.2 hk) ⟨c, hc⟩
  simpa using Subgroup.mem_subgroupOf.1 this

end

section

open Subgroup
variable {G : Type} [Group G] {L : Subgroup G}

theorem index_two_mul_mem {H : Subgroup G} (hrel : L.relIndex H = 2) {a b : G} (ha : a ∈ H)
    (hb : b ∈ H) (haL : a ∉ L) (hbL : b ∉ L) : a * b ∈ L := by
  have := (Subgroup.mul_mem_iff_of_index_two (H := L.subgroupOf H) hrel (a := ⟨a, ha⟩)
    (b := ⟨b, hb⟩)).2 (iff_of_false (by rwa [Subgroup.mem_subgroupOf])
      (by rwa [Subgroup.mem_subgroupOf]))
  rwa [Subgroup.mem_subgroupOf] at this

end

section

open Subgroup
variable {Q : Type} [Group Q]

theorem mem_of_sq_eq_one_of_odd_index {L : Subgroup Q} [L.Normal] (hL : Odd L.index) {x : Q}
    (hx : x ^ 2 = 1) : x ∈ L := by
  have h1 : orderOf (x : Q ⧸ L) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one])
  have h2 : orderOf (x : Q ⧸ L) ∣ L.index := L.index_eq_card ▸ orderOf_dvd_natCard _
  have h3 : orderOf (x : Q ⧸ L) = 1 :=
    (Nat.Coprime.coprime_dvd_left h1 (Nat.coprime_two_left.mpr hL)).eq_one_of_dvd h2
  rwa [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem mem_of_pow_two_pow_eq_one {N : Subgroup X} [N.Normal] (hN : Odd N.index) {x : X}
    {k : ℕ} (hx : x ^ 2 ^ k = 1) : x ∈ N := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx)
  have hcop : N.index.Coprime (orderOf x) := by
    rw [hj]
    exact Nat.Coprime.pow_right j (Nat.coprime_two_right.mpr hN)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact pow_mem (N.pow_index_mem x) m

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem relIndex_centralizer_conj {W : Subgroup X} {g : X}
    (hg : g ∈ normalizer (W : Set X)) (x : X) :
    (centralizer ({g * x * g⁻¹} : Set X)).relIndex W =
      (centralizer ({x} : Set X)).relIndex W := by
  have hcomap : (centralizer ({g * x * g⁻¹} : Set X)).comap
      (MulAut.conj g).toMonoidHom = centralizer ({x} : Set X) := by
    ext y
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hy
      have h1 : g * (x * y) * g⁻¹ = g * (y * x) * g⁻¹ := by
        calc g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
          _ = g * y * g⁻¹ * (g * x * g⁻¹) := hy.symm
          _ = g * (y * x) * g⁻¹ := by group
      exact (mul_left_cancel (mul_right_cancel h1)).symm
    · intro hy
      calc g * y * g⁻¹ * (g * x * g⁻¹) = g * (y * x) * g⁻¹ := by group
        _ = g * (x * y) * g⁻¹ := by rw [hy]
        _ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
  rw [← hcomap, Subgroup.relIndex_comap]
  congr 1
  exact (Subgroup.mem_normalizer_iff_map_conj_eq.mp hg).symm

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

theorem sq_mem_of_relIndex_le_two {H K : Subgroup G} (h : H.relIndex K ≤ 2)
    {t : G} (ht : t ∈ K) : t * t ∈ H := by
  have hpos : 0 < H.relIndex K := by
    have h1 := Subgroup.relIndex_mul_card H K
    have h2 : 0 < Nat.card K := Nat.card_pos
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h1; omega
  rcases (by omega : H.relIndex K = 1 ∨ H.relIndex K = 2) with h1 | h2
  · have : K ≤ H := by
      have := Subgroup.relIndex_eq_one.1 h1
      exact this
    exact this (K.mul_mem ht ht)
  · have := Subgroup.mul_self_mem_of_index_two (H := H.subgroupOf K) h2 ⟨t, ht⟩
    exact this

end

section

open scoped IsMulCommutative Pointwise
variable {X : Type*} [Group X] {N : Subgroup X} {M : Subgroup X}

theorem mul_mem_iff_of_relIndex_two (hMi : (M.subgroupOf N).index = 2) {a b : X} (ha : a ∈ N)
    (hb : b ∈ N) : a * b ∈ M ↔ (a ∈ M ↔ b ∈ M) := by
  have := Subgroup.mul_mem_iff_of_index_two hMi (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
  simpa [Subgroup.mem_subgroupOf] using this

end

section

open scoped IsMulCommutative commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise
open Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_map_subgroupOf_eq {A N : Subgroup G} {n : ℕ} (ψ : ↥A →* Perm (Fin n))
    (hker : ∀ x : ↥A, ψ x = 1 ↔ (x : G) ∈ N) {K : Subgroup G} (hK : K ≤ A) :
    Nat.card ((K.subgroupOf A).map ψ) = N.relIndex K := by
  have h1 : ψ.ker = N.comap A.subtype := by
    ext x; exact (MonoidHom.mem_ker.trans (hker x))
  rw [← Subgroup.relIndex_ker, h1, Subgroup.relIndex_comap, Subgroup.map_subgroupOf_eq_of_le hK]

end

section

open scoped Pointwise
open Subgroup
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
theorem tf_card_mul_index {H L : Subgroup A} (hHL : H ≤ L) :
    Nat.card H * (H.subgroupOf L).index = Nat.card L := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHL).toEquiv]
  exact Subgroup.card_mul_index _

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem asf_card_eq_relIndex_mul {A K : Subgroup G} (h : A ≤ K) :
    Nat.card K = A.relIndex K * Nat.card A := by
  rw [← Subgroup.relIndex_mul_card, inf_eq_left.mpr h]

theorem mem_or_mul_inv_mem {V₁ V₂ : Subgroup G}
    (hidx : V₁.relIndex V₂ = 2) {a : G} (ha : a ∈ V₂) (ha1 : a ∉ V₁) {e : G} (he : e ∈ V₂) :
    e ∈ V₁ ∨ e * a⁻¹ ∈ V₁ := by
  by_cases he1 : e ∈ V₁
  · exact Or.inl he1
  · right
    have h := (Subgroup.mul_mem_iff_of_index_two (H := V₁.subgroupOf V₂) hidx
      (a := (⟨e, he⟩ : V₂)) (b := (⟨a, ha⟩ : V₂)⁻¹)).2
      (iff_of_false (by rw [Subgroup.mem_subgroupOf]; exact he1)
        (by rw [Subgroup.inv_mem_iff, Subgroup.mem_subgroupOf]; exact ha1))
    rw [Subgroup.mem_subgroupOf] at h
    exact h

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

theorem card_eq_mul_relIndex_le {A B : Subgroup G} (h : A ≤ B) :
    Nat.card ↥B = Nat.card ↥A * A.relIndex B := by
  have h1 := Subgroup.card_mul_index (A.subgroupOf B)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at h1
  exact h1.symm

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

theorem commutator_le_of_relIndex_eq_two {H K : Subgroup G} (h2 : H.relIndex K = 2) :
    ⁅K, K⁆ ≤ H := by
  have hsq : ∀ a ∈ K, a * a ∈ H := fun a ha =>
    mem_subgroupOf.1 (Subgroup.mul_self_mem_of_index_two (H := H.subgroupOf K) h2 ⟨a, ha⟩)
  rw [commutator_le]
  intro a ha b hb
  have e : ⁅a, b⁆ = (a * a) * ((a⁻¹ * b) * (a⁻¹ * b)) * (b⁻¹ * b⁻¹) := by
    rw [commutatorElement_def]
    group
  rw [e]
  exact mul_mem (mul_mem (hsq a ha) (hsq _ (mul_mem (inv_mem ha) hb))) (hsq _ (inv_mem hb))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem commutator_mem_of_relIndex_le_two {H K : Subgroup G}
    (h2 : H.relIndex K ≤ 2) {a b : G} (ha : a ∈ K) (hb : b ∈ K) : ⁅a, b⁆ ∈ H := by
  have h0 : H.relIndex K ≠ 0 := by
    rw [relIndex]; exact index_ne_zero_of_finite
  rcases (show H.relIndex K = 1 ∨ H.relIndex K = 2 by omega) with h1 | h1
  · refine relIndex_eq_one.mp h1 ?_
    rw [commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)
  · have hidx : (H.subgroupOf K).index = 2 := h1
    have key : ⁅(⟨a, ha⟩ : K), ⟨b, hb⟩⁆ ∈ H.subgroupOf K := by
      rw [commutatorElement_def, mul_assoc, Subgroup.mul_mem_iff_of_index_two hidx,
        Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.mul_mem_iff_of_index_two hidx,
        Subgroup.inv_mem_iff, Subgroup.inv_mem_iff]
    rw [mem_subgroupOf] at key
    simpa [commutatorElement_def] using key

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem commutator_le_of_relIndex_two {S R : Subgroup G} (hRidx : R.relIndex S = 2) :
    ⁅S, S⁆ ≤ R := by
  rw [commutator_le]
  intro a ha b hb
  have hidx : (R.subgroupOf S).index = 2 := hRidx
  set a' : S := ⟨a, ha⟩
  set b' : S := ⟨b, hb⟩
  have h : ⁅a', b'⁆ ∈ R.subgroupOf S := by
    rw [commutatorElement_def, mul_mem_iff_of_index_two hidx, mul_mem_iff_of_index_two hidx,
      mul_mem_iff_of_index_two hidx, inv_mem_iff, inv_mem_iff]
    tauto
  have := mem_subgroupOf.1 h
  simpa [a', b', commutatorElement_def] using this

theorem relIndex_eq_of_card [Finite G] {H K : Subgroup G} (hHK : H ≤ K) {n : ℕ}
    (h : Nat.card ↥K = n * Nat.card ↥H) : H.relIndex K = n := by
  have hcard := Subgroup.relIndex_mul_card (H := H) (K := K)
  rw [inf_of_le_left hHK, h] at hcard
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem relIndex_sup_zpowers_le_two {H : Subgroup G} {t : G}
    (hn : t ∈ normalizer (H : Set G)) (hsq : t ^ 2 ∈ H) :
    H.relIndex (H ⊔ zpowers t) ∣ 2 := by
  rw [Subgroup.relIndex_dvd_two_iff]
  refine ⟨t, Subgroup.mem_sup_right (Subgroup.mem_zpowers t), ?_⟩
  intro b hb
  have hle : zpowers t ≤ normalizer (H : Set G) := by
    rw [Subgroup.zpowers_le]
    exact hn
  obtain ⟨x, hx, s, hs, rfl⟩ := (Subgroup.mem_sup_of_right_le_normalizer_left hle).1 hb
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
  have h2 : t ^ (2 : ℤ) ∈ H := by simpa using hsq
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · right
    refine H.mul_mem hx ?_
    rw [zpow_mul]
    exact H.zpow_mem h2 m
  · left
    have h3 : t ^ (2 * m + 1) * t = (t ^ (2 : ℤ)) ^ (m + 1) := by
      rw [← zpow_add_one, ← zpow_mul]
      congr 1
      ring
    rw [mul_assoc, h3]
    exact H.mul_mem hx (H.zpow_mem h2 (m + 1))

omit [Finite G] in
theorem sa_mul_mem_of_index_two {T T₀ : Subgroup G} (hidx : T₀.relIndex T = 2) {x t : G}
    (hx : x ∈ T) (ht : t ∈ T) (hxN : x ∉ T₀) (htN : t ∉ T₀) : x * t ∈ T₀ := by
  have h := (Subgroup.mul_mem_iff_of_index_two (H := T₀.subgroupOf T) hidx
    (a := (⟨x, hx⟩ : ↥T)) (b := ⟨t, ht⟩)).mpr
    ⟨fun h => absurd (Subgroup.mem_subgroupOf.mp h) hxN,
      fun h => absurd (Subgroup.mem_subgroupOf.mp h) htN⟩
  exact Subgroup.mem_subgroupOf.mp h

end

section

open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H]

theorem sq_mem_of_index_le_two [Finite H] {N : Subgroup H} [N.Normal] (hidx : N.index ≤ 2)
    (x : H) : x ^ 2 ∈ N := by
  have h := Subgroup.pow_index_mem N x
  have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rcases (by omega : N.index = 1 ∨ N.index = 2) with h1 | h1
  · rw [h1, pow_one] at h
    exact pow_mem h 2
  · rwa [h1] at h

end

section

open scoped commutatorElement
open Subgroup
variable {Γ : Type*} [Group Γ] [Finite Γ] {A : Subgroup Γ} {B : Subgroup Γ}

omit [Finite Γ] in
theorem card_section (A B : Subgroup Γ) : Nat.card (A ⧸ B.subgroupOf A) = B.relIndex A := rfl

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement
variable {G : Type*} {H : Type*} [Group G] [Group H]

theorem card_map_eq_relIndex (f : G →* H) (A : Subgroup G) :
    Nat.card (A.map f) = f.ker.relIndex A := by
  rw [← MonoidHom.domRestrict_range, ← Subgroup.index_ker, MonoidHom.ker_domRestrict]
  rfl

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem eq_or_eq_of_relIndex_two {N K L : Subgroup G} (hNK : N ≤ K) (hKL : K ≤ L)
    (h : N.relIndex L = 2) : K = N ∨ K = L := by
  have hm := Subgroup.relIndex_mul_relIndex N K L hNK hKL
  rw [h] at hm
  rcases (Nat.dvd_prime Nat.prime_two).mp ⟨K.relIndex L, hm.symm⟩ with h1 | h2
  · exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hNK)
  · rw [h2] at hm
    exact Or.inr (le_antisymm hKL (Subgroup.relIndex_eq_one.mp (by omega)))

theorem inv_mul_mem_of_relIndex_eq_two {K L : Subgroup G} (hrel : L.relIndex K = 2) {a b : G}
    (ha : a ∈ K) (hb : b ∈ K) (haL : a ∉ L) (hbL : b ∉ L) : a⁻¹ * b ∈ L := by
  have key := (Subgroup.mul_mem_iff_of_index_two (H := L.subgroupOf K) hrel
    (a := (⟨a, ha⟩ : K)⁻¹) (b := ⟨b, hb⟩)).2 (by
      rw [inv_mem_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact iff_of_false haL hbL)
  exact Subgroup.mem_subgroupOf.1 key

theorem relIndex_mul_card_inf (H K : Subgroup G) :
    H.relIndex K * Nat.card ↥(H ⊓ K) = Nat.card ↥K := by
  rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective K.subtype_injective,
    mul_comm]
  exact (H.subgroupOf K).card_mul_index

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inv_mul_mem_of_index_two {S Q : Subgroup G} (hidx : (Q.subgroupOf S).index = 2)
    {u v : G} (hu : u ∈ S) (hv : v ∈ S) (hun : u ∉ Q) (hvn : v ∉ Q) : u⁻¹ * v ∈ Q := by
  have key := (Subgroup.mul_mem_iff_of_index_two (H := Q.subgroupOf S) hidx
    (a := (⟨u, hu⟩ : S)⁻¹) (b := ⟨v, hv⟩)).2 (by
      rw [inv_mem_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact iff_of_false hun hvn)
  exact Subgroup.mem_subgroupOf.1 key

omit [Finite G] in
theorem relIndex_mul_card_of_le {A C : Subgroup G} (h : A ≤ C) :
    A.relIndex C * Nat.card A = Nat.card C := by
  have := Subgroup.relIndex_mul_card A C
  rwa [inf_of_le_left h] at this

theorem relIndex_pos' (H K : Subgroup G) : 0 < H.relIndex K :=
  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {H : Subgroup G} (S : Subgroup H)

theorem relIndex_map_subtype : (S.map H.subtype).relIndex H = S.index := by
  have h0 : (S.map H.subtype).subgroupOf H = S :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective S
  rw [Subgroup.relIndex, h0]

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem sup_eq_of_relIndex_two_pow_of_odd {A D X : Subgroup G} (hAX : A ≤ X) (hDX : D ≤ X)
    (hA : ∃ k : ℕ, A.relIndex X = 2 ^ k) (hD : Odd (D.relIndex X)) : A ⊔ D = X := by
  have hsup : A ⊔ D ≤ X := sup_le hAX hDX
  have h1 : (A ⊔ D).relIndex X ∣ A.relIndex X := Subgroup.relIndex_dvd_of_le_left X le_sup_left
  have h2 : (A ⊔ D).relIndex X ∣ D.relIndex X := Subgroup.relIndex_dvd_of_le_left X le_sup_right
  obtain ⟨k, hk⟩ := hA
  rw [hk] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  have hodd : Odd ((A ⊔ D).relIndex X) := hD.of_dvd_nat h2
  have hj0 : j = 0 := by
    by_contra hne
    rw [hj] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, hne⟩)
  rw [hj0, pow_zero, Subgroup.relIndex_eq_one] at hj
  exact le_antisymm hsup hj

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem relIndex_centralizer_eq_ncard (X : Subgroup G) (θ : G) :
    (Subgroup.centralizer ({θ} : Set G)).relIndex X =
      {g : G | ∃ x ∈ X, x * θ * x⁻¹ = g}.ncard := by
  classical
  let _ : MulAction ↥X G := MulAction.compHom G ((MulAut.conj).comp X.subtype)
  have hsmul : ∀ (x : ↥X) (g : G), x • g = (x : G) * g * (x : G)⁻¹ := fun x g => rfl
  have hstab : MulAction.stabilizer ↥X θ =
      (Subgroup.centralizer ({θ} : Set G)).subgroupOf X := by
    ext x
    rw [MulAction.mem_stabilizer_iff, hsmul, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h
      calc (x : G) * θ = (x : G) * θ * (x : G)⁻¹ * x := by group
        _ = θ * x := by rw [h]
    · intro h
      rw [h, mul_inv_cancel_right]
  have horb : MulAction.orbit ↥X θ = {g : G | ∃ x ∈ X, x * θ * x⁻¹ = g} := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, (hsmul x θ).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hsmul _ θ⟩
  rw [Subgroup.relIndex, ← hstab, MulAction.index_stabilizer, horb]

end

section

variable {D : Type*} [Group D]

theorem index_two_inv_mul_mem {H K : Subgroup D} (h2 : H.relIndex K = 2) {x y : D} (hx : x ∈ K)
    (hy : y ∈ K) (hxH : x ∉ H) (hyH : y ∉ H) : x⁻¹ * y ∈ H := by
  obtain ⟨a, haK, -, hall⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mp h2
  have h1 : a * x ∈ H := (hall x hx).resolve_right hxH
  have h2' : a * y ∈ H := (hall y hy).resolve_right hyH
  have := H.mul_mem (H.inv_mem h1) h2'
  have e : (a * x)⁻¹ * (a * y) = x⁻¹ * y := by group
  rwa [e] at this

theorem le_normalizer_of_relIndex_two {H K : Subgroup D} (hHK : H ≤ K)
    (h2 : H.relIndex K = 2) : K ≤ Subgroup.normalizer (H : Set D) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hHK).1 (Subgroup.normal_of_index_eq_two h2)

end

section

variable {E : Type} [Group E]

end

section

variable {E : Type} [Group E] [Finite E] {Gp : Subgroup E} [Gp.Normal]

omit [Finite E] in
theorem mem_of_two_pow_eq_one_of_odd_index (hodd : Odd Gp.index) {x : E} {k : ℕ} (hx : x ^ (2 ^ k) = 1) :
    x ∈ Gp := by
  have h1 : orderOf (QuotientGroup.mk x : E ⧸ Gp) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hx]; rfl)
  have h2 : orderOf (QuotientGroup.mk x : E ⧸ Gp) ∣ Gp.index := by
    rw [Subgroup.index]
    exact orderOf_dvd_natCard _
  have h3 : Nat.Coprime (2 ^ k) Gp.index := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  have h4 : orderOf (QuotientGroup.mk x : E ⧸ Gp) = 1 := Nat.eq_one_of_dvd_coprimes h3 h1 h2
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h4)

end

section

variable {G : Type*} [Group G]

theorem comm_mem_of_relIndex_two {A B : Subgroup G} (hidx : A.relIndex B = 2) {g : G}
    (hgA : g ∈ Subgroup.normalizer (A : Set G)) (hgB : g ∈ Subgroup.normalizer (B : Set G))
    {b : G} (hb : b ∈ B) : (g * b * g⁻¹) * b⁻¹ ∈ A := by
  by_cases hbA : b ∈ A
  · have h1 : g * b * g⁻¹ ∈ A := (Subgroup.mem_normalizer_iff.mp hgA b).mp hbA
    exact A.mul_mem h1 (A.inv_mem hbA)
  · have hcB : g * b * g⁻¹ ∈ B := (Subgroup.mem_normalizer_iff.mp hgB b).mp hb
    have hcA' : g * b * g⁻¹ ∉ A := fun h => hbA ((Subgroup.mem_normalizer_iff.mp hgA b).mpr h)
    obtain ⟨a, ha⟩ := (Subgroup.index_eq_two_iff).mp (show (A.subgroupOf B).index = 2 from hidx)
    have hb' : (⟨b, hb⟩ : B) ∉ A.subgroupOf B := fun h => hbA (Subgroup.mem_subgroupOf.mp h)
    have hc' : (⟨g * b * g⁻¹, hcB⟩ : B) ∉ A.subgroupOf B := fun h =>
      hcA' (Subgroup.mem_subgroupOf.mp h)
    have e1 : (⟨b, hb⟩ : B) * a ∈ A.subgroupOf B := ((ha ⟨b, hb⟩).resolve_right
      (fun h => hb' h.1)).1
    have e2 : (⟨g * b * g⁻¹, hcB⟩ : B) * a ∈ A.subgroupOf B := ((ha ⟨g * b * g⁻¹, hcB⟩).resolve_right
      (fun h => hc' h.1)).1
    have := (A.subgroupOf B).mul_mem e2 ((A.subgroupOf B).inv_mem e1)
    have e3 : ((⟨g * b * g⁻¹, hcB⟩ : B) * a) * ((⟨b, hb⟩ : B) * a)⁻¹ =
        ⟨(g * b * g⁻¹) * b⁻¹, B.mul_mem hcB (B.inv_mem hb)⟩ := by
      apply Subtype.ext
      simp [mul_assoc]
    rw [e3] at this
    exact Subgroup.mem_subgroupOf.mp this

theorem relIndex_ne_zero_of_finite' [Finite G] (H K : Subgroup G) : H.relIndex K ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

end

section

variable {G : Type*} [Group G] [Finite G]

theorem pow_index_eq_one_of_isPerfect (hG : commutator G = ⊤) (P : Subgroup G)
    [IsMulCommutative P] {g : G} (hg : g ∈ Subgroup.center G) : g ^ P.index = 1 := by
  let _ : CommGroup P := IsMulCommutative.instCommGroup
  have hker : g ∈ (MonoidHom.transfer (MonoidHom.id P)).ker :=
    Group.Abelianization.commutator_le_ker _ (hG ▸ Subgroup.mem_top g)
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ g fun k g₀ _ => ?_] at hker
  · exact congrArg Subtype.val hker
  · rw [mul_assoc, ← Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hg k) g₀,
      inv_mul_cancel_left]

end

section

variable {G : Type*} {H : Type*} [Group G] [Group H] {f : G →* H}

theorem burnsideF46_relIndex_map_sup (hf : Function.Injective f) {A B : Subgroup H}
    (hA : A ≤ f.range) (hB : B ≤ f.range) (Q : Subgroup G) :
    (Q.map f ⊔ A).relIndex B = (Q ⊔ A.comap f).relIndex (B.comap f) := by
  conv_lhs => rw [← Subgroup.map_comap_eq_self hA, ← Subgroup.map_comap_eq_self hB]
  rw [← Subgroup.map_sup, Subgroup.relIndex_map_map_of_injective _ _ hf]

end

section

variable {G : Type} [Group G]

theorem relIndex_inf_eq_of_card_eq [Finite G] {E C : Subgroup G} {k : ℕ}
    (h : Nat.card E = k * Nat.card (E ⊓ C : Subgroup G)) : (E ⊓ C).relIndex E = k := by
  have h1 := Subgroup.relIndex_mul_card (E ⊓ C) E
  rw [inf_of_le_left (inf_le_left : E ⊓ C ≤ E)] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h)

theorem relIndex_le_two_of {C V : Subgroup G}
    (h : ∀ u ∈ V, ∀ v ∈ V, u ∉ C → v ∉ C → u⁻¹ * v ∈ C) : C.relIndex V ≤ 2 := by
  by_cases hV : V ≤ C
  · rw [Subgroup.relIndex_eq_one.mpr hV]
    omega
  · obtain ⟨a, haV, haC⟩ := Set.not_subset.mp hV
    have h2 : (C.subgroupOf V).index = 2 := by
      refine Subgroup.index_eq_two_iff.mpr ⟨⟨a, haV⟩, fun b => ?_⟩
      by_cases hbC : (b : G) ∈ C
      · refine Or.inr ⟨hbC, fun hba => haC ?_⟩
        have := C.mul_mem (C.inv_mem hbC) (show (b : G) * a ∈ C from hba)
        simpa using this
      · refine Or.inl ⟨?_, hbC⟩
        show (b : G) * a ∈ C
        have := h _ (V.inv_mem b.2) a haV (fun hc => hbC (by simpa using C.inv_mem hc)) haC
        simpa using this
    exact h2.le

theorem relIndex_map_dvd_of_le {H : Type*} [Group H] (f : G →* H) {A B : Subgroup G}
    (hAB : A ≤ B) : (A.map f).relIndex (B.map f) ∣ A.relIndex B := by
  have heq : (A.map f).subgroupOf (B.map f) = (A.subgroupOf B).map (f.subgroupMap B) := by
    ext y
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, hay⟩
      exact ⟨⟨a, hAB ha⟩, ha, Subtype.ext hay⟩
    · rintro ⟨b, hb, hby⟩
      exact ⟨b, hb, congrArg Subtype.val hby⟩
  rw [Subgroup.relIndex, heq]
  exact Subgroup.index_map_dvd _ (f.subgroupMap_surjective B)

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem card_eq_mul_index {B P : Subgroup G} (h : P ≤ B) :
    Nat.card B = Nat.card P * (P.subgroupOf B).index := by
  rw [← Subgroup.card_mul_index (P.subgroupOf B),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

omit [Finite G] in
theorem card_mul_relIndex' {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  rw [Subgroup.relIndex, ← (H.subgroupOf K).card_mul_index,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

omit [Finite G] in
theorem card_sup_eq {A B : Subgroup G} (h : A ≤ Subgroup.normalizer (B : Set G)) :
    Nat.card ↥(A ⊔ B) = B.relIndex A * Nat.card B := by
  have hrel : B.relIndex (A ⊔ B) = B.relIndex A := by
    have := Subgroup.normal_subgroupOf_of_le_normalizer h
    have := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B h).toEquiv.symm
  have h1 := Subgroup.relIndex_mul_card B (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_right, hrel] at h1
  exact h1.symm

omit [Finite G] in
theorem k32_le_normalizer_of_index_two {S T : Subgroup G} (hST : S ≤ T) (h : S.relIndex T = 2) :
    T ≤ Subgroup.normalizer (S : Set G) := by
  have hn : (S.subgroupOf T).Normal := Subgroup.normal_of_index_eq_two h
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hST).mp hn

theorem le_normalizer_of_relIndex_le_two {H D : Subgroup G} (hHD : H ≤ D)
    (h : H.relIndex D ≤ 2) : D ≤ Subgroup.normalizer (H : Set G) := by
  have h0 : H.relIndex D ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases (show H.relIndex D = 1 ∨ H.relIndex D = 2 by omega) with h1 | h2
  · have := Subgroup.relIndex_eq_one.1 h1
    rw [le_antisymm hHD this]
    exact Subgroup.le_normalizer
  · have hn : (H.subgroupOf D).Normal := Subgroup.normal_of_index_eq_two h2
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hHD).1 hn

theorem relIndex_centralizer_le_card {P Z : Subgroup G} {y : G}
    (h : ∀ u ∈ P, u * y * u⁻¹ * y⁻¹ ∈ Z) :
    (Subgroup.centralizer ({y} : Set G)).relIndex P ≤ Nat.card Z := by
  set K := (Subgroup.centralizer ({y} : Set G)).subgroupOf P with hK
  have key : ∀ a b : ↥P, a⁻¹ * b ∈ K ↔ (a : G) * y * (a : G)⁻¹ = b * y * (b : G)⁻¹ := by
    intro a b
    rw [hK, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    constructor
    · intro hab
      calc (a : G) * y * (a : G)⁻¹ = a * (y * ((a : G)⁻¹ * b)) * (b : G)⁻¹ := by group
        _ = a * ((a : G)⁻¹ * b * y) * (b : G)⁻¹ := by rw [hab]
        _ = b * y * (b : G)⁻¹ := by group
    · intro hab
      calc (a : G)⁻¹ * b * y = (a : G)⁻¹ * (b * y * (b : G)⁻¹) * b := by group
        _ = (a : G)⁻¹ * (a * y * (a : G)⁻¹) * b := by rw [hab]
        _ = y * ((a : G)⁻¹ * b) := by group
  let F : ↥P ⧸ K → ↥Z := Quotient.lift (fun u : ↥P => (⟨u * y * (u : G)⁻¹ * y⁻¹, h u u.2⟩ : ↥Z))
    (fun a b hab => by
      have hab' : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
      apply Subtype.ext
      simp only
      rw [(key a b).mp hab'])
  have hF : Function.Injective F := by
    intro p q hpq
    induction p using QuotientGroup.induction_on with
    | H a =>
      induction q using QuotientGroup.induction_on with
      | H b =>
        have h1 : (a : G) * y * (a : G)⁻¹ * y⁻¹ = b * y * (b : G)⁻¹ * y⁻¹ :=
          congrArg Subtype.val hpq
        have h2 : (a : G) * y * (a : G)⁻¹ = b * y * (b : G)⁻¹ := mul_right_cancel h1
        exact QuotientGroup.eq.mpr ((key a b).mpr h2)
  exact Nat.card_le_card_of_injective F hF

omit [Finite G] in
theorem relIndex_eq_two_of_lt {A B C : Subgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
    (h2 : A.relIndex C = 2) (hne : ¬ C ≤ B) : B.relIndex C = 2 := by
  have h1 := Subgroup.relIndex_mul_relIndex A B C hAB hBC
  have hdvd : B.relIndex C ∣ 2 := h2 ▸ Dvd.intro_left _ h1
  have hne1 : B.relIndex C ≠ 1 := fun h => hne (Subgroup.relIndex_eq_one.mp h)
  exact ((Nat.dvd_prime Nat.prime_two).1 hdvd).resolve_left hne1

theorem relIndex_eq_two_of_not_le {A B : Subgroup G} (h2 : A.relIndex B ≤ 2) (hne : ¬ B ≤ A) :
    A.relIndex B = 2 := by
  have h1 : A.relIndex B ≠ 1 := fun h => hne (Subgroup.relIndex_eq_one.mp h)
  have h0 : A.relIndex B ≠ 0 := Subgroup.index_ne_zero_of_finite
  omega

end

section

variable {H : Type} [Group H]

theorem conj_mul_inv_mem_of_relIndex_two {E D : Subgroup H} (hidx : D.relIndex E = 2)
    {g : H} (hgE : g ∈ Subgroup.normalizer (E : Set H)) (hgD : g ∈ Subgroup.normalizer (D : Set H))
    {x : H} (hx : x ∈ E) : g * x * g⁻¹ * x⁻¹ ∈ D := by
  have hidx' : (D.subgroupOf E).index = 2 := hidx
  have hgx : g * x * g⁻¹ ∈ E := (Subgroup.mem_normalizer_iff.mp hgE x).mp hx
  have key := (Subgroup.mul_mem_iff_of_index_two hidx' (a := ⟨g * x * g⁻¹, hgx⟩)
    (b := ⟨x⁻¹, E.inv_mem hx⟩)).mpr (by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact ((Subgroup.mem_normalizer_iff.mp hgD x).symm.trans inv_mem_iff.symm))
  exact key

end

section

variable {Q : Type} [Group Q] [Finite Q]

end

section

variable {V : Type} [CommGroup V] [Finite V]

theorem l3t_relIndex_ne_zero (H J : Subgroup V) : H.relIndex J ≠ 0 :=
  Subgroup.FiniteIndex.index_ne_zero (H := H.subgroupOf J)

end

section

variable {X : Type} [Group X]

end

section

variable {Y : Type} [Group Y]

theorem commutator_le_of_index_le_two [Finite Y] {Y₀ : Subgroup Y} (hidx : Y₀.index ≤ 2) :
    ⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆ ≤ Y₀ := by
  have hpos : Y₀.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases (by omega : Y₀.index = 1 ∨ Y₀.index = 2) with h1 | h2
  · rw [Subgroup.index_eq_one.mp h1]
    exact le_top
  · rw [Subgroup.commutator_le]
    intro a _ b _
    rw [commutatorElement_def, mul_assoc, ← mul_inv_rev,
      Subgroup.mul_mem_iff_of_index_two h2, Subgroup.inv_mem_iff,
      Subgroup.mul_mem_iff_of_index_two h2, Subgroup.mul_mem_iff_of_index_two h2]
    tauto

end

section

variable {Y : Type} [Group Y] [Finite Y]

set_option linter.unusedSectionVars false in
theorem relIndex_mul_card_of_le_sylowIndep {H K : Subgroup Y} (hHK : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  have h1 := Subgroup.relIndex_mul_card H K
  rwa [inf_of_le_left hHK] at h1

end

section

variable {Γ : Type*} [Group Γ]

theorem commutator_mem_of_relIndex_two {H K : Subgroup Γ} (h : H.relIndex K = 2) {a b : Γ}
    (ha : a ∈ K) (hb : b ∈ K) : a * b * a⁻¹ * b⁻¹ ∈ H := by
  have h2 : (H.subgroupOf K).index = 2 := h
  have key : (⟨a, ha⟩ : ↥K) * ⟨b, hb⟩ * (⟨a, ha⟩ : ↥K)⁻¹ * (⟨b, hb⟩ : ↥K)⁻¹ ∈
      H.subgroupOf K := by
    rw [Subgroup.mul_mem_iff_of_index_two h2, Subgroup.mul_mem_iff_of_index_two h2,
      Subgroup.mul_mem_iff_of_index_two h2, Subgroup.inv_mem_iff, Subgroup.inv_mem_iff]
    tauto
  simpa [Subgroup.mem_subgroupOf] using key

end

section

universe u

theorem abelian_index_le_two_of_le {S : Type} [Group S] {R P : Subgroup S} [Finite P]
    (hRP : R ≤ P) {A : Subgroup P} (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hi : A.index ≤ 2) :
    ∃ B : Subgroup R, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ B.index ≤ 2 := by
  refine ⟨A.comap (Subgroup.inclusion hRP), fun a ha b hb => ?_, ?_⟩
  · apply Subgroup.inclusion_injective hRP
    rw [map_mul, map_mul]
    exact hA _ ha _ hb
  · rw [Subgroup.index_comap]
    calc A.relIndex (Subgroup.inclusion hRP).range ≤ A.relIndex ⊤ :=
          Subgroup.relIndex_le_of_le_right le_top
            (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
      _ = A.index := Subgroup.relIndex_top_right A
      _ ≤ 2 := hi

theorem commutator_mem_of_index_le_two_U4qExt {X : Type*} [Group X] [Finite X]
    {H : Subgroup X} (h : H.index ≤ 2) (a b : X) : a * b * a⁻¹ * b⁻¹ ∈ H := by
  have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h1 | h2
  · rw [Subgroup.index_eq_one.mp h1]
    exact Subgroup.mem_top _
  · rw [Subgroup.mul_mem_iff_of_index_two h2, Subgroup.mul_mem_iff_of_index_two h2,
      Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff, inv_mem_iff]
    tauto

theorem conjugate_family_card
    {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) :
    Nat.card {T : Subgroup G // ∃ g : G,
      T = U.map (MulAut.conj g).toMonoidHom} =
      (Subgroup.normalizer (U : Set G)).index := by
  classical
  let : MulAction G (Subgroup G) :=
    { smul := fun g H => H.map (MulAut.conj g).toMonoidHom
      one_smul := by
        intro H
        change H.map (MulAut.conj (1 : G)).toMonoidHom = H
        apply Subgroup.ext
        intro x
        rw [show (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G by
          ext x; simp]
        simp
      mul_smul := by
        intro g h H
        change H.map (MulAut.conj (g * h)).toMonoidHom =
          (H.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
        rw [Subgroup.map_map]
        congr 1
        ext x
        simp [MulAut.conj_apply, mul_assoc] }
  have horbit :
      MulAction.orbit G U =
        {T : Subgroup G | ∃ g : G,
          T = U.map (MulAut.conj g).toMonoidHom} := by
    ext T
    constructor
    · intro hT
      rcases hT with ⟨g, rfl⟩
      exact ⟨g, by change U.map _ = _; rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, by change U.map _ = _; rfl⟩
  have hstab : MulAction.stabilizer G U =
      Subgroup.normalizer (U : Set G) := by
    ext g
    change g • U = U ↔ g ∈ Subgroup.normalizer (U : Set G)
    rw [eq_comm, SetLike.ext_iff,
      ← inv_mem_iff (G := G) (H := Subgroup.normalizer U),
      Subgroup.mem_normalizer_iff, inv_inv]
    exact forall_congr' fun h =>
      iff_congr Iff.rfl
        ⟨fun ⟨a, b, c⟩ => c ▸ by simpa [mul_assoc] using b,
          fun hh => ⟨(MulAut.conj g)⁻¹ h, hh,
            MulAut.apply_inv_self G (MulAut.conj g) h⟩⟩
  change Nat.card ↥{T : Subgroup G | ∃ g : G,
    T = U.map (MulAut.conj g).toMonoidHom} = _
  rw [← horbit, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer G U, hstab]

theorem gold_sup_zpowers_eq_top {A : Type*} [Group A] {H : Subgroup A}
    (hH : H.index = 3) {c : A} (hc : c ∉ H) : H ⊔ Subgroup.zpowers c = ⊤ := by
  have h1 := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ Subgroup.zpowers c)
  rw [hH] at h1
  rcases (Nat.dvd_prime Nat.prime_three).mp (Dvd.intro_left _ h1) with h | h
  · exact Subgroup.index_eq_one.mp h
  · rw [h] at h1
    have h2 : H.relIndex (H ⊔ Subgroup.zpowers c) = 1 := by omega
    exact absurd (Subgroup.relIndex_eq_one.mp h2
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))) hc

/-- If a normal subgroup `E` generates the whole group with a subgroup `C`,
then `C` has the same index as `E ∩ C` in `E`.  This is the cardinal part of
the second isomorphism theorem for the non-normal factor `C`. -/
lemma index_eq_index_of_normal_sup
    {G : Type u} [Group G] [Finite G]
    (E C : Subgroup G) (hE : E.Normal) (hEC : E ⊔ C = ⊤) :
    C.index = ((E ⊓ C).subgroupOf E).index := by
  classical
  let : E.Normal := hE
  let b : G ⧸ C := QuotientGroup.mk (1 : G)
  have horbit : MulAction.orbit E b = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro q
    refine Quotient.inductionOn q ?_
    intro g
    have hg : g ∈ E ⊔ C := by
      rw [hEC]
      trivial
    rcases ((@Subgroup.mem_sup_of_normal_left G _ E C hE g).mp hg) with ⟨e, he, c, hc, rfl⟩
    refine ⟨⟨e, he⟩, ?_⟩
    change (e : G) • (QuotientGroup.mk (1 : G) : G ⧸ C) =
      (QuotientGroup.mk (e * c : G) : G ⧸ C)
    have hsmul : (e : G) • (QuotientGroup.mk (1 : G) : G ⧸ C) =
        QuotientGroup.mk (e * 1 : G) := rfl
    rw [hsmul, mul_one]
    rw [QuotientGroup.eq]
    simpa using hc
  have hstab : MulAction.stabilizer E b = C.subgroupOf E := by
    ext e
    rw [MulAction.mem_stabilizer_iff]
    rw [Subgroup.mem_subgroupOf]
    change (e : E) • (QuotientGroup.mk (1 : G) : G ⧸ C) =
      (QuotientGroup.mk (1 : G) : G ⧸ C) ↔ (e : G) ∈ C
    have hsmul : (e : E) • (QuotientGroup.mk (1 : G) : G ⧸ C) =
        QuotientGroup.mk ((e : G) * 1 : G) := rfl
    rw [hsmul, mul_one]
    rw [QuotientGroup.eq]
    simp
  have hindex : (MulAction.stabilizer E b).index = C.index := by
    rw [MulAction.index_stabilizer]
    rw [horbit, Set.ncard_univ]
    rfl
  rw [← hindex]
  rw [hstab, ← Subgroup.inf_subgroupOf_right, inf_comm]

theorem index_lt_natCard {G : Type*} [Group G] [Finite G] {U : Subgroup G}
    (h : U ≠ ⊥) : U.index < Nat.card G := by
  have h1 := Subgroup.card_mul_index U
  have h2 : Nat.card U ≠ 1 := fun h' => h (Subgroup.card_eq_one.mp h')
  have h4 : 0 < Nat.card U := Nat.card_pos
  have h3 : 0 < U.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  nlinarith [show 2 ≤ Nat.card U by omega]

lemma inv_mul_mem_of_index_le_two {A : Type*} [Group A] [Finite A] {K : Subgroup A}
    (hidx : K.index ≤ 2) {x y : A} (hx : x ∉ K) (hy : y ∉ K) : x⁻¹ * y ∈ K := by
  have h2 : K.index = 2 := by
    have h0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := by
      intro h1
      have htop : K = ⊤ := Subgroup.index_eq_one.mp h1
      exact hx (by rw [htop]; exact Subgroup.mem_top x)
    omega
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff'.mp h2
  have hx' : a * x ∈ K := (xor_iff_iff_not.mp (ha x)).2 hx
  have hy' : a * y ∈ K := (xor_iff_iff_not.mp (ha y)).2 hy
  have hm : (a * x)⁻¹ * (a * y) ∈ K := K.mul_mem (K.inv_mem hx') hy'
  have he : (a * x)⁻¹ * (a * y) = x⁻¹ * y := by group
  rwa [he] at hm

theorem irr_three_le_index {Γ : Type} [Group Γ] [Finite Γ] {S : Subgroup Γ} {a b c : Γ}
    (hab : a⁻¹ * b ∉ S) (hac : a⁻¹ * c ∉ S) (hbc : b⁻¹ * c ∉ S) : 3 ≤ S.index := by
  let F : Fin 3 → Γ ⧸ S := ![(a : Γ ⧸ S), (b : Γ ⧸ S), (c : Γ ⧸ S)]
  have hF : Function.Injective F := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (QuotientGroup.eq.mp hij) hab
    · exact absurd (QuotientGroup.eq.mp hij) hac
    · exact absurd (QuotientGroup.eq.mp hij.symm) hab
    · rfl
    · exact absurd (QuotientGroup.eq.mp hij) hbc
    · exact absurd (QuotientGroup.eq.mp hij.symm) hac
    · exact absurd (QuotientGroup.eq.mp hij.symm) hbc
    · rfl
  have h := Nat.card_le_card_of_injective F hF
  simpa [Subgroup.index] using h

open scoped IsMulCommutative commutatorElement in
theorem lemma106_index_dvd_card_of_sup_eq_top_normal
    {Q : Type u} [Group Q] [Finite Q]
    {K U : Subgroup Q} [K.Normal]
    (hKU : K ⊔ U = ⊤) :
    U.index ∣ Nat.card K := by
  have hrel_eq :
      U.relIndex (U ⊔ K) = (U ⊓ K).relIndex K := by
    have hK_rel :
        K.relIndex (U ⊔ K) = (U ⊓ K).relIndex U := by
      calc
        K.relIndex (U ⊔ K) = K.relIndex U := by
          simp
        _ = (U ⊓ K).relIndex U := by
          symm
          simpa [inf_comm] using (Subgroup.inf_relIndex_left (H := U) (K := K))
    have hmul :
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
          (U ⊓ K).relIndex K * (U ⊓ K).relIndex U := by
      calc
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
            (U ⊓ K).relIndex (U ⊔ K) := by
          exact
            Subgroup.relIndex_mul_relIndex (H := U ⊓ K) (K := U) (L := U ⊔ K)
              inf_le_left le_sup_left
        _ = (U ⊓ K).relIndex K * K.relIndex (U ⊔ K) := by
          symm
          exact
            Subgroup.relIndex_mul_relIndex (H := U ⊓ K) (K := K) (L := U ⊔ K)
              inf_le_right le_sup_right
        _ = (U ⊓ K).relIndex K * (U ⊓ K).relIndex U := by
          rw [hK_rel]
    have hrel_pos : 0 < (U ⊓ K).relIndex U := by
      have hrel_ne_zero : (U ⊓ K).relIndex U ≠ 0 := by
        dsimp [Subgroup.relIndex]
        exact Subgroup.index_ne_zero_of_finite (H := (U ⊓ K).subgroupOf U)
      exact Nat.pos_of_ne_zero hrel_ne_zero
    have hmul' :
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
          (U ⊓ K).relIndex U * (U ⊓ K).relIndex K := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    exact Nat.eq_of_mul_eq_mul_left hrel_pos hmul'
  have hidx_eq : U.relIndex (U ⊔ K) = U.index := by
    rw [show U ⊔ K = ⊤ by simpa [sup_comm] using hKU]
    exact Subgroup.relIndex_top_right (H := U)
  have hrel_dvd_cardK : U.relIndex (U ⊔ K) ∣ Nat.card K := by
    rw [hrel_eq]
    exact Subgroup.relIndex_dvd_card (H := U ⊓ K) (K := K)
  simpa [hidx_eq] using hrel_dvd_cardK

theorem mem_of_pow_eq_one_of_coprime {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    {n : ℕ} (hn : Nat.Coprime n N.index) {g : G} (hg : g ^ n = 1) : g ∈ N := by
  have h1 : orderOf (g : G ⧸ N) ∣ n :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hg, QuotientGroup.mk_one])
  have h2 : orderOf (g : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
  have h3 := (Nat.Coprime.coprime_dvd_left h1 hn).eq_one_of_dvd h2
  rwa [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3

theorem natCard_range_eq_index {N α : Type*} [Group N] (K : Subgroup N) (f : N → α)
    (hf : ∀ n m : N, f n = f m ↔ n⁻¹ * m ∈ K) : Nat.card (Set.range f) = K.index := by
  let g : N ⧸ K → α := Quotient.lift f fun a b hab =>
    (hf a b).mpr (QuotientGroup.leftRel_apply.mp hab)
  have hg : Function.Injective g := by
    intro a b hab
    induction a using QuotientGroup.induction_on
    induction b using QuotientGroup.induction_on
    exact QuotientGroup.eq.mpr ((hf _ _).mp hab)
  have hrange : Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(n : N ⧸ K), rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using QuotientGroup.induction_on with
      | H n => exact ⟨n, rfl⟩
  rw [hrange, Nat.card_range_of_injective hg]
  rfl

/-- A normal subgroup of index four forces a normal subgroup of index two. -/
theorem normal_index_two_of_normal_index_four
    {Q : Type*} [Group Q] [Finite Q]
    (hN4 : ∃ N : Subgroup Q, N.Normal ∧ N.index = 4) :
    ∃ N : Subgroup Q, N.Normal ∧ N.index = 2 := by
  classical
  rcases hN4 with ⟨N4, hN4, hindex4⟩
  let : N4.Normal := hN4
  let : Fintype (Q ⧸ N4) := N4.fintypeQuotientOfFiniteIndex
  have hcardQ : Nat.card (Q ⧸ N4) = 4 := by
    rw [← N4.index_eq_card, hindex4]
  have h2dvd : 2 ∣ Fintype.card (Q ⧸ N4) := by
    rw [← Nat.card_eq_fintype_card, hcardQ]
    norm_num
  obtain ⟨x, hx2⟩ := exists_prime_orderOf_dvd_card (G := Q ⧸ N4) 2 h2dvd
  let H : Subgroup (Q ⧸ N4) := Subgroup.zpowers x
  have hHcard : Nat.card H = 2 := by
    rw [Nat.card_zpowers, hx2]
  have hHindex : H.index = 2 := by
    have hprod := H.index_mul_card
    rw [hHcard, hcardQ] at hprod
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
      (by simpa [mul_comm] using hprod)
  have hHnormal : H.Normal := Subgroup.normal_of_index_eq_two hHindex
  let N : Subgroup Q := H.comap (QuotientGroup.mk' N4)
  have hNnormal : N.Normal := hHnormal.comap (QuotientGroup.mk' N4)
  have hNindex : N.index = 2 := by
    rw [Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective N4)]
    exact hHindex
  exact ⟨N, hNnormal, hNindex⟩

theorem odd_index_conj_range_of_mulEquiv {K G : Type*} [Group K] [Group G] (e : K ≃* G)
    (hodd : Odd (MulAut.conj : G →* MulAut G).range.index) :
    Odd (MulAut.conj : K →* MulAut K).range.index := by
  let φ : MulAut K ≃* MulAut G := MulAut.congr e
  have hmap : (MulAut.conj : K →* MulAut K).range.map φ.toMonoidHom =
      (MulAut.conj : G →* MulAut G).range := by
    ext x
    constructor
    · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
      refine ⟨e k, ?_⟩
      ext g
      simp [φ, MulAut.congr_apply, MulAut.conj_apply]
    · rintro ⟨g, rfl⟩
      refine ⟨φ.symm (MulAut.conj g), ⟨e.symm g, ?_⟩, by simp⟩
      apply φ.injective
      ext g'
      simp [φ, MulAut.congr_apply, MulAut.conj_apply]
  rw [← Subgroup.index_map_of_bijective (f := φ.toMonoidHom) φ.bijective, hmap]
  exact hodd

theorem pow_index_center_eq_one {W : Type*} [Group W] [Finite W] (hperf : commutator W = ⊤)
    (z : W) : z ^ (Subgroup.center W).index = 1 := by
  have hker : commutator W ≤ (MonoidHom.transferCenterPow W).ker := by
    rw [commutator_def]
    refine Subgroup.commutator_le.mpr fun g₁ _ g₂ _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  have h1 : MonoidHom.transferCenterPow W z = 1 := by
    have : z ∈ (MonoidHom.transferCenterPow W).ker := hker (hperf ▸ Subgroup.mem_top z)
    exact this
  have h2 := congrArg Subtype.val h1
  simpa using h2

open Subgroup in
theorem pow_mem_iff_even {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) {ρ : G}
    (hρ : ρ ∉ H) (k : ℕ) : ρ ^ k ∈ H ↔ Even k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Subgroup.mul_mem_iff_of_index_two hH, ih, Nat.even_add_one]
    simp [hρ]

theorem relIndex_eq_relIndex_sup_of_normal {G : Type} [Group G] [Finite G] (S N : Subgroup G)
    [N.Normal] : S.relIndex N = S.relIndex (S ⊔ N) := by
  have h1 : N.relIndex (S ⊔ N) = N.relIndex S := Subgroup.relIndex_sup_right S N
  have h2 := Subgroup.relIndex_mul_card S N
  have h3 := Subgroup.relIndex_mul_card S (S ⊔ N)
  have h4 := Subgroup.relIndex_mul_card N (S ⊔ N)
  have h5 := Subgroup.relIndex_mul_card N S
  rw [inf_eq_left.mpr le_sup_left] at h3
  rw [inf_eq_left.mpr le_sup_right, h1] at h4
  rw [inf_comm N S] at h5
  have hs : 0 < Nat.card S := Nat.card_pos
  have hd : 0 < Nat.card ↥(S ⊓ N) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hs hd)
  calc S.relIndex N * (Nat.card S * Nat.card ↥(S ⊓ N))
      = Nat.card N * Nat.card S := by rw [← h2]; ring
    _ = (N.relIndex S * Nat.card ↥(S ⊓ N)) * Nat.card N := by rw [h5]; ring
    _ = (N.relIndex S * Nat.card N) * Nat.card ↥(S ⊓ N) := by ring
    _ = Nat.card ↥(S ⊔ N) * Nat.card ↥(S ⊓ N) := by rw [h4]
    _ = (S.relIndex (S ⊔ N) * Nat.card S) * Nat.card ↥(S ⊓ N) := by rw [h3]
    _ = S.relIndex (S ⊔ N) * (Nat.card S * Nat.card ↥(S ⊓ N)) := by ring

theorem relIndex_inf_centralizer_inf_normalizer_le_two {G : Type} [Group G]
    [Finite G] {M A : Subgroup G} (hA3 : Nat.card A = 3) :
    (M ⊓ Subgroup.centralizer (A : Set G)).relIndex
      (M ⊓ Subgroup.normalizer (A : Set G)) ≤ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C : Subgroup G := M ⊓ Subgroup.centralizer (A : Set G)
  let N : Subgroup G := M ⊓ Subgroup.normalizer (A : Set G)
  change C.relIndex N ≤ 2
  have hNM : N ≤ M := inf_le_left
  let ρ : ↥N →* MulAut ↥A := (Subgroup.normalizerMonoidHom A).comp
    (Subgroup.inclusion (inf_le_right : N ≤ Subgroup.normalizer (A : Set G)))
  have hker : ρ.ker = C.subgroupOf N := by
    rw [show ρ = (Subgroup.normalizerMonoidHom A).comp
        (Subgroup.inclusion (inf_le_right : N ≤ Subgroup.normalizer (A : Set G))) from rfl,
      ← MonoidHom.comap_ker, Subgroup.normalizerMonoidHom_ker,
      Subgroup.comap_inclusion_subgroupOf]
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, C]
    simp [hNM x.2]
  have hrel : C.relIndex N = Nat.card ρ.range := by
    rw [← Subgroup.index_ker ρ, hker]
    rfl
  have hAut : Nat.card (MulAut ↥A) = 2 := by
    have : IsCyclic ↥A := isCyclic_of_prime_card hA3
    rw [IsCyclic.card_mulAut, hA3, Nat.totient_prime Nat.prime_three]
  have hdvd : Nat.card ρ.range ∣ Nat.card (MulAut ↥A) :=
    Subgroup.card_subgroup_dvd_card ρ.range
  rw [hAut] at hdvd
  rw [hrel]
  exact Nat.le_of_dvd (by norm_num) hdvd

theorem relIndex_map_eq_index {E G' : Type*} [Group E] [Group G'] (φ : E →* G') (P : Subgroup E)
    (hker : φ.ker ≤ P) : (P.map φ).relIndex φ.range = P.index := by
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
    Subgroup.relIndex_top_right, sup_of_le_left hker]

theorem relIndex_zpowers_dvd {p : ℕ} {P : Type*} [Group P] (F : Subgroup P) [F.Normal]
    (c : P) (hc : c ^ p ∈ F) : F.relIndex (Subgroup.zpowers c) ∣ p := by
  let N : Subgroup (Subgroup.zpowers c) := F.subgroupOf (Subgroup.zpowers c)
  let g : Subgroup.zpowers c := ⟨c, Subgroup.mem_zpowers c⟩
  have hgen : ∀ y : Subgroup.zpowers c ⧸ N,
      y ∈ Subgroup.zpowers (QuotientGroup.mk g : Subgroup.zpowers c ⧸ N) := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow]
    exact congrArg QuotientGroup.mk (Subtype.ext (by simpa [g] using hk))
  have h1 : Nat.card (Subgroup.zpowers c ⧸ N) =
      orderOf (QuotientGroup.mk g : Subgroup.zpowers c ⧸ N) :=
    (orderOf_eq_card_of_forall_mem_zpowers hgen).symm
  have h2 : (QuotientGroup.mk g : Subgroup.zpowers c ⧸ N) ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hc
  change Nat.card (Subgroup.zpowers c ⧸ N) ∣ p
  rw [h1]
  exact orderOf_dvd_of_pow_eq_one h2

lemma s16c11_altcount_inf_stabilizer_eq {G : Type} [Group G] {V : Type} [CommGroup V]
    {ρ : G →* MulAut V} {T X : Subgroup G} {y : V}
    (hTX : T ≤ X) (h3 : T.relIndex X = 3) (hfix : ∀ t ∈ T, ρ t y = y)
    (hmov : ∃ g ∈ X, ρ g y ≠ y) :
    X ⊓ (MulAction.stabilizer (MulAut V) y).comap ρ = T := by
  set S : Subgroup G := X ⊓ (MulAction.stabilizer (MulAut V) y).comap ρ with hS
  have hTS : T ≤ S := fun t ht =>
    Subgroup.mem_inf.2 ⟨hTX ht, Subgroup.mem_comap.2 (by
      rw [MulAction.mem_stabilizer_iff]
      exact hfix t ht)⟩
  have hSX : S ≤ X := inf_le_left
  have hne : ¬ X ≤ S := by
    rintro h
    obtain ⟨g, hgX, hgy⟩ := hmov
    exact hgy (MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 (h hgX)).2)
  have hmul := Subgroup.relIndex_mul_relIndex T S X hTS hSX
  rw [h3] at hmul
  have h1 : S.relIndex X ≠ 1 := fun h => hne (Subgroup.relIndex_eq_one.1 h)
  have hd : S.relIndex X ∣ 3 := ⟨T.relIndex S, by rw [← hmul, mul_comm]⟩
  have h2 : S.relIndex X = 3 := ((Nat.dvd_prime Nat.prime_three).1 hd).resolve_left h1
  rw [h2] at hmul
  have h4 : T.relIndex S = 1 := by omega
  exact le_antisymm (Subgroup.relIndex_eq_one.1 h4) hTS

theorem supplement_index_dvd_normal_card {G : Type*} [Group G] [Finite G]
    (N V : Subgroup G) [N.Normal] (hNV : N ⊔ V = ⊤) : V.index ∣ Nat.card N := by
  let f := (QuotientGroup.mk' N).domRestrict V
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hx : x ∈ N ⊔ V := by rw [hNV]; trivial
    obtain ⟨n, hn, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    refine ⟨⟨v, hv⟩, ?_⟩
    have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    change QuotientGroup.mk' N v = QuotientGroup.mk' N (n * v)
    rw [map_mul, hn1, one_mul]
  have hker := Subgroup.card_ker_mul_card_of_surjective hf
  have hN := N.card_mul_index
  rw [Subgroup.index_eq_card] at hN
  have hcard : Nat.card f.ker * V.index * Nat.card (G ⧸ N) =
      Nat.card N * Nat.card (G ⧸ N) := by
    calc Nat.card f.ker * V.index * Nat.card (G ⧸ N)
        = (Nat.card f.ker * Nat.card (G ⧸ N)) * V.index := by ring
      _ = Nat.card V * V.index := by rw [hker]
      _ = Nat.card G := V.card_mul_index
      _ = Nat.card N * Nat.card (G ⧸ N) := hN.symm
  exact ⟨Nat.card f.ker, by
    rw [mul_comm]; exact (Nat.mul_right_cancel (Nat.card_pos (α := G ⧸ N)) hcard).symm⟩

theorem w1369_index_sup_zpowers_le_two {A : Type*} [Group A] [Finite A] {K : Subgroup A}
    {e : A} (he2 : e ^ 2 = 1) (hN : Subgroup.zpowers e ≤ Subgroup.normalizer (K : Set A)) :
    (K.subgroupOf (K ⊔ Subgroup.zpowers e)).index ≤ 2 := by
  classical
  have hNsub : (K.subgroupOf (K ⊔ Subgroup.zpowers e)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (sup_le Subgroup.le_normalizer hN)
  have htop : (K.subgroupOf (K ⊔ Subgroup.zpowers e)) ⊔
      (Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup (le_sup_left : K ≤ K ⊔ Subgroup.zpowers e)
      (le_sup_right : Subgroup.zpowers e ≤ K ⊔ Subgroup.zpowers e), Subgroup.subgroupOf_self]
  have hindex_eq : (K.subgroupOf (K ⊔ Subgroup.zpowers e)).index =
      (K.subgroupOf (K ⊔ Subgroup.zpowers e)).relIndex
        ((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e)) := by
    rw [← Subgroup.relIndex_top_right (H := K.subgroupOf (K ⊔ Subgroup.zpowers e))]
    rw [← htop, Subgroup.relIndex_sup_left]
  rw [hindex_eq]
  have hbound : (K.subgroupOf (K ⊔ Subgroup.zpowers e)).relIndex
      ((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e)) ≤
      Nat.card ↥((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e)) := by
    have h := Subgroup.relIndex_mul_card
      (K.subgroupOf (K ⊔ Subgroup.zpowers e))
      ((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e))
    have hpos : 0 < Nat.card ↥((K.subgroupOf (K ⊔ Subgroup.zpowers e)) ⊓
        ((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e))) := Nat.card_pos
    nlinarith [h, hpos]
  refine hbound.trans ?_
  have hcard_le : Nat.card ↥((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e)) ≤
      Nat.card ↥(Subgroup.zpowers e) := by
    refine Nat.card_le_card_of_injective
      (fun z : ↥((Subgroup.zpowers e).subgroupOf (K ⊔ Subgroup.zpowers e)) =>
        (⟨((z.1 : ↥(K ⊔ Subgroup.zpowers e)) : A), z.2⟩ : ↥(Subgroup.zpowers e))) ?_
    intro z w h
    have h' : (z.1 : A) = (w.1 : A) :=
      congrArg (fun t : ↥(Subgroup.zpowers e) => (t : A)) h
    exact Subtype.ext (Subtype.ext h')
  have hcard_e : Nat.card ↥(Subgroup.zpowers e) ≤ 2 := by
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_iff_pow_eq_one.mpr he2)
  exact hcard_le.trans hcard_e

theorem wrSect_sup_eq {G : Type*} [Group G] {A B P : Subgroup G} (hA : A ≤ P)
    (hB : B ≤ P) (hAi : A.relIndex P = 2) (hBi : B.relIndex P = 2) (hAB : A ≠ B) :
    A ⊔ B = P := by
  have hsup : A ⊔ B ≤ P := sup_le hA hB
  have h1 := Subgroup.relIndex_mul_relIndex A (A ⊔ B) P le_sup_left hsup
  rw [hAi] at h1
  have hd : (A ⊔ B).relIndex P ∣ 2 := Dvd.intro_left _ h1
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact le_antisymm hsup (Subgroup.relIndex_eq_one.mp h)
  · rw [h] at h1
    have h3 : A.relIndex (A ⊔ B) = 1 := by omega
    have hBA : B ≤ A := le_sup_right.trans (Subgroup.relIndex_eq_one.mp h3)
    exfalso
    have h4 := Subgroup.relIndex_mul_relIndex B A P hBA hA
    rw [hBi, hAi] at h4
    have h5 : B.relIndex A = 1 := by omega
    exact hAB (le_antisymm (Subgroup.relIndex_eq_one.mp h5) hBA)

section

open Equiv
variable {G : Type*} [Group G]

theorem relIndex_inf_eq_of_le_normalizer {K Q : Subgroup G}
    (hK : K ≤ Subgroup.normalizer (Q : Set G)) :
    (K ⊓ Q).relIndex K = Q.relIndex (K ⊔ Q) := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hK
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hK
  rw [Subgroup.inf_relIndex_left]
  exact Nat.card_congr
    (QuotientGroup.quotientInfEquivProdNormalizerQuotient K Q hK).toEquiv

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem index_subgroupOf_centralizer_eq_ncard (H : Subgroup G) (x : G) :
    ((centralizer ({x} : Set G)).subgroupOf H).index =
      {y : G | ∃ h ∈ H, h * x * h⁻¹ = y}.ncard := by
  rw [← MulAction.stabilizer_comap_conj_eq_centralizer_singleton, ← relIndex, relIndex_comap,
    relIndex, MulAction.stabilizer_subgroupOf, MulAction.index_stabilizer]
  congr 1
  ext y
  simp [MulAction.mem_orbit_iff, Subgroup.smul_def]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem ks_relIndex_eq {Y T N A : Subgroup G} (hTY : T ≤ Y) (hNA : N ≤ A)
    (hAY : A ≤ Y) (hYN : Y ≤ normalizer (N : Set G)) (hY : Y ≤ T ⊔ N) :
    A.relIndex T = A.relIndex Y := by
  have hNY : N ≤ Y := hNA.trans hAY
  have : (N.subgroupOf Y).Normal := (normal_subgroupOf_iff_le_normalizer hNY).2 hYN
  let π : ↥Y →* ↥Y ⧸ N.subgroupOf Y := QuotientGroup.mk' (N.subgroupOf Y)
  let ψ : ↥T →* ↥Y ⧸ N.subgroupOf Y := π.comp (inclusion hTY)
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hy : (y : G) ∈ T ⊔ N := hY y.2
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right T N (hTY.trans hYN)] at hy
    obtain ⟨t, ht, n, hn, hty⟩ := Set.mem_mul.1 hy
    refine ⟨⟨t, ht⟩, ?_⟩
    change ((⟨t, hTY ht⟩ : ↥Y) : ↥Y ⧸ N.subgroupOf Y) = y
    rw [QuotientGroup.eq, mem_subgroupOf]
    simpa [← hty] using hn
  have hker : π.ker ≤ A.subgroupOf Y := by
    rw [QuotientGroup.ker_mk']
    exact subgroupOf_mono Y hNA
  have h1 : ((A.subgroupOf Y).map π).index = (A.subgroupOf Y).index :=
    index_map_eq _ (QuotientGroup.mk'_surjective _) hker
  have h2 : (((A.subgroupOf Y).map π).comap ψ).index = ((A.subgroupOf Y).map π).index :=
    index_comap_of_surjective _ hψ
  have h3 : ((A.subgroupOf Y).map π).comap ψ = A.subgroupOf T := by
    change ((A.subgroupOf Y).map π).comap (π.comp (inclusion hTY)) = _
    rw [← comap_comap, comap_map_eq, sup_of_le_left hker]
    ext t
    simp [mem_subgroupOf]
  change (A.subgroupOf T).index = (A.subgroupOf Y).index
  rw [← h3, h2, h1]

omit [Finite G] in
theorem relIndex_inf_eq_of_sup_eq {B R S : Subgroup G} (hBS : B ≤ S) (hRS : R ≤ S)
    (hsup : B ⊔ R = S) (hRn : (R.subgroupOf S).Normal) :
    (B ⊓ R).relIndex B = R.relIndex S := by
  have : (R.subgroupOf S).Normal := hRn
  have hsup' : (B.subgroupOf S) ⊔ (R.subgroupOf S) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hBS hRS, hsup]
    exact Subgroup.subgroupOf_self S
  have h1 := Subgroup.relIndex_sup_right (H := B.subgroupOf S) (K := R.subgroupOf S)
  rw [hsup', Subgroup.relIndex_top_right] at h1
  have h2 : (R.subgroupOf S).relIndex (B.subgroupOf S) = R.relIndex B :=
    Subgroup.relIndex_subgroupOf hBS
  calc (B ⊓ R).relIndex B = R.relIndex B := Subgroup.inf_relIndex_left (H := B) (K := R)
    _ = (R.subgroupOf S).relIndex (B.subgroupOf S) := h2.symm
    _ = (R.subgroupOf S).index := h1.symm
    _ = R.relIndex S := rfl

omit [Finite G] in
lemma relIndex_inf_map_conj {P C : Subgroup G} {g : G} (hg : g ∈ P) :
    (P ⊓ C.map (MulAut.conj g).toMonoidHom).relIndex (C.map (MulAut.conj g).toMonoidHom) =
      (P ⊓ C).relIndex C := by
  have hP : P.map (MulAut.conj g).toMonoidHom = P :=
    mem_normalizer_iff_map_conj_eq.mp (le_normalizer hg)
  calc (P ⊓ C.map (MulAut.conj g).toMonoidHom).relIndex (C.map (MulAut.conj g).toMonoidHom)
      = (P.map (MulAut.conj g).toMonoidHom ⊓ C.map (MulAut.conj g).toMonoidHom).relIndex
          (C.map (MulAut.conj g).toMonoidHom) := by rw [hP]
    _ = ((P ⊓ C).map (MulAut.conj g).toMonoidHom).relIndex (C.map (MulAut.conj g).toMonoidHom) := by
        rw [map_inf_eq P C (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    _ = (P ⊓ C).relIndex C :=
        relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) _ _
          (MulAut.conj g).injective

end

section

open Subgroup
variable {W : Type} [CommGroup W]

theorem s16h_e3_CycTwo_orbit_mul_stab [Finite W] [Finite (MulAut W)]
    (K : Subgroup (MulAut W)) (w : W) :
    (MulAction.orbit ↥K w).ncard * Nat.card (MulAction.stabilizer ↥K w) = Nat.card ↥K := by
  rw [← MulAction.index_stabilizer, mul_comm]
  exact Subgroup.card_mul_index _

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem relIndex_centralizer_conj_eight {I : Subgroup X} (hI : I.Normal) (g x : X) :
    (centralizer ({g * x * g⁻¹} : Set X)).relIndex I =
      (centralizer ({x} : Set X)).relIndex I := by
  have hcomap : (centralizer ({g * x * g⁻¹} : Set X)).comap
      (MulAut.conj g).toMonoidHom = centralizer ({x} : Set X) := by
    ext y
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hy
      have h1 : g * (x * y) * g⁻¹ = g * (y * x) * g⁻¹ := by
        calc g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
          _ = g * y * g⁻¹ * (g * x * g⁻¹) := hy.symm
          _ = g * (y * x) * g⁻¹ := by group
      exact (mul_left_cancel (mul_right_cancel h1)).symm
    · intro hy
      calc g * y * g⁻¹ * (g * x * g⁻¹) = g * (y * x) * g⁻¹ := by group
        _ = g * (x * y) * g⁻¹ := by rw [hy]
        _ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
  rw [← hcomap, Subgroup.relIndex_comap]
  congr 1
  exact (Subgroup.normal_iff_map_conj_eq.mp hI g).symm

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem relIndex_eq_of_supplement {D H M : Subgroup G} (hDM : D ≤ M)
    (hsupp : ∀ x ∈ M, ∃ d ∈ D, ∃ c ∈ H, x = d * c) : H.relIndex D = H.relIndex M := by
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index, Subgroup.index]
  refine Nat.card_congr (Equiv.ofBijective (Subgroup.quotientSubgroupOfEmbeddingOfLE H hDM)
    ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE H hDM).injective, fun y => ?_⟩)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨d, hd, c, hc, hx⟩ := hsupp x x.2
  refine ⟨QuotientGroup.mk ⟨d, hd⟩, ?_⟩
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq]
  rw [Subgroup.mem_subgroupOf]
  have : ((Subgroup.inclusion hDM ⟨d, hd⟩)⁻¹ * x : M) = (c : G) := by
    simp [hx]
  rw [this]
  exact hc

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {C : Type*} [Group C]

theorem normal_index_le_two_of_mul_mem {C₀ : Subgroup C}
    (h : ∀ a b, a ∉ C₀ → b ∉ C₀ → a * b ∈ C₀) : C₀.Normal ∧ C₀.index ≤ 2 := by
  by_cases htop : C₀ = ⊤
  · subst htop
    exact ⟨inferInstance, by simp⟩
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ C₀ := by
      by_contra hcon
      push Not at hcon
      exact htop (eq_top_iff.mpr fun x _ => hcon x)
    have h2 : C₀.index = 2 := index_eq_two_iff.mpr ⟨a, fun b => by
      by_cases hb : b ∈ C₀
      · exact Or.inr ⟨hb, fun hba => ha (by simpa using C₀.mul_mem (C₀.inv_mem hb) hba)⟩
      · exact Or.inl ⟨by simpa using h b⁻¹⁻¹ a (by simpa using hb) ha, hb⟩⟩
    exact ⟨normal_of_index_eq_two h2, h2.le⟩

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem kpack_relIndex_inf_le_relIndex_sup (A B : Subgroup G) :
    (A ⊓ B).relIndex A ≤ B.relIndex (A ⊔ B) := by
  have hcard : (A ⊓ B).relIndex A = (B.subgroupOf A).index := by
    show ((A ⊓ B).subgroupOf A).index = (B.subgroupOf A).index
    rw [Subgroup.inf_subgroupOf_left]
  rw [hcard]
  exact Finite.card_le_of_embedding
    (Subgroup.quotientSubgroupOfEmbeddingOfLE (α := G) B (le_sup_left : A ≤ A ⊔ B))

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_le_of_index_two15129 {V₂ Z₂ Y : Subgroup G}
    (hidx : (Z₂.subgroupOf V₂).index = 2) (hYV : Y ≤ Subgroup.normalizer (V₂ : Set G))
    (hYZ : Y ≤ Subgroup.normalizer (Z₂ : Set G)) : ⁅V₂, Y⁆ ≤ Z₂ := by
  rw [Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨v, hv, y, hy, rfl⟩
  have hw : y * v * y⁻¹ ∈ V₂ := (Subgroup.mem_normalizer_iff.mp (hYV hy) v).mp hv
  have hiff : v ∈ Z₂ ↔ y * v * y⁻¹ ∈ Z₂ := Subgroup.mem_normalizer_iff.mp (hYZ hy) v
  have hab : (⟨v, hv⟩ : ↥V₂) * (⟨y * v * y⁻¹, hw⟩ : ↥V₂)⁻¹ ∈ Z₂.subgroupOf V₂ := by
    rw [Subgroup.mul_mem_iff_of_index_two hidx, inv_mem_iff]
    exact hiff
  have hab' : v * (y * v * y⁻¹)⁻¹ ∈ Z₂ := hab
  have hc : ⁅v, y⁆ = v * (y * v * y⁻¹)⁻¹ := by
    rw [commutatorElement_def]; group
  show ⁅v, y⁆ ∈ Z₂
  rw [hc]
  exact hab'

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] {N : Subgroup X} {E : Subgroup X} {Y : Type} [Group Y] {q : ↥N →* Y}

theorem lemma34_card_push (hqE : ∀ n : ↥N, q n = 1 ↔ (n : X) ∈ E) {R : Subgroup X}
    (hRN : R ≤ N) : Nat.card ((R.subgroupOf N).map q) = E.relIndex R := by
  let φ : ↥R →* Y := q.comp (Subgroup.inclusion hRN)
  have hrange : φ.range = (R.subgroupOf N).map q := by
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  have hker : φ.ker = E.subgroupOf R := by
    ext r
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact hqE (Subgroup.inclusion hRN r)
  rw [← hrange, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm, hker]
  rfl

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem index_subgroupOf_eq_two {B F : Subgroup G} (hFB : F ≤ B)
    (hF2 : Nat.card F * 2 = Nat.card B) : (F.subgroupOf B).index = 2 := by
  have h1 := Subgroup.card_mul_index (F.subgroupOf B)
  have h2 : Nat.card (F.subgroupOf B) = Nat.card F :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hFB).toEquiv
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans hF2.symm)

omit [Finite G] in
theorem s1_relIndex_inf_left_of_le {H K X : Subgroup G} (h : H ≤ K) :
    (K ⊓ X).relIndex H = X.relIndex H := by
  have e := Subgroup.relIndex_inf_mul_relIndex (H := X) (K := K) (L := H)
  rw [inf_eq_right.mpr h, Subgroup.relIndex_eq_one.mpr h, mul_one, inf_comm] at e
  exact e.symm

end

section

open scoped commutatorElement
variable {P : Type*} [Group P]

theorem mem_or_mul_inv_mem_of_index_two {H : Subgroup P} (hH : H.index = 2) {s : P} (hs : s ∉ H)
    (g : P) : g ∈ H ∨ g * s⁻¹ ∈ H := by
  by_cases hg : g ∈ H
  · exact Or.inl hg
  · right
    rw [Subgroup.mul_mem_iff_of_index_two hH]
    exact iff_of_false hg (fun h => hs (by simpa using H.inv_mem h))

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem s762C_le_sup_zpowers_of_relIndex_eq_two {L K : Subgroup G} (_hLK : L ≤ K)
    (h : L.relIndex K = 2) {a : G} (haK : a ∈ K) (haL : a ∉ L) :
    K ≤ L ⊔ Subgroup.zpowers a := by
  intro x hxK
  have hKindex : (L.subgroupOf K).index = 2 := h
  by_cases hxL : x ∈ L
  · exact Subgroup.mem_sup_left hxL
  · have hmul := Subgroup.mul_mem_iff_of_index_two (H := L.subgroupOf K) hKindex
      (a := (⟨x, hxK⟩ : K)) (b := (⟨a, haK⟩ : K))
    have hxa : x * a ∈ L := by
      have : (⟨x, hxK⟩ : K) * (⟨a, haK⟩ : K) ∈ L.subgroupOf K := by
        rw [hmul]
        exact ⟨fun hx' => absurd (Subgroup.mem_subgroupOf.mp hx') hxL,
          fun ha' => absurd (Subgroup.mem_subgroupOf.mp ha') haL⟩
      exact Subgroup.mem_subgroupOf.mp this
    have hmem : (x * a) * a⁻¹ ∈ L ⊔ Subgroup.zpowers a :=
      (L ⊔ Subgroup.zpowers a).mul_mem (Subgroup.mem_sup_left hxa)
        (Subgroup.mem_sup_right ((Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a)))
    rwa [show (x * a) * a⁻¹ = x by group] at hmem

end

section

variable {G : Type*} [Group G]

theorem relIndex_sup_of_le_normalizer_ctl {D T : Subgroup G}
    (hT : T ≤ Subgroup.normalizer (D : Set G)) : D.relIndex (T ⊔ D) = D.relIndex T := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hT
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hT
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient T D hT).toEquiv.symm

end

section

variable {G : Type*} [Group G] [Finite G]

theorem exists_relIndex_eq_two_pow' {K D : Subgroup G}
    (hDK : D ≤ Subgroup.normalizer (K : Set G)) (hD : ∀ d ∈ D, ∃ k : ℕ, d ^ (2 ^ k) ∈ K) :
    ∃ n : ℕ, K.relIndex D = 2 ^ n := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hDK
  have hp : IsPGroup 2 (D ⧸ K.subgroupOf D) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H d =>
      obtain ⟨k, hk⟩ := hD d d.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      simpa using hk
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  exact ⟨n, hn⟩

theorem relIndex_dvd_relIndex_of_le_normalizer {T R N : Subgroup G}
    (hTN : T ≤ N) (hRN : R ≤ N) (hNR : N ≤ (Subgroup.normalizer (R : Set G))) :
    T.relIndex R ∣ T.relIndex N := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer (hTN.trans hNR)
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer (hTN.trans hNR)
  have hsecond : R.relIndex T = R.relIndex (T ⊔ R) :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient T R
      (hTN.trans hNR)).toEquiv
  have e1 := Subgroup.relIndex_mul_relIndex (R ⊓ T) T N inf_le_right hTN
  have e2 := Subgroup.relIndex_mul_relIndex (R ⊓ T) R N inf_le_left hRN
  have e3 := Subgroup.relIndex_mul_relIndex R (T ⊔ R) N le_sup_right (sup_le hTN hRN)
  rw [Subgroup.inf_relIndex_right] at e1
  rw [Subgroup.inf_relIndex_left] at e2
  have hne : R.relIndex T ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine ⟨(T ⊔ R).relIndex N, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) ?_⟩
  rw [e1, ← e2, ← e3, hsecond]
  ring

end

section

variable {G : Type} [Group G]

theorem relIndex_inf_le_U4qExt [Finite G] {Q S L : Subgroup G} (hQS : Q ≤ S) :
    (Q ⊓ L).relIndex Q ≤ (S ⊓ L).relIndex S := by
  rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_left]
  exact Subgroup.relIndex_le_of_le_right hQS Subgroup.index_ne_zero_of_finite

end

section

variable {G : Type} [Group G] [Finite G]

theorem mem_or_mul_inv_mem_of_relIndex_le_two {Q Y : Subgroup G}
    (h : Q.relIndex Y ≤ 2) {v y : G} (hv : v ∈ Y) (hvQ : v ∉ Q) (hy : y ∈ Y) :
    y ∈ Q ∨ y * v⁻¹ ∈ Q := by
  have hpos : 0 < Q.relIndex Y :=
    Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card (H := Q) (K := Y)) Nat.card_pos
  have hdvd : Q.relIndex Y ∣ 2 := by
    rcases (show Q.relIndex Y = 1 ∨ Q.relIndex Y = 2 by omega) with h1 | h2
    · rw [h1]
      exact one_dvd _
    · rw [h2]
  obtain ⟨a, -, ha⟩ := Subgroup.relIndex_dvd_two_iff.mp hdvd
  have hva : v * a ∈ Q := (ha v hv).resolve_right hvQ
  rcases ha y hy with hya | hyQ
  · right
    have e : y * a * (v * a)⁻¹ = y * v⁻¹ := by group
    simpa only [e] using Q.mul_mem hya (Q.inv_mem hva)
  · exact Or.inl hyQ

end

section

variable {V : Type*} {G : Type*} [Group G] [MulAction G V]

end

section

variable {n : ℕ} {E : Subgroup (Equiv.Perm (Fin n))}

lemma ncard_orbit_le (x : Fin n) : (MulAction.orbit E x).ncard ≤ n := by
  calc (MulAction.orbit E x).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = n := by simp [Set.ncard_univ]

end

end

end CFSG

end

namespace CFSG.Quasithin.J4M2
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {N : Subgroup G} {M : Subgroup G}

public theorem normal_subgroupOf_of_card_eq_two_mul (hNM : N ≤ M)
    (hcard : Nat.card M = 2 * Nat.card N) : (N.subgroupOf M).Normal :=
  Subgroup.normal_of_index_eq_two (CGT.Stroth77.index_two_of_relIndex hNM hcard)

end CFSG.Quasithin.J4M2

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped Pointwise commutatorElement

public theorem card_conj_orbit {H P : Type*} [Group H] [Group P] (σ : H →* P) (F : P) :
    Nat.card (Set.range fun c : H => σ c * F * (σ c)⁻¹) =
      ((centralizer ({F} : Set P)).comap σ).index := by
  refine card_range_eq_index _ _ fun a b => ?_
  rw [mem_comap, mem_centralizer_singleton_iff, map_mul, map_inv]
  constructor
  · intro h
    calc (σ a)⁻¹ * σ b * F = (σ a)⁻¹ * (σ b * F * (σ b)⁻¹) * σ b := by group
      _ = (σ a)⁻¹ * (σ a * F * (σ a)⁻¹) * σ b := by rw [h]
      _ = F * ((σ a)⁻¹ * σ b) := by group
  · intro h
    calc σ a * F * (σ a)⁻¹ = σ a * (F * ((σ a)⁻¹ * σ b)) * (σ b)⁻¹ := by group
      _ = σ a * ((σ a)⁻¹ * σ b * F) * (σ b)⁻¹ := by rw [h]
      _ = σ b * F * (σ b)⁻¹ := by group

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.Quasithin
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.s14111_odd_relIndex {S D : Subgroup G} (hS : ¬ 2 ∣ S.index)
    (hSN : S ≤ Subgroup.normalizer (D : Set G)) : ¬ 2 ∣ (S ⊓ D).relIndex D := by
  have h1 : (S ⊓ D).relIndex S * S.relIndex (S ⊔ D) = (S ⊓ D).relIndex (S ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left le_sup_left
  have h2 : (S ⊓ D).relIndex D * D.relIndex (S ⊔ D) = (S ⊓ D).relIndex (S ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le_sup_right
  have h3 : D.relIndex (S ⊔ D) = (S ⊓ D).relIndex S :=
    (relIndex_sup_of_le_normalizer_ctl hSN).trans (Subgroup.inf_relIndex_left S D).symm
  have h4 : 0 < (S ⊓ D).relIndex S :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := ((S ⊓ D).subgroupOf S)))
  have h5 : (S ⊓ D).relIndex D = S.relIndex (S ⊔ D) := by
    refine Nat.eq_of_mul_eq_mul_left h4 ?_
    rw [h3] at h2
    rw [mul_comm ((S ⊓ D).relIndex S) ((S ⊓ D).relIndex D), h2, ← h1]
  rw [h5]
  exact fun h => hS (h.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left))

end CFSG.Quasithin

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7.A
open Subgroup
variable {G : Type*} [Group G]

public theorem conj_mem_of_relIndex_two {X H : Subgroup G} (hH : H.relIndex X = 2) {x h : G} (hx : x ∈ X)
    (hh : h ∈ H) (hHX : H ≤ X) : x * h * x⁻¹ ∈ H := by
  have h2 : (H.subgroupOf X).index = 2 := hH
  have hN : (H.subgroupOf X).Normal := Subgroup.normal_of_index_eq_two h2
  have h1 : (⟨h, hHX hh⟩ : ↥X) ∈ H.subgroupOf X := hh
  exact hN.conj_mem _ h1 ⟨x, hx⟩

end CFSG.GH74.GLS.Stage1.Thm3.Sec7.A
