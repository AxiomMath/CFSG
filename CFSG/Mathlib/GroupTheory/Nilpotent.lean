module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.CompletePartialOrder
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.RepresentationTheory.CharacterTable.Solvable
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Nilpotent`

Lemmas about notions from `Mathlib.GroupTheory.Nilpotent` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Subgroup in
theorem isSolvable_normalizer_of_sup {G : Type*} [Group G] [Finite G] {Q D : Subgroup G}
    (hQ : IsPGroup 2 Q) (hD : IsCyclic D) (hQD : Q ⊔ D = normalizer (Q : Set G)) :
    Group.IsSolvable (normalizer (Q : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set B := normalizer (Q : Set G) with hB
  have hQB : Q ≤ B := le_normalizer
  have hDB : D ≤ B := hQD ▸ le_sup_right
  set Q' : Subgroup B := Q.subgroupOf B with hQ'
  have : Q'.Normal := Subgroup.normal_in_normalizer
  set D' : Subgroup B := D.subgroupOf B with hD'
  have hD'c : IsCyclic D' :=
    isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hDB).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hDB).symm.surjective
  have htop : Q' ⊔ D' = ⊤ := by
    rw [hQ', hD', ← Subgroup.subgroupOf_sup hQB hDB, hQD, Subgroup.subgroupOf_self]
  have hmap : D'.map (QuotientGroup.mk' Q') = ⊤ := by
    have h1 : (Q' ⊔ D').map (QuotientGroup.mk' Q') = ⊤ := by
      rw [htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Q')]
    rwa [Subgroup.map_sup, (Subgroup.map_eq_bot_iff Q').2 (QuotientGroup.ker_mk' Q').ge,
      bot_sup_eq] at h1
  have hsurj : Function.Surjective ((QuotientGroup.mk' Q').comp D'.subtype) := by
    intro y
    obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 (hmap ▸ Subgroup.mem_top y)
    exact ⟨⟨d, hd⟩, rfl⟩
  have : IsCyclic (↥B ⧸ Q') := isCyclic_of_surjective _ hsurj
  have hsq : Group.IsSolvable (↥B ⧸ Q') :=
    Group.isSolvable_of_comm fun a b => (IsMulCommutative.is_comm (M := ↥B ⧸ Q')).comm a b
  have hsQ : Group.IsSolvable Q' := by
    have := (hQ.of_equiv (Subgroup.subgroupOfEquivOfLe hQB).symm).isNilpotent
    infer_instance
  exact Group.isSolvable_of_ker_le_range Q'.subtype (QuotientGroup.mk' Q')
    (le_of_eq (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]))

theorem isSubnormal_of_isNilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G) : H.IsSubnormal := by
  suffices h : ∀ n : ℕ, ∀ K : Subgroup G, K.index = n → K.IsSubnormal from h _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn
    by_cases hK : K = ⊤
    · rw [hK]; exact Subgroup.IsSubnormal.top
    · have hlt : K < ⊤ := lt_top_iff_ne_top.2 hK
      have hN : K < Subgroup.normalizer (K : Set G) :=
        Group.normalizerCondition_of_isNilpotent K hlt
      have hidx : (Subgroup.normalizer (K : Set G)).index < K.index :=
        Subgroup.index_strictAnti hN
      exact Subgroup.IsSubnormal.step K _ hN.le (ih _ (hn ▸ hidx) _ rfl) inferInstance

theorem nilpotent_of_commutator_le_center {group : Type*} [Group group]
    (commutator_central : commutator group ≤ Subgroup.center group) :
    Group.IsNilpotent group := by
  apply Subgroup.isNilpotent_of_ker_le_center (Group.Abelianization.of (G := group))
  rwa [Group.Abelianization.ker_of]

theorem not_isSolvable_of_simple {S : Type*} [Group S] [IsSimpleGroup S]
    (h : ¬ (Nat.card S).Prime) : ¬ Group.IsSolvable S := by
  intro hs
  have hc := (IsSimpleGroup.comm_iff_isSolvable (G := S)).2 hs
  exact h (@IsSimpleGroup.prime_card _ ⟨fun a b => hc a b⟩ _)

theorem s12_isSolvable_of_isPGroup_two {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) :
    Group.IsSolvable P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hP.isNilpotent
  infer_instance

theorem subgroupOf_nilpotent {Y : Type*} [Group Y] (N K : Subgroup Y) [Group.IsNilpotent ↥N] :
    Group.IsNilpotent ↥(N.subgroupOf K) := by
  let ι : ↥(N.subgroupOf K) →* ↥N :=
    { toFun := fun x => ⟨((x : ↥K) : Y), Subgroup.mem_subgroupOf.mp x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun x y h => by
    have h1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h1)
  exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hι).symm

section

open Subgroup
variable {G : Type*} [Group G]

theorem lt_inf_normalizer {P S : Subgroup G} [Group.IsNilpotent P] (hSP : S < P) :
    S < P ⊓ normalizer (S : Set G) := by
  have hlt : S.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    apply hSP.ne
    apply le_antisymm hSP.le
    intro x hx
    have : (⟨x, hx⟩ : P) ∈ S.subgroupOf P := h ▸ mem_top _
    exact this
  have h := Group.normalizerCondition_of_isNilpotent (S.subgroupOf P) hlt
  rw [← subgroupOf_normalizer_eq hSP.le] at h
  have h2 := (map_lt_map_iff_of_injective P.subtype_injective).mpr h
  rwa [subgroupOf_map_subtype, subgroupOf_map_subtype, inf_of_le_left hSP.le, inf_comm] at h2

end

section

open scoped IsMulCommutative Matrix commutatorElement
variable {G : Type} [Group G] [Finite G]

theorem isSolvable_of_isPGroup_two {X : Subgroup G} (hX : IsPGroup 2 ↥X) : Group.IsSolvable ↥X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hX.isNilpotent
  infer_instance

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem map_upperCentralSeries_zero (P : Subgroup G) :
    (Subgroup.upperCentralSeries P 0).map P.subtype = ⊥ := by
  rw [Subgroup.upperCentralSeries_zero, Subgroup.map_bot]

end

section

variable {G : Type*} [Group G] [Finite G]

theorem isSolvable_of_isPGroup {q : ℕ} (hq : q.Prime) {X : Subgroup G}
    (hX : IsPGroup q X) : Group.IsSolvable X := by
  have : Fact q.Prime := ⟨hq⟩
  have := hX.isNilpotent
  infer_instance

end

section

universe groupUniverse u

open Equiv Equiv.Perm in
theorem cycleType_viaEmbeddingHom {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (ι : α ↪ β) (σ : Perm α) :
    (Equiv.Perm.viaEmbeddingHom ι σ).cycleType = σ.cycleType := by
  show (Equiv.Perm.viaEmbedding σ ι).cycleType = σ.cycleType
  unfold Equiv.Perm.viaEmbedding
  classical
  convert Equiv.Perm.cycleType_extendDomain (Equiv.ofInjective ι.1 ι.2) (g := σ) using 3

open scoped commutatorElement in
open Subgroup in
theorem eq_bot_of_commutator_top_eq {H : Type*} [Group H] [Group.IsNilpotent H] {N : Subgroup H}
    (h : ⁅N, ⊤⁆ = N) : N = ⊥ := by
  have key : ∀ k, N ≤ (⊤ : Subgroup H).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      calc N = ⁅N, ⊤⁆ := h.symm
        _ ≤ ⁅(⊤ : Subgroup H).lowerCentralSeries k, ⊤⁆ := commutator_mono ih le_rfl
  obtain ⟨n, hn⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := H)).1 inferInstance
  exact eq_bot_iff.2 (hn ▸ key n)

theorem isNilpotent_of_central_two_quot {Ω : Type*} [Group Ω] [Finite Ω]
    {N A : Subgroup Ω} (hc : ∀ a ∈ A, ∀ n ∈ N, a * n = n * a)
    (h2 : ∀ n ∈ N, ∃ e : ℕ, n ^ 2 ^ e ∈ A) : Group.IsNilpotent ↥N := by
  have hAn : (A.subgroupOf N).Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    have h1 := hc a ha g g.2
    have e : (g : Ω) * a * (g : Ω)⁻¹ = a := by
      rw [← h1, mul_assoc, mul_inv_cancel, mul_one]
    show (g : Ω) * a * (g : Ω)⁻¹ ∈ A
    rw [e]
    exact ha
  have hcen : (QuotientGroup.mk' (A.subgroupOf N)).ker ≤ Subgroup.center ↥N := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro g
    rw [Subgroup.mem_subgroupOf] at ha
    exact Subtype.ext (hc a ha g g.2).symm
  have hP : IsPGroup 2 (↥N ⧸ A.subgroupOf N) := by
    intro q
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨e, he⟩ := h2 n n.2
    refine ⟨e, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    simpa using he
  have : Group.IsNilpotent (↥N ⧸ A.subgroupOf N) := hP.isNilpotent
  exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' (A.subgroupOf N)) hcen

theorem isNilpotent_of_isMulCommutative (A : Type*) [Group A] [IsMulCommutative A] :
    Group.IsNilpotent A := by
  have h : Std.Commutative (α := A) (· * ·) := IsMulCommutative.is_comm
  let _ : CommGroup A := { mul_comm := h.comm }
  infer_instance

theorem isSolvable_sup_of_cyclic {G : Type*} [Group G] [Finite G] {Q D : Subgroup G}
    (hQ : IsPGroup 2 Q) (hD : IsCyclic D) (hsup : Q ⊔ D = Subgroup.normalizer (Q : Set G)) :
    Group.IsSolvable ↥(Q ⊔ D) := by
  set M : Subgroup G := Q ⊔ D with hM
  have hQM : Q ≤ M := le_sup_left
  have hDM : D ≤ M := le_sup_right
  have hnorm : (Q.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hQM).2 hsup.le
  have hQp : IsPGroup 2 (Q.subgroupOf M) := hQ.comap_of_injective M.subtype M.subtype_injective
  have : Group.IsSolvable ↥(Q.subgroupOf M) := by
    have := hQp.isNilpotent
    infer_instance
  have hcyc : IsCyclic (↥M ⧸ Q.subgroupOf M) := by
    let f : D →* ↥M ⧸ Q.subgroupOf M :=
      (QuotientGroup.mk' (Q.subgroupOf M)).comp (Subgroup.inclusion hDM)
    have hf : Function.Surjective f := by
      have htop : Q.subgroupOf M ⊔ D.subgroupOf M = ⊤ := by
        rw [← Subgroup.subgroupOf_sup hQM hDM, ← hM, Subgroup.subgroupOf_self]
      intro x
      obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
      have hm : m ∈ Q.subgroupOf M ⊔ D.subgroupOf M := by rw [htop]; exact Subgroup.mem_top m
      obtain ⟨y, hy, d, hd, hyd⟩ := Subgroup.mem_sup_of_normal_left.1 hm
      refine ⟨⟨(d : G), hd⟩, ?_⟩
      rw [← hyd]
      change QuotientGroup.mk (Subgroup.inclusion hDM ⟨(d : G), hd⟩) = QuotientGroup.mk (y * d)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).2 hy, one_mul]
      rfl
    exact isCyclic_of_surjective f hf
  have : Group.IsSolvable (↥M ⧸ Q.subgroupOf M) := inferInstance
  exact Group.isSolvable_of_ker_le_range (Q.subgroupOf M).subtype
    (QuotientGroup.mk' (Q.subgroupOf M)) (by simp)

open Equiv in
theorem sign_viaEmbeddingHom {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ι : α ↪ β) (e : Perm α) :
    Perm.sign (Perm.viaEmbeddingHom ι e) = Perm.sign e :=
  @Perm.sign_extendDomain α _ β _ _ _ e (fun b => b ∈ Set.range ι)
    (fun _ => Classical.propDecidable _) (Equiv.ofInjective ι.1 ι.2)

section

open scoped Pointwise commutatorElement
open Subgroup
variable {X : Type*} [Group X]

theorem mem_secondCenter_iff {K : Subgroup X} {x : X} :
    x ∈ (Subgroup.upperCentralSeries K 2).map K.subtype ↔
      x ∈ K ∧ ∀ y ∈ K, ∀ k ∈ K, k * ⁅x, y⁆ = ⁅x, y⁆ * k := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.2, fun y hy k hk => ?_⟩
    have h1 := Subgroup.mem_upperCentralSeries_succ_iff.1 hu ⟨y, hy⟩
    rw [Subgroup.upperCentralSeries_one] at h1
    exact congrArg Subtype.val (mem_center_iff.1 h1 ⟨k, hk⟩)
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_upperCentralSeries_succ_iff.2 fun y => ?_, rfl⟩
    rw [Subgroup.upperCentralSeries_one]
    exact mem_center_iff.2 fun k => Subtype.ext (hc y y.2 k k.2)

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem isSolvable_of_two_five [Finite Γ]
    (hΓ : ∀ r : ℕ, r.Prime → r ∣ Nat.card Γ → r = 2 ∨ r = 5) :
    Group.IsSolvable Γ := by
  have hne : Nat.card Γ ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩
  have hdvd : Nat.card Γ ∣ 10 ^ Nat.card Γ := by
    rw [Nat.dvd_pow_self_iff hne (by norm_num : (10 : ℕ) ≠ 0)]
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ Nat.card Γ := Nat.dvd_of_mem_primeFactors hp
    have hp10 : (10 : ℕ) ≠ 0 := by norm_num
    rcases hΓ p hp' hpdvd with rfl | rfl
    · exact Nat.Prime.mem_primeFactors Nat.prime_two (by norm_num) hp10
    · exact Nat.Prime.mem_primeFactors Nat.prime_five (by norm_num) hp10
  have hdvd' : Nat.card Γ ∣ 2 ^ Nat.card Γ * 5 ^ Nat.card Γ := by
    refine hdvd.trans ?_
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  exact TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_five hdvd'

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G] [Finite G]

end

section

variable {GroupType : Type groupUniverse} [Group GroupType]

end

end

end CFSG

end

namespace CFSG.GroupTheory
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_normalized {P N : Subgroup G}
    (hNn : ∀ s ∈ P, ∀ n ∈ N, s * n * s⁻¹ ∈ N) :
    ∀ s ∈ P, ∀ n ∈ ⁅N, P⁆, s * n * s⁻¹ ∈ ⁅N, P⁆ := by
  intro s hs n hn
  have : ∀ m ∈ ⁅N, P⁆, s * m * s⁻¹ ∈ ⁅N, P⁆ := by
    intro m hm
    refine Subgroup.closure_induction (p := fun m _ => s * m * s⁻¹ ∈ ⁅N, P⁆) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, ha, c, hc, rfl⟩
      have : s * ⁅a, c⁆ * s⁻¹ = ⁅s * a * s⁻¹, s * c * s⁻¹⁆ := by
        simp only [commutatorElement_def]
        group
      rw [this]
      exact Subgroup.commutator_mem_commutator (hNn s hs a ha) (P.mul_mem (P.mul_mem hs hc)
        (P.inv_mem hs))
    · simp
    · intro x y _ _ hx hy
      have : s * (x * y) * s⁻¹ = (s * x * s⁻¹) * (s * y * s⁻¹) := by group
      rw [this]
      exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      have : s * x⁻¹ * s⁻¹ = (s * x * s⁻¹)⁻¹ := by group
      rw [this]
      exact Subgroup.inv_mem _ hx
  exact this n hn

end CFSG.GroupTheory
