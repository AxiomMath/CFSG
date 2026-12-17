module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.IntegralDomain
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Subtype.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.IndexNormal

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.IsPerfect`

Lemmas about notions from `Mathlib.GroupTheory.IsPerfect` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem aut_eq_one_of_central {S : Type*} [Group S] [Group.IsPerfect S] (β : MulAut S)
    (h : ∀ x, β x * x⁻¹ ∈ Subgroup.center S) : β = 1 := by
  let f : S →* Subgroup.center S :=
    { toFun := fun x => ⟨β x * x⁻¹, h x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        have hc := Subgroup.mem_center_iff.mp (h y) x⁻¹
        simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
        calc β x * β y * (y⁻¹ * x⁻¹) = β x * ((β y * y⁻¹) * x⁻¹) := by group
          _ = β x * (x⁻¹ * (β y * y⁻¹)) := by rw [hc]
          _ = β x * x⁻¹ * (β y * y⁻¹) := by group }
  have hker : commutator S ≤ f.ker := Group.Abelianization.commutator_le_ker f
  ext x
  have hx : f x = 1 := (MonoidHom.mem_ker).mp (hker Group.IsPerfect.mem_commutator)
  have h1 : β x * x⁻¹ = 1 := congrArg Subtype.val hx
  rw [MulAut.one_apply]
  exact mul_inv_eq_one.mp h1

theorem bad1517_aux_nonabelian_of_perfect {G : Type} [Group G] [Nontrivial G]
    (h : Group.IsPerfect G) : ∃ a b : G, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  exact Group.IsPerfect.not_isSolvable (G := G) (Group.isSolvable_of_comm hcon)

theorem center_eq_bot_of_isSimpleGroup_of_isPerfect {W : Type*} [Group W] [IsSimpleGroup W] [Group.IsPerfect W] :
    Subgroup.center W = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center W) with h | h
  · exact h
  · exfalso
    have hc : IsMulCommutative W := ⟨⟨fun a b => by
      have ha : a ∈ Subgroup.center W := h ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm⟩⟩
    exact Group.IsPerfect.not_isMulCommutative W hc

theorem center_eq_bot_of_perfect_simple {K : Type*} [Group K] [Group.IsPerfect K] (hs : IsSimpleGroup K) :
    Subgroup.center K = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center K) with h | h
  · exact h
  · exfalso
    have := hs.toNontrivial
    have hc : IsMulCommutative K := by
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ Subgroup.center K := by rw [h]; trivial
      exact (Subgroup.mem_center_iff.1 ha b).symm
    exact Group.IsPerfect.not_isMulCommutative (G := K) hc

theorem center_eq_bot_of_simple_perfect {T : Type*} [Group T] [IsSimpleGroup T]
    (hperf : Group.IsPerfect T) : Subgroup.center T = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
  · exact h
  · exfalso
    have hcomm : IsMulCommutative T :=
      ⟨⟨fun a b => Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a⟩⟩
    exact Group.IsPerfect.not_isMulCommutative T hcomm

theorem center_quotient_center_eq_bot_of_isPerfect {D : Type*} [Group D]
    (h : Group.IsPerfect (D ⧸ Subgroup.center D)) :
    Subgroup.center (D ⧸ Subgroup.center D) = ⊥ := by
  have hsup : commutator D ⊔ Subgroup.center D = ⊤ := by
    have h1 : (commutator D).map (QuotientGroup.mk' (Subgroup.center D)) = ⊤ := by
      rw [commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _), ← commutator_def]
      exact h.commutator_eq_top
    have h2 := congrArg (Subgroup.comap (QuotientGroup.mk' (Subgroup.center D))) h1
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h2
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center D) q
  have hc : ∀ y : D, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center D := by
    intro y
    have h1 := Subgroup.mem_center_iff.mp hq (QuotientGroup.mk' (Subgroup.center D) y)
    rw [← QuotientGroup.ker_mk' (Subgroup.center D), MonoidHom.mem_ker]
    simp only [map_mul, map_inv, ← h1, mul_inv_cancel_right, mul_inv_cancel]
  let f : D →* Subgroup.center D :=
    { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hc y⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        have hb := Subgroup.mem_center_iff.mp (hc b) a
        simp only [Subgroup.coe_mul]
        calc x * (a * b) * x⁻¹ * (a * b)⁻¹
            = x * a * x⁻¹ * a⁻¹ * (a * (x * b * x⁻¹ * b⁻¹) * a⁻¹) := by group
          _ = x * a * x⁻¹ * a⁻¹ * (x * b * x⁻¹ * b⁻¹) := by
            rw [hb, mul_inv_cancel_right] }
  have hker : commutator D ⊔ Subgroup.center D ≤ f.ker := by
    refine sup_le (Group.Abelianization.commutator_le_ker f) fun z hz => ?_
    rw [MonoidHom.mem_ker]
    ext
    change x * z * x⁻¹ * z⁻¹ = 1
    rw [Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right, mul_inv_cancel]
  have hx : x ∈ Subgroup.center D := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : f y = 1 := hker (hsup ▸ Subgroup.mem_top y)
    have hy' : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val hy
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hy'
    exact hy'.symm
  rw [Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff x).mpr hx

open Subgroup in
theorem center_quotient_eq_map_center {G : Type*} [Group G] [Group.IsPerfect G]
    (A : Subgroup G) [A.Normal] (hA : A ≤ center G) :
    center (G ⧸ A) = (center G).map (QuotientGroup.mk' A) := by
  refine le_antisymm (fun y hy => ?_) (map_center_le_center (QuotientGroup.mk'_surjective A))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
  let π : G ⧸ A →* G ⧸ center G :=
    QuotientGroup.map A (center G) (MonoidHom.id G) fun a ha => hA ha
  have hπ : Function.Surjective π := fun z => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (center G) z
    exact ⟨QuotientGroup.mk' A w, rfl⟩
  have h1 : π (QuotientGroup.mk' A x) ∈ center (G ⧸ center G) := by
    rw [mem_center_iff]
    intro z
    obtain ⟨w, rfl⟩ := hπ z
    rw [← map_mul, ← map_mul, (mem_center_iff.1 hy) w]
  rw [Group.IsPerfect.center_quotient_center_eq_bot G, mem_bot] at h1
  have h2 : QuotientGroup.mk' (center G) x = 1 := h1
  exact ⟨x, (QuotientGroup.eq_one_iff x).1 h2, rfl⟩

theorem central_lift_derived_sup_kernel
    {G Image : Type*} [Group G] [Group Image] [Group.IsPerfect Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism) :
    commutator G ⊔ homomorphism.ker = ⊤ := by
  have hmap : Subgroup.map homomorphism (commutator G) = ⊤ := by
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective homomorphism hsurjective,
      ← commutator_def, Group.IsPerfect.commutator_eq_top]
  have hcomap := Subgroup.comap_map_eq homomorphism (commutator G)
  rw [hmap, Subgroup.comap_top] at hcomap
  exact hcomap.symm

theorem closure_odd_eq_top {P : Type*} [Group P] [Finite P] [Group.IsPerfect P] :
    Subgroup.closure {x : P | Odd (orderOf x)} = ⊤ := by
  set K := Subgroup.closure {x : P | Odd (orderOf x)} with hK
  have hKn : K.Normal := by
    constructor
    intro x hx g
    have hle : K.map (MulAut.conj g).toMonoidHom ≤ K := by
      rw [hK, MonoidHom.map_closure]
      apply Subgroup.closure_mono
      rintro _ ⟨y, hy, rfl⟩
      change Odd (orderOf ((MulAut.conj g) y))
      rw [MulEquiv.orderOf_eq]
      exact hy
    exact hle ⟨x, hx, rfl⟩
  have h2 : IsPGroup 2 (P ⧸ K) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, m, hm, hord⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
    refine ⟨a, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    apply Subgroup.subset_closure
    change Odd (orderOf (x ^ 2 ^ a))
    rw [orderOf_pow' x (by positivity), hord, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left _ (by positivity)]
    exact hm
  by_contra hne
  have : Nontrivial (P ⧸ K) := QuotientGroup.nontrivial_iff.mpr hne
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (P ⧸ K) := h2.isNilpotent
  exact Group.IsPerfect.not_isSolvable (P ⧸ K) inferInstance

open scoped commutatorElement Polynomial in
set_option linter.unusedSectionVars false in
theorem comm_central_mem_center {C : Type*} [Group C] (hC : Group.IsPerfect C)
    {c : C} (hc : ∀ x : C, ⁅c, x⁆ ∈ Subgroup.center C) : c ∈ Subgroup.center C := by
  let φ : C →* Subgroup.center C :=
    { toFun := fun x => ⟨⁅c, x⁆, hc x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        have hz : ⁅c, y⁆ ∈ Subgroup.center C := hc y
        have h1 : ⁅c, x * y⁆ = ⁅c, x⁆ * (x * ⁅c, y⁆ * x⁻¹) := by
          simp only [commutatorElement_def]; group
        have h2 : x * ⁅c, y⁆ * x⁻¹ = ⁅c, y⁆ := by
          have := (Subgroup.mem_center_iff.1 hz x)
          rw [this]; group
        simp only [Subgroup.coe_mul]
        rw [h1, h2] }
  have hker : commutator C ≤ φ.ker := by
    rw [commutator_def C, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker]
    have h1 : φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := map_commutatorElement φ a b
    rw [h1]
    exact commutatorElement_eq_one_iff_mul_comm.2
      (Subtype.ext (Subgroup.mem_center_iff.1 (φ b).2 (φ a : C)))
  have htop : commutator C = ⊤ := Group.isPerfect_def.1 hC
  rw [htop] at hker
  rw [Subgroup.mem_center_iff]
  intro x
  have h3 : φ x = 1 := hker (Subgroup.mem_top x)
  have h4 : ⁅c, x⁆ = 1 := congrArg Subtype.val h3
  rw [commutatorElement_eq_one_iff_mul_comm] at h4
  exact h4.symm

theorem comm_eq_self_of_isPerfect {M : Type*} [Group M] (J : Subgroup M) (h : Group.IsPerfect ↥J) :
    ⁅J, J⁆ = J :=
  Subgroup.isPerfect_iff.mp h

theorem commutator_eq_ker_of_perfect {G A : Type*} [Group G] [CommGroup A] (D : G →* A)
    (hq : Group.IsPerfect ↥D.ker) : commutator G = D.ker := by
  have hle : commutator G ≤ D.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  have hge : D.ker ≤ commutator G := by
    have h1 := Subgroup.isPerfect_iff.mp hq
    calc D.ker = ⁅D.ker, D.ker⁆ := h1.symm
      _ ≤ ⁅(⊤ : Subgroup G), ⊤⁆ := Subgroup.commutator_mono le_top le_top
      _ = commutator G := (_root_.commutator_def G).symm
  exact le_antisymm hle hge

theorem commutator_range_eq_of_perfect {X H : Type*} [Group X] [Group H] (hX : Group.IsPerfect X)
    (φ : X →* H) : ⁅φ.range, φ.range⁆ = φ.range := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hX.commutator_eq_top]

theorem derivedSeries_eq_top_of_isPerfect {G : Type*} [Group G] [Group.IsPerfect G] (k : ℕ) :
    Subgroup.derivedSeries G k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Subgroup.derivedSeries_succ, ih, ← _root_.commutator_def, Group.IsPerfect.commutator_eq_top]

theorem eq_of_forall_inv_mul_mem_center {S : Type*} [Group S] [Group.IsPerfect S]
    {σ₁ σ₂ : MulAut S} (h : ∀ g : S, (σ₁ g)⁻¹ * σ₂ g ∈ Subgroup.center S) : σ₁ = σ₂ := by
  let δ : S →* Subgroup.center S :=
    { toFun := fun g => ⟨(σ₁ g)⁻¹ * σ₂ g, h g⟩
      map_one' := by ext; simp
      map_mul' := fun g g' => by
        ext
        have hc := Subgroup.mem_center_iff.mp (h g) (σ₁ g')⁻¹
        change (σ₁ (g * g'))⁻¹ * σ₂ (g * g') = ((σ₁ g)⁻¹ * σ₂ g) * ((σ₁ g')⁻¹ * σ₂ g')
        calc (σ₁ (g * g'))⁻¹ * σ₂ (g * g')
            = (σ₁ g')⁻¹ * ((σ₁ g)⁻¹ * σ₂ g) * σ₂ g' := by rw [map_mul, map_mul]; group
          _ = ((σ₁ g)⁻¹ * σ₂ g) * (σ₁ g')⁻¹ * σ₂ g' := by rw [hc]
          _ = ((σ₁ g)⁻¹ * σ₂ g) * ((σ₁ g')⁻¹ * σ₂ g') := by group }
  ext g
  have h1 : δ g = 1 := Group.Abelianization.commutator_le_ker δ Group.IsPerfect.mem_commutator
  have h2 : (σ₁ g)⁻¹ * σ₂ g = 1 := congrArg Subtype.val h1
  exact inv_mul_eq_one.mp h2

open scoped commutatorElement in
theorem eq_of_inv_mul_mem_center {H G : Type*} [Group H] [Group G] [Group.IsPerfect H]
    (f₁ f₂ : H →* G) (hc : ∀ g, (f₁ g)⁻¹ * f₂ g ∈ Subgroup.center G) : f₁ = f₂ := by
  let δ : H →* G := MonoidHom.mk' (fun g => (f₁ g)⁻¹ * f₂ g) (fun a b => by
    have h := Subgroup.mem_center_iff.mp (hc a) (f₁ b)⁻¹
    simp only [map_mul, mul_inv_rev]
    calc (f₁ b)⁻¹ * (f₁ a)⁻¹ * (f₂ a * f₂ b)
        = ((f₁ b)⁻¹ * ((f₁ a)⁻¹ * f₂ a)) * f₂ b := by group
      _ = (f₁ a)⁻¹ * f₂ a * ((f₁ b)⁻¹ * f₂ b) := by rw [h]; group)
  have hker : ⁅(⊤ : Subgroup H), ⊤⁆ ≤ δ.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hc a) (δ b)).symm
  have htop : ⁅(⊤ : Subgroup H), ⊤⁆ = ⊤ := Group.isPerfect_def.mp inferInstance
  rw [htop] at hker
  ext g
  have := hker (Subgroup.mem_top g)
  rw [MonoidHom.mem_ker] at this
  exact inv_mul_eq_one.mp this

theorem eq_of_perfect {K : Type*} [Group K] (hK : Group.IsPerfect K) (Θ : K →* K)
    (h : ∀ k, Θ k * k⁻¹ ∈ Subgroup.center K) (k : K) : Θ k = k := by
  let lam : K →* K := MonoidHom.mk' (fun k => Θ k * k⁻¹) (by
    intro a b
    have hc : Commute a⁻¹ (Θ b * b⁻¹) :=
      Commute.inv_left (Subgroup.mem_center_iff.mp (h b) a : Commute a (Θ b * b⁻¹))
    calc Θ (a * b) * (a * b)⁻¹ = Θ a * ((Θ b * b⁻¹) * a⁻¹) := by
          simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = Θ a * (a⁻¹ * (Θ b * b⁻¹)) := by rw [hc.eq.symm]
      _ = (Θ a * a⁻¹) * (Θ b * b⁻¹) := by rw [mul_assoc])
  have hker : commutator K ≤ lam.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.mp (h a) (lam b) : _).symm
  have hk := hker (by rw [Group.isPerfect_def.mp hK]; trivial : k ∈ commutator K)
  rw [MonoidHom.mem_ker] at hk
  exact mul_inv_eq_one.mp hk

theorem eq_one_of_isSolvable_range {K H : Type*} [Group K] [Group H] [Group.IsPerfect K]
    (f : K →* H) (hs : Group.IsSolvable f.range) (k : K) : f k = 1 := by
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  rcases subsingleton_or_nontrivial f.range with h | h
  · exact congrArg Subtype.val (Subsingleton.elim (⟨f k, k, rfl⟩ : f.range) 1)
  · exact absurd hs (Group.IsPerfect.not_isSolvable f.range)

open scoped commutatorElement in
theorem eq_one_of_mod_center {K : Type*} [Group K] (hK : Group.IsPerfect K)
    (α : MulAut K) (h : ∀ k : K, α k * k⁻¹ ∈ Subgroup.center K) : α = 1 := by
  let ζ : K →* Subgroup.center K :=
    { toFun := fun k => ⟨α k * k⁻¹, h k⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := by
        intro k l
        apply Subtype.ext
        have hz : ∀ g : K, g * (α l * l⁻¹) = (α l * l⁻¹) * g :=
          fun g => Subgroup.mem_center_iff.mp (h l) g
        show α (k * l) * (k * l)⁻¹ = (α k * k⁻¹) * (α l * l⁻¹)
        calc α (k * l) * (k * l)⁻¹ = α k * ((α l * l⁻¹) * k⁻¹) := by
              rw [map_mul]; group
          _ = α k * (k⁻¹ * (α l * l⁻¹)) := by rw [hz k⁻¹]
          _ = (α k * k⁻¹) * (α l * l⁻¹) := by group }
  have hcomm : ∀ x y : K, ζ ⁅x, y⁆ = 1 := by
    intro x y
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (ζ y).2 (ζ x).1
  have htop : (⊤ : Subgroup K) ≤ ζ.ker := by
    have hc : ⁅(⊤ : Subgroup K), ⊤⁆ = ⊤ := Group.IsPerfect.commutator_eq_top
    rw [← hc]
    refine Subgroup.commutator_le.mpr ?_
    intro x _ y _
    exact MonoidHom.mem_ker.mpr (hcomm x y)
  ext k
  have hk : ζ k = 1 := MonoidHom.mem_ker.mp (htop (Subgroup.mem_top k))
  have h1 : α k * k⁻¹ = 1 := congrArg Subtype.val hk
  rw [MulAut.one_apply]
  exact mul_inv_eq_one.mp h1

theorem eq_one_of_perfect {H A : Type*} [Group H] [CommGroup A] [Group.IsPerfect H]
    (φ : H →* A) (h : H) : φ h = 1 :=
  (MonoidHom.mem_ker).mp (Group.Abelianization.commutator_le_ker φ Group.IsPerfect.mem_commutator)

theorem eq_one_of_perfect_center {K G : Type*} [Group K] [Group.IsPerfect K] [Group G]
    (f : K →* Subgroup.center G) : f = 1 := by
  have hp : Group.IsPerfect f.range := Group.IsPerfect.range f
  have hs : Subsingleton f.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  ext x
  have h1 : (⟨f x, x, rfl⟩ : f.range) = 1 := Subsingleton.elim _ _
  simpa using congrArg Subtype.val h1

theorem eq_one_of_perfect_of_isSolvable {A B : Type*} [Group A] [Group B] [Group.IsPerfect A]
    [Group.IsSolvable B] (f : A →* B) (a : A) : f a = 1 := by
  by_contra h
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Nontrivial f.range := ⟨⟨⟨f a, a, rfl⟩, 1, fun h' => h (congrArg Subtype.val h')⟩⟩
  exact Group.IsPerfect.not_isSolvable f.range inferInstance

theorem eq_one_of_solvable_range {G H : Type*} [Group G] [Group H] [Group.IsPerfect G]
    (f : G →* H) (hf : Group.IsSolvable f.range) : f = 1 := by
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have hsub : Subsingleton f.range := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    exact Group.IsPerfect.not_isSolvable f.range hf
  ext x
  exact congrArg Subtype.val (Subsingleton.elim (⟨f x, x, rfl⟩ : f.range) 1)

theorem eq_one_of_transfer {Q : Type*} [Group Q] [Finite Q] [Group.IsPerfect Q]
    (P : Subgroup Q) (hP : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) {ζ : Q}
    (hζc : ζ ∈ Subgroup.center Q) (hcop : Nat.Coprime P.index (orderOf ζ)) : ζ = 1 := by
  classical
  let _ : CommGroup ↥P :=
    { (inferInstance : Group ↥P) with
      mul_comm := fun a b => Subtype.ext (hP a a.2 b b.2) }
  let τ : Q →* ↥P := MonoidHom.transfer (MonoidHom.id ↥P)
  have h1 : τ ζ = 1 := by
    have hk : commutator Q ≤ τ.ker := Group.Abelianization.commutator_le_ker τ
    rw [Group.IsPerfect.commutator_eq_top] at hk
    exact hk (Subgroup.mem_top ζ)
  have h2 := MonoidHom.transfer_eq_pow (MonoidHom.id ↥P) ζ (fun k g₀ _ => by
      have hc : ζ ^ k ∈ Subgroup.center Q := Subgroup.pow_mem _ hζc k
      rw [Subgroup.mem_center_iff] at hc
      rw [mul_assoc, ← hc g₀]; group)
  have h3 : ζ ^ P.index = 1 := by
    have := congrArg Subtype.val (h2.symm.trans h1)
    simpa using this
  have h4 : orderOf ζ ∣ Nat.gcd P.index (orderOf ζ) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) dvd_rfl
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at h4
  exact h4

theorem eq_top_of_isPerfect_of_isSolvable_quotient {T : Type*} [Group T] [Group.IsPerfect T]
    (N : Subgroup T) [N.Normal] (hs : Group.IsSolvable (T ⧸ N)) : N = ⊤ := by
  have := hs
  have : Group.IsPerfect (T ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  by_contra hne
  have : Nontrivial (T ⧸ N) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    exact ⟨⟨(x : T ⧸ N), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := T ⧸ N)).ne
    (Group.isPerfect_def.mp inferInstance)

theorem eq_top_of_perfect_pgroup_quotient {J : Type*} [Group J] [Finite J] [Group.IsPerfect J] {p : ℕ}
    [Fact p.Prime] (N : Subgroup J) [N.Normal] (h : IsPGroup p (J ⧸ N)) : N = ⊤ := by
  by_contra hne
  have hnsub : ¬ Subsingleton (J ⧸ N) := fun hs => hne ((QuotientGroup.subsingleton_iff).1 hs)
  have hnt : Nontrivial (J ⧸ N) := not_subsingleton_iff_nontrivial.1 hnsub
  have hnil : Group.IsNilpotent (J ⧸ N) := h.isNilpotent
  exact Group.IsPerfect.not_isSolvable (J ⧸ N) inferInstance

open scoped commutatorElement in
theorem eq_top_of_sup_center_eq_top_of_perfect {X : Type*} [Group X] [Group.IsPerfect X]
    {S : Subgroup X} (h : S ⊔ Subgroup.center X = ⊤) : S = ⊤ := by
  rw [eq_top_iff, ← Group.IsPerfect.commutator_eq_top (G := X), commutator_def,
    Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨a, ha, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (h ▸ Subgroup.mem_top x)
  obtain ⟨b, hb, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (h ▸ Subgroup.mem_top y)
  have hc' := Subgroup.mem_center_iff.mp hc
  have hd' := Subgroup.mem_center_iff.mp hd
  have : ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    calc a * c * (b * d) * (a * c)⁻¹ * (b * d)⁻¹
        = a * (c * b) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by group
      _ = a * (b * c) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [hc' b]
      _ = a * b * (c * (d * c⁻¹)) * a⁻¹ * d⁻¹ * b⁻¹ := by group
      _ = a * b * (c * (c⁻¹ * d)) * a⁻¹ * d⁻¹ * b⁻¹ := by
          rw [(Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hc) d).symm]
      _ = a * b * (d * a⁻¹) * d⁻¹ * b⁻¹ := by group
      _ = a * b * (a⁻¹ * d) * d⁻¹ * b⁻¹ := by rw [hd' a⁻¹]
      _ = a * b * a⁻¹ * b⁻¹ := by group
  rw [this, commutatorElement_def]
  exact S.mul_mem (S.mul_mem (S.mul_mem ha hb) (S.inv_mem ha)) (S.inv_mem hb)

theorem exists_mul_ne_mul_of_perfect_nontrivial (G : Type*) [Group G] [Nontrivial G] [Group.IsPerfect G] :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra h
  push Not at h
  exact Group.IsPerfect.not_isMulCommutative G (isMulCommutative_iff.mpr h)

theorem exists_mul_ne_of_isPerfect {X : Type*} [Group X] [Nontrivial X] [Group.IsPerfect X] :
    ∃ a b : X, a * b ≠ b * a := by
  by_contra h
  push Not at h
  exact Group.IsPerfect.not_isMulCommutative X ⟨⟨h⟩⟩

theorem exists_ne_comm_of_isPerfect {X : Type*} [Group X] [Nontrivial X] (hX : Group.IsPerfect X) :
    ∃ a b : X, a * b ≠ b * a := by
  by_contra h
  push Not at h
  exact Group.IsPerfect.not_isSolvable X (Group.isSolvable_of_comm h)

theorem ext_perfect_hom_eq_one {G M : Type*} [Group G] [Group.IsPerfect G] [CommMonoid M]
    (f : G →* M) (g : G) : f g = 1 := by
  have h := Group.Abelianization.commutator_le_ker f.toHomUnits
  rw [Group.IsPerfect.commutator_eq_top] at h
  have hg : f.toHomUnits g = 1 := h (Subgroup.mem_top g)
  rw [← MonoidHom.coe_toHomUnits, hg, Units.val_one]

theorem ggRCS_center_eq_bot_of_isSimpleGroup_of_isPerfect {S : Type} [Group S] [IsSimpleGroup S]
    (hperf : Group.IsPerfect S) : Subgroup.center S = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · exact h
  · have h1 := hperf.commutator_eq_top
    rw [(commutator_eq_bot_iff_center_eq_top _).2 h] at h1
    exact absurd h1 bot_ne_top

theorem glTwoSol_perfect_hom_central {G : Type*} [Group G] [Group.IsPerfect G]
    (f : G →* G) (hf : ∀ g, f g ∈ Subgroup.center G) (g : G) : f g = 1 := by
  have hker : commutator G ≤ f.ker := by
    unfold commutator
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.1 (hf a) (f b)).symm
  have htop : g ∈ commutator G := by
    rw [Group.IsPerfect.commutator_eq_top]
    exact Subgroup.mem_top g
  exact MonoidHom.mem_ker.1 (hker htop)

theorem hom_eq_of_central_diff {B C : Type*} [Group B] [Group C]
    (hB : Group.IsPerfect B) (f g : B →* C) (h : ∀ b, (f b)⁻¹ * g b ∈ Subgroup.center C) :
    f = g := by
  let δ : B →* C := MonoidHom.mk' (fun b => (f b)⁻¹ * g b) (fun b c => by
    have hb := Subgroup.mem_center_iff.1 (h b) (f c)⁻¹
    show (f (b * c))⁻¹ * g (b * c) = ((f b)⁻¹ * g b) * ((f c)⁻¹ * g c)
    rw [map_mul, map_mul, mul_inv_rev]
    calc (f c)⁻¹ * (f b)⁻¹ * (g b * g c) = ((f c)⁻¹ * ((f b)⁻¹ * g b)) * g c := by group
      _ = (((f b)⁻¹ * g b) * (f c)⁻¹) * g c := by rw [hb]
      _ = ((f b)⁻¹ * g b) * ((f c)⁻¹ * g c) := by group)
  have hδ : ∀ b, δ b = (f b)⁻¹ * g b := fun b => rfl
  have hker : commutator B ≤ δ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨p, q, rfl⟩
    have hc : δ q * δ p = δ p * δ q := by
      rw [hδ p]
      exact Subgroup.mem_center_iff.1 (h p) (δ q)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv, ← hc]
    group
  have hperf : commutator B = ⊤ := Group.isPerfect_def.1 hB
  ext b
  have hb : b ∈ δ.ker := hker (by rw [hperf]; exact Subgroup.mem_top b)
  rw [MonoidHom.mem_ker, hδ] at hb
  exact inv_mul_eq_one.1 hb

theorem hom_eq_of_perfect {Lb Γ : Type*} [Group Lb] [Group Γ]
    (hperf : Group.IsPerfect Lb) (θ θ' : Lb →* Γ)
    (h : ∀ l, θ l * (θ' l)⁻¹ ∈ Subgroup.center Γ) : θ = θ' := by
  let f : Lb →* Subgroup.center Γ := MonoidHom.mk' (fun l => ⟨θ l * (θ' l)⁻¹, h l⟩) fun a b => by
    apply Subtype.ext
    have hc := Subgroup.mem_center_iff.1 (h b) (θ' a)⁻¹
    simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
    rw [mul_assoc (θ a) (θ' a)⁻¹, hc]
    simp only [mul_assoc]
  ext l
  have hl : l ∈ f.ker :=
    Group.Abelianization.commutator_le_ker f (hperf.commutator_eq_top ▸ Subgroup.mem_top l)
  have h1 : θ l * (θ' l)⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hl)
  exact mul_inv_eq_one.1 h1

theorem hom_eq_one_of_perfect_of_comm {Γ A : Type*} [Group Γ] [Group A] [Group.IsPerfect Γ]
    (hA : ∀ a b : A, a * b = b * a) (f : Γ →* A) (g : Γ) : f g = 1 := by
  have hle : commutator Γ ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hA _ _
  exact hle Group.IsPerfect.mem_commutator

open scoped Pointwise commutatorElement in
theorem isPerfect_of_center_eq_bot {G : Type*} [Group G] [IsSimpleGroup G]
    (hc : Subgroup.center G = ⊥) : Group.IsPerfect G := by
  rw [Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    have hz : a⁻¹ * b ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have : ⁅g, a⁻¹ * b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    rw [hc, Subgroup.mem_bot, inv_mul_eq_one] at hz
    exact hab hz
  · exact h

theorem isPerfect_of_isSimpleGroup_card_not_prime {X : Type} [Group X] [Finite X]
    [IsSimpleGroup X] (h : ¬ (Nat.card X).Prime) : Group.IsPerfect X := by
  rw [Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator X) with h1 | h1
  · exfalso
    have hc : IsMulCommutative X := (commutator_eq_bot_iff X).mp h1
    let : CommGroup X := { ‹Group X› with mul_comm := fun a b => hc.is_comm.comm a b }
    exact h IsSimpleGroup.prime_card
  · exact h1

theorem isPerfect_of_isSimpleGroup_of_card {B : Type} [Group B] [IsSimpleGroup B]
    (hB : ¬ (Nat.card B).Prime) : Group.IsPerfect B := by
  have hnab : ∃ a b : B, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    let _ : CommGroup B := { (inferInstance : Group B) with mul_comm := hc }
    exact hB (IsSimpleGroup.prime_card (α := B))
  refine ⟨?_⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator B) with h1 | h1
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ commutator B := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h1, Subgroup.mem_bot] at h2
    calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [h2, one_mul]
  · exact h1

open scoped commutatorElement in
open Subgroup in
theorem isPerfect_of_isSimpleGroup_of_card_not_prime {G : Type*} [Group G] [Finite G]
    (hs : IsSimpleGroup G) (hc : ¬ (Nat.card G).Prime) : Group.IsPerfect G := by
  refine Group.isPerfect_def.2 ?_
  rcases hs.eq_bot_or_eq_top_of_normal (commutator G) with h | h
  · exfalso
    have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
      have h1 : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.1 h1
    let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
    exact hc (IsSimpleGroup.prime_card (α := G))
  · exact h

theorem isPerfect_of_isSimpleGroup_of_not_prime {K : Type*} [Group K] [IsSimpleGroup K]
    (h : ¬ (Nat.card K).Prime) : Group.IsPerfect K := by
  have hnab : ∃ a b : K, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := hc }
    exact h (IsSimpleGroup.prime_card (α := K))
  refine ⟨?_⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator K) with h1 | h1
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ commutator K := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h1, Subgroup.mem_bot] at h2
    calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [h2, one_mul]
  · exact h1

theorem le_center_of_commutator_le {E : Type*} [Group E] [Group.IsPerfect E]
    {N : Subgroup E} (h : ⁅N, ⊤⁆ ≤ Subgroup.center E) : N ≤ Subgroup.center E := by
  have h1 : ⁅⁅N, (⊤ : Subgroup E)⁆, (⊤ : Subgroup E)⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact h.trans (Subgroup.center_le_centralizer _)
  have h2 : ⁅⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆, N⁆ = ⊥ := by
    apply Subgroup.commutator_commutator_eq_bot_of_rotate
    · rw [Subgroup.commutator_comm (⊤ : Subgroup E) N]
      exact h1
    · exact h1
  rw [← _root_.commutator_def, Group.IsPerfect.commutator_eq_top,
    Subgroup.commutator_eq_bot_iff_le_centralizer] at h2
  intro n hn
  rw [Subgroup.mem_center_iff]
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (h2 (Subgroup.mem_top g)) n hn).symm

theorem le_of_isPerfect_of_isSolvable_quotient {Y : Type*} [Group Y] {N J : Subgroup Y} [N.Normal]
    (hsol : Group.IsSolvable (Y ⧸ N)) (hJ : Group.IsPerfect ↥J) : J ≤ N := by
  let g : ↥J →* Y ⧸ N := (QuotientGroup.mk' N).comp J.subtype
  have hr : Group.IsPerfect g.range := Group.IsPerfect.range g
  have htriv : g.range = ⊥ := by
    by_contra hne
    have : Nontrivial g.range := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    exact Group.IsPerfect.not_isSolvable g.range inferInstance
  intro j hj
  have h1 : g ⟨j, hj⟩ = 1 := by
    have hmem : g ⟨j, hj⟩ ∈ g.range := ⟨_, rfl⟩
    rw [htriv] at hmem
    exact hmem
  exact (QuotientGroup.eq_one_iff _).1 h1

theorem mem_center_of_comm_mem_center {X : Type*} [Group X] [Group.IsPerfect X] {w : X}
    (h : ∀ x : X, w * x * w⁻¹ * x⁻¹ ∈ Subgroup.center X) : w ∈ Subgroup.center X := by
  let f : X →* Subgroup.center X :=
    { toFun := fun x => ⟨w * x * w⁻¹ * x⁻¹, h x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        have hc := Subgroup.mem_center_iff.mp (h y) x
        simp only [Subgroup.coe_mul]
        calc w * (x * y) * w⁻¹ * (x * y)⁻¹ = w * x * w⁻¹ * x⁻¹ * (x * (w * y * w⁻¹ * y⁻¹) * x⁻¹) :=
              by group
          _ = w * x * w⁻¹ * x⁻¹ * (w * y * w⁻¹ * y⁻¹ * x * x⁻¹) := by rw [hc]
          _ = w * x * w⁻¹ * x⁻¹ * (w * y * w⁻¹ * y⁻¹) := by rw [mul_inv_cancel_right] }
  have hker : commutator X ≤ f.ker := Group.Abelianization.commutator_le_ker f
  rw [Subgroup.mem_center_iff]
  intro x
  have hx : f x = 1 := (MonoidHom.mem_ker).mp (hker Group.IsPerfect.mem_commutator)
  have h1 : w * x * w⁻¹ * x⁻¹ = 1 := congrArg Subtype.val hx
  have h2 : w * x = x * w := by
    calc w * x = w * x * w⁻¹ * x⁻¹ * (x * w) := by group
      _ = x * w := by rw [h1, one_mul]
  exact h2.symm

theorem mem_center_of_commutators_central {J : Type*} [Group J] (hperf : Group.IsPerfect J) {x : J}
    (hx : ∀ y : J, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center J) : x ∈ Subgroup.center J := by
  let φ : J →* J :=
    { toFun := fun y => x * y * x⁻¹ * y⁻¹
      map_one' := by simp
      map_mul' := fun y w => by
        have hw := Subgroup.mem_center_iff.mp (hx w) y
        calc x * (y * w) * x⁻¹ * (y * w)⁻¹
            = (x * y * x⁻¹ * y⁻¹) * (y * (x * w * x⁻¹ * w⁻¹) * y⁻¹) := by group
          _ = (x * y * x⁻¹ * y⁻¹) * (x * w * x⁻¹ * w⁻¹) := by rw [hw]; group }
  have hφ : ∀ y, φ y = x * y * x⁻¹ * y⁻¹ := fun y => rfl
  have hle : commutator J ≤ φ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have h : φ b * φ a = φ a * φ b := Subgroup.mem_center_iff.mp (hx a) (φ b)
    simp only [commutatorElement_def, MonoidHom.mem_ker, map_mul, map_inv]
    calc φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹ = φ b * φ a * (φ a)⁻¹ * (φ b)⁻¹ := by rw [h]
      _ = 1 := by group
  rw [Group.IsPerfect.commutator_eq_top] at hle
  rw [Subgroup.mem_center_iff]
  intro y
  have h1 : φ y = 1 := hle (Subgroup.mem_top y)
  rw [hφ] at h1
  calc y * x = (x * y * x⁻¹ * y⁻¹) * (y * x) := by rw [h1]; group
    _ = x * y := by group

theorem mem_center_of_map_mem_center {Q X : Type*} [Group Q] [Group X] [Group.IsPerfect Q]
    (π : Q →* X) (hk : π.ker ≤ Subgroup.center Q) {q : Q} (hq : π q ∈ Subgroup.center X) :
    q ∈ Subgroup.center Q := by
  have h2 : q ∈ Subgroup.upperCentralSeries Q (1 + 1) := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    rw [Subgroup.upperCentralSeries_one]
    apply hk
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq (π y)).symm
  rwa [Group.IsPerfect.upperCentralSeries_eq_center Q (by norm_num : 1 + 1 ≠ 0)] at h2

theorem mulAut_eq_one_of_central {Q : Type*} [Group Q] (hQ : Group.IsPerfect Q) (α : MulAut Q)
    (h : ∀ q, q⁻¹ * α q ∈ Subgroup.center Q) : α = 1 := by
  let δ : Q →* Subgroup.center Q :=
    { toFun := fun q => ⟨q⁻¹ * α q, h q⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        have hc := Subgroup.mem_center_iff.1 (h x) y⁻¹
        show (x * y)⁻¹ * α (x * y) = x⁻¹ * α x * (y⁻¹ * α y)
        calc (x * y)⁻¹ * α (x * y) = y⁻¹ * (x⁻¹ * α x) * α y := by simp [mul_assoc]
          _ = x⁻¹ * α x * y⁻¹ * α y := by rw [hc]
          _ = x⁻¹ * α x * (y⁻¹ * α y) := by simp [mul_assoc] }
  have hker : commutator Q ≤ δ.ker := Group.Abelianization.commutator_le_ker δ
  rw [hQ.commutator_eq_top] at hker
  ext q
  have hq : δ q = 1 := MonoidHom.mem_ker.1 (hker (Subgroup.mem_top q))
  have := congrArg Subtype.val hq
  simp only [OneMemClass.coe_one] at this
  rw [MulAut.one_apply]
  exact (inv_mul_eq_one.1 this).symm

theorem mulAut_eq_one_of_inv_mul_mem_center {S : Type*} [Group S] [Group.IsPerfect S]
    {α : MulAut S} (h : ∀ s, s⁻¹ * α s ∈ Subgroup.center S) : α = 1 := by
  let z : S →* Subgroup.center S :=
    { toFun := fun s => ⟨s⁻¹ * α s, h s⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun s t => by
        apply Subtype.ext
        have hc := Subgroup.mem_center_iff.mp (h s) (t⁻¹)
        simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul]
        calc (t⁻¹ * s⁻¹) * (α s * α t) = t⁻¹ * (s⁻¹ * α s) * α t := by group
          _ = (s⁻¹ * α s) * t⁻¹ * α t := by rw [hc]
          _ = (s⁻¹ * α s) * (t⁻¹ * α t) := by group }
  have hker : z.ker = ⊤ := by
    rw [eq_top_iff, ← Group.IsPerfect.commutator_eq_top (G := S)]
    exact Group.Abelianization.commutator_le_ker z
  ext s
  have h1 : z s = 1 := (MonoidHom.mem_ker).mp (hker ▸ Subgroup.mem_top s)
  have h2 := congrArg Subtype.val h1
  simp only [z, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one] at h2
  rw [MulAut.one_apply]
  exact (inv_mul_eq_one.mp h2).symm

open scoped commutatorElement in
open Subgroup in
theorem no_index_two_of_perfect {J : Type*} [Group J] [Group.IsPerfect J] (N : Subgroup J) :
    N.index ≠ 2 := by
  intro hN
  have h : commutator J ≤ N := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [commutatorElement_def, mul_mem_iff_of_index_two hN, mul_mem_iff_of_index_two hN,
      mul_mem_iff_of_index_two hN, inv_mem_iff, inv_mem_iff]
    tauto
  rw [Group.IsPerfect.commutator_eq_top, top_le_iff] at h
  rw [h, index_top] at hN
  exact absurd hN (by norm_num)

theorem nonabelian_of_perfect_surjective {A B : Type} [Group A] [Group B] [Group.IsPerfect A]
    [Nontrivial B] (f : A →* B) (hf : Function.Surjective f) : ∃ a b : B, a * b ≠ b * a := by
  by_contra h
  push Not at h
  have hker : commutator A ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      h (f a) (f b)]
    group
  rw [Group.IsPerfect.commutator_eq_top] at hker
  obtain ⟨x, y, hxy⟩ := exists_pair_ne B
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  apply hxy
  rw [hker (Subgroup.mem_top a), hker (Subgroup.mem_top b)]

theorem normal_le_center_or_eq_top' {Q : Type*} [Group Q] (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) (N : Subgroup Q) [N.Normal] :
    N ≤ Subgroup.center Q ∨ N = ⊤ := by
  have := hperf
  have := hs
  let quotient := QuotientGroup.mk' (Subgroup.center Q)
  have hnormal : (N.map quotient).Normal :=
    Subgroup.Normal.map inferInstance quotient (QuotientGroup.mk'_surjective _)
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · left
    have hkernel : N ≤ quotient.ker := N.map_eq_bot_iff.mp hbot
    change N ≤ (QuotientGroup.mk' (Subgroup.center Q)).ker at hkernel
    simpa only [QuotientGroup.ker_mk'] using hkernel
  · right
    have hsup : N ⊔ Subgroup.center Q = ⊤ := by
      have hcomap := Subgroup.comap_map_eq quotient N
      rw [htop, Subgroup.comap_top, QuotientGroup.ker_mk'] at hcomap
      exact hcomap.symm
    have hderived : commutator Q ≤ N :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup
    rw [Group.IsPerfect.commutator_eq_top] at hderived
    exact top_unique hderived

theorem not_comm_of_perfect {H : Type*} [Group H] [Nontrivial H] (hp : Group.IsPerfect H) :
    ¬ ∀ x y : H, x * y = y * x := by
  intro hc
  have : IsMulCommutative H := ⟨⟨hc⟩⟩
  exact Group.IsPerfect.not_isMulCommutative H inferInstance

theorem not_dvd_card_of_perfect_of_sylow_le_center {K : Type*} [Group K] [Finite K]
    [Group.IsPerfect K] {p : ℕ} [Fact p.Prime] (P : Sylow p K)
    (hP : (P : Subgroup K) ≤ Subgroup.center K) : ¬ p ∣ Nat.card K := by
  have hnc : Subgroup.normalizer ((P : Subgroup K) : Set K) ≤
      Subgroup.centralizer ((P : Subgroup K) : Set K) := fun g _ =>
    Subgroup.mem_centralizer_iff.mpr fun h hh => (Subgroup.mem_center_iff.mp (hP hh) g).symm
  have hker : (MonoidHom.transferSylow P hnc).ker = ⊤ := by
    refine top_unique ?_
    rw [← (Group.IsPerfect.commutator_eq_top : commutator K = ⊤)]
    refine Subgroup.commutator_le.mpr fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hP (MonoidHom.transferSylow P hnc b).2) _)
  have h := MonoidHom.not_dvd_card_ker_transferSylow P hnc
  rwa [hker, Subgroup.card_top] at h

open scoped commutatorElement in
theorem not_isPerfect_of_card_eq_six {Q : Type*} [Group Q] (h : Nat.card Q = 6) :
    ¬ Group.IsPerfect Q := by
  intro hperf
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 3 (by rw [h]; norm_num)
  have hN : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx]
  have hidx : (Subgroup.zpowers x).index = 2 := by
    have := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [hN, h] at this
    omega
  have hle : commutator Q ≤ Subgroup.zpowers x := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    have key : ⁅a, b⁆ = a * b * (a⁻¹ * b⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [key, Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.mul_mem_iff_of_index_two hidx,
      Subgroup.mul_mem_iff_of_index_two hidx, inv_mem_iff, inv_mem_iff]
  have htop : Subgroup.zpowers x = ⊤ := top_le_iff.mp (hperf.commutator_eq_top ▸ hle)
  have hcard := congrArg (fun H : Subgroup Q => Nat.card H) htop
  simp only [Subgroup.card_top, hN, h] at hcard
  omega

theorem not_isPerfect_of_index_eq_two {H : Type*} [Group H] {N : Subgroup H} (hN : N.index = 2) :
    ¬ Group.IsPerfect H := by
  intro hH
  have : N.Normal := Subgroup.normal_of_index_eq_two hN
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (H ⧸ N) = 2 := by rw [← Subgroup.index_eq_card]; exact hN
  have : IsCyclic (H ⧸ N) := isCyclic_of_prime_card hcard
  have : IsMulCommutative (H ⧸ N) := IsCyclic.isMulCommutative
  have hc : commutator H ≤ N :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  rw [hH.commutator_eq_top, top_le_iff] at hc
  rw [hc, Subgroup.index_top] at hN
  omega

theorem not_isPerfect_perm_six : ¬ Group.IsPerfect (Equiv.Perm (Fin 6)) := by
  intro hp
  have hle : commutator (Equiv.Perm (Fin 6)) ≤ (Equiv.Perm.sign : Equiv.Perm (Fin 6) →* ℤˣ).ker :=
    Group.Abelianization.commutator_le_ker _
  have hmem : Equiv.swap (0 : Fin 6) 1 ∈ commutator (Equiv.Perm (Fin 6)) := by
    rw [hp.1]
    exact Subgroup.mem_top _
  have h1 := MonoidHom.mem_ker.mp (hle hmem)
  rw [Equiv.Perm.sign_swap (by decide)] at h1
  exact absurd h1 (by decide)

theorem not_isSolvable_of_isPerfect {X : Type*} [Group X] [Nontrivial X] (hX : Group.IsPerfect X) :
    ¬ Group.IsSolvable X := by
  have := hX
  exact Group.IsPerfect.not_isSolvable X

theorem orth_exists_noncomm_of_surjective {G P : Type*} [Group G] [Group P] [Nontrivial P]
    (hG : Group.IsPerfect G) (f : G →* P) (hf : Function.Surjective f) :
    ∃ a b : P, a * b ≠ b * a := by
  by_contra h
  push Not at h
  have h1 : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _ b _
    exact h b a
  have hG' : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ := by
    rw [← commutator_def]
    exact hG.commutator_eq_top
  have h2 := Subgroup.map_commutator (⊤ : Subgroup G) (⊤ : Subgroup G) f
  rw [hG', Subgroup.map_top, MonoidHom.range_eq_top.2 hf, h1] at h2
  exact (Subgroup.nontrivial_iff_ne_bot ⊤).1 (inferInstance : Nontrivial (⊤ : Subgroup P)) h2.symm.symm

theorem perfect_hom_eq_one {G A : Type*} [Group G] [CommGroup A] (hG : Group.IsPerfect G)
    (φ : G →* A) (g : G) : φ g = 1 := by
  have h := Group.Abelianization.commutator_le_ker φ
  rw [hG.commutator_eq_top] at h
  exact h (Subgroup.mem_top g)

theorem perfect_hom_perm_eq_one {G X : Type*} [Group G] [Group.IsPerfect G] [Finite X]
    (hX : Nat.card X ≤ 4) (φ : G →* Equiv.Perm X) (g : G) : φ g = 1 := by
  have : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  have : Group.IsSolvable (Equiv.Perm X) := Equiv.Perm.isSolvable hX
  by_contra hne
  have : Nontrivial φ.range := ⟨⟨⟨φ g, g, rfl⟩, 1, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact Group.IsPerfect.not_isSolvable φ.range inferInstance

open scoped Pointwise commutatorElement in
theorem perfect_le_of_commutator_mem {G : Type*} [Group G] {S : Subgroup G}
    (hS : Group.IsPerfect S) {K : Subgroup G} (h : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ K) : S ≤ K := by
  have h1 : commutator S ≤ K.comap S.subtype := by
    rw [commutator_def]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    exact h a a.2 b b.2
  rw [hS.commutator_eq_top] at h1
  intro x hx
  exact h1 (Subgroup.mem_top (⟨x, hx⟩ : S))

theorem perfect_le_of_solvable_quotient {Q : Type*} [Group Q] {K : Subgroup Q} [K.Normal]
    (hS : Group.IsSolvable (Q ⧸ K)) {A : Subgroup Q} (hA : Group.IsPerfect A) : A ≤ K := by
  have hperf : Group.IsPerfect (A.map (QuotientGroup.mk' K)) :=
    Group.IsPerfect.map (QuotientGroup.mk' K)
  have hsolv : Group.IsSolvable (A.map (QuotientGroup.mk' K)) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.subtype_injective _)
  have hbot : A.map (QuotientGroup.mk' K) = ⊥ := by
    by_contra hne
    have : Nontrivial (A.map (QuotientGroup.mk' K)) := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    exact Group.IsPerfect.not_isSolvable _ hsolv
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

theorem perfect_of_le_commutator {X : Type} [Group X] {H : Subgroup X} (h : H ≤ ⁅H, H⁆) :
    Group.IsPerfect ↥H := by
  refine Subgroup.isPerfect_iff.mpr (le_antisymm ?_ h)
  exact Subgroup.commutator_le.mpr fun a ha b hb =>
    H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

theorem perfect_sign_eq_one {G : Type*} [Group G] [Group.IsPerfect G] (f : G →* ℤˣ)
    (g : G) : f g = 1 :=
  MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker f Group.IsPerfect.mem_commutator)

theorem perfect_sylow_two_not_cyclic {J : Type} [Group J] [Finite J] (hperf : Group.IsPerfect J)
    (heven : 2 ∣ Nat.card J) (T : Sylow 2 J) : ¬ IsCyclic ↥T := by
  intro hcyclic
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmin : (Nat.card J).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr heven
  let transfer := MonoidHom.transferSylow T (hcyclic.normalizer_le_centralizer hmin)
  have hcomplement : transfer.ker.IsComplement' (T : Subgroup J) :=
    hcyclic.isComplement' hmin
  have hker : transfer.ker = ⊤ := by
    rw [eq_top_iff]
    have hle : commutator J ≤ transfer.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.2 (IsMulCommutative.is_comm.comm _ _)
    rw [Group.isPerfect_def.mp hperf] at hle
    exact hle
  rw [hker] at hcomplement
  exact T.ne_bot_of_dvd_card heven (Subgroup.isComplement'_top_left.mp hcomplement)

theorem range_eq_commutator_of_perfect {P H : Type*} [Group P] [Group H] [Group.IsPerfect P]
    (φ : P →* H) : φ.range = ⁅φ.range, φ.range⁆ := by
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, ← commutator_def,
    Group.IsPerfect.commutator_eq_top]

theorem range_le_commutator {A X : Type} [Group A] [Group X] (hA : Group.IsPerfect A)
    (f : A →* X) : f.range ≤ ⁅f.range, f.range⁆ := by
  have h : ⁅(⊤ : Subgroup A), ⊤⁆ = ⊤ := hA.commutator_eq_top
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, h]

theorem range_le_commutator_of_perfect {A B : Type*} [Group A] [Group B] [Group.IsPerfect A]
    (φ : A →* B) : φ.range ≤ ⁅φ.range, φ.range⁆ := by
  have h1 : ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = ⊤ := by
    rw [← commutator_def]
    exact Group.IsPerfect.commutator_eq_top
  rw [MonoidHom.range_eq_map, ← Subgroup.map_commutator, h1]

theorem range_perfect {H M : Type*} [Group H] [Group M] [Group.IsPerfect H] (f : H →* M) :
    ⁅f.range, f.range⁆ = f.range :=
  Subgroup.isPerfect_iff.mp (Group.IsPerfect.ofSurjective (f := f.rangeRestrict)
    f.rangeRestrict_surjective)

theorem surjective_comp_commutator_subtype
    {G Image : Type*} [Group G] [Group Image] [Group.IsPerfect Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism) :
    Function.Surjective (homomorphism.comp (commutator G).subtype) := by
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.range_comp, Subgroup.range_subtype, commutator_def,
    Subgroup.map_commutator, Subgroup.map_top_of_surjective homomorphism hsurjective,
    ← commutator_def, Group.IsPerfect.commutator_eq_top]

open scoped commutatorElement in
theorem uni_mem_center_of_map {J L : Type*} [Group J] [Group L] (hJ : Group.IsPerfect J)
    (φ : J →* L) (hker : φ.ker ≤ Subgroup.center J) {z : J} (hz : φ z ∈ Subgroup.center L) :
    z ∈ Subgroup.center J := by
  have hcen : (QuotientGroup.mk z : J ⧸ Subgroup.center J) ∈
      Subgroup.center (J ⧸ Subgroup.center J) := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hc : ⁅z, m⁆ ∈ Subgroup.center J := by
      refine hker ?_
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
        ← (Subgroup.mem_center_iff.1 hz (φ m))]
      group
    have e : z * m = ⁅z, m⁆ * (m * z) := by
      rw [commutatorElement_def]
      group
    have hzc := Subgroup.mem_center_iff.1 hc (m * z)
    have e2 : (m * z)⁻¹ * (z * m) = ⁅z, m⁆ := by
      rw [e, ← hzc]
      exact inv_mul_cancel_left _ _
    rw [e2]
    exact hc
  rw [Group.IsPerfect.center_quotient_center_eq_bot] at hcen
  exact (QuotientGroup.eq_one_iff z).1 (Subgroup.mem_bot.1 hcen)

section

open Equiv
variable {X : Type} [Group X]

theorem k32_eq_one_of_trivial_mod_center [Group.IsPerfect X] (σ : MulAut X)
    (hσ : ∀ x : X, σ x * x⁻¹ ∈ Subgroup.center X) : σ = 1 := by
  let f : X →* Subgroup.center X :=
    { toFun := fun x => ⟨σ x * x⁻¹, hσ x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change σ (x * y) * (x * y)⁻¹ = (σ x * x⁻¹) * (σ y * y⁻¹)
        have hc := Subgroup.mem_center_iff.mp (hσ y) x⁻¹
        calc σ (x * y) * (x * y)⁻¹ = σ x * ((σ y * y⁻¹) * x⁻¹) := by rw [map_mul]; group
          _ = σ x * (x⁻¹ * (σ y * y⁻¹)) := by rw [hc]
          _ = (σ x * x⁻¹) * (σ y * y⁻¹) := by group }
  have hker := Group.Abelianization.commutator_le_ker f
  rw [Group.IsPerfect.commutator_eq_top] at hker
  ext x
  have h1 := hker (Subgroup.mem_top x)
  rw [MonoidHom.mem_ker] at h1
  have h2 : σ x * x⁻¹ = 1 := congrArg Subtype.val h1
  rw [MulAut.one_apply]
  exact mul_inv_eq_one.mp h2

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem le_commutator_of_isPerfect {B : Subgroup G} (hB : Group.IsPerfect B) :
    B ≤ commutator G := by
  rw [← Subgroup.isPerfect_iff.mp hB, _root_.commutator_def]
  exact Subgroup.commutator_mono le_top le_top

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPerfect_subgroupOf {K H : Subgroup G} (hKH : K ≤ H) (hK : ⁅K, K⁆ = K) :
    Group.IsPerfect ↥(K.subgroupOf H) := by
  rw [Subgroup.isPerfect_iff]
  apply Subgroup.map_injective H.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hKH, hK]

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem commutator_eq_self_of_perfect {X : Subgroup G} (h : Group.IsPerfect X) :
    ⁅X, X⁆ = X := by
  have h' := congrArg (map X.subtype) (Group.isPerfect_def.1 h)
  rwa [commutator_def, map_commutator, ← MonoidHom.range_eq_map, range_subtype] at h'

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem isPerfect_of_simple [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a) :
    Group.IsPerfect G := by
  refine ⟨?_⟩
  rcases (inferInstance : (commutator G).Normal).eq_bot_or_eq_top with h | h
  · obtain ⟨a, b, hab⟩ := hnonab
    have hcomm := isMulCommutative_iff.mp ((commutator_eq_bot_iff G).mp h)
    exact (hab (hcomm a b)).elim
  · exact h

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem isPerfect_of_comm_eq {C : Subgroup G} (hperf : ⁅C, C⁆ = C) : Group.IsPerfect C := by
  rw [Group.isPerfect_def]
  apply Subgroup.map_injective C.subtype_injective
  rw [map_subtype_commutator, hperf, ← MonoidHom.range_eq_map, range_subtype]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem mem_center_of_forall_commutator_mem_center [Group.IsPerfect G] {g : G}
    (h : ∀ y, ⁅g, y⁆ ∈ Subgroup.center G) : g ∈ Subgroup.center G := by
  have h2 : g ∈ Subgroup.upperCentralSeries G 2 := by
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    rw [Subgroup.upperCentralSeries_one]
    exact h y
  rwa [Group.IsPerfect.upperCentralSeries_eq_center G (by norm_num)] at h2

end

section

open scoped commutatorElement
variable {G : Type*} {H : Type*} [Group G] [Group H]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPerfect_of_comm_eq_self {D : Subgroup G} (hD : ⁅D, D⁆ = D) : Group.IsPerfect ↥D := by
  refine ⟨Subgroup.map_injective D.subtype_injective ?_⟩
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype, hD]

end

section

variable {G : Type} [Group G]

theorem isPerfect_sSup_of_forall_isPerfect {S : Set (Subgroup G)}
    (h : ∀ M ∈ S, Group.IsPerfect M) : Group.IsPerfect (sSup S : Subgroup G) := by
  rw [Subgroup.isPerfect_iff]
  refine le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb => ?_) (sSup_le fun M hM => ?_)
  · rw [commutatorElement_def]
    exact (sSup S).mul_mem ((sSup S).mul_mem ((sSup S).mul_mem ha hb) ((sSup S).inv_mem ha))
      ((sSup S).inv_mem hb)
  · calc M = ⁅M, M⁆ := (Subgroup.isPerfect_iff.mp (h M hM)).symm
      _ ≤ ⁅sSup S, sSup S⁆ := Subgroup.commutator_mono (le_sSup hM) (le_sSup hM)

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPerfect_sup {X Z : Subgroup G} (hX : Group.IsPerfect ↥X) (hZ : Group.IsPerfect ↥Z) :
    Group.IsPerfect ↥(X ⊔ Z) := by
  rw [Subgroup.isPerfect_iff] at hX hZ ⊢
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [Subgroup.commutator_le]
    intro x hx z hz
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hz) (inv_mem hx)) (inv_mem hz)
  · calc X = ⁅X, X⁆ := hX.symm
      _ ≤ ⁅X ⊔ Z, X ⊔ Z⁆ := Subgroup.commutator_mono le_sup_left le_sup_left
  · calc Z = ⁅Z, Z⁆ := hZ.symm
      _ ≤ ⁅X ⊔ Z, X ⊔ Z⁆ := Subgroup.commutator_mono le_sup_right le_sup_right

end

section

variable {K : Type*} {S : Type*} [Group K] [Group S]

theorem eq_top_of_map_eq_top_central [Group.IsPerfect K] (ρ : K →* S)
    (hker : ρ.ker ≤ Subgroup.center K) {H : Subgroup K} (h : H.map ρ = ⊤) : H = ⊤ := by
  have hdec : ∀ g : K, ∃ h₀ ∈ H, ∃ z ∈ Subgroup.center K, g = h₀ * z := by
    intro g
    have : ρ g ∈ H.map ρ := by rw [h]; exact Subgroup.mem_top _
    obtain ⟨h₀, hh₀, e⟩ := this
    refine ⟨h₀, hh₀, h₀⁻¹ * g, hker ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  have hcomm : commutator K ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := hdec g₁
    obtain ⟨a₂, ha₂, z₂, hz₂, rfl⟩ := hdec g₂
    have c1 := Subgroup.mem_center_iff.mp hz₁
    have c2 := Subgroup.mem_center_iff.mp hz₂
    have e : a₁ * z₁ * (a₂ * z₂) * (a₁ * z₁)⁻¹ * (a₂ * z₂)⁻¹ = a₁ * a₂ * a₁⁻¹ * a₂⁻¹ := by
      calc a₁ * z₁ * (a₂ * z₂) * (a₁ * z₁)⁻¹ * (a₂ * z₂)⁻¹
          = a₁ * (z₁ * (a₂ * z₂)) * z₁⁻¹ * a₁⁻¹ * z₂⁻¹ * a₂⁻¹ := by group
        _ = a₁ * (a₂ * z₂ * z₁) * z₁⁻¹ * a₁⁻¹ * z₂⁻¹ * a₂⁻¹ := by rw [← c1 (a₂ * z₂)]
        _ = a₁ * a₂ * (z₂ * a₁⁻¹) * z₂⁻¹ * a₂⁻¹ := by group
        _ = a₁ * a₂ * (a₁⁻¹ * z₂) * z₂⁻¹ * a₂⁻¹ := by rw [← c2 a₁⁻¹]
        _ = a₁ * a₂ * a₁⁻¹ * a₂⁻¹ := by group
    rw [commutatorElement_def, e]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha₁ ha₂) (H.inv_mem ha₁)) (H.inv_mem ha₂)
  rw [eq_top_iff, ← Group.IsPerfect.commutator_eq_top (G := K)]
  exact hcomm

end

section

variable {M : Type*} [Group M]

theorem le_derivedSeries_of_isPerfect {H : Subgroup M} (hH : Group.IsPerfect H) (m : ℕ) :
    H ≤ Subgroup.derivedSeries M m := by
  induction m with
  | zero => exact le_top
  | succ m ih =>
    rw [Subgroup.derivedSeries_succ]
    calc H = ⁅H, H⁆ := (Subgroup.isPerfect_iff.1 hH).symm
      _ ≤ ⁅Subgroup.derivedSeries M m, Subgroup.derivedSeries M m⁆ := Subgroup.commutator_mono ih ih

end

section

universe u

theorem a6grp_perfect_map_one {G H : Type*} [Group G] [Group H] [Group.IsSolvable H]
    [Group.IsPerfect G] (f : G →* H) (g : G) : f g = 1 := by
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have hsub : Subsingleton f.range := by
    by_contra h
    have : Nontrivial f.range := not_subsingleton_iff_nontrivial.mp h
    exact Group.IsPerfect.not_isSolvable f.range inferInstance
  have h1 : (⟨f g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩ : f.range) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val h1

lemma commutator_range_eq_self_E07 {G H : Type} [Group G] [Group H] (f : G →* H)
    (hG : Group.IsPerfect G) : ⁅f.range, f.range⁆ = f.range := by
  have : Group.IsPerfect G := hG
  exact Subgroup.isPerfect_iff.mp (Group.IsPerfect.range f)

open scoped commutatorElement in
theorem cqEquiv_of_cover
    {G H : Type*} [Group G] [Group H] [Group.IsPerfect G]
    (φ : G →* H) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G) :
    Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H) := by
  let ψ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' _).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ
  have hkerψ : ψ.ker = Subgroup.center G := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx1 : ψ x = 1 := MonoidHom.mem_ker.mp hx
      have hxH : φ x ∈ Subgroup.center H := by
        change (QuotientGroup.mk (φ x) : H ⧸ Subgroup.center H) = 1 at hx1
        exact (QuotientGroup.eq_one_iff (φ x)).mp hx1
      have hmem : ∀ y : G, ⁅x, y⁆ ∈ Subgroup.center G := by
        intro y
        apply hker
        rw [MonoidHom.mem_ker, map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          ((Subgroup.mem_center_iff.mp hxH) (φ y)).symm
      have hZ2 : Subgroup.upperCentralSeries G 2 = Subgroup.center G := by
        rw [show (2 : ℕ) = 1 + 1 from rfl,
          ← Subgroup.comap_upperCentralSeries_quotient_center (G := G) 1,
          Subgroup.upperCentralSeries_one, Group.IsPerfect.center_quotient_center_eq_bot,
          MonoidHom.comap_bot, QuotientGroup.ker_mk']
      have hxZ2 : x ∈ Subgroup.upperCentralSeries G 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.mem_upperCentralSeries_succ_iff,
          Subgroup.upperCentralSeries_one]
        exact hmem
      rwa [hZ2] at hxZ2
    · intro x hx
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk (φ x) : H ⧸ Subgroup.center H) = 1
      rw [QuotientGroup.eq_one_iff]
      exact Subgroup.map_center_le_center hφ (Subgroup.mem_map_of_mem φ hx)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)⟩

theorem derivedSeries_eq_top_of_perfect {X : Type} [Group X] (h : Group.IsPerfect X) (n : ℕ) :
    Subgroup.derivedSeries X n = ⊤ := by
  induction n with
  | zero => exact Subgroup.derivedSeries_zero X
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, ih]
    exact h.commutator_eq_top

theorem derived_map_eq_top {G H : Type*} [Group G] [Group H] [Group.IsPerfect H]
    (quotient : G →* H) (hsurjective : Function.Surjective quotient) :
    (commutator G).map quotient = ⊤ := by
  rw [commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective quotient hsurjective]
  exact Group.IsPerfect.commutator_eq_top

theorem eq_of_comp_eq_of_perfect {Y E Q : Type*} [Group Y] [Group E] [Group Q]
    [Group.IsPerfect Y] {π : E →* Q} (hcen : π.ker ≤ Subgroup.center E)
    {β₁ β₂ : Y →* E} (h : ∀ y, π (β₁ y) = π (β₂ y)) : β₁ = β₂ := by
  have hmem : ∀ x, β₁ x * (β₂ x)⁻¹ ∈ Subgroup.center E := fun x => hcen (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel])
  let γ : Y →* Subgroup.center E :=
    { toFun := fun x => ⟨β₁ x * (β₂ x)⁻¹, hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        have hc := Subgroup.mem_center_iff.1 (hmem y)
        change β₁ (x * y) * (β₂ (x * y))⁻¹ = β₁ x * (β₂ x)⁻¹ * (β₁ y * (β₂ y)⁻¹)
        rw [map_mul, map_mul, mul_inv_rev]
        calc β₁ x * β₁ y * ((β₂ y)⁻¹ * (β₂ x)⁻¹)
            = β₁ x * ((β₁ y * (β₂ y)⁻¹) * (β₂ x)⁻¹) := by group
          _ = β₁ x * ((β₂ x)⁻¹ * (β₁ y * (β₂ y)⁻¹)) := by rw [← hc]
          _ = β₁ x * (β₂ x)⁻¹ * (β₁ y * (β₂ y)⁻¹) := by group) }
  have hγ : ∀ x, γ x = 1 := by
    intro x
    have hx : x ∈ commutator Y := by
      rw [Group.IsPerfect.commutator_eq_top]
      trivial
    exact Group.Abelianization.commutator_le_ker γ hx
  ext x
  have := congrArg Subtype.val (hγ x)
  simp only [γ, MonoidHom.coe_mk, OneHom.coe_mk, OneMemClass.coe_one] at this
  exact mul_inv_eq_one.1 this

theorem eq_one_of_commute_image {K H : Type*} [Group K] [Group.IsPerfect K] [Group H]
    (f : K →* H) (hf : ∀ a b : K, f a * f b = f b * f a) : f = 1 := by
  have hker : commutator K ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hf a b
  rw [Group.IsPerfect.commutator_eq_top] at hker
  ext k
  exact hker (Subgroup.mem_top k)

open Subgroup in
theorem eq_one_of_forall_mem_center {C : Type} [Group C] (hC : Group.IsPerfect C)
    (β : MulAut C) (hβ : ∀ c : C, c⁻¹ * β c ∈ center C) : β = 1 := by
  let ζ : C →* center C :=
    { toFun := fun c => ⟨c⁻¹ * β c, hβ c⟩
      map_one' := by ext; simp
      map_mul' := fun c d => by
        apply Subtype.ext
        have hc : c⁻¹ * β c ∈ center C := hβ c
        have h1 := Subgroup.mem_center_iff.mp hc d⁻¹
        calc (c * d)⁻¹ * β (c * d) = d⁻¹ * (c⁻¹ * β c) * β d := by simp [mul_assoc]
          _ = (c⁻¹ * β c) * d⁻¹ * β d := by rw [h1]
          _ = _ := by simp [mul_assoc] }
  have hker : commutator C ≤ ζ.ker := Group.Abelianization.commutator_le_ker ζ
  rw [hC.commutator_eq_top] at hker
  ext c
  have : ζ c = 1 := MonoidHom.mem_ker.mp (hker (Subgroup.mem_top c))
  have h2 : c⁻¹ * β c = 1 := congrArg Subtype.val this
  have : β c = c := by
    have := congrArg (fun z => c * z) h2
    simpa using this
  simpa using this

theorem eq_one_of_isPGroup_range {K H : Type*} [Group K] [Finite K] [Group.IsPerfect K]
    [Group H] (f : K →* H) {p : ℕ} [Fact p.Prime] (hf : IsPGroup p f.range) : f = 1 := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (MonoidHom.ext h)
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Nontrivial f.range :=
    ⟨⟨⟨f k, k, rfl⟩, 1, fun h => hk (congrArg Subtype.val h)⟩⟩
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Group.IsNilpotent f.range := hf.isNilpotent
  exact Group.IsPerfect.not_isNilpotent f.range this

theorem eq_one_of_perfect_of_commutative {G A : Type*} [Group G] [Group A] (hP : Group.IsPerfect G)
    (hA : ∀ a b : A, a * b = b * a) (φ : G →* A) : ∀ g, φ g = 1 := by
  have hφ : (⊤ : Subgroup G) ≤ φ.ker := by
    rw [← hP.commutator_eq_top]
    refine Subgroup.commutator_le.mpr fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, hA (φ a) (φ b),
      mul_inv_cancel_right, mul_inv_cancel]
  intro g
  exact MonoidHom.mem_ker.mp (hφ (Subgroup.mem_top g))

theorem eq_top_of_forall_eq_mul_center {X : Type*} [Group X] (hperf : Group.IsPerfect X)
    {K : Subgroup X} (h : ∀ x : X, ∃ k ∈ K, ∃ z ∈ Subgroup.center X, x = k * z) : K = ⊤ := by
  have hc : ∀ z ∈ Subgroup.center X, ∀ g : X, Commute z g := fun z hz g =>
    (Subgroup.mem_center_iff.mp hz g).symm
  rw [eq_top_iff, ← hperf.commutator_eq_top, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  obtain ⟨k₁, hk₁, z₁, hz₁, rfl⟩ := h a
  obtain ⟨k₂, hk₂, z₂, hz₂, rfl⟩ := h b
  rw [commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_commute.mpr (hc z₁ hz₁ _), mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_commute.mpr (hc z₂ hz₂ k₁).symm, mul_one, mul_inv_cancel_right,
    commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hk₁ hk₂) (K.inv_mem hk₁)) (K.inv_mem hk₂)

theorem eq_top_of_index_le_four {L : Type*} [Group L] [Finite L] [Group.IsPerfect L]
    {H : Subgroup L} (hH : H.index ≤ 4) : H = ⊤ := by
  classical
  have hcard : Nat.card (L ⧸ H) ≤ 4 := hH
  have hsolv : Group.IsSolvable (Equiv.Perm (L ⧸ H)) := Equiv.Perm.isSolvable hcard
  let φ : L →* Equiv.Perm (L ⧸ H) := MulAction.toPermHom L (L ⧸ H)
  obtain ⟨n, hn⟩ := hsolv.solvable
  have h1 : (Subgroup.derivedSeries L n).map φ ≤
      Subgroup.derivedSeries (Equiv.Perm (L ⧸ H)) n :=
    Subgroup.map_derivedSeries_le_derivedSeries φ n
  rw [Group.IsPerfect.derivedSeries_eq_top, hn] at h1
  have htop : ∀ g : L, φ g = 1 := by
    intro g
    have : φ g ∈ Subgroup.map φ (⊤ : Subgroup L) := ⟨g, Subgroup.mem_top g, rfl⟩
    exact Subgroup.mem_bot.mp (h1 this)
  rw [eq_top_iff]
  intro g _
  have hg : φ g = 1 := htop g
  have h2 : g • (((1 : L) : L ⧸ H)) = ((1 : L) : L ⧸ H) := by
    have := congrArg (fun π : Equiv.Perm (L ⧸ H) => π (((1 : L) : L ⧸ H))) hg
    simpa [φ] using this
  have h3 : ((g : L) : L ⧸ H) = ((1 : L) : L ⧸ H) := by
    simpa [MulAction.Quotient.smul_mk] using h2
  have h4 := QuotientGroup.eq.mp h3
  simpa using H.inv_mem h4

theorem eq_top_of_isPGroup_quotient_of_isPerfect {X : Type*} [Group X] [Finite X]
    (hperf : Group.IsPerfect X) (N : Subgroup X) [N.Normal]
    (h : IsPGroup 2 (X ⧸ N)) : N = ⊤ := by
  have : Group.IsPerfect X := hperf
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hNt
  have : Nontrivial (X ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNt
  exact Group.IsPerfect.not_isNilpotent (X ⧸ N) h.isNilpotent

theorem eq_top_of_isSubnormal_of_sup_eq_top {P : Type*} [Group P] [Group.IsPerfect P]
    {K M : Subgroup P} (hK : K.IsSubnormal) (hM : M.Normal) (hMs : Group.IsSolvable M)
    (hKM : K ⊔ M = ⊤) : K = ⊤ := by
  revert hKM
  induction hK with
  | top => intro _; rfl
  | step K T hKT hT hN ih =>
    intro hKM
    have hTM : T ⊔ M = ⊤ := by
      rw [eq_top_iff, ← hKM]
      exact sup_le_sup_right hKT M
    have hT' : T = ⊤ := ih hTM
    subst hT'
    have hKn : K.Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hKT, top_le_iff,
        Subgroup.normalizer_eq_top_iff] at hN
      exact hN
    have hf : Function.Surjective ((QuotientGroup.mk' K).comp M.subtype) := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg : g ∈ K ⊔ M := by
        rw [hKM]
        exact Subgroup.mem_top g
      obtain ⟨k, hk, m, hm, rfl⟩ := (Subgroup.mem_sup_of_normal_right (s := K) (t := M)).mp hg
      refine ⟨⟨m, hm⟩, ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hKn.conj_mem' k hk m
    have hsolv : Group.IsSolvable (P ⧸ K) := Group.isSolvable_of_surjective hf
    have hsub : Subsingleton (P ⧸ K) := by
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      exact Group.IsPerfect.not_isSolvable (P ⧸ K) hsolv
    refine top_le_iff.mp fun g _ => ?_
    have h1 : (g : P ⧸ K) = ((1 : P) : P ⧸ K) := Subsingleton.elim _ _
    rw [QuotientGroup.eq] at h1
    simpa using h1

theorem eq_top_of_solvable_quotient {Y : Type*} [Group Y] [Group.IsPerfect Y] {N : Subgroup Y}
    [N.Normal] (h : Group.IsSolvable (Y ⧸ N)) : N = ⊤ := by
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra hall
    exact hne (eq_top_iff.2 fun g _ => by_contra fun hg => hall ⟨g, hg⟩)
  have : Nontrivial (Y ⧸ N) :=
    ⟨⟨QuotientGroup.mk g, 1, fun h' => hg ((QuotientGroup.eq_one_iff g).1 h')⟩⟩
  exact Group.IsPerfect.not_isSolvable (Y ⧸ N) h

theorem exists_mul_ne_mul_of_simple_perfect {Q : Type*} [Group Q] [IsSimpleGroup Q]
    [Group.IsPerfect Q] : ∃ a b : Q, a * b ≠ b * a := by
  by_contra hc
  push Not at hc
  exact Group.IsPerfect.not_isMulCommutative Q ⟨⟨fun a b => hc a b⟩⟩

theorem isPerfect_map_conj {H : Type*} [Group H] {X : Subgroup H} (hX : Group.IsPerfect ↥X)
    (g : H) : Group.IsPerfect ↥(X.map (MulAut.conj g).toMonoidHom) := by
  have := hX
  exact Group.IsPerfect.map _

lemma isPerfect_of_isSimpleGroup_of_not_comm {A : Type*} [Group A] (hA : IsSimpleGroup A)
    (hnc : ¬ ∀ a b : A, a * b = b * a) : Group.IsPerfect A := by
  rw [Group.isPerfect_def]
  rcases hA.eq_bot_or_eq_top_of_normal (commutator A) with h | h
  · exfalso
    have : IsMulCommutative A := (commutator_eq_bot_iff A).mp h
    exact hnc fun a b => mul_comm a b
  · exact h

lemma isPerfect_of_simple_card_sixty {X : Type*} [Group X] [IsSimpleGroup X]
    (hcard : Nat.card X = 60) : Group.IsPerfect X := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (commutator X) with h | h
  · exfalso
    have hcomm : IsMulCommutative X := (commutator_eq_bot_iff X).mp h
    have := hcomm
    have hp : Nat.Prime (Nat.card X) := (Group.is_simple_iff_prime_card).mp inferInstance
    rw [hcard] at hp
    exact absurd hp (by norm_num)
  · exact Group.IsPerfect.mk h

theorem j217_center_eq_bot_of_equiv_simple {X S : Type} [Group X] [Group S] [IsSimpleGroup S]
    (hperf : Group.IsPerfect X) (θ : X ≃* S) : Subgroup.center X = ⊥ := by
  have hmap : ((Subgroup.center X).map θ.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance θ.toMonoidHom θ.surjective
  have := hmap
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((Subgroup.center X).map θ.toMonoidHom) with h | h
  · exact (Subgroup.map_eq_bot_iff_of_injective _ θ.injective).mp h
  · exfalso
    have hX : Subgroup.center X = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have : θ x ∈ (Subgroup.center X).map θ.toMonoidHom := by
        rw [h]; exact Subgroup.mem_top _
      obtain ⟨y, hy, hyx⟩ := this
      have : y = x := θ.injective hyx
      rwa [← this]
    have hc : commutator X = ⊥ := (commutator_eq_bot_iff_center_eq_top X).mpr hX
    have h1 := Group.IsPerfect.commutator_eq_top (G := X)
    rw [hc] at h1
    obtain ⟨s, hs⟩ := exists_ne (1 : S)
    have : θ.symm s ∈ (⊤ : Subgroup X) := Subgroup.mem_top _
    rw [← h1, Subgroup.mem_bot] at this
    exact hs (by simpa using congrArg θ this)

theorem ker_le_of_perfect {X : Type*} [Group X] [Group.IsPerfect X] {N : Subgroup X}
    [N.Normal] (hN : Group.IsSolvable N) (hsimple : IsSimpleGroup (X ⧸ N)) {M : Type*} [Monoid M]
    (ρ : X →* M) (hρ : ∃ x, ρ x ≠ 1) : ρ.ker ≤ N := by
  by_contra hK
  have hnorm : (ρ.ker.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map ρ.normal_ker _ (QuotientGroup.mk'_surjective N)
  have hsup : ρ.ker ⊔ N = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (ρ.ker.map (QuotientGroup.mk' N)) with h | h
    · exact absurd (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h) hK
    · rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, h, Subgroup.comap_top]
  have hg : Function.Surjective ((QuotientGroup.mk' ρ.ker).comp N.subtype) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q
    obtain ⟨k, hk, n, hn, rfl⟩ :=
      Subgroup.mem_sup_of_normal_left.1 (hsup ▸ Subgroup.mem_top x)
    refine ⟨⟨n, hn⟩, ?_⟩
    simp [(QuotientGroup.eq_one_iff k).2 hk]
  have : Group.IsSolvable N := hN
  have : Group.IsSolvable (X ⧸ ρ.ker) := Group.isSolvable_of_surjective hg
  have : Nontrivial (X ⧸ ρ.ker) := by
    obtain ⟨x, hx⟩ := hρ
    refine ⟨⟨QuotientGroup.mk' ρ.ker x, 1, fun h => hx ?_⟩⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, MonoidHom.mem_ker] at h
    exact h
  exact Group.IsPerfect.not_isSolvable (X ⧸ ρ.ker) inferInstance

theorem l02qf1_noncomm_of_perfect {R : Type} [Group R] [Nontrivial R]
    [Group.IsPerfect R] : ∃ a b : R, a * b ≠ b * a := by
  by_contra hcon
  push Not at hcon
  exact Group.IsPerfect.not_isMulCommutative R (IsMulCommutative.of_comm hcon)

lemma le_ker_of_isPerfect_of_isSolvable {G Q : Type*} [Group G] [Group Q] [Group.IsSolvable Q]
    (H : Subgroup G) [Group.IsPerfect H] (f : G →* Q) : H ≤ f.ker := by
  have : Group.IsPerfect (H.map f) := Group.IsPerfect.map f
  have : Subsingleton (H.map f) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    exact Group.IsPerfect.not_isSolvable (H.map f) inferInstance
  rw [← Subgroup.map_eq_bot_iff]
  exact Subgroup.eq_bot_of_subsingleton _

theorem le_of_isPerfect_of_card_quotient {C : Type*} [Group C] [Finite C] {F K : Subgroup C}
    [F.Normal] {n : ℕ} (hq : Nat.card (C ⧸ F) = 2 ^ n) (hK : Group.IsPerfect K) : K ≤ F := by
  have hp : IsPGroup 2 (C ⧸ F) := IsPGroup.of_card hq
  have : Group.IsNilpotent (C ⧸ F) := hp.isNilpotent
  have hmap : Group.IsPerfect (K.map (QuotientGroup.mk' F)) := Group.IsPerfect.map _
  by_contra hnot
  have hne : K.map (QuotientGroup.mk' F) ≠ ⊥ := by
    rw [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hnot
  have : Nontrivial (K.map (QuotientGroup.mk' F)) := (Subgroup.nontrivial_iff_ne_bot _).2 hne
  exact Group.IsPerfect.not_isSolvable (K.map (QuotientGroup.mk' F)) inferInstance

theorem lr2h2_eq_one_of_forall_mul_inv_mem_center {S : Type*} [Group S]
    [Group.IsPerfect S] {τ : MulAut S} (h : ∀ s : S, τ s * s⁻¹ ∈ Subgroup.center S) :
    τ = 1 := by
  let z : S →* S :=
    { toFun := fun s => τ s * s⁻¹
      map_one' := by simp
      map_mul' := fun s t => by
        have ht : (τ t * t⁻¹) * s⁻¹ = s⁻¹ * (τ t * t⁻¹) :=
          ((Subgroup.mem_center_iff.mp (h t)) s⁻¹).symm
        calc τ (s * t) * (s * t)⁻¹
            = τ s * (τ t * t⁻¹) * s⁻¹ := by rw [map_mul]; group
          _ = τ s * ((τ t * t⁻¹) * s⁻¹) := by group
          _ = τ s * (s⁻¹ * (τ t * t⁻¹)) := by rw [ht]
          _ = (τ s * s⁻¹) * (τ t * t⁻¹) := by group }
  have hzc : ∀ s, z s ∈ Subgroup.center S := h
  have hcomm : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ ≤ z.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    have hab := (Subgroup.mem_center_iff.mp (hzc a)) (z b)
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact hab.symm
  have htop : ⁅(⊤ : Subgroup S), (⊤ : Subgroup S)⁆ = ⊤ := Group.IsPerfect.commutator_eq_top
  rw [htop] at hcomm
  refine MulEquiv.ext fun s => ?_
  have hs : z s = 1 := hcomm (Subgroup.mem_top s)
  change τ s * s⁻¹ = 1 at hs
  rw [MulAut.one_apply]
  exact eq_of_mul_inv_eq_one hs

open scoped commutatorElement in
open Subgroup in
theorem mem_center_of_commutator_mem_central {A : Type*} [Group A] [Group.IsPerfect A]
    {N : Subgroup A} (hN : N ≤ Subgroup.center A) {g : A} (hg : ∀ h : A, ⁅g, h⁆ ∈ N) :
    g ∈ Subgroup.center A := by
  have h1 : QuotientGroup.mk' (Subgroup.center A) g ∈
      Subgroup.center (A ⧸ Subgroup.center A) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have h2 : QuotientGroup.mk' (Subgroup.center A) ⁅g, h⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hN (hg h))
    rw [map_commutatorElement] at h2
    exact (commutatorElement_eq_one_iff_mul_comm.mp h2).symm
  rw [Group.IsPerfect.center_quotient_center_eq_bot A, Subgroup.mem_bot] at h1
  exact (QuotientGroup.eq_one_iff _).mp h1

open Subgroup in
theorem mem_center_of_commutators_central' {Q : Type} [Group Q]
    (hperf : Group.IsPerfect Q) {a : Q}
    (h : ∀ b : Q, a * b * a⁻¹ * b⁻¹ ∈ center Q) : a ∈ center Q := by
  have hmem : (a : Q ⧸ center Q) ∈ center (Q ⧸ center Q) := by
    rw [Subgroup.mem_center_iff]
    intro g
    induction g using QuotientGroup.induction_on with
    | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hc : a * b⁻¹ * a⁻¹ * b ∈ center Q := by simpa using h b⁻¹
      have hc' : (a * b⁻¹ * a⁻¹ * b)⁻¹ ∈ center Q := (center Q).inv_mem hc
      have e1 : (a * b⁻¹ * a⁻¹ * b)⁻¹ = b⁻¹ * a * b * a⁻¹ := by group
      rw [e1] at hc'
      have e2 : (b * a)⁻¹ * (a * b) = a⁻¹ * (b⁻¹ * a * b * a⁻¹) * a := by group
      rw [e2, (Subgroup.mem_center_iff.mp hc') a⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      exact hc'
  rw [Group.IsPerfect.center_quotient_center_eq_bot Q, Subgroup.mem_bot,
    QuotientGroup.eq_one_iff] at hmem
  exact hmem

open scoped Pointwise commutatorElement BigOperators in
theorem monoidHom_eq_one_of_perfect_abelian
    {G A : Type u} [Group G] [Group A]
    (hG : Group.IsPerfect G) (hA : IsMulCommutative A) (f : G →* A) :
    f = 1 := by
  apply MonoidHom.ext
  intro x
  have hx : x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
    have htop : Group.IsPerfect (↥(⊤ : Subgroup G)) := by
      let : Group.IsPerfect G := hG
      infer_instance
    have hcomm : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ :=
      (Subgroup.isPerfect_iff (H := (⊤ : Subgroup G))).mp htop
    rw [hcomm]
    trivial
  rw [Subgroup.commutator_def] at hx
  refine Subgroup.closure_induction (p := fun y _hy => f y = 1) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨g₁, _hg₁, g₂, _hg₂, rfl⟩
    rw [map_commutatorElement]
    exact (commutatorElement_eq_one_iff_mul_comm).2
      ((IsMulCommutative.is_comm (M := A)).comm (f g₁) (f g₂))
  · simp
  · intro a b _ha _hb ha hb
    rw [map_mul, ha, hb, mul_one]
  · intro a _ha ha
    rw [map_inv, ha, inv_one]

theorem noncomm_of_perfect_nontrivial (G : Type) [Group G] [Nontrivial G] [Group.IsPerfect G] :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra h
  push Not at h
  exact Group.IsPerfect.not_isMulCommutative G ⟨⟨fun a b => h a b⟩⟩

theorem not_isPerfect_of_mulEquiv_perm {K : Type} [Group K] {m : ℕ} (hm : 2 ≤ m)
    (θ : K ≃* Equiv.Perm (Fin m)) : ¬ Group.IsPerfect K := by
  intro hK
  have hPerm : Group.IsPerfect (Equiv.Perm (Fin m)) :=
    Group.IsPerfect.ofSurjective (f := θ.toMonoidHom) θ.surjective
  have hsign : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin m) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      exact ⟨Equiv.swap _ _, Equiv.Perm.sign_swap hne⟩
  have hZ : Group.IsPerfect ℤˣ := Group.IsPerfect.ofSurjective hsign
  have : IsMulCommutative ℤˣ := ⟨⟨fun a b => mul_comm a b⟩⟩
  have : Subsingleton ℤˣ := Group.IsPerfect.subsingleton_of_isMulCommutative
  have h1 : (-1 : ℤˣ) = 1 := Subsingleton.elim _ _
  have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) h1
  norm_num at h2

theorem not_isPerfect_of_surjective_comm {X A : Type*} [Group X] [CommGroup A]
    [Nontrivial A] (φ : X →* A) (hφ : Function.Surjective φ) : ¬ Group.IsPerfect X := by
  intro hperf
  have hle := Group.Abelianization.commutator_le_ker φ
  rw [@Group.IsPerfect.commutator_eq_top _ _ hperf, top_le_iff] at hle
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨x, rfl⟩ := hφ a
  exact ha ((MonoidHom.mem_ker).mp (hle ▸ Subgroup.mem_top x))

theorem not_isPerfect_perm_five : ¬ Group.IsPerfect (Equiv.Perm (Fin 5)) := by
  intro h
  have h1 : commutator (Equiv.Perm (Fin 5)) ≤ alternatingGroup (Fin 5) :=
    alternatingGroup.commutator_perm_le
  rw [h.commutator_eq_top] at h1
  have h2 : Equiv.swap (0 : Fin 5) 1 ∈ alternatingGroup (Fin 5) := h1 (Subgroup.mem_top _)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at h2
  exact absurd h2 (by decide)

theorem not_isPerfect_perm_three : ¬ Group.IsPerfect (Equiv.Perm (Fin 3)) := by
  intro h
  have : Group.IsPerfect ℤˣ := Group.IsPerfect.ofSurjective (Equiv.Perm.sign_surjective (Fin 3))
  have : Subsingleton ℤˣ := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact absurd (Subsingleton.elim (1 : ℤˣ) (-1)) (by decide)

theorem not_isSolvable_of_perfect_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (hH : Group.IsPerfect H) (hne : H ≠ ⊥) : ¬ Group.IsSolvable H := by
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).2 hne
  exact Group.IsPerfect.not_isSolvable H

open Matrix in
theorem perfect_central_automorphism_eq
    {E : Type u} [Group E]
    (hperf : Group.IsPerfect E) (α β : E ≃* E)
    (hdelta : ∀ x : E, α x * (β x)⁻¹ ∈ Subgroup.center E) :
    α = β := by
  apply MulEquiv.ext
  intro x
  let : Bracket E E := commutatorElement
  have hcomm : ∀ a b : E, α ⁅a, b⁆ = β ⁅a, b⁆ := by
    intro a b
    have hza := Subgroup.mem_center_iff.mp (hdelta a)
    have hzb := Subgroup.mem_center_iff.mp (hdelta b)
    have htarget : ⁅α a, α b⁆ = ⁅β a, β b⁆ := by
      rw [show α a = (α a * (β a)⁻¹) * β a by group,
        show α b = (α b * (β b)⁻¹) * β b by group]
      let za : E := α a * (β a)⁻¹
      let zb : E := α b * (β b)⁻¹
      have hza_center : za ∈ Subgroup.center E := by simpa [za] using hdelta a
      have hzb_center : zb ∈ Subgroup.center E := by simpa [zb] using hdelta b
      have hleft : ∀ z x y : E, z ∈ Subgroup.center E →
          ⁅z * x, y⁆ = ⁅x, y⁆ := by
        intro z x y hz
        rw [commutatorElement_mul_left_eq_conj_mul]
        have hzy : ⁅z, y⁆ = 1 := by
          rw [commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_center_iff.mp hz y).symm
        have hzc : z * ⁅x, y⁆ * z⁻¹ = ⁅x, y⁆ := by
          rw [(Subgroup.mem_center_iff.mp hz ⁅x, y⁆).symm]
          simp
        rw [hzy, hzc]
        simp
      have hright : ∀ z x y : E, z ∈ Subgroup.center E →
          ⁅x, y * z⁆ = ⁅x, y⁆ := by
        intro z x y hz
        rw [commutatorElement_mul_right_eq_mul_conj]
        have hxy : ⁅x, z⁆ = 1 := by
          rw [commutatorElement_eq_one_iff_mul_comm]
          exact Subgroup.mem_center_iff.mp hz x
        have hzc : z * ⁅x, y⁆ * z⁻¹ = ⁅x, y⁆ := by
          rw [(Subgroup.mem_center_iff.mp hz ⁅x, y⁆).symm]
          simp
        rw [hxy]
        simp [mul_assoc]
      rw [hleft za (β a) (zb * β b) hza_center]
      rw [show zb * β b = β b * zb by
        exact (Subgroup.mem_center_iff.mp hzb_center (β b)).symm]
      rw [hright zb (β a) (β b) hzb_center]
    simpa only [map_commutatorElement] using htarget
  have hx : x ∈ ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ := by
    have htop : Group.IsPerfect (↥(⊤ : Subgroup E)) := by
      let : Group.IsPerfect E := hperf
      infer_instance
    have hcommtop : ⁅(⊤ : Subgroup E), (⊤ : Subgroup E)⁆ = ⊤ :=
      (Subgroup.isPerfect_iff (H := (⊤ : Subgroup E))).mp htop
    rw [hcommtop]
    trivial
  rw [Subgroup.commutator_def] at hx
  refine Subgroup.closure_induction (p := fun y _hy => α y = β y)
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨a, _ha, b, _hb, rfl⟩
    exact hcomm a b
  · simp
  · intro a b _ha _hb ha hb
    rw [map_mul, ha, hb, map_mul]
  · intro a _ha ha
    rw [map_inv, ha, map_inv]

theorem perfect_hom_to_commutative_eq_one {Q : Type*} [Group Q] [Group.IsPerfect Q]
    {A : Type*} [CommGroup A] (f : Q →* A) : f = 1 := by
  rw [← MonoidHom.ker_eq_top_iff]
  refine eq_top_iff.mpr ?_
  rw [← (inferInstance : Group.IsPerfect Q).commutator_eq_top]
  exact Group.Abelianization.commutator_le_ker f

theorem perfect_le_closure_odd {P : Type} [Group P] [Finite P] (E : Subgroup P)
    (hE : Group.IsPerfect ↥E) :
    E ≤ Subgroup.closure {y : P | y ∈ E ∧ Odd (orderOf y)} := by
  classical
  set S : Set ↥E := {c : ↥E | Odd (orderOf c)} with hS
  set N : Subgroup ↥E := Subgroup.closure S with hN
  have hnorm : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      show Odd (orderOf (g * y * g⁻¹))
      have h1 : orderOf (g * y * g⁻¹) = orderOf y := by
        have := MulEquiv.orderOf_eq (MulAut.conj g) y
        simpa [MulAut.conj_apply] using this
      rw [h1]; exact hy
    | one => simp
    | mul x y hx hy ihx ihy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact N.mul_mem ihx ihy
    | inv x hx ih =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact N.inv_mem ih
  have h2 : IsPGroup 2 (↥E ⧸ N) := by
    intro q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, m, hm, hcm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
    refine ⟨a, ?_⟩
    have hordpow : orderOf (c ^ (2 ^ a)) = m := by
      rw [orderOf_pow_of_dvd (by positivity) ⟨m, hcm⟩, hcm,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hmem : c ^ 2 ^ a ∈ N := Subgroup.subset_closure (by
      show Odd (orderOf (c ^ 2 ^ a))
      rw [hordpow]; exact hm)
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hmem
  have hperfQ : Group.IsPerfect (↥E ⧸ N) :=
    Group.IsPerfect.ofSurjective (f := (QuotientGroup.mk' N)) (QuotientGroup.mk'_surjective N)
  have hnil : Group.IsNilpotent (↥E ⧸ N) := h2.isNilpotent
  have hsub : Subsingleton (↥E ⧸ N) := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact Group.IsPerfect.not_isNilpotent _ hnil
  have hNtop : N = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact (QuotientGroup.eq_one_iff c).mp (Subsingleton.elim _ _)
  have key : ∀ (c : ↥E), c ∈ N → (c : P) ∈ Subgroup.closure {y : P | y ∈ E ∧ Odd (orderOf y)} := by
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      refine ⟨y.2, ?_⟩
      have : orderOf (y : P) = orderOf y := Subgroup.orderOf_coe y
      rw [this]; exact hy
    | one => simp
    | mul x y hx hy ihx ihy => simpa using Subgroup.mul_mem _ ihx ihy
    | inv x hx ih => simpa using Subgroup.inv_mem _ ih
  intro y hy
  exact key ⟨y, hy⟩ (hNtop ▸ Subgroup.mem_top _)

theorem perfect_map_eq_one {Γ : Type*} [Group Γ] [Group.IsPerfect Γ] {M : Type*} [Group M]
    [IsMulCommutative M] (χ : Γ → M) (hχ : ∀ g h, χ (g * h) = χ g * χ h) : ∀ g, χ g = 1 := by
  let f : Γ →* M := MonoidHom.mk' χ hχ
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Subsingleton f.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  intro s
  have h : (⟨f s, s, rfl⟩ : f.range) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val h

theorem perfect_smul_eq_of_card_le_four {E S : Type*} [Group E] [Group.IsPerfect E]
    [MulAction E S] [Finite S] (hS : Nat.card S ≤ 4) (e : E) (s : S) : e • s = s := by
  have hsolv : Group.IsSolvable (Equiv.Perm S) := Equiv.Perm.isSolvable hS
  let f : E →* Equiv.Perm S := MulAction.toPermHom E S
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Group.IsSolvable f.range := inferInstance
  have : Subsingleton f.range := by
    by_contra h
    have : Nontrivial f.range := not_subsingleton_iff_nontrivial.mp h
    exact Group.IsPerfect.not_isSolvable f.range inferInstance
  have h1 : f e = 1 := by
    have : (⟨f e, e, rfl⟩ : f.range) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have h2 : (f e) s = e • s := rfl
  rw [← h2, h1]
  rfl

open scoped commutatorElement in
theorem pow_index_eq_one_of_central_of_perfect {H : Type*} [Group H] [Finite H]
    [Group.IsPerfect H] (B : Subgroup H) (hB : ∀ x y : B, x * y = y * x)
    {z : H} (hz : z ∈ Subgroup.center H) :
    z ^ B.index = 1 := by
  classical
  let _ : CommGroup B := { (inferInstance : Group B) with mul_comm := hB }
  let f : H →* B := MonoidHom.transfer (MonoidHom.id B)
  have hcomm : ∀ x y : H, f (⁅x, y⁆ : H) = 1 := by
    intro x y
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hker : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ f.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    exact MonoidHom.mem_ker.mpr (hcomm a b)
  have hc : (⊤ : Subgroup H) = ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ :=
    (Group.IsPerfect.commutator_eq_top (G := H)).symm
  have htop : (⊤ : Subgroup H) ≤ f.ker := by
    rw [hc]
    exact hker
  have hf1 : f z = 1 := MonoidHom.mem_ker.mp (htop (Subgroup.mem_top z))
  have key : ∀ (k : ℕ) (g₀ : H), g₀⁻¹ * z ^ k * g₀ ∈ B → g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have hzk : z ^ k ∈ Subgroup.center H := Subgroup.pow_mem _ hz k
    rw [Subgroup.mem_center_iff] at hzk
    rw [mul_assoc, ← hzk g₀, inv_mul_cancel_left]
  have hVz := MonoidHom.transfer_eq_pow (MonoidHom.id B) z key
  have h3 := congrArg Subtype.val (hVz.symm.trans hf1)
  simpa using h3

lemma pslB2d_hom_trivial_of_perfect {G A : Type} [Group G] [CommGroup A]
    [Group.IsPerfect G] (f : G →* A) : f = 1 := by
  rw [← MonoidHom.ker_eq_top_iff]
  apply top_le_iff.mp
  rw [← Group.IsPerfect.commutator_eq_top (G := G)]
  change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ f.ker
  rw [Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def, mul_comm (f a) (f b),
    mul_assoc (f b) (f a) ((f a)⁻¹), mul_inv_cancel (f a), mul_one, mul_inv_cancel (f b)]

lemma psuKg2_perfect_le_commutator {G : Type} [Group G] (H : Subgroup G)
    [Group.IsPerfect ↥H] : H ≤ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
  have htop : commutator ↥H = ⊤ := Group.IsPerfect.commutator_eq_top
  have hmap : Subgroup.map H.subtype (⊤ : Subgroup ↥H) = H := by
    ext x; simp [Subgroup.mem_map]
  calc H = Subgroup.map H.subtype (⊤ : Subgroup ↥H) := hmap.symm
    _ = Subgroup.map H.subtype (commutator ↥H) := by rw [htop]
    _ = ⁅H, H⁆ := Subgroup.map_subtype_commutator H
    _ ≤ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := Subgroup.commutator_mono le_top le_top

lemma s1611e3_commutator_prod {Z S : Type*} [CommGroup Z] [Group S]
    (hperf : Group.IsPerfect S) :
    commutator (Z × S × S) = (⊥ : Subgroup Z).prod ((⊤ : Subgroup S).prod (⊤ : Subgroup S)) := by
  rw [_root_.commutator_def]
  simp only [← Subgroup.top_prod_top]
  rw [Subgroup.commutator_prod_prod, Subgroup.commutator_prod_prod]
  simp only [show ⁅(⊤ : Subgroup Z), ⊤⁆ = ⊥ from commutator_eq_bot Z,
    show ⁅(⊤ : Subgroup S), ⊤⁆ = ⊤ from hperf.commutator_eq_top]

theorem s16c167_frame_isPerfect_prod {G G' : Type*} [Group G] [Group G'] (h : Group.IsPerfect G)
    (h' : Group.IsPerfect G') : Group.IsPerfect (G × G') := by
  rw [Group.isPerfect_def, commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
    ← commutator_def, ← commutator_def, h.commutator_eq_top, h'.commutator_eq_top]

theorem subsingleton_of_isPerfect_isPGroup {p : ℕ} [Fact p.Prime] {H : Type} [Group H] [Finite H]
    [Group.IsPerfect H] (hH : IsPGroup p H) : Subsingleton H := by
  by_contra hns
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hns
  exact Group.IsPerfect.not_isNilpotent H hH.isNilpotent

open scoped commutatorElement in
theorem thmc_mem_center_of_comm {E : Type} [Group E] [Group.IsPerfect E] {x : E}
    (hx : ∀ y : E, ⁅x, y⁆ ∈ Subgroup.center E) : x ∈ Subgroup.center E := by
  have hmul : ∀ u v : E, ⁅x, u * v⁆ = ⁅x, u⁆ * ⁅x, v⁆ := by
    intro u v
    have hcv : u * ⁅x, v⁆ * u⁻¹ = ⁅x, v⁆ := by
      rw [Subgroup.mem_center_iff.mp (hx v) u, mul_inv_cancel_right]
    calc ⁅x, u * v⁆ = ⁅x, u⁆ * (u * ⁅x, v⁆ * u⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅x, u⁆ * ⁅x, v⁆ := by rw [hcv]
  have hinv : ∀ w : E, ⁅x, w⁻¹⁆ = ⁅x, w⁆⁻¹ := by
    intro w
    have h1 := hmul w w⁻¹
    rw [mul_inv_cancel, commutatorElement_one_right] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have key : ∀ y z : E, Commute x ⁅y, z⁆ := by
    intro y z
    rw [← commutatorElement_eq_one_iff_commute, commutatorElement_def y z,
      hmul (y * z * y⁻¹) z⁻¹, hmul (y * z) y⁻¹, hmul y z, hinv y, hinv z]
    have hc : ⁅x, z⁆ * ⁅x, y⁆ = ⁅x, y⁆ * ⁅x, z⁆ := Subgroup.mem_center_iff.mp (hx y) _
    rw [← hc]
    group
  have hTop : (⊤ : Subgroup E) ≤ Subgroup.centralizer ({x} : Set E) := by
    rw [← Group.IsPerfect.commutator_eq_top (G := E)]
    refine Subgroup.commutator_le.mpr fun y _ z _ => ?_
    exact Subgroup.mem_centralizer_singleton_iff.mpr (key y z).symm
  exact Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (hTop (Subgroup.mem_top g))

theorem uc22p22vg_isPerfect_map {A B : Type} [Group A] [Group B] {K : Subgroup A} (hK : ⁅K, K⁆ = K) (f : A →* B) :
    Group.IsPerfect ↥(K.map f) := by
  refine ⟨Subgroup.map_injective (K.map f).subtype_injective ?_⟩
  have htop : (⊤ : Subgroup ↥(K.map f)).map (K.map f).subtype = K.map f := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [commutator_def, Subgroup.map_commutator, htop, ← Subgroup.map_commutator, hK]

theorem z3_hom_trivial_of_perfect_comm {P A : Type*} [Group P] [Group A] (hP : Group.IsPerfect P)
    (f : P →* A) (hc : ∀ g h : P, f g * f h = f h * f g) : f = 1 := by
  have hker : commutator P ≤ f.ker := by
    rw [commutator_def]
    refine Subgroup.commutator_le.mpr fun g _ h _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hc g h)
  rw [hP.commutator_eq_top] at hker
  ext g
  exact hker (Subgroup.mem_top g)

section

open Subgroup
variable {H : Type} [Group H] [Finite H] {N : Subgroup H} {L : Subgroup H}

theorem le_of_perfect_of_index_le_two [N.Normal] (hidx : N.index ≤ 2)
    (hL : Group.IsPerfect ↥L) : L ≤ N := by
  have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rcases (by omega : N.index = 1 ∨ N.index = 2) with h | h
  · rw [Subgroup.index_eq_one] at h
    rw [h]
    exact le_top
  · have hcard : Nat.card (H ⧸ N) = 2 := by rwa [← Subgroup.index_eq_card]
    have : IsCyclic (H ⧸ N) := isCyclic_of_prime_card hcard
    have : IsMulCommutative (H ⧸ N) := IsCyclic.isMulCommutative
    let f : L →* H ⧸ N := (QuotientGroup.mk' N).comp L.subtype
    have : Group.IsPerfect f.range := Group.IsPerfect.range f
    have : Subsingleton f.range := Group.IsPerfect.subsingleton_of_isMulCommutative
    intro x hx
    have hfx : f ⟨x, hx⟩ = 1 :=
      congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict ⟨x, hx⟩) 1)
    exact (QuotientGroup.eq_one_iff (N := N) x).mp hfx

end

end

end CFSG

end

namespace CFSG.QuasithinUnique.Ch1.HSCover

public theorem subnormal_le_center_or_eq_top' {Q : Type*} [Group Q] (hperf : Group.IsPerfect Q)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) (N : Subgroup Q) (hN : N.IsSubnormal) :
    N ≤ Subgroup.center Q ∨ N = ⊤ := by
  rcases Subgroup.IsSubnormal.lt_normal hN with htop | ⟨K, hKnorm, hNK, hKlt⟩
  · exact Or.inr htop
  · left
    rcases normal_le_center_or_eq_top' hperf hs K with hKc | hKtop
    · exact hNK.trans hKc
    · exact absurd hKtop hKlt.ne

end CFSG.QuasithinUnique.Ch1.HSCover
