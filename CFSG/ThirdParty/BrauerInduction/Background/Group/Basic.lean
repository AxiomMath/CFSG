module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace CFSG
end CFSG
open CFSG

/-!
# Basic group-theoretic helper lemmas

This file contains small general-purpose lemmas about finite groups, subgroup
cardinalities, subgroups of subgroups, quotient-group cardinalities, and finite
sums over subtypes.

More specialised material about cosets, conjugacy, nilpotent groups, and double
cosets is developed in separate files.
-/

universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H]


namespace Subgroup

/--
If `H ≤ K`, then the subgroup of `K` induced by `H` is multiplicatively
equivalent to `H`.

This is the equivalence between viewing `H` as a subgroup of the ambient group
and viewing it as a subgroup of the intermediate subgroup `K`.
-/
@[expose] def subgroupOfEquiv {H K : Subgroup G} (h : H ≤ K) :
    H.subgroupOf K ≃* H where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The forward map of `Subgroup.subgroupOfEquiv` preserves the underlying element of `G`. -/
@[simp]
theorem subgroupOfEquiv_apply {H K : Subgroup G} (hHK : H ≤ K) (x : H.subgroupOf K) :
    (Subgroup.subgroupOfEquiv hHK x : G) = (x : K) := rfl

/-- The inverse map of `Subgroup.subgroupOfEquiv` preserves the underlying element of `G`. -/
@[simp]
theorem subgroupOfEquiv_symm_apply {H K : Subgroup G} (hHK : H ≤ K) (h : H) :
    ((Subgroup.subgroupOfEquiv hHK).symm h : K) = (h : G) := rfl

/--
Mapping a subgroup of `K` into the ambient group through `K.subtype` and then
pulling it back to `K` recovers the original subgroup.
-/
@[simp]
lemma subgroupOf_map_subtype_eq_self {K : Subgroup G} (H : Subgroup K) :
    (H.map K.subtype).subgroupOf K = H := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact Subtype.ext hxy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Subgroup


@[simp]
lemma Subgroup.commute_subtype_iff
    {H : Subgroup G} (x y : H) :
    Commute ((x : H) : G) ((y : H) : G) ↔ Commute x y := by
  constructor
  · intro h
    apply Subtype.ext
    exact h.eq
  · intro h
    exact h.map (Subgroup.subtype H)

/--
The two ways of viewing `A ∩ B`, either as a subgroup of `A` or as a subgroup
of `B`, are multiplicatively equivalent.
-/
@[expose] def Subgroup.comapSubtypeCommEquiv
    (A B : Subgroup G) :
    Subgroup.comap (Subgroup.subtype A) B ≃*
      Subgroup.comap (Subgroup.subtype B) A where
  toFun x := by
    refine ⟨⟨((x : A) : G), x.property⟩, ?_⟩
    exact (x : A).property
  invFun x := by
    refine ⟨⟨((x : B) : G), x.property⟩, ?_⟩
    exact (x : B).property
  left_inv := by
    intro x
    ext
    rfl
  right_inv := by
    intro x
    ext
    rfl
  map_mul' := by
    intro x y
    ext
    rfl

end

namespace CFSG.StandardType.GGQ2Frame.UnitPlacement
variable {G : Type} [Group G]

public theorem ura_eq_one_of_pow_three {C : Subgroup G} (hC : ¬ 3 ∣ Nat.card ↥C) {c : G}
    (hc : c ∈ C) (h3 : c ^ 3 = 1) : c = 1 := by
  have hord3 : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one h3
  have hord : orderOf c ∣ Nat.card ↥C := Subgroup.orderOf_dvd_natCard C hc
  rcases (Nat.dvd_prime Nat.prime_three).mp hord3 with h | h
  · exact orderOf_eq_one_iff.mp h
  · exact absurd (h ▸ hord) hC

end CFSG.StandardType.GGQ2Frame.UnitPlacement

namespace CFSG

public theorem dq7_pow_three_eq_one_of_odd {M : Type*} [Monoid M] {x : M} (hx : Odd (orderOf x))
    (h12 : x ^ 12 = 1) : x ^ 3 = 1 := by
  have hdvd : orderOf x ∣ 3 * 4 := orderOf_dvd_of_pow_eq_one h12
  have hcop : Nat.Coprime (orderOf x) 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_right.mpr hx).pow_right 2
  exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right hdvd)

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem casegamma_centralizes_of_perfect {K : Subgroup G} (hperf : commutator ↥K = ⊤) {t : G}
    (htN : t ∈ Subgroup.normalizer (K : Set G))
    (hcen : ∀ k ∈ K, ∀ k' ∈ K, (t * k * t⁻¹ * k⁻¹) * k' = k' * (t * k * t⁻¹ * k⁻¹)) :
    t ∈ Subgroup.centralizer (K : Set G) := by
  let tk : ↥K → ↥K := fun k => ⟨t * (k : G) * t⁻¹, (Subgroup.mem_normalizer_iff.1 htN k).1 k.2⟩
  have htk_mul : ∀ k k' : ↥K, tk (k * k') = tk k * tk k' := fun k k' =>
    Subtype.ext (by simp only [tk, Subgroup.coe_mul]; group)
  let u : ↥K → ↥K := fun k => tk k * k⁻¹
  have hucen : ∀ k k' : ↥K, u k * k' = k' * u k := fun k k' =>
    Subtype.ext (hcen k k.2 k' k'.2)
  have hu_mul : ∀ k k' : ↥K, u (k * k') = u k * u k' := by
    intro k k'
    calc u (k * k') = tk k * (tk k' * k'⁻¹) * k⁻¹ := by simp only [u, htk_mul]; group
      _ = (tk k * k⁻¹) * (k * (tk k' * k'⁻¹) * k⁻¹) := by group
      _ = (tk k * k⁻¹) * (tk k' * k'⁻¹) := by
        congr 1
        have := hucen k' k
        calc k * (tk k' * k'⁻¹) * k⁻¹ = (k * u k') * k⁻¹ := rfl
          _ = (u k' * k) * k⁻¹ := by rw [← this]
          _ = u k' := mul_inv_cancel_right _ _
          _ = tk k' * k'⁻¹ := rfl
  let ψ : ↥K →* ↥K :=
    { toFun := u
      map_one' := by simp [u, tk]
      map_mul' := hu_mul }
  have hψ : ∀ k, ψ k = 1 := by
    have hle : commutator ↥K ≤ ψ.ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hucen a (ψ b)
    intro k
    have hk : k ∈ commutator ↥K := by rw [hperf]; exact Subgroup.mem_top k
    exact MonoidHom.mem_ker.1 (hle hk)
  rw [Subgroup.mem_centralizer_iff]
  intro k hk
  have h1 : tk ⟨k, hk⟩ * (⟨k, hk⟩ : ↥K)⁻¹ = 1 := hψ ⟨k, hk⟩
  have h2 : tk ⟨k, hk⟩ = ⟨k, hk⟩ := mul_inv_eq_one.1 h1
  have h3 : t * k * t⁻¹ = k := congrArg Subtype.val h2
  calc k * t = (t * k * t⁻¹) * t := by rw [h3]
    _ = t * k := by group

end CFSG.LocalAnalysis.GLTheoremA.S10

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

public theorem three_ne_zero_of_charP {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (h3p : p ≠ 3) : (3 : K) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact h3p ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h')

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.StandardType

public theorem omega_ne_one {K : Type} [Field K] {ω : Kˣ} (hω : orderOf ω = 3) : ω ≠ 1 := by
  intro h
  rw [h, orderOf_one] at hω
  omega

end CFSG.StandardType
