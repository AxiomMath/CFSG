module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SchurZassenhaus

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Basic

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Invariant
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative commutatorElement

section QuotientSubgroupRange

/-- Cardinality of a quotient by a kernel equals the cardinality of the range. -/
public lemma CFSG.natCard_quotient_eq_card_range_of_ker_eq {A B : Type*} [Group A] [Finite A]
    [Group B] (φ : A →* B) (H : Subgroup A) [H.Normal] (hφker : φ.ker = H) :
    Nat.card (A ⧸ H) = Nat.card φ.range := by
  simpa [hφker] using Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv

/-- Cardinality of a quotient by a kernel, rewritten along an explicit range subgroup. -/
public lemma CFSG.natCard_quotient_eq_card_of_ker_eq_of_range_eq {A B : Type*} [Group A]
    [Finite A] [Group B] (φ : A →* B) (H : Subgroup A) [H.Normal] (S : Subgroup B)
    (hφker : φ.ker = H) (hφrange : φ.range = S) :
    Nat.card (A ⧸ H) = Nat.card S := by
  rw [natCard_quotient_eq_card_range_of_ker_eq φ H hφker, hφrange]

/-- The range of the quotient map restricted to a subgroup has the quotient cardinality. -/
public lemma CFSG.natCard_map_mk'_eq {G : Type*} [Group G] [Finite G]
    (K N : Subgroup G) [N.Normal] :
    Nat.card (K.map (QuotientGroup.mk' N)) = Nat.card (K ⧸ N.subgroupOf K) := by
  let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hφker : φ.ker = N.subgroupOf K := by
    ext x
    simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hφrange : φ.range = K.map (QuotientGroup.mk' N) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hyK, rfl⟩
      exact ⟨⟨y, hyK⟩, rfl⟩
  symm
  exact natCard_quotient_eq_card_of_ker_eq_of_range_eq φ (N.subgroupOf K)
    (K.map (QuotientGroup.mk' N)) hφker hφrange

/-- The quotient of a subgroup by the induced normal subgroup is the range of the quotient map. -/
@[expose]
public noncomputable def CFSG.quotientSubgroupRangeEquiv {G : Type*} [Group G]
    (K N : Subgroup G) [N.Normal] :
    (↥K ⧸ N.subgroupOf K) ≃* K.map (QuotientGroup.mk' N) := by
  let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hφker : φ.ker = N.subgroupOf K := by
    ext x
    simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hφrange : φ.range = K.map (QuotientGroup.mk' N) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hyK, rfl⟩
      exact ⟨⟨y, hyK⟩, rfl⟩
  exact
    (QuotientGroup.quotientMulEquivOfEq hφker.symm).trans
      ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hφrange))

public theorem CFSG.quotientSubgroupRangeEquiv_apply_mk
    {G : Type*} [Group G] (K N : Subgroup G) [N.Normal] (x : K) :
    ((quotientSubgroupRangeEquiv K N) (QuotientGroup.mk' (N.subgroupOf K) x) :
        G ⧸ N) =
      QuotientGroup.mk' N (x : G) := by
  let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hφker : φ.ker = N.subgroupOf K := by
    ext y
    simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hφrange : φ.range = K.map (QuotientGroup.mk' N) := by
    ext y
    constructor
    · rintro ⟨z, -, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hzK, rfl⟩
      exact ⟨⟨z, hzK⟩, rfl⟩
  change (((QuotientGroup.quotientMulEquivOfEq hφker.symm).trans
      ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hφrange)))
      (QuotientGroup.mk' (N.subgroupOf K) x) : G ⧸ N) =
    QuotientGroup.mk' N (x : G)
  rfl

end QuotientSubgroupRange

section CoprimeCocycle

open scoped Pointwise

variable {A N : Type*} [Group A] [Finite A] [CommGroup N] [Finite N]
variable [MulDistribMulAction A N]

/-- A (multiplicative) 1-cocycle for an action. -/
@[expose]
public def CFSG.IsCocycle₁ (c : A → N) : Prop :=
  ∀ a b : A, c (a * b) = c a * (a • c b)

/-- If `c : A → N` is a 1-cocycle and `|A|` is coprime to `|N|`, then `c` is a 1-coboundary.

This is the elementary “`H¹(A, N) = 0` for coprime finite actions” statement, specialized to
`Nat.card` and proved by an explicit averaging/product argument. -/
public lemma CFSG.exists_coboundary_of_cocycle_of_coprime_card
    (c : A → N) (hc : IsCocycle₁ (A := A) (N := N) c)
    (hcop : Nat.Coprime (Nat.card A) (Nat.card N)) :
    ∃ n : N, ∀ a : A, c a = (a • n)⁻¹ * n := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype N := Fintype.ofFinite N
  let m : ℕ := Fintype.card A
  let t : N := (Finset.univ : Finset A).prod c

  have hsmul_t (b : A) :
      b • t = (c b)⁻¹ ^ m * t := by
    have hbca (a : A) : b • c a = (c b)⁻¹ * c (b * a) := by
      -- Rearrange the cocycle identity: `c (b*a) = c b * (b • c a)`.
      have := hc b a
      -- Multiply by `(c b)⁻¹` on the left.
      have := congrArg (fun x : N => (c b)⁻¹ * x) this
      -- Simplify.
      simpa [mul_assoc] using this.symm
    have hreindex :
        (Finset.univ : Finset A).prod (fun a : A => c (b * a)) =
          (Finset.univ : Finset A).prod c := by
      -- Reindex by the bijection `a ↦ b*a`.
      -- We use `prod_bij` since the map depends on membership proofs.
      simpa using
        (Finset.prod_bij
          (s := (Finset.univ : Finset A))
          (t := (Finset.univ : Finset A))
          (i := fun a _ha => b * a)
          (f := fun a : A => c (b * a))
          (g := c)
          (hi := by intro a ha; simp)
          (i_inj := by
            intro a₁ ha₁ a₂ ha₂ h
            exact mul_left_cancel h)
          (i_surj := by
            intro a ha
            refine ⟨b⁻¹ * a, by simp, ?_⟩
            simp)
          (h := by intro a ha; rfl))
    calc
      b • t
          = (Finset.univ : Finset A).prod (fun a : A => b • c a) := by
              simpa [t] using
                (Finset.smul_prod' (r := b) (f := c) (s := (Finset.univ : Finset A)))
      _ = (Finset.univ : Finset A).prod (fun a : A => (c b)⁻¹ * c (b * a)) := by
              refine Finset.prod_congr rfl (fun a ha => ?_)
              simp [hbca]
      _ = ((Finset.univ : Finset A).prod (fun _a : A => (c b)⁻¹)) *
            (Finset.univ : Finset A).prod (fun a : A => c (b * a)) := by
              simp [Finset.prod_mul_distrib]
      _ = (c b)⁻¹ ^ m * (Finset.univ : Finset A).prod (fun a : A => c (b * a)) := by
              simp [Finset.prod_const, m]
      _ = (c b)⁻¹ ^ m * t := by
              simpa [t] using congrArg (fun x => (c b)⁻¹ ^ m * x) hreindex

  -- Choose an `m`-th root of `t` in `N` using coprimality of `m` with `|N|`.
  have hpow : Nat.Coprime (Nat.card N) m := by
    simpa [m, Nat.card_eq_fintype_card] using hcop.symm
  let e : N ≃ N := powCoprime (G := N) (n := m) hpow
  let n : N := e.symm t
  have hn_pow : n ^ m = t := by
    -- Unfold `n` and use the defining property of `powCoprime`.
    simpa [n, e] using (e.apply_symm_apply t)

  refine ⟨n, ?_⟩
  intro b
  have ht_rel : t * (b • t)⁻¹ = (c b) ^ m := by
    have hb : b • t = (c b)⁻¹ ^ m * t := hsmul_t b
    have hb' : (b • t) * t⁻¹ = (c b)⁻¹ ^ m := by
      simpa [mul_assoc] using congrArg (fun x => x * t⁻¹) hb
    calc
      t * (b • t)⁻¹ = ((b • t) * t⁻¹)⁻¹ := by
        -- in a commutative group: `(x * y⁻¹)⁻¹ = y * x⁻¹`
        simp
      _ = ((c b)⁻¹ ^ m)⁻¹ := by simp [hb']
      _ = (c b) ^ m := by simp
  -- Now compare `m`-th powers of `(b • n)⁻¹ * n` and `c b`.
  have hpow_eq : ((b • n)⁻¹ * n) ^ m = (c b) ^ m := by
    have hbn_pow : (b • n) ^ m = b • t := by
      -- `b • (n^m) = (b•n)^m`.
      have : b • (n ^ m) = (b • n) ^ m := by simp
      simpa [hn_pow] using this.symm
    calc
      ((b • n)⁻¹ * n) ^ m
          = (b • n)⁻¹ ^ m * (n ^ m) := by
              simp [mul_pow, mul_comm]
      _ = ((b • n) ^ m)⁻¹ * t := by
              simp [hn_pow]
      _ = (b • t)⁻¹ * t := by
              simp [hbn_pow]
      _ = t * (b • t)⁻¹ := by
              simp [mul_comm]
      _ = (c b) ^ m := by simp [ht_rel]
  -- Use injectivity of the `m`-th power map on `N`.
  have hinj : Function.Injective fun x : N => x ^ m :=
    (powCoprime (G := N) (n := m) hpow).injective
  exact (hinj hpow_eq).symm

end CoprimeCocycle

section QuotientActionInfrastructure

open MulAction

variable {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]

/-- If a subgroup `H` is `A`-invariant (in the sense of `IsInvariant`), then the action descends to
`G ⧸ H`. -/
public lemma CFSG.quotientAction_of_isInvariant (H : Subgroup G) (hH : IsInvariant A G H) :
    MulAction.QuotientAction A H where
  inv_mul_mem a {g g'} hg := by
    -- Use invariance of `H` and the fact `a` acts by an automorphism.
    have hH' : ∀ a : A, ∀ g : G, g ∈ H ↔ a • g ∈ H := by
      exact IsInvariant.invariant
    have : a • (g⁻¹ * g') ∈ H := (hH' a (g⁻¹ * g')).1 hg
    simpa [smul_mul_assoc, smul_inv_smul] using this

/-- A `MulDistribMulAction` on `G ⧸ H` induced by an `A`-action on `G` that preserves `H`. -/
@[reducible, expose]
public noncomputable def CFSG.quotientMulDistribMulAction (H : Subgroup G) (hH : IsInvariant A G H)
    [H.Normal] : MulDistribMulAction A (G ⧸ H) := by
  classical
  -- First, install the descended `MulAction`.
  letI : MulAction.QuotientAction A H := quotientAction_of_isInvariant (A := A) H hH
  -- Then, upgrade it to a `MulDistribMulAction`.
  let base : MulAction A (G ⧸ H) := inferInstance
  refine
    { smul := base.smul
      one_smul := base.one_smul
      mul_smul := base.mul_smul
      smul_mul := by
        intro a x y
        refine Quotient.inductionOn₂ x y (fun g h => ?_)
        change a • ((g : G ⧸ H) * (h : G ⧸ H)) =
            ((a • g : G) : G ⧸ H) * ((a • h : G) : G ⧸ H)
        calc
          a • ((g : G ⧸ H) * (h : G ⧸ H))
              = a • (((g * h : G) : G ⧸ H)) := by
                  simp only [QuotientGroup.mk_mul]
          _ = ((a • (g * h : G) : G) : G ⧸ H) := by
                  simpa using (MulAction.Quotient.smul_coe (H := H) a (g * h))
          _ = (((a • g : G) * (a • h : G) : G) : G ⧸ H) := by
                  simp [smul_mul']
          _ = ((a • g : G) : G ⧸ H) * ((a • h : G) : G ⧸ H) := by
                  simp only [QuotientGroup.mk_mul]
      smul_one := by
        intro a
        change a • ((1 : G) : G ⧸ H) = (1 : G ⧸ H)
        simpa using (MulAction.Quotient.smul_coe (H := H) a (1 : G)) }

/-- For the induced action on `G ⧸ H`, the image of fixed points in `G` lies in fixed points of
the quotient. -/
public theorem CFSG.fixedPointSubgroup_map_mk'_le_fixedPointSubgroup_quotient
    (H : Subgroup G) [H.Normal] (hH : IsInvariant A G H) :
    letI : MulDistribMulAction A (G ⧸ H) := quotientMulDistribMulAction (A := A) (G := G) H hH
    (fixedPointSubgroup A G).map (QuotientGroup.mk' H) ≤ fixedPointSubgroup A (G ⧸ H) := by
  let : IsInvariant A G H := hH
  let : MulDistribMulAction A (G ⧸ H) := quotientMulDistribMulAction (A := A) (G := G) H hH
  let : MulAction.QuotientAction A H := quotientAction_of_isInvariant (A := A) H hH
  intro q hq
  rcases Subgroup.mem_map.mp hq with ⟨g, hg, rfl⟩
  change ∀ a : A, a • ((g : G) : G ⧸ H) = ((g : G) : G ⧸ H)
  intro a
  have hg_fixed : ∀ b : A, b • g = g := by
    simpa [fixedPointSubgroup] using hg
  calc
    a • ((g : G) : G ⧸ H) = ((a • g : G) : G ⧸ H) := by
      simp
    _ = ((g : G) : G ⧸ H) := by
      simp [hg_fixed a]

/-- If `H` is an abelian `A`-invariant normal subgroup with `(|A|,|H|)=1`, then fixed points in
`G ⧸ H` are exactly the image of fixed points in `G`. -/
public theorem CFSG.fixedPointSubgroup_quotient_eq_map_of_isMulCommutative
    {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
    [MulDistribMulAction A G]
    (H : Subgroup G) [H.Normal] (hH : IsInvariant A G H)
    [IsMulCommutative H]
    (hcoprime : Nat.Coprime (Nat.card A) (Nat.card H)) :
    letI : MulDistribMulAction A (G ⧸ H) := quotientMulDistribMulAction (A := A) (G := G) H hH
    fixedPointSubgroup A (G ⧸ H) = (fixedPointSubgroup A G).map (QuotientGroup.mk' H) := by
  let : IsInvariant A G H := hH
  let : MulDistribMulAction A (G ⧸ H) := quotientMulDistribMulAction (A := A) (G := G) H hH
  let : MulAction.QuotientAction A H := quotientAction_of_isInvariant (A := A) H hH
  let : CommGroup H := by infer_instance
  refine le_antisymm ?_ ?_
  · intro q
    refine QuotientGroup.induction_on q ?_
    intro g hq
    have hqfix : ∀ a : A, a • ((g : G) : G ⧸ H) = ((g : G) : G ⧸ H) := by
      simpa [fixedPointSubgroup] using hq
    let c : A → H := fun a =>
      ⟨g⁻¹ * (a • g), by
        have hqeq : (QuotientGroup.mk' H) (a • g) = (QuotientGroup.mk' H) g :=
          (MulAction.Quotient.smul_mk (H := H) a g).trans (hqfix a)
        have hdiv_mem : (a • g) / g ∈ H := (QuotientGroup.eq_iff_div_mem).1 hqeq
        have hmul_mem : (a • g) * g⁻¹ ∈ H := by
          simpa [div_eq_mul_inv] using hdiv_mem
        have hconj_mem : g⁻¹ * ((a • g) * g⁻¹) * (g⁻¹)⁻¹ ∈ H :=
          (inferInstance : H.Normal).conj_mem _ hmul_mem g⁻¹
        simpa [mul_assoc] using hconj_mem⟩
    have hcocycle : IsCocycle₁ (A := A) (N := H) c := by
      intro a b
      ext
      change g⁻¹ * ((a * b) • g) =
        (g⁻¹ * (a • g)) * (a • (g⁻¹ * (b • g)))
      simp [mul_assoc, smul_mul', smul_smul]
    obtain ⟨n, hn⟩ :=
      exists_coboundary_of_cocycle_of_coprime_card (A := A) (N := H) c hcocycle hcoprime
    let x : G := g * (n : G)
    have hxfix : ∀ a : A, a • x = x := by
      intro a
      have hcn : (g⁻¹ * (a • g) : G) = (((a • n)⁻¹ * n : H) : G) := by
        exact congrArg Subtype.val (by simpa [c] using hn a)
      calc
        a • x = (a • g) * (a • (n : G)) := by
          simp [x, smul_mul']
        _ = g * (g⁻¹ * (a • g)) * (a • (n : G)) := by
          simp
        _ = g * ((((a • n)⁻¹ * n : H) : G) * (a • (n : G))) := by
          rw [hcn]
          simp [mul_assoc]
        _ = g * (n : G) := by
          have hsmul_coe : a • (n : G) = ((a • n : H) : G) := rfl
          rw [hsmul_coe]
          norm_num [mul_assoc, mul_left_comm, mul_comm]
        _ = x := by
          simp [x]
    refine ⟨x, ?_, ?_⟩
    · simpa [fixedPointSubgroup] using hxfix
    · simp [x]
  · exact fixedPointSubgroup_map_mk'_le_fixedPointSubgroup_quotient (A := A) (G := G) H hH

universe u v

/-- Under solvability and coprime action assumptions, fixed points commute with quotienting by any
`A`-invariant normal subgroup. -/
public theorem CFSG.fixedPointSubgroup_quotient_eq_map_of_solvable_coprime
    {G : Type u} {A : Type v} [Group G] [Finite G] [Group A] [Finite A]
    [MulDistribMulAction A G]
    (hsolv : Group.IsSolvable G)
    (hcoprime : Nat.Coprime (Nat.card A) (Nat.card G)) :
    ∀ (H : Subgroup G) [H.Normal] (hH : IsInvariant A G H),
      letI : MulDistribMulAction A (G ⧸ H) := quotientMulDistribMulAction (A := A) (G := G) H hH
      fixedPointSubgroup A (G ⧸ H) = (fixedPointSubgroup A G).map (QuotientGroup.mk' H) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ (G' : Type u) [Group G'] [Finite G'] [MulDistribMulAction A G'],
      Nat.card G' = n →
        Group.IsSolvable G' →
          Nat.Coprime (Nat.card A) (Nat.card G') →
            ∀ (H' : Subgroup G') [H'.Normal] (hH' : IsInvariant A G' H'),
              letI : MulDistribMulAction A (G' ⧸ H') :=
                quotientMulDistribMulAction (A := A) (G := G') H' hH'
              fixedPointSubgroup A (G' ⧸ H') = (fixedPointSubgroup A G').map (QuotientGroup.mk' H')
  have hP : ∀ n, P n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih G' _ _ _ hcard hsolv' hcop' H' _hH'Normal hH'
    let : IsInvariant A G' H' := hH'
    let : MulAction.QuotientAction A H' := quotientAction_of_isInvariant (A := A) H' hH'
    let : MulDistribMulAction A (G' ⧸ H') :=
      quotientMulDistribMulAction (A := A) (G := G') H' hH'
    by_cases hHbot : H' = ⊥
    · subst hHbot
      have hcop_bot : Nat.Coprime (Nat.card A) (Nat.card (⊥ : Subgroup G')) := by simp
      simpa using
        (fixedPointSubgroup_quotient_eq_map_of_isMulCommutative (G := G') (A := A)
          (H := (⊥ : Subgroup G')) (hH := hH') hcop_bot)
    · have : Group.IsSolvable H' := by infer_instance
      have : Nontrivial H' := (Subgroup.nontrivial_iff_ne_bot H').2 hHbot
      let pds : ℕ → Prop := fun i => Subgroup.derivedSeries H' i = ⊥
      have hpds : ∃ i, pds i := Group.IsSolvable.solvable (G := H')
      let i : ℕ := Nat.find hpds
      have hi_spec : Subgroup.derivedSeries H' i = ⊥ := Nat.find_spec hpds
      have hi_ne_zero : i ≠ 0 := by
        intro hi0
        have htop_bot : (⊤ : Subgroup H') = (⊥ : Subgroup H') := by
          calc
            (⊤ : Subgroup H') = Subgroup.derivedSeries H' 0 := by simp [Subgroup.derivedSeries_zero]
            _ = Subgroup.derivedSeries H' i := by simp [i, hi0]
            _ = ⊥ := hi_spec
        exact top_ne_bot htop_bot
      let N0 : Subgroup H' := Subgroup.derivedSeries H' (i - 1)
      have hN0_ne_bot : N0 ≠ ⊥ := by
        have hi_lt : i - 1 < i := Nat.sub_one_lt hi_ne_zero
        have : ¬ pds (i - 1) := Nat.find_min hpds hi_lt
        exact fun hbot => this (by simpa [pds, N0] using hbot)
      have : N0.Characteristic := Subgroup.derivedSeries_characteristic (G := H') (i - 1)
      let N : Subgroup G' := N0.map H'.subtype
      have hN_le_H' : N ≤ H' := by
        simpa [N] using (Subgroup.map_subtype_le (H := H') (K := N0))
      have hN_ne_bot : N ≠ ⊥ := by
        intro hNbot
        have hN0_bot : N0 = ⊥ :=
          (Subgroup.map_eq_bot_iff_of_injective (H := N0) (f := H'.subtype)
            H'.subtype_injective).1 (by simpa [N] using hNbot)
        exact hN0_ne_bot hN0_bot
      have hcomm_bot0 : ⁅N0, N0⁆ = ⊥ := by
        have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi_ne_zero)
        have hderived : Subgroup.derivedSeries H' i = ⁅N0, N0⁆ := by
          calc
            Subgroup.derivedSeries H' i = Subgroup.derivedSeries H' (i - 1 + 1) := by simp [hi1]
            _ = ⁅Subgroup.derivedSeries H' (i - 1), Subgroup.derivedSeries H' (i - 1)⁆ := by
              simp [Subgroup.derivedSeries_succ]
            _ = ⁅N0, N0⁆ := by simp [N0]
        simpa [hderived] using hi_spec
      have hcomm_botN : ⁅N, N⁆ = ⊥ := by
        have hmap_comm : (⁅N0, N0⁆).map H'.subtype = ⁅N, N⁆ := by
          simpa [N] using (Subgroup.map_commutator (H₁ := N0) (H₂ := N0) H'.subtype)
        calc
          ⁅N, N⁆ = (⁅N0, N0⁆).map H'.subtype := hmap_comm.symm
          _ = ⊥ := by simp [hcomm_bot0]
      have hN_le_cent : N ≤ Subgroup.centralizer (N : Set G') :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := N) (H₂ := N)).1 hcomm_botN
      have : IsMulCommutative N :=
        (Subgroup.le_centralizer_iff_isMulCommutative (K := N)).1 hN_le_cent
      have : IsInvariant A H' N0 := by
        refine ⟨?_⟩
        intro a g
        have hfixed :
            N0.comap (MulDistribMulAction.toMulAut A H' a).toMonoidHom = N0 :=
          (inferInstance : N0.Characteristic).fixed (MulDistribMulAction.toMulAut A H' a)
        constructor
        · intro hg
          have hg' : g ∈ N0.comap (MulDistribMulAction.toMulAut A H' a).toMonoidHom := by
            rw [hfixed]
            exact hg
          simpa [Subgroup.mem_comap] using hg'
        · intro hg
          have hg' : g ∈ N0.comap (MulDistribMulAction.toMulAut A H' a).toMonoidHom := by
            simpa [Subgroup.mem_comap] using hg
          have hg'' := hg'
          rw [hfixed] at hg''
          exact hg''
      have hNinv : IsInvariant A G' N := by
        refine ⟨?_⟩
        intro a g
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a • x, (IsInvariant.invariant (A := A) (G := H') (H := N0) a x).1 hx, ?_⟩
          rfl
        · rintro ⟨x, hx, hxg⟩
          refine ⟨a⁻¹ • x, (IsInvariant.invariant (A := A) (G := H') (H := N0) a⁻¹ x).1 hx, ?_⟩
          have : ((a⁻¹ • x : H') : G') = g := by
            calc
              ((a⁻¹ • x : H') : G') = a⁻¹ • (x : G') := by rfl
              _ = a⁻¹ • (a • g) := by simpa using congrArg (fun t : G' => a⁻¹ • t) hxg
              _ = g := inv_smul_smul a g
          simp [this]
      let : IsInvariant A G' N := hNinv
      let : MulAction.QuotientAction A N := quotientAction_of_isInvariant (A := A) N hNinv
      let Q := G' ⧸ N
      let : Group Q := by infer_instance
      let : Finite Q := by infer_instance
      let : MulDistribMulAction A Q :=
        quotientMulDistribMulAction (A := A) (G := G') N hNinv
      have hQ_solv : Group.IsSolvable Q := by infer_instance
      have hQ_coprime : Nat.Coprime (Nat.card A) (Nat.card Q) := by
        have hdvd : Nat.card Q ∣ Nat.card G' := Subgroup.card_quotient_dvd_card (s := N)
        exact Nat.Coprime.of_dvd_right hdvd hcop'
      have hQ_lt : Nat.card Q < n := by
        have hmul := (Subgroup.card_eq_card_quotient_mul_card_subgroup (α := G') (s := N))
        have hN_one_lt : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot (H := N)).2 hN_ne_bot
        have hQ_pos : 0 < Nat.card Q := Nat.card_pos (α := Q)
        have hlt : Nat.card Q < Nat.card Q * Nat.card N := by
          simpa [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hN_one_lt hQ_pos
        have hEq : Nat.card Q * Nat.card N = n := by
          simpa [Q, hcard] using hmul.symm
        simpa [hEq] using hlt
      let fN : G' →* Q := QuotientGroup.mk' N
      let Hbar : Subgroup Q := H'.map fN
      have hHbar_inv : IsInvariant A Q Hbar := by
        refine ⟨?_⟩
        intro a q
        constructor
        · rintro ⟨g, hg, rfl⟩
          refine ⟨a • g, (IsInvariant.invariant (A := A) (G := G') (H := H') a g).1 hg, ?_⟩
          change (QuotientGroup.mk' N) (a • g) = a • ((QuotientGroup.mk' N) g)
          exact MulAction.Quotient.smul_mk (H := N) a g
        · rintro ⟨g, hg, hq⟩
          refine ⟨a⁻¹ • g, (IsInvariant.invariant (A := A) (G := G') (H := H') a⁻¹ g).1 hg, ?_⟩
          have : fN (a⁻¹ • g) = a⁻¹ • fN g := by
            change (QuotientGroup.mk' N) (a⁻¹ • g) = a⁻¹ • ((QuotientGroup.mk' N) g)
            exact MulAction.Quotient.smul_mk (H := N) (a⁻¹) g
          simp [this, hq]
      let : IsInvariant A Q Hbar := hHbar_inv
      let : MulAction.QuotientAction A Hbar := quotientAction_of_isInvariant (A := A) Hbar hHbar_inv
      let : MulDistribMulAction A (Q ⧸ Hbar) :=
        quotientMulDistribMulAction (A := A) (G := Q) Hbar hHbar_inv
      have hIH_Hbar :
          fixedPointSubgroup A (Q ⧸ Hbar) = (fixedPointSubgroup A Q).map (QuotientGroup.mk' Hbar) :=
        (ih (Nat.card Q) hQ_lt) Q rfl hQ_solv hQ_coprime Hbar hHbar_inv
      have hN_coprime : Nat.Coprime (Nat.card A) (Nat.card N) := by
        have hdvd : Nat.card N ∣ Nat.card G' := Subgroup.card_subgroup_dvd_card N
        exact Nat.Coprime.of_dvd_right hdvd hcop'
      have hfixed_N :
          fixedPointSubgroup A Q = (fixedPointSubgroup A G').map (QuotientGroup.mk' N) := by
        simpa [Q] using
          (fixedPointSubgroup_quotient_eq_map_of_isMulCommutative (G := G') (A := A)
            (H := N) (hH := hNinv) hN_coprime)
      have hforward :
          (fixedPointSubgroup A G').map (QuotientGroup.mk' H') ≤ fixedPointSubgroup A (G' ⧸ H') :=
        fixedPointSubgroup_map_mk'_le_fixedPointSubgroup_quotient (A := A) (G := G') H' hH'
      have hreverse :
          fixedPointSubgroup A (G' ⧸ H') ≤ (fixedPointSubgroup A G').map (QuotientGroup.mk' H') := by
        intro q
        refine QuotientGroup.induction_on q ?_
        intro g hq
        have hqfix : ∀ a : A, a • ((g : G') : G' ⧸ H') = ((g : G') : G' ⧸ H') := by
          simpa [fixedPointSubgroup] using hq
        let gbar : Q := (QuotientGroup.mk' N) g
        have hqbar : ((gbar : Q) : Q ⧸ Hbar) ∈ fixedPointSubgroup A (Q ⧸ Hbar) := by
          change ∀ a : A, a • ((gbar : Q) : Q ⧸ Hbar) = ((gbar : Q) : Q ⧸ Hbar)
          intro a
          have hqeq : (QuotientGroup.mk' H') (a • g) = (QuotientGroup.mk' H') g :=
            (MulAction.Quotient.smul_mk (H := H') a g).trans (hqfix a)
          have hdivH : (a • g) / g ∈ H' := (QuotientGroup.eq_iff_div_mem).1 hqeq
          have hmulH : (a • g) * g⁻¹ ∈ H' := by simpa [div_eq_mul_inv] using hdivH
          have hmulHbar : (a • gbar) * gbar⁻¹ ∈ Hbar := by
            refine ⟨(a • g) * g⁻¹, hmulH, ?_⟩
            change (QuotientGroup.mk' N) ((a • g) * g⁻¹) =
              (a • ((QuotientGroup.mk' N) g)) * ((QuotientGroup.mk' N) g)⁻¹
            simp
          exact (QuotientGroup.eq_iff_div_mem).2 (by simpa [div_eq_mul_inv] using hmulHbar)
        have hqbar_map :
            ((gbar : Q) : Q ⧸ Hbar) ∈ (fixedPointSubgroup A Q).map (QuotientGroup.mk' Hbar) := by
          simpa [hIH_Hbar] using hqbar
        rcases Subgroup.mem_map.mp hqbar_map with ⟨ybar, hybar_fix, hybar_eq⟩
        have hybar_in_mapN : ybar ∈ (fixedPointSubgroup A G').map (QuotientGroup.mk' N) := by
          simpa [hfixed_N] using hybar_fix
        rcases Subgroup.mem_map.mp hybar_in_mapN with ⟨y, hy_fix, hy_eq⟩
        have hy_eq' : ybar = (QuotientGroup.mk' N) y := hy_eq.symm
        have hybar_eq'' :
            (QuotientGroup.mk' Hbar) ybar = (QuotientGroup.mk' Hbar) ((QuotientGroup.mk' N) g) := by
          simpa [gbar, fN] using hybar_eq
        have hybar_eq' :
            (QuotientGroup.mk' Hbar) ((QuotientGroup.mk' N) y) =
              (QuotientGroup.mk' Hbar) ((QuotientGroup.mk' N) g) := by
          simpa [hy_eq'] using hybar_eq''
        have hydivHbar : ((QuotientGroup.mk' N) y) / ((QuotientGroup.mk' N) g) ∈ Hbar :=
          (QuotientGroup.eq_iff_div_mem).1 hybar_eq'
        have hydiv_comap : y / g ∈ Subgroup.comap (QuotientGroup.mk' N) Hbar := by
          change (QuotientGroup.mk' N) (y / g) ∈ Hbar
          simpa using hydivHbar
        have hcomap_Hbar : Subgroup.comap (QuotientGroup.mk' N) Hbar = H' := by
          calc
            Subgroup.comap (QuotientGroup.mk' N) Hbar = N ⊔ H' := by
              change Subgroup.comap (QuotientGroup.mk' N) (Subgroup.map (QuotientGroup.mk' N) H') = N ⊔ H'
              exact QuotientGroup.comap_map_mk' (N := N) (H := H')
            _ = H' := sup_eq_right.mpr hN_le_H'
        have hydivH : y / g ∈ H' := by
          simpa [hcomap_Hbar] using hydiv_comap
        have hy_eq_g : (QuotientGroup.mk' H') y = (QuotientGroup.mk' H') g :=
          (QuotientGroup.eq_iff_div_mem).2 hydivH
        exact ⟨y, hy_fix, hy_eq_g⟩
      exact le_antisymm hreverse hforward
  exact hP (Nat.card G) G rfl hsolv hcoprime

end QuotientActionInfrastructure

public lemma CFSG.card_quotient_subgroupOf_comap_eq
    {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (H : Subgroup Q) :
    Nat.card ((H.comap f) ⧸ (f.ker.subgroupOf (H.comap f))) = Nat.card H := by
  classical
  let K : Subgroup G := H.comap f
  let φ : K →* Q := f.comp K.subtype
  have hker : φ.ker = f.ker.subgroupOf K := by
    ext x
    simp [φ, K, Subgroup.mem_subgroupOf]
  have hrange : φ.range = H := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx : (x : G) ∈ K := x.property
      dsimp [K] at hx
      change f (x : G) ∈ H
      exact hx
    · intro hy
      rcases hf y with ⟨g, rfl⟩
      refine ⟨⟨g, ?_⟩, rfl⟩
      dsimp [K]
      exact hy
  have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  simpa [K, hker, hrange] using hcard

section IsInvariantQuotient

open QuotientGroup

public lemma CFSG.isInvariant_map_quotient {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    {N : Subgroup G} [N.Normal] [IsInvariant A G N]
    (H : Subgroup G) [IsInvariant A G H] :
    letI : MulDistribMulAction A (G ⧸ N) :=
      quotientMulDistribMulAction (A := A) (G := G) N inferInstance
    IsInvariant A (G ⧸ N) (H.map (mk' N)) := by
  let : MulAction.QuotientAction A N :=
    quotientAction_of_isInvariant (A := A) (G := G) N inferInstance
  let : MulDistribMulAction A (G ⧸ N) :=
    quotientMulDistribMulAction (A := A) (G := G) N inferInstance
  refine ⟨?_⟩
  intro a q
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨a • g, (IsInvariant.invariant (A := A) (G := G) (H := H) a g).1 hg, ?_⟩
    -- Show that `(a • g : G) ⧸ N = a • (g : G ⧸ N)`
    -- This holds because the quotient action is defined via `QuotientAction`.
    exact (MulAction.Quotient.smul_coe (H := N) (a : A) (g : G)).symm
  · rintro ⟨g, hg, hq⟩
    refine ⟨a⁻¹ • g, (IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ g).1 hg, ?_⟩
    have hsmul := congrArg (fun z : G ⧸ N => a⁻¹ • z) hq
    simpa [inv_smul_smul] using hsmul

public lemma CFSG.isInvariant_comap_quotient {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    {N : Subgroup G} [N.Normal] [IsInvariant A G N]
    (H : Subgroup (G ⧸ N))
    [hQ : MulDistribMulAction A (G ⧸ N)] [IsInvariant A (G ⧸ N) H]
    (hq : ∀ a : A, ∀ g : G, a • ((mk' N) g) = (mk' N) (a • g)) :
    IsInvariant A G (H.comap (mk' N)) := by
  refine ⟨?_⟩
  intro a g
  constructor
  · intro hg
    change (mk' N) (a • g) ∈ H
    rw [← hq a g]
    exact (IsInvariant.invariant (A := A) (G := G ⧸ N) (H := H) a ((mk' N) g)).1 hg
  · intro hg
    change (mk' N) g ∈ H
    have hg' : a⁻¹ • ((mk' N) (a • g)) ∈ H :=
      (IsInvariant.invariant (A := A) (G := G ⧸ N) (H := H) a⁻¹ ((mk' N) (a • g))).1 hg
    have hcalc : a⁻¹ • ((mk' N) (a • g)) = (mk' N) g := by
      calc
        a⁻¹ • ((mk' N) (a • g)) = (mk' N) (a⁻¹ • (a • g)) := by
          rw [← hq a⁻¹ (a • g)]
        _ = (mk' N) g := by simp
    rw [hcalc] at hg'
    exact hg'

end IsInvariantQuotient

namespace CFSG.GH72.G4b
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

end CFSG.GH72.G4b

namespace CFSG.HardMathSupport.Dickson.I271.Amb
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.kdc_eq_bot_of_perfect_of_solvable {J S : Subgroup Y} (hS : Group.IsSolvable ↥S) (hJS : J ≤ S)
    (hperf : ⁅J, J⁆ = J) : J = ⊥ := by
  by_contra hne
  have hJ'ne : J.subgroupOf S ≠ ⊥ := by
    intro h0
    apply hne
    rw [← Subgroup.map_subgroupOf_eq_of_le hJS, h0, Subgroup.map_bot]
  have hlt : ⁅J.subgroupOf S, J.subgroupOf S⁆ < J.subgroupOf S :=
    Group.IsSolvable.commutator_lt_of_ne_bot hJ'ne
  have heq : ⁅J.subgroupOf S, J.subgroupOf S⁆ = J.subgroupOf S := by
    apply Subgroup.map_injective (f := S.subtype) S.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hJS]
    exact hperf
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end CFSG.HardMathSupport.Dickson.I271.Amb

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem isSolvable_of_surjective_of_ker_le {A G Q : Type*} [Group A] [Group G] [Group Q]
    [Group.IsSolvable Q] (ψ : A →* Q) (φ : A →* G) (hφ : Function.Surjective φ)
    (hker : ψ.ker ≤ φ.ker) : Group.IsSolvable G := by
  have : Group.IsSolvable (A ⧸ ψ.ker) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective ψ)
  exact Group.isSolvable_of_surjective
    (QuotientGroup.lift_surjective_of_surjective ψ.ker φ hφ hker)

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.CGT.Foote81L6.Normalizer

public theorem _root_.CFSG.exists_lift_inverted {G : Type*} [Group G] {d o : G} (hd : d * d = 1) :
    d * (o⁻¹ * (d * o * d⁻¹)) * d⁻¹ = (o⁻¹ * (d * o * d⁻¹))⁻¹ := by
  have hdinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  rw [hdinv]
  calc d * (o⁻¹ * (d * o * d)) * d = d * o⁻¹ * d * o * (d * d) := by group
    _ = d * o⁻¹ * d * o := by rw [hd, mul_one]
    _ = (o⁻¹ * (d * o * d))⁻¹ := by simp only [mul_inv_rev, inv_inv, hdinv, mul_assoc]

end CFSG.CGT.Foote81L6.Normalizer

namespace CFSG.GorensteinWalter
universe u

/-- Solvability is invariant under a group isomorphism. -/
public theorem _root_.CFSG.BenderSuzuki.External.hkt_isSolvable_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) [Group.IsSolvable G] : Group.IsSolvable H :=
  Group.isSolvable_of_surjective (f := e.toMonoidHom) e.toEquiv.surjective

end CFSG.GorensteinWalter

namespace CFSG.Semidihedral.FixedCoreNontrivial
variable {G : Type*} [Group G] [Finite G]

public theorem odd_card_of_forall_odd {R : Subgroup G} (hR : ∀ x ∈ R, Odd (orderOf x)) :
    Odd (Nat.card R) := by
  by_contra h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := R) 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h2))
  have := hR x x.2
  rw [Subgroup.orderOf_coe, hx] at this
  exact absurd this (by decide)

end CFSG.Semidihedral.FixedCoreNontrivial

namespace CFSG.GorensteinWalter
universe u

/-- Solvability is preserved by extensions: if a normal subgroup and the
quotient are solvable, so is the group. -/
public theorem isSolvable_of_normal_solvable_quotient_solvable
    {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Group.IsSolvable N) (hQ : Group.IsSolvable (G ⧸ N)) :
    Group.IsSolvable G := by
  let : Group.IsSolvable N := hN
  let : Group.IsSolvable (G ⧸ N) := hQ
  refine Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) ?_
  intro x hx
  rw [QuotientGroup.ker_mk'] at hx
  exact ⟨⟨x, hx⟩, rfl⟩

end CFSG.GorensteinWalter

namespace CFSG.Quasithin.ModG

public theorem _root_.CFSG.QuasithinUnique.L246C127.C127Block.isSolvable_map_subgroup_aux {K' M' : Type*} [Group K'] [Group M'] (H : Subgroup K') [Group.IsSolvable ↥H]
    (f : K' →* M') : Group.IsSolvable ↥(H.map f) :=
  Group.isSolvable_of_surjective (f := f.subgroupMap H) (f.subgroupMap_surjective H)

end CFSG.Quasithin.ModG

namespace CFSG

public theorem _root_.CFSG.RankThree.PartTwo.Sec6.Wales65B.isSolvable_subgroup_of_le {Y : Type} [Group Y] {X N : Subgroup Y} (hXN : X ≤ N)
    (hN : Group.IsSolvable ↥N) : Group.IsSolvable ↥X :=
  Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hXN)
    (Subgroup.inclusion_injective hXN)

end CFSG

namespace CFSG

public theorem exists_invariant_sylow_of_not_dvd' {A G : Type*} [Group A] [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hA : IsPGroup p A)
    (hnd : ¬ p ∣ Nat.card (Sylow q G)) (φ : A →* MulAut G) :
    ∃ P : Sylow q G, ∀ a : A, (P : Subgroup G).map (φ a).toMonoidHom = P := by
  let := MulDistribMulAction.compHom G φ
  obtain ⟨P, hP⟩ := hA.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q G) hnd
  refine ⟨P, fun a => ?_⟩
  have h := congrArg (fun Q : Sylow q G => (Q : Subgroup G)) (MulAction.mem_fixedPoints.mp hP a)
  rw [Sylow.pointwise_smul_def] at h
  exact h

end CFSG

namespace CFSG.Goldschmidt.LemmaX
variable {G : Type*} [Group G]

public theorem not_mem_of_odd_card {K : Subgroup G} (hK : Odd (Nat.card K)) {t : G}
    (ht : orderOf t = 2) : t ∉ K := by
  intro htK
  have h2 : 2 ∣ Nat.card K := ht ▸ Subgroup.orderOf_dvd_natCard K htK
  exact (Nat.not_even_iff_odd.2 hK) (even_iff_two_dvd.2 h2)

end CFSG.Goldschmidt.LemmaX

namespace CFSG.OddStandard.SmallF3.Omega
variable {G : Type} [Group G]

public lemma s888_commutator_eq {a b q : G} (hbq : b * q = q * b) :
    a * b * q * (a * b)⁻¹ * q⁻¹ = a * q * a⁻¹ * q⁻¹ := by
  rw [mul_inv_rev]
  calc a * b * q * (b⁻¹ * a⁻¹) * q⁻¹
      = a * (b * q * b⁻¹) * a⁻¹ * q⁻¹ := by group
    _ = a * q * a⁻¹ * q⁻¹ := by rw [conj_eq_of_comm' hbq.symm]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.H13
variable {G : Type*} [Group G]

public theorem isSolvable_of_commutator_le {X P : Subgroup G} (hc : ⁅X, X⁆ ≤ P)
    (hP : Group.IsSolvable ↥P) : Group.IsSolvable ↥X := by
  have hle : ∀ x ∈ commutator ↥X, ((x : ↥X) : G) ∈ P := by
    intro x hx
    apply hc
    have h1 : X.subtype x ∈ (commutator ↥X).map X.subtype := Subgroup.mem_map_of_mem _ hx
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at h1
    exact h1
  let e : ↥(commutator ↥X) →* ↥P :=
    { toFun := fun x => ⟨((x : ↥X) : G), hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : ↥P => (y : G)) h))
  have : Group.IsSolvable ↥(commutator ↥X) := Group.isSolvable_of_isSolvable_injective he
  exact Group.isSolvable_commutator_iff.mp inferInstance

end CFSG.Quasithin.H13

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8
open Subgroup

public theorem center_eq_bot_of_simple {Y : Type} [Group Y] (hs : IsSimpleGroup Y)
    (hns : ¬ Group.IsSolvable Y) : center Y = ⊥ := by
  rcases hs.eq_bot_or_eq_top_of_normal (center Y) with h | h
  · exact h
  · exfalso
    apply hns
    refine Group.isSolvable_of_comm (G := Y) (fun a b => ?_)
    have : a ∈ center Y := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 this b).symm

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.GH74.Uniqueness.Bender.isSolvable_of_le_isSolvable {J K : Subgroup G} (hJK : J ≤ K) [Group.IsSolvable K] :
    Group.IsSolvable J :=
  Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hJK)
    (Subgroup.inclusion_injective hJK)

end CFSG.ABGTheoremB

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Thm211
open scoped Pointwise
universe u
variable {Γ : Type u} [Group Γ]

public theorem isSolvable_of_le {P Q : Subgroup Γ} (h : P ≤ Q) (hQ : Group.IsSolvable Q) :
    Group.IsSolvable P :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)

end CFSG.SignalizerFunctorTheorem.McBride.Near.Thm211

namespace CFSG.Quasithin.H13.NQCat.T513P

public theorem isSolvable_map {G H : Type*} [Group G] [Group H] (f : G →* H) {K : Subgroup G}
    (h : Group.IsSolvable ↥K) : Group.IsSolvable ↥(K.map f) :=
  Group.isSolvable_of_surjective (f.subgroupMap_surjective K)

end CFSG.Quasithin.H13.NQCat.T513P

namespace CFSG

open Subgroup in
public theorem _root_.CFSG.RankThree.PartTwo.Sec6.isSolvable_sup_of_le_normalizer {G : Type*} [Group G] {N T : Subgroup G}
    (hTN : T ≤ normalizer (N : Set G)) (hN : Group.IsSolvable N) (hT : Group.IsSolvable T) :
    Group.IsSolvable ↥(N ⊔ T) := by
  set V := N ⊔ T
  have hNV : N ≤ V := le_sup_left
  have hTV : T ≤ V := le_sup_right
  have hVN : V ≤ normalizer (N : Set G) := sup_le le_normalizer hTN
  have : (N.subgroupOf V).Normal := (normal_subgroupOf_iff_le_normalizer hNV).mpr hVN
  set π := QuotientGroup.mk' (N.subgroupOf V)
  set f : T →* V ⧸ N.subgroupOf V := π.comp (inclusion hTV)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have hv : (v : G) ∈ ((T ⊔ N : Subgroup G) : Set G) := by
      rw [sup_comm]
      exact v.2
    rw [coe_mul_of_left_le_normalizer_right T N hTN] at hv
    obtain ⟨t, ht, n, hn, htn⟩ := hv
    refine ⟨⟨t, ht⟩, ?_⟩
    change π (inclusion hTV ⟨t, ht⟩) = π v
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, mem_subgroupOf]
    have h : ((inclusion hTV ⟨t, ht⟩)⁻¹ * v : V) = (t⁻¹ * v : G) := rfl
    rw [h, ← htn, inv_mul_cancel_left]
    exact hn
  have hNVsol : Group.IsSolvable (N.subgroupOf V) :=
    Group.isSolvable_of_isSolvable_injective (f := (subgroupOfEquivOfLe hNV).toMonoidHom)
      (subgroupOfEquivOfLe hNV).injective
  have hQsol : Group.IsSolvable (V ⧸ N.subgroupOf V) := Group.isSolvable_of_surjective hf
  refine Group.isSolvable_of_ker_le_range (N.subgroupOf V).subtype π ?_
  rw [QuotientGroup.ker_mk', range_subtype]

end CFSG

namespace CFSG.Goldschmidt.LemmaX
variable {G : Type*} [Group G]

public theorem exists_mem_orderOf_eq_two [Finite G] {K : Subgroup G} (hK : ¬ Odd (Nat.card K)) :
    ∃ t ∈ K, orderOf t = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := K) 2
    (Nat.not_odd_iff_even.1 hK).two_dvd
  exact ⟨t, t.2, (Subgroup.orderOf_coe t).trans ht⟩

end CFSG.Goldschmidt.LemmaX
