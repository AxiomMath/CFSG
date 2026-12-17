module

public import CFSG.GH74.GLS.Stage2.Final.Thm4.Defs
public import CFSG.GroupTheory.LocalCores.Fitting
public import CFSG.GroupTheory.LocalCores.Layer

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182

open Subgroup CFSG CFSG.GH74.GLS.Bg CFSG.GH74.GLS.Stage2.Final.Thm4
open scoped commutatorElement

section Norm

variable {G : Type} [Group G]

theorem conj_mem_map_subtype {M : Subgroup G} (K : Subgroup ↥M) [K.Normal] {m : G} (hm : m ∈ M)
    {y : G} (hy : y ∈ K.map M.subtype) : m * y * m⁻¹ ∈ K.map M.subtype := by
  obtain ⟨y', hy', rfl⟩ := hy
  exact ⟨⟨m, hm⟩ * y' * ⟨m, hm⟩⁻¹, ‹K.Normal›.conj_mem y' hy' ⟨m, hm⟩, rfl⟩

end Norm

section Cores

variable {G : Type} [Group G] [Finite G]

theorem Op_le_Fm (r : ℕ) [Fact r.Prime] (M : Subgroup G) : Op r M ≤ Fm M :=
  Subgroup.map_mono (pCore_le_fitting ↥M r)

omit [Finite G] in
theorem isPGroup_Op (r : ℕ) [Fact r.Prime] (M : Subgroup G) : IsPGroup r ↥(Op r M) :=
  (pCore_isPGroup (G := ↥M) (p := r)).map M.subtype

theorem odd_card_of_isPGroup {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {N : Subgroup G}
    (hN : IsPGroup p ↥N) : Odd (Nat.card ↥N) := by
  obtain ⟨n, hn⟩ := hN.exists_card_eq
  rw [hn]
  exact (hp.out.odd_of_ne_two hp2).pow

theorem fm_centralized_of_op {M X : Subgroup G}
    (h : ∀ r : ℕ, r.Prime → ∀ x ∈ X, ∀ y ∈ Op r M, x * y * x⁻¹ = y) :
    ∀ x ∈ X, ∀ y ∈ Fm M, x * y * x⁻¹ = y := by
  have hle : Fm M ≤ centralizer (X : Set G) := by
    change (fittingSubgroup ↥M).map M.subtype ≤ _
    rw [fitting_eq_sup_pCore, Subgroup.map_iSup]
    refine iSup_le fun r => ?_
    have hr : (r.1.1).Prime := Nat.prime_of_mem_primeFactors r.1.2
    intro y hy x hx
    exact mul_inv_eq_iff_eq_mul.1 (h _ hr x hx y hy)
  intro x hx y hy
  exact mul_inv_eq_iff_eq_mul.2 (hle hy x hx)

end Cores

section Perfect

variable {G : Type} [Group G]

theorem Em_perfect (H : Subgroup G) [Finite G] : ⁅Em H, Em H⁆ = Em H := by
  show ⁅(layer ↥H).map H.subtype, (layer ↥H).map H.subtype⁆ = (layer ↥H).map H.subtype
  rw [← Subgroup.map_commutator, CFSG.LocalCores.layer_perfect]

theorem layer_eq_top_of_Em_eq {X : Subgroup G} (h : Em X = X) : layer ↥X = ⊤ := by
  apply Subgroup.map_injective X.subtype_injective
  rw [Subgroup.map_top, Subgroup.range_subtype]
  exact h

theorem fm_inf_central [Finite G] {M X : Subgroup G} (hXM : X ≤ M) (hXE : Em X = X) {y : G}
    (hyX : y ∈ X) (hyF : y ∈ Fm M) {x : G} (hx : x ∈ X) : y * x = x * y := by
  let N : Subgroup ↥X := (Fm M).subgroupOf X
  have hN : N.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using Final.Thm6.L20.Fm_conj_mem M (hXM g.2) (Subgroup.mem_subgroupOf.1 hn)⟩
  have : Group.IsNilpotent ↥(Fm M) := Bender.Thm1.Fm_nilpotent M
  let φ : ↥N →* ↥(Fm M) :=
    { toFun := fun n => ⟨(n.1 : G), Subgroup.mem_subgroupOf.1 n.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun t : ↥(Fm M) => (t : G)) hab))
  have hnil : Group.IsNilpotent ↥N :=
    Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hφ).symm
  have hNF : N ≤ fittingSubgroup ↥X := CFSG.LocalCores.fitting_characteristic.2.2 N hN hnil
  have hcomm := CFSG.LocalCores.fitting_layer_commute (G := ↥X)
  rw [layer_eq_top_of_Em_eq hXE] at hcomm
  have hmem : (⟨y, hyX⟩ : ↥X) ∈ fittingSubgroup ↥X := hNF (Subgroup.mem_subgroupOf.2 hyF)
  have hcen := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm hmem
  have := Subgroup.mem_centralizer_iff.1 hcen ⟨x, hx⟩ trivial
  exact (congrArg Subtype.val this).symm

end Perfect

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.L182
