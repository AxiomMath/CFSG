module

public import CFSG.LocalAnalysis.ABGTheoremB.Setting

public noncomputable section

namespace CFSG.ABGTheoremB

open CFSG.QuasiDihedralFusion CFSG.ABGLocalTools CFSG.ABGQGroups
open scoped Pointwise Classical

namespace Setting

variable {G : Type} [Group G] (σ : Setting G)

@[expose] def x₃ : G := σ.x * σ.x₂

@[expose] def xs (i : Fin 3) : G := ![σ.x, σ.x₂, σ.x₃] i

@[expose] def Ns (i : Fin 3) : Subgroup G := Subgroup.centralizer ({σ.xs i} : Set G)

@[expose] def DeltaEpsMinus : Prop :=
  (σ.height = 1 ∧ σ.q % 4 = 3) ∨ (σ.height ≠ 1 ∧ σ.q % 4 = 1)

@[expose] def F₀ : Subgroup G := σ.D ⊓ Subgroup.centralizer (σ.T : Set G)

@[expose] def Ps (r : ℕ) (i : Fin 3) : Subgroup G := pCoreIn r (σ.Ns i)

end Setting

namespace TotallyInverted

variable {G : Type} [Group G]

@[expose] def conjSub (g : G) (X : Subgroup G) : Subgroup G :=
  X.map (MulAut.conj g).toMonoidHom

structure Data [Finite G] (σ : Setting G) (r : ℕ) where
  prime : r.Prime
  ne_two : r ≠ 2
  dvd : r ∣ Nat.card σ.ON
  exceptional : σ.Exceptional r
  totallyInverted : σ.TotallyInverted r
  a : G
  a_mem : a ∈ σ.M
  a_three : ∃ k : ℕ, a ^ 3 ^ k = 1
  a_cycle : ∀ i : Fin 3, a * σ.xs i * a⁻¹ = σ.xs (i + 1)
  d : G
  d_mem : d ∈ σ.D
  d_x : d * σ.x * d⁻¹ = σ.x
  d_x₂ : d * σ.x₂ * d⁻¹ = σ.x₃
  M_eq : σ.M = σ.C ⊔ Subgroup.closure ({d, a} : Set G)
  F₀_sylow : IsSylowOf 2 σ.F₀ σ.C
  F₀_abelian : ∀ g ∈ σ.F₀, ∀ h ∈ σ.F₀, g * h = h * g
  F₀_omega : ∀ g ∈ σ.F₀, g ^ 2 = 1 → g ∈ σ.T
  L_normal : σ.N ≤ Subgroup.normalizer (σ.L : Set G)
  T_le_L : σ.T ≤ σ.L
  J : Subgroup G
  J_le : J ≤ σ.L₀
  L₀_eq : σ.L₀ = J ⊔ σ.ON
  J_centralizes : J ≤ Subgroup.centralizer (σ.ON : Set G)
  J_normal : σ.N ≤ Subgroup.normalizer (J : Set G)
  J_inf : J ⊓ σ.ON = ⊥ ∨ (σ.q = 9 ∧ σ.height = 1 ∧ Nat.card (J ⊓ σ.ON : Subgroup G) = 3)
  J_sl2 : J ⊓ σ.ON = ⊥ → ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = σ.q ∧
    Nonempty (J ≃* Matrix.SpecialLinearGroup (Fin 2) F)
  W : Subgroup G
  W_eq : W = oddCoreIn (σ.C ⊓ J)
  W_cyclic : IsCyclic W
  W_coprime : ¬ r ∣ Nat.card W
  Op_C : pCoreIn r σ.C = ⊥
  P_conj : ∀ i : Fin 3, conjSub a (σ.Ps r i) = σ.Ps r (i + 1)
  P_abelian : ∀ i : Fin 3, ∀ g ∈ σ.Ps r i, ∀ h ∈ σ.Ps r i, g * h = h * g
  P_centralized : ∀ i : Fin 3, σ.Ps r i ≤ Subgroup.centralizer ({σ.xs i} : Set G)
  P_inverted : ∀ i j : Fin 3, j ≠ i → ∀ u ∈ σ.Ps r i, σ.xs j * u * (σ.xs j)⁻¹ = u⁻¹
  P_sylow : IsSylowOf r (σ.Ps r 0) σ.ON
  Q : Fin 3 → Subgroup G
  Qs : Fin 3 → Subgroup G
  Q_trivial : ¬ (σ.DeltaEpsMinus ∧ r ∣ σ.q) → ∀ i, Q i = ⊥ ∧ Qs i = ⊥
  Q_le : ∀ i, Q i ≤ conjSub (a ^ (i : ℕ)) J ∧ Qs i ≤ conjSub (a ^ (i : ℕ)) J
  Q_pgroup : ∀ i, IsPGroup r (Q i) ∧ IsPGroup r (Qs i)
  Q_C : ∀ i, σ.C ≤ Subgroup.normalizer (Q i : Set G) ∧ σ.C ≤ Subgroup.normalizer (Qs i : Set G)
  Q_conj : ∀ i, conjSub a (Q i) = Q (i + 1) ∧ conjSub a (Qs i) = Qs (i + 1)
  Q_cases : σ.DeltaEpsMinus ∧ r ∣ σ.q → ∀ i : Fin 3,
    Q i ≠ Qs i ∧ Nat.card (Q i) = σ.q ∧ Nat.card (Qs i) = σ.q ∧
    conjSub (a ^ (i : ℕ)) J = Q i ⊔ Qs i ∧
    (∃ z ∈ conjSub (a ^ (i : ℕ)) σ.D, conjSub z (Q i) = Qs i) ∧
    (∀ X : Subgroup G, X ≤ conjSub (a ^ (i : ℕ)) J → IsPGroup r X →
      σ.C ≤ Subgroup.normalizer (X : Set G) → X ≤ Q i ∨ X ≤ Qs i) ∧
    (∀ X : Subgroup G, X ≤ Q i → σ.C ≤ Subgroup.normalizer (X : Set G) → X = ⊥ ∨ X = Q i) ∧
    (∀ X : Subgroup G, X ≤ Qs i → σ.C ≤ Subgroup.normalizer (X : Set G) → X = ⊥ ∨ X = Qs i) ∧
    Q i ≤ Subgroup.centralizer (σ.Ps r i : Set G) ∧
    Qs i ≤ Subgroup.centralizer (σ.Ps r i : Set G)
  P : Subgroup G
  P_sylowC : IsSylowOf r P σ.C
  P_D : σ.D ≤ Subgroup.normalizer (P : Set G)
  P_L : P ⊓ σ.L = ⊥
  lemma71 : ∀ i : Fin 3, maximals (signalizers (σ.Ns i) σ.C r) =
    if σ.DeltaEpsMinus ∧ r ∣ σ.q then {σ.Ps r i ⊔ Q i, σ.Ps r i ⊔ Qs i} else {σ.Ps r i}
  lemma72 : ∀ (i : Fin 3) (R : Subgroup G), IsSylowOf r R σ.C →
    {U | U ∈ maximals (signalizersPerm (σ.Ns i) σ.T σ.C r) ∧ R ≤ U} =
      if σ.DeltaEpsMinus ∧ r ∣ σ.q then
        {R ⊔ Q i ⊔ σ.Ps r i, R ⊔ Qs i ⊔ σ.Ps r i} else {R ⊔ σ.Ps r i}

end TotallyInverted

end CFSG.ABGTheoremB

end

namespace CFSG.ABGTheoremB.TotallyInverted.Sec11
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G] {σ : Setting G} {r : ℕ} (Δ : Data σ r)

public theorem Ps_zero_ne_bot (Δ : Data σ r) : σ.Ps r 0 ≠ ⊥ := by
  have : Fact r.Prime := ⟨Δ.prime⟩
  intro h
  have hc := Δ.P_sylow.card_eq
  rw [h, Subgroup.card_bot] at hc
  have hpos : 0 < (Nat.card σ.ON).factorization r :=
    Nat.Prime.factorization_pos_of_dvd Δ.prime Nat.card_pos.ne' Δ.dvd
  exact (Nat.one_lt_pow hpos.ne' Δ.prime.one_lt).ne' hc.symm

end CFSG.ABGTheoremB.TotallyInverted.Sec11

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem F₀_le_C : σ.F₀ ≤ σ.C := inf_le_right

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G]

public theorem mem_conjSub {g x : G} {X : Subgroup G} : x ∈ conjSub g X ↔ g⁻¹ * x * g ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conj_mem_conjSub {g x : G} {X : Subgroup G} (hx : x ∈ X) : g * x * g⁻¹ ∈ conjSub g X :=
  ⟨x, hx, by simp [MulAut.conj_apply]⟩

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_eq_self_iff {g : G} {X : Subgroup G} :
    conjSub g X = X ↔ g ∈ Subgroup.normalizer (X : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.Semidihedral.AllPrime
open CFSG.ABGTheoremB
open CFSG.ABGTheoremB.TotallyInverted
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem fi_conjSub_one (X : Subgroup G) : conjSub 1 X = X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [MulAut.conj_apply] using hx
  · intro hy
    exact ⟨y, hy, by simp⟩

end CFSG.Semidihedral.AllPrime

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_mono {g : G} {X Y : Subgroup G} (h : X ≤ Y) : conjSub g X ≤ conjSub g Y :=
  Subgroup.map_mono h

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.Semidihedral.AllPrime
open CFSG.ABGTheoremB
open CFSG.ABGTheoremB.TotallyInverted
variable {G : Type} [Group G] [Finite G] {σ : Setting G} {ρ : ℕ}

public theorem fi_J_inf_eq_bot (Δ : Data σ ρ) (hδ : σ.DeltaEpsMinus) : Δ.J ⊓ σ.ON = ⊥ := by
  refine Δ.J_inf.resolve_right ?_
  rintro ⟨h9, hh, -⟩
  rcases hδ with ⟨-, h3⟩ | ⟨hh', -⟩
  · rw [h9] at h3
    exact absurd h3 (by decide)
  · exact hh' hh

end CFSG.Semidihedral.AllPrime

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G]

public theorem coe_conjSub (g : G) (X : Subgroup G) :
    (conjSub g X : Set G) = MulAut.conj g '' (X : Set G) :=
  Subgroup.coe_map _ X

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_eq_self {g : G} {X : Subgroup G} (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    conjSub g X = X := by
  ext x
  rw [mem_conjSub, Subgroup.mem_normalizer_iff''.mp hg x]

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem card_conjSub (g : G) (X : Subgroup G) : Nat.card (conjSub g X) = Nat.card X :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G]

public theorem exists_le_conjSub_of_isSylowOf [Finite G] {p : ℕ} [Fact p.Prime] {P K X : Subgroup G}
    (hP : IsSylowOf p P K) (hXK : X ≤ K) (hX : IsPGroup p X) :
    ∃ c ∈ K, X ≤ conjSub c P := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨Q', hQ'⟩ := (hX.comap_subtype (K := K)).exists_le_sylow
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq K Q Q'
  refine ⟨c, c.2, fun x hx => ?_⟩
  have hx' : (⟨x, hXK hx⟩ : K) ∈ ((c • Q : Sylow p K) : Subgroup K) := hQ' hx
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx'
  rw [Omnibus.mem_conjSub]
  refine ⟨_, hx', ?_⟩
  simp [MulAut.inv_apply]

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.Sec10
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_le_conjSub_iff {g : G} {X Y : Subgroup G} :
    conjSub g X ≤ conjSub g Y ↔ X ≤ Y := by
  constructor
  · intro h x hx
    have := h (Omnibus.conj_mem_conjSub (g := g) hx)
    rw [Omnibus.mem_conjSub] at this
    simpa [mul_assoc] using this
  · intro h x hx
    rw [Omnibus.mem_conjSub] at hx ⊢
    exact h hx

end CFSG.ABGTheoremB.TotallyInverted.Sec10

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_sup (g : G) (X Y : Subgroup G) :
    conjSub g (X ⊔ Y) = conjSub g X ⊔ conjSub g Y :=
  Subgroup.map_sup X Y _

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_eq_self_of_mem {g : G} {X : Subgroup G} (hg : g ∈ X) : conjSub g X = X :=
  DataConstruction.conjSub_eq_self_iff.mpr (Subgroup.le_normalizer hg)

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_bot (g : G) : conjSub g (⊥ : Subgroup G) = ⊥ :=
  Subgroup.map_bot _

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem conjSub_inf (g : G) (X Y : Subgroup G) :
    conjSub g (X ⊓ Y) = conjSub g X ⊓ conjSub g Y :=
  Subgroup.map_inf_eq X Y _ (MulAut.conj g).injective

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G]

public theorem isPGroup_conjSub {p : ℕ} {X : Subgroup G} (hX : IsPGroup p X) (g : G) :
    IsPGroup p (conjSub g X) :=
  hX.map _

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open CFSG.ABGLocalTools
open scoped Pointwise
variable {G : Type} [Group G]

public theorem isSylowOf_conjSub [Finite G] {p : ℕ} [Fact p.Prime] {P K : Subgroup G}
    (h : IsSylowOf p P K) (g : G) : IsSylowOf p (conjSub g P) (conjSub g K) :=
  isSylowOf_of_card (conjSub_mono h.le) (by rw [card_conjSub, card_conjSub, h.card_eq])

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy
