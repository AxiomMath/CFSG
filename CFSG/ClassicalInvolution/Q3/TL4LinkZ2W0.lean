module

public import CFSG.ClassicalInvolution.Q3.TL4Conn264A
public import CFSG.ClassicalInvolution.Q3.TL4E3S3ODefs
public import CFSG.ClassicalInvolution.Q3.TL4LinkZ2Defs

public section

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Disconnected (DConnected)
open CFSG.Blueprint

section Defs

variable {Y : Type} [Group Y]

@[expose] def ActsTriv (Λ : Subgroup Y) (x : Y) : Prop :=
  ∀ z ∈ Λ, x * z * x⁻¹ * z⁻¹ ∈ oddCoreOf Λ

@[expose] def ActsLike (Λ : Subgroup Y) (x w : Y) : Prop :=
  ∀ z ∈ Λ, x * z * x⁻¹ * (w * z * w⁻¹)⁻¹ ∈ oddCoreOf Λ

abbrev edgeCent (P : Subgroup Y) (t u : Y) : Subgroup Y :=
  P ⊓ Subgroup.centralizer ({t} : Set Y) ⊓ Subgroup.centralizer ({u} : Set Y)

@[expose] def NoA1 (t u : Y) (R₀ T₀ : Subgroup Y) : Prop :=
  ¬ ∃ w : Y, w * w = 1 ∧ w * t = t * w ∧ w * u = u * w ∧
    w ∉ Subgroup.closure ({t, u} : Set Y) ∧
    R₀ ≤ Subgroup.centralizer ({w} : Set Y) ∧ T₀ ≤ Subgroup.centralizer ({w} : Set Y)

@[expose] def NoThreeMeetSylow (Ω : Set (Subgroup Y)) : Prop :=
  ∀ (S₂ : Sylow 2 Y) (L₁ L₂ L₃ : Subgroup Y), L₁ ∈ Ω → L₂ ∈ Ω → L₃ ∈ Ω → L₁ ≠ L₂ → L₁ ≠ L₃ →
    L₂ ≠ L₃ → 2 < Nat.card ↥(L₁ ⊓ (S₂ : Subgroup Y)) → 2 < Nat.card ↥(L₂ ⊓ (S₂ : Subgroup Y)) →
      2 < Nat.card ↥(L₃ ⊓ (S₂ : Subgroup Y)) → False

noncomputable abbrev fixSylGen (Φ : Set (Subgroup Y)) (σ : MulAut Y) : Subgroup Y :=
  ⨆ Q ∈ {Q : Subgroup Y | (∃ M ∈ Φ, IsSylow2In Q M) ∧ ∀ x ∈ Q, σ x = x}, Q

structure TwinSProp3 {W : Type} [Group W] (Φ : Set (Subgroup W)) (K K' : Subgroup W) (k k' : W)
    (σ : MulAut W) : Prop extends TwinBase3 Φ K K' k k' where
  perm : ∀ M ∈ Φ, M.map σ.toMonoidHom ∈ Φ
  sq : σ * σ = 1
  fixK : ∃ Q : Subgroup W, IsSylow2In Q K ∧ ∀ x ∈ Q, σ x = x
  onK' : ∃ Q : Subgroup W, IsSylow2In Q K' ∧ (∀ x ∈ Q, σ x ∈ Q) ∧ ∀ x ∈ Q, σ x = x → x * x = 1

end Defs

section Cit3

structure Z2Set (n : ℕ) {Y : Type} [Group Y] [Finite Y] (R : Subgroup Y) (S : Sylow 2 R) (t : Y)
    (J : Subgroup Y) (u : Y) (R₀ T₀ : Subgroup Y) (P : Sylow 2 Y) : Prop where
  large : TightLargeHypR 3 n Y R S t
  conn : DConnected (CoreAssembly.conjClass (tightCore R))
  noTri : ¬ TriNbrAll R t
  z2 : LinkZ2 R t
  simple : IsSimpleGroup ↥(genFittingFStar ↥(linkGrp R t))
  index : (genFittingFStar ↥(linkGrp R t)).index ≤ 2
  model : ∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ Even f ∧ p ^ f ≠ 9 ∧
    LieModel (FStarQuot ↥(linkGrp R t)) .PSL 2 p f
  hJ : J ∈ omegaNbr (CoreAssembly.conjClass (tightCore R)) (tightCore R)
  hu : IsUniqueInvolution J u
  hR₀ : IsSylow2In R₀ (tightCore R)
  hR₀u : R₀ ≤ Subgroup.centralizer ({u} : Set Y)
  hT₀ : IsSylow2In T₀ J
  hT₀N : T₀ ≤ Subgroup.normalizer ((tightCore R : Subgroup Y) : Set Y)
  noA1 : NoA1 t u R₀ T₀
  hR₀P : R₀ ≤ (P : Subgroup Y)
  hT₀P : T₀ ≤ (P : Subgroup Y)

@[expose] def TightLinkZ2L2CoreR (n : ℕ) : Prop :=
  ∀ (Y : Type) [Group Y] [Finite Y] (R : Subgroup Y) (S : Sylow 2 R) (t : Y),
    TightLargeHypR 3 n Y R S t → DConnected (CoreAssembly.conjClass (tightCore R)) →
      ¬ TriNbrAll R t → LinkZ2 R t →
      IsSimpleGroup ↥(genFittingFStar ↥(linkGrp R t)) →
      (genFittingFStar ↥(linkGrp R t)).index ≤ 2 →
      (∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ Even f ∧ p ^ f ≠ 9 ∧
        LieModel (FStarQuot ↥(linkGrp R t)) .PSL 2 p f) →
      ∀ J ∈ omegaNbr (CoreAssembly.conjClass (tightCore R)) (tightCore R), ∀ u : Y,
        IsUniqueInvolution J u →
      (∀ R₀ T₀ : Subgroup Y, IsSylow2In R₀ (tightCore R) →
        R₀ ≤ Subgroup.centralizer ({u} : Set Y) → IsSylow2In T₀ J →
        T₀ ≤ Subgroup.normalizer ((tightCore R : Subgroup Y) : Set Y) → NoA1 t u R₀ T₀) →
          False

@[expose] def TightLinkC264One (n : ℕ) : Prop :=
  TightBelowRPlus 3 n → Thm4RBelow 3 n → PhilipHall.Frame.Thm1RTwinLiftSetEBelow n →
  ∀ (Y : Type) [Group Y] [Finite Y] (R : Subgroup Y) (S : Sylow 2 R) (t : Y),
    TightLargeHypR 3 n Y R S t → DConnected (CoreAssembly.conjClass (tightCore R)) →
      ¬ TriNbrAll R t → LinkZ2 R t →
      IsSimpleGroup ↥(genFittingFStar ↥(linkGrp R t)) →
      (genFittingFStar ↥(linkGrp R t)).index ≤ 2 →
      (∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ Even f ∧ p ^ f ≠ 9 ∧
        LieModel (FStarQuot ↥(linkGrp R t)) .PSL 2 p f) →
      ∀ J ∈ omegaNbr (CoreAssembly.conjClass (tightCore R)) (tightCore R), ∀ u : Y,
        IsUniqueInvolution J u →
      ∀ R₀ T₀ : Subgroup Y, IsSylow2In R₀ (tightCore R) →
        R₀ ≤ Subgroup.centralizer ({u} : Set Y) → IsSylow2In T₀ J →
        T₀ ≤ Subgroup.normalizer ((tightCore R : Subgroup Y) : Set Y) →
        (¬ ∃ w : Y, w * w = 1 ∧ w * t = t * w ∧ w * u = u * w ∧
          w ∉ Subgroup.closure ({t, u} : Set Y) ∧
          R₀ ≤ Subgroup.centralizer ({w} : Set Y) ∧ T₀ ≤ Subgroup.centralizer ({w} : Set Y)) →
        (∃ P : Sylow 2 Y, R₀ ≤ (P : Subgroup Y) ∧ T₀ ≤ (P : Subgroup Y)) →
        C264One (CoreAssembly.conjClass (tightCore R)) t u

theorem Z2Set.c264One {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R}
    {t : Y} {J : Subgroup Y} {u : Y} {R₀ T₀ : Subgroup Y} {P : Sylow 2 Y}
    (hs : Z2Set n R S t J u R₀ T₀ P) (h : TightLinkC264One n) (hP : TightBelowRPlus 3 n)
    (h4 : Thm4RBelow 3 n) (htw : PhilipHall.Frame.Thm1RTwinLiftSetEBelow n) :
    C264One (CoreAssembly.conjClass (tightCore R)) t u :=
  h hP h4 htw Y R S t hs.large hs.conn hs.noTri hs.z2 hs.simple hs.index hs.model J hs.hJ u hs.hu
    R₀ T₀ hs.hR₀ hs.hR₀u hs.hT₀ hs.hT₀N hs.noA1 ⟨P, hs.hR₀P, hs.hT₀P⟩

end Cit3

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

end

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem actsTriv_conjSub_iff {Λ : Subgroup G} {g y : G} :
    ActsTriv (conjSub g Λ) y ↔ ActsTriv Λ (g⁻¹ * y * g) := by
  constructor
  · intro h z hz
    have h1 := h _ (Generic.conj_mem_conjSub (n := g) hz)
    rw [Thompson.oddCoreOf_conjSub_eq, mem_conjSub_iff] at h1
    have e : g⁻¹ * (y * (g * z * g⁻¹) * y⁻¹ * (g * z * g⁻¹)⁻¹) * g =
        g⁻¹ * y * g * z * (g⁻¹ * y * g)⁻¹ * z⁻¹ := by
      group
    rwa [e] at h1
  · intro h z hz
    rw [mem_conjSub_iff] at hz
    rw [Thompson.oddCoreOf_conjSub_eq, mem_conjSub_iff]
    have e : g⁻¹ * (y * z * y⁻¹ * z⁻¹) * g =
        g⁻¹ * y * g * (g⁻¹ * z * g) * (g⁻¹ * y * g)⁻¹ * (g⁻¹ * z * g)⁻¹ := by
      group
    rw [e]
    exact h _ hz

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem actsTriv_mul {Λ : Subgroup G} {x y : G}
    (hxN : x ∈ Subgroup.normalizer (Λ : Set G)) (hx : ActsTriv Λ x) (hy : ActsTriv Λ y) :
    ActsTriv Λ (x * y) := by
  intro z hz
  have hxO := mem_normalizer_oddCore_of_mem_normalizer hxN
  have h1 : x * (y * z * y⁻¹ * z⁻¹) * x⁻¹ ∈ oddCoreOf Λ :=
    (Subgroup.mem_normalizer_iff.mp hxO _).mp (hy z hz)
  have h2 := (oddCoreOf Λ).mul_mem h1 (hx z hz)
  have e : x * (y * z * y⁻¹ * z⁻¹) * x⁻¹ * (x * z * x⁻¹ * z⁻¹) =
      x * y * z * (x * y)⁻¹ * z⁻¹ := by
    group
  rwa [e] at h2

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem actsTriv_mul_of_comm {Λ : Subgroup G} {x c : G} (hc : ∀ y ∈ Λ, c * y = y * c)
    (h : ActsTriv Λ x) : ActsTriv Λ (x * c) := by
  intro y hy
  have e : x * c * y * (x * c)⁻¹ * y⁻¹ = x * y * x⁻¹ * y⁻¹ := by
    calc x * c * y * (x * c)⁻¹ * y⁻¹ = x * (c * y) * c⁻¹ * x⁻¹ * y⁻¹ := by group
      _ = x * (y * c) * c⁻¹ * x⁻¹ * y⁻¹ := by rw [hc y hy]
      _ = x * y * x⁻¹ * y⁻¹ := by group
  rw [e]
  exact h y hy

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem actsTriv_mul_of_actsLike {Λ : Subgroup G} {x w : G} (hwΛ : w ∈ Λ)
    (hw2 : w * w = 1) (h : ActsLike Λ x w) : ActsTriv Λ (x * w) := by
  intro y hy
  have h1 := h _ (Λ.mul_mem (Λ.mul_mem hwΛ hy) (Λ.inv_mem hwΛ))
  have e1 : w * (w * y * w⁻¹) * w⁻¹ = y := by
    calc w * (w * y * w⁻¹) * w⁻¹ = (w * w) * y * (w * w)⁻¹ := by group
      _ = y := by rw [hw2]; group
  rw [e1] at h1
  have e2 : x * (w * y * w⁻¹) * x⁻¹ * y⁻¹ = x * w * y * (x * w)⁻¹ * y⁻¹ := by group
  rwa [e2] at h1

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big.C264
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W

public theorem actsTriv_one {Y : Type} [Group Y] (Λ : Subgroup Y) : ActsTriv Λ 1 := by
  intro z hz
  simp

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big.C264

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {Y : Type} [Group Y]

public theorem actsTriv_iff {Λ : Subgroup Y} {x : Y} : ActsTriv Λ x ↔ ActsLike Λ x 1 := by
  constructor
  · intro h z hz
    have h1 := h z hz
    rwa [show x * z * x⁻¹ * z⁻¹ = x * z * x⁻¹ * (1 * z * 1⁻¹)⁻¹ by group] at h1
  · intro h z hz
    have h1 := h z hz
    rwa [show x * z * x⁻¹ * (1 * z * 1⁻¹)⁻¹ = x * z * x⁻¹ * z⁻¹ by group] at h1

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
variable {Y : Type} [Group Y]

public theorem actsLike_conj {Λ : Subgroup Y} {x w : Y} (h : ActsLike Λ x w) (g : Y) :
    ActsLike (conjSub g Λ) (g * x * g⁻¹) (g * w * g⁻¹) := by
  intro z hz
  rw [mem_conjSub_iff] at hz
  rw [Thompson.oddCoreOf_conjSub_eq, mem_conjSub_iff]
  rw [show g⁻¹ * (g * x * g⁻¹ * z * (g * x * g⁻¹)⁻¹ * (g * w * g⁻¹ * z * (g * w * g⁻¹)⁻¹)⁻¹) * g =
    x * (g⁻¹ * z * g) * x⁻¹ * (w * (g⁻¹ * z * g) * w⁻¹)⁻¹ by group]
  exact h _ hz

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {Y : Type} [Group Y]

public theorem actsLike_trans {Λ : Subgroup Y} {x w v : Y} (h1 : ActsLike Λ x w)
    (h2 : ActsLike Λ w v) : ActsLike Λ x v := by
  intro z hz
  have h3 := Subgroup.mul_mem _ (h1 z hz) (h2 z hz)
  rwa [show x * z * x⁻¹ * (w * z * w⁻¹)⁻¹ * (w * z * w⁻¹ * (v * z * v⁻¹)⁻¹) =
    x * z * x⁻¹ * (v * z * v⁻¹)⁻¹ by group] at h3

end CFSG.ClassicalInvolution.Q3.TL4.Z2W

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {Y : Type} [Group Y]

public theorem actsLike_refl (Λ : Subgroup Y) (x : Y) : ActsLike Λ x x := by
  intro z _
  rw [mul_inv_cancel]
  exact Subgroup.one_mem _

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {Y : Type} [Group Y]

public theorem actsLike_symm {Λ : Subgroup Y} {x w : Y} (h : ActsLike Λ x w) :
    ActsLike Λ w x := by
  intro z hz
  have h1 := Subgroup.inv_mem _ (h z hz)
  rwa [mul_inv_rev, inv_inv] at h1

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {G : Type} [Group G]

public theorem actsTriv_pow {Λ : Subgroup G} {x : G} (hxN : x ∈ Subgroup.normalizer (Λ : Set G))
    (hx : ActsTriv Λ x) (m : ℕ) : ActsTriv Λ (x ^ m) := by
  induction m with
  | zero =>
    intro z _
    simp
  | succ m ih =>
    rw [pow_succ]
    exact Z2W.actsTriv_mul (Subgroup.pow_mem _ hxN m) ih hx

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {Y : Type} [Group Y]

public theorem actsTriv_conj {Λ : Subgroup Y} {x : Y} (h : ActsTriv Λ x) (g : Y) :
    ActsTriv (conjSub g Λ) (g * x * g⁻¹) := by
  have h1 := actsLike_conj (actsTriv_iff.mp h) g
  rw [show g * 1 * g⁻¹ = 1 by group] at h1
  exact actsTriv_iff.mpr h1

end CFSG.ClassicalInvolution.Q3.TL4.Z2W
