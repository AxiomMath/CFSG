module

public import CFSG.ClassicalInvolution.Asc77.AscIHLie
public import CFSG.ClassicalInvolution.SmallCases.DSplitDefs
public import CFSG.ClassicalInvolution.Asc77.WP1Defs

public section

namespace CFSG.ClassicalInvolution.Asc77

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open scoped commutatorElement

@[expose] def CITBelowAll (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ e : ℕ, 5 ≤ p ^ e → CITBelowU p e n

section Notation

variable {G : Type} [Group G]

@[expose] def MuIso (Ω : Set (Subgroup G)) (W : Subgroup G) (X : Type) [Group X] : Prop :=
  Nonempty (↥(muGroup Ω W) ≃* X)

@[expose] def MuIsoZ2 (Ω : Set (Subgroup G)) (W : Subgroup G) : Prop :=
  MuIso Ω W (Multiplicative (ZMod 2))

@[expose] def MuIsoS3 (Ω : Set (Subgroup G)) (W : Subgroup G) : Prop :=
  MuIso Ω W (Equiv.Perm (Fin 3))

@[expose] def MuIsoE4 (Ω : Set (Subgroup G)) (W : Subgroup G) : Prop :=
  MuIso Ω W (Multiplicative (ZMod 2 × ZMod 2))

@[expose] def MuIsoS4 (Ω : Set (Subgroup G)) (W : Subgroup G) : Prop :=
  MuIso Ω W (Equiv.Perm (Fin 4))

@[expose] def coxeterD4 : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 2; 3, 1, 3, 3; 2, 3, 1, 2; 2, 3, 2, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

@[expose] def MuIsoWylD4 (Ω : Set (Subgroup G)) (W : Subgroup G) : Prop :=
  MuIso Ω W coxeterD4.Group

@[expose] def IsElemAbelian2 (A : Subgroup G) (k : ℕ) : Prop :=
  Nat.card ↥A = 2 ^ k ∧ ∀ x ∈ A, x * x = 1

@[expose] def alphaOf (A : Subgroup G) : Subgroup G :=
  (⨆ a ∈ A, ⨆ (_ : a ≠ 1), ⁅oddCoreOf (Subgroup.centralizer ({a} : Set G)), A⁆) ⊔
    ⨅ a ∈ A, ⨅ (_ : a ≠ 1), oddCoreOf (Subgroup.centralizer ({a} : Set G))

@[expose] def gamma2 (B H : Subgroup G) : Subgroup G :=
  ⨆ A ∈ {A : Subgroup G | A ≤ B ∧ IsElemAbelian2 A 2}, H ⊓ Subgroup.centralizer (A : Set G)

@[expose] def zStarOf (H : Subgroup G) : Subgroup G :=
  ((Subgroup.center (↥H ⧸ classicalInvolutionOddCore ↥H)).comap
    (QuotientGroup.mk' (classicalInvolutionOddCore ↥H))).map H.subtype

@[expose] def WeaklyClosedIn (A S : Subgroup G) : Prop :=
  ∀ g : G, conjSub g A ≤ S → conjSub g A = A

@[expose] def StronglyClosedIn (A S : Subgroup G) : Prop :=
  A ≤ S ∧ ∀ a ∈ A, ∀ g : G, g * a * g⁻¹ ∈ S → g * a * g⁻¹ ∈ A

@[expose] def oddTwoCoreOf (Y : Subgroup G) : Subgroup G :=
  ((sSup {N : Subgroup (↥Y ⧸ classicalInvolutionOddCore ↥Y) | N.Normal ∧ IsPGroup 2 N}).comap
    (QuotientGroup.mk' (classicalInvolutionOddCore ↥Y))).map Y.subtype

@[expose] def oTwoCore (H : Subgroup G) : Subgroup G :=
  (sSup {N : Subgroup ↥H | N.Normal ∧ IsPGroup 2 N}).map H.subtype

@[expose] def centralizerModOdd (H L : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ H ∧ x ∈ Subgroup.normalizer (L : Set G) ∧
    x ∈ Subgroup.normalizer (oddCoreOf L : Set G) ∧ ∀ l ∈ L, ⁅x, l⁆ ∈ oddCoreOf L}
  one_mem' := by
    refine ⟨H.one_mem, Subgroup.one_mem _, Subgroup.one_mem _, fun l _ => ?_⟩
    simp
  mul_mem' := by
    rintro x y ⟨hxH, hxL, hxO, hx⟩ ⟨hyH, hyL, hyO, hy⟩
    refine ⟨H.mul_mem hxH hyH, Subgroup.mul_mem _ hxL hyL, Subgroup.mul_mem _ hxO hyO,
      fun l hl => ?_⟩
    have key : ⁅x * y, l⁆ = (x * ⁅y, l⁆ * x⁻¹) * ⁅x, l⁆ := by
      simp only [commutatorElement_def]; group
    rw [key]
    refine (oddCoreOf L).mul_mem ?_ (hx l hl)
    exact (Subgroup.mem_normalizer_iff.mp hxO _).mp (hy l hl)
  inv_mem' := by
    rintro x ⟨hxH, hxL, hxO, hx⟩
    refine ⟨H.inv_mem hxH, Subgroup.inv_mem _ hxL, Subgroup.inv_mem _ hxO, fun l hl => ?_⟩
    have key : ⁅x⁻¹, l⁆ = x⁻¹ * ⁅x, l⁆⁻¹ * x := by
      simp only [commutatorElement_def]; group
    rw [key]
    have h1 : ⁅x, l⁆⁻¹ ∈ oddCoreOf L := (oddCoreOf L).inv_mem (hx l hl)
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hxO) _).mp h1
    simpa using this

@[expose] def omegaOfSet (Ω : Set (Subgroup G)) (Δ : Set (Subgroup G)) : Set (Subgroup G) :=
  {J | J ∈ Ω ∧ ∀ K ∈ Δ, J ∈ omegaNbr Ω K}

@[expose] def dComp (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  {J | Relation.ReflTransGen (fun M N : Subgroup G => N ∈ Ω ∧ Disconnected.dAdj Ω M N) K J}

end Notation

@[expose] def HasLieType (p f : ℕ) [Fact p.Prime] {G : Type} [Group G] (Ω : Set (Subgroup G))
    (t : CFSG.Assembly.LowTwoRank.StatedLieTag) (n : ℕ) : Prop :=
  ∃ D : OmegaLie p f Ω, D.card = 1 ∧ ∃ i : Fin D.card, D.tag i = t ∧ D.rank i = n

@[expose] def IsOrthTag (d : ℕ) (ε : Bool) (t : CFSG.Assembly.LowTwoRank.StatedLieTag) (n : ℕ) :
    Prop :=
  (d = 5 ∧ t = .PSp ∧ n = 2) ∨
  (d = 6 ∧ ε = true ∧ t = .PSL ∧ n = 4) ∨ (d = 6 ∧ ε = false ∧ t = .PSU ∧ n = 4) ∨
  (7 ≤ d ∧ d % 2 = 1 ∧ t = .POmegaOdd ∧ 2 * n + 1 = d) ∨
  (8 ≤ d ∧ d % 2 = 0 ∧ ε = true ∧ t = .POmegaPlus ∧ 2 * n = d) ∨
  (8 ≤ d ∧ d % 2 = 0 ∧ ε = false ∧ t = .POmegaMinus ∧ 2 * n = d)

@[expose] def HasOrthType (p f : ℕ) [Fact p.Prime] {G : Type} [Group G] (Ω : Set (Subgroup G))
    (d : ℕ) (ε : Bool) : Prop :=
  ∃ t n, IsOrthTag d ε t n ∧ HasLieType p f Ω t n

@[expose] def SectionLieType (p f : ℕ) [Fact p.Prime] {G : Type} [Group G] (Ω : Set (Subgroup G))
    (Y : Subgroup G) (t : CFSG.Assembly.LowTwoRank.StatedLieTag) (n : ℕ) : Prop :=
  ∃ D : LieSystemData p f (↥Y ⧸ classicalInvolutionOddCore ↥Y)
    (oddQuotientFamily (restrictFamily Ω Y)),
    D.card = 1 ∧ ∃ i : Fin D.card, D.tag i = t ∧ D.rank i = n

@[expose] def SectionOrthType (p f : ℕ) [Fact p.Prime] {G : Type} [Group G] (Ω : Set (Subgroup G))
    (Y : Subgroup G) (d : ℕ) (ε : Bool) : Prop :=
  ∃ t n, IsOrthTag d ε t n ∧ SectionLieType p f Ω Y t n

@[expose] def piSign (p f : ℕ) : Bool := decide (p ^ f % 4 = 1)

@[expose] def signMul (a b : Bool) : Bool := decide (a = b)

end CFSG.ClassicalInvolution.Asc77

end

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDimTool
open CFSG
open CFSG.Open hiding StatedLieTag
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
set_option linter.unusedSectionVars false

public theorem orth_ne_g2d4 {d : ℕ} {ε : Bool} {tag : CFSG.Assembly.LowTwoRank.StatedLieTag} {k : ℕ}
    (h : IsOrthTag d ε tag k) : tag ≠ .G2 ∧ tag ≠ .trialityD4 := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ |
    ⟨-, -, -, rfl, -⟩ <;> exact ⟨by decide, by decide⟩

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDimTool

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S19R
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem not_muIsoZ2_of_muIsoS3 {Ω : Set (Subgroup G)} {W : Subgroup G} (h3 : MuIsoS3 Ω W) :
    ¬ MuIsoZ2 Ω W := by
  rintro ⟨e2⟩
  obtain ⟨e3⟩ := h3
  have h := (Nat.card_congr e2.toEquiv).symm.trans (Nat.card_congr e3.toEquiv)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_perm, Nat.card_fin] at h
  norm_num [Nat.factorial] at h

end CFSG.ClassicalInvolution.Disconnected.AschTight.S19R

namespace CFSG.ClassicalInvolution.Asc77.T7D
open CFSG.ClassicalInvolution
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {W : Subgroup G}

omit [Finite G] in
public theorem muGroup_comm_of_E4 (h : MuIsoE4 Ω W) (a b : ↥(muGroup Ω W)) : a * b = b * a := by
  obtain ⟨e⟩ := h
  apply e.injective
  rw [map_mul, map_mul]
  exact mul_comm _ _

end CFSG.ClassicalInvolution.Asc77.T7D

namespace CFSG.ClassicalInvolution.Asc77.T7A
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Disconnected
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem mem_of_mem_dComp {K J : Subgroup G} (hK : K ∈ Ω) (hJ : J ∈ dComp Ω K) : J ∈ Ω := by
  induction hJ with
  | refl => exact hK
  | tail _ hbc _ => exact hbc.1

end CFSG.ClassicalInvolution.Asc77.T7A

namespace CFSG.ClassicalInvolution.Asc77.T7A
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Disconnected
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem mem_dComp_of_mem_omegaNbr {K J : Subgroup G} (hJ : J ∈ omegaNbr Ω K) :
    J ∈ dComp Ω K :=
  Relation.ReflTransGen.single ⟨hJ.1, Or.inl hJ⟩

end CFSG.ClassicalInvolution.Asc77.T7A

namespace CFSG.ClassicalInvolution.Asc77.C25W
open CFSG.Open (classicalInvolutionOddCore)
open CFSG.ClassicalInvolution
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem mem_zStarOf_iff (H : Subgroup G) {x : G} :
    x ∈ zStarOf H ↔ x ∈ H ∧ ∀ y ∈ H, x⁻¹ * y⁻¹ * x * y ∈ oddCoreOf H := by
  unfold zStarOf
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h.2, fun y hy => ?_⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_center_iff] at hh
    have h1 := hh (QuotientGroup.mk (⟨y, hy⟩ : ↥H))
    rw [← QuotientGroup.mk'_apply (classicalInvolutionOddCore ↥H) (⟨y, hy⟩ : ↥H), ← map_mul,
      ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h1
    exact Subgroup.mem_map.mpr ⟨_, h1, by simp [mul_assoc]⟩
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk'_apply (classicalInvolutionOddCore ↥H) y, ← map_mul, ← map_mul,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    obtain ⟨w, hw, hwv⟩ := Subgroup.mem_map.mp (hc (y : G) y.2)
    have hwv' : (w : G) = x⁻¹ * (y : G)⁻¹ * x * y := hwv
    have : (y * (⟨x, hx⟩ : ↥H))⁻¹ * ((⟨x, hx⟩ : ↥H) * y) = w := by
      apply Subtype.ext
      rw [hwv']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    rw [this]
    exact hw

end CFSG.ClassicalInvolution.Asc77.C25W

namespace CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_oddCore_le_alphaOf {c : G} (hc1 : c ≠ 1) (A₀ : Subgroup G) (hcA : c ∈ A₀) :
    ⁅oddCoreOf (Subgroup.centralizer ({c} : Set G)), A₀⁆ ≤ alphaOf A₀ := by
  unfold alphaOf
  exact le_sup_of_le_left (le_iSup₂_of_le c hcA (le_iSup_of_le hc1 le_rfl))

end CFSG.ClassicalInvolution.Asc77

namespace CFSG.ClassicalInvolution.Q3.Disc3
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem alphaOf_eq_bot_of_oddCentralizers {A : Subgroup G} (hA : ∃ a ∈ A, a ≠ 1)
    (h : ∀ a ∈ A, a ≠ 1 → oddCoreOf (Subgroup.centralizer ({a} : Set G)) = ⊥) :
    alphaOf A = ⊥ := by
  unfold alphaOf
  have h1 : (⨆ a ∈ A, ⨆ (_ : a ≠ 1), ⁅oddCoreOf (Subgroup.centralizer ({a} : Set G)), A⁆) =
      ⊥ := by
    refine le_bot_iff.mp (iSup₂_le fun a ha => iSup_le fun hne => ?_)
    exact (by rw [h a ha hne, Subgroup.commutator_bot_left] :
      ⁅oddCoreOf (Subgroup.centralizer ({a} : Set G)), A⁆ = ⊥).le
  have h2 : (⨅ a ∈ A, ⨅ (_ : a ≠ 1), oddCoreOf (Subgroup.centralizer ({a} : Set G))) = ⊥ := by
    obtain ⟨a, ha, hne⟩ := hA
    exact le_bot_iff.mp ((iInf₂_le a ha).trans ((iInf_le _ hne).trans (h a ha hne).le))
  rw [h1, h2, sup_bot_eq]

end CFSG.ClassicalInvolution.Q3.Disc3

namespace CFSG.ClassicalInvolution.Hat2A7S8.T21
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem mem_of_mem_dComp {K M : Subgroup G} (hK : K ∈ Ω) (hM : M ∈ dComp Ω K) : M ∈ Ω := by
  induction hM with
  | refl => exact hK
  | tail _ hbc _ => exact hbc.1

end CFSG.ClassicalInvolution.Hat2A7S8.T21
