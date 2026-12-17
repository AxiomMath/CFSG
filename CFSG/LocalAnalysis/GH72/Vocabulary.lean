module

public import CFSG.LocalAnalysis.GH72.Core
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
public import CFSG.Foundations.Basic
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs

public section

namespace CFSG.GH72

open Subgroup
open scoped MatrixGroups

section Vocabulary

variable {G : Type*} [Group G]

abbrev O (H : Subgroup G) : Subgroup G := (CFSG.oddCore H).map H.subtype

abbrev O2 (H : Subgroup G) : Subgroup G := CFSG.GorensteinWalter.twoResidualOf H

abbrev Bar (H : Subgroup G) : Type _ := H ⧸ CFSG.oddCore H

@[expose] def bar (H K : Subgroup G) : Subgroup (Bar H) := (K.subgroupOf H).map (QuotientGroup.mk' _)

abbrev C (a : G) : Subgroup G := centralizer ({a} : Set G)

@[expose] def IsIsolatedIn (H : Subgroup G) (t : G) : Prop :=
  t ∈ H ∧ orderOf t = 2 ∧ ∀ h ∈ H, Commute (h * t * h⁻¹) t → h * t * h⁻¹ = t

@[expose] def Covers (H M₀ OM : Subgroup G) : Prop := M₀ ≤ (H ⊓ M₀) ⊔ OM

@[expose] def IsE16 (E : Subgroup G) : Prop := CFSG.Open.IsElemAbelian 2 E ∧ Nat.card E = 16

@[expose] def IsDih (D : Subgroup G) : Prop := ∃ a : ℕ, 1 ≤ a ∧ Nonempty (D ≃* DihedralGroup (2 ^ a))

@[expose] def IsDihNonab (D : Subgroup G) : Prop := ∃ a : ℕ, 2 ≤ a ∧ Nonempty (D ≃* DihedralGroup (2 ^ a))

@[expose] def IsL2OrA7 (L : Type*) [Group L] (qmin : ℕ) : Prop :=
  Nonempty (L ≃* alternatingGroup (Fin 7)) ∨
    ∃ p k : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ qmin ≤ p ^ k ∧ Nonempty (L ≃* PSL(2, GaloisField p k))

@[expose] def IsL2PGL2OrA7OrV4 (L : Type*) [Group L] : Prop :=
  IsL2OrA7 L 5 ∨
    (∃ p k : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ 3 ≤ p ^ k ∧
      Nonempty (L ≃* CFSG.GorensteinWalter.PGL2 (GaloisField p k))) ∨
    IsKleinFour L

@[expose] def HasNormalTwoComplement (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, K ≤ H ∧ (K.subgroupOf H).Normal ∧ Odd (Nat.card K) ∧
    ∃ n : ℕ, K.relIndex H = 2 ^ n

@[expose] def xySup (X Y : Subgroup G) (f : G → G → Subgroup G) : Subgroup G :=
  ⨆ (x : G) (_ : x ∈ X) (_ : x ≠ 1) (y : G) (_ : y ∈ Y) (_ : y ≠ 1), f x y

@[expose] def XYGenerated (X Y F : Subgroup G) : Prop :=
  F = xySup X Y fun x y => F ⊓ O (C x) ⊓ O (C y)

@[expose] def theta (X Y : Subgroup G) (a : G) : Subgroup G :=
  xySup X Y fun x y => C a ⊓ O (C x) ⊓ O (C y)

structure IsXYBalanced (X Y : Subgroup G) : Prop where
  a₁ : ∀ x ∈ X, x ≠ 1 → ∀ a ∈ X ⊔ Y, a ∉ Y → O (C x) ⊓ C a ≤ O (C a)
  a₂ : ∀ y ∈ Y, y ≠ 1 → ∀ b ∈ X ⊔ Y, b ∉ X → O (C y) ⊓ C b ≤ O (C b)
  b₁ : ∀ x ∈ X, x ≠ 1 → ∀ D : Subgroup G, D ≤ C x → Odd (Nat.card D) →
    X ⊔ Y ≤ normalizer (D : Set G) → ⁅D, X⁆ ⊔ ⁅⁅D, Y⁆, ⁅D, Y⁆⁆ ≤ O (C x)
  b₂ : ∀ y ∈ Y, y ≠ 1 → ∀ D : Subgroup G, D ≤ C y → Odd (Nat.card D) →
    X ⊔ Y ≤ normalizer (D : Set G) → ⁅D, Y⁆ ⊔ ⁅⁅D, X⁆, ⁅D, X⁆⁆ ≤ O (C y)
  c : ∀ (p : ℕ) (P : Subgroup G), p.Prime → p ≠ 2 → IsPGroup p P →
    X ⊔ Y ≤ normalizer (P : Set G) → XYGenerated X Y P →
    ∀ Q ≤ P, X ⊔ Y ≤ normalizer (Q : Set G) → XYGenerated X Y Q

structure DDDecomp (S S₁ S₂ : Subgroup G) : Prop where
  sup_eq : S₁ ⊔ S₂ = S
  inf_eq : S₁ ⊓ S₂ = ⊥
  commute : S₂ ≤ centralizer (S₁ : Set G)
  dih₁ : IsDih S₁
  dih₂ : IsDihNonab S₂

structure HasProductFusion (S₁ S₂ : Subgroup G) : Prop where
  conj₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, orderOf x = 2 → orderOf y = 2 → IsConj x y
  conj₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, orderOf x = 2 → orderOf y = 2 → IsConj x y
  conj₃ : ∀ x ∈ S₁ ⊔ S₂, ∀ y ∈ S₁ ⊔ S₂, x ∉ S₁ → x ∉ S₂ → y ∉ S₁ → y ∉ S₂ →
    orderOf x = 2 → orderOf y = 2 → IsConj x y
  separate : ∀ x ∈ S₁ ⊔ S₂, ∀ y ∈ S₁ ⊔ S₂, orderOf x = 2 → IsConj x y →
    (x ∈ S₁ ↔ y ∈ S₁) ∧ (x ∈ S₂ ↔ y ∈ S₂)

@[expose] def IsMaxInvIn (p : ℕ) (A H P : Subgroup G) : Prop :=
  P ≤ H ∧ IsPGroup p P ∧ A ≤ normalizer (P : Set G) ∧
    ∀ Q : Subgroup G, Q ≤ H → IsPGroup p Q → A ≤ normalizer (Q : Set G) → P ≤ Q → Q = P

end Vocabulary

structure Sec3Setting (G : Type*) [Group G] [Finite G] where
  S : Sylow 2 G
  S₁ : Subgroup G
  S₂ : Subgroup G
  decomp : DDDecomp (S : Subgroup G) S₁ S₂
  noIndexTwo : ∀ N : Subgroup G, N.Normal → N.index ≠ 2

end CFSG.GH72

namespace CFSG.GH72

open Subgroup
open scoped MatrixGroups Pointwise

section QuotientShapes

variable {G : Type} [Group G]

@[expose] def QuotIs (K N : Subgroup G) (P : ∀ L : Type, Group L → Prop) : Prop :=
  ∃ (L : Type) (_ : Group L) (f : K →* L), Function.Surjective f ∧ f.ker = N.subgroupOf K ∧
    P L inferInstance

@[expose] def QuotIso (K N K' N' : Subgroup G) : Prop :=
  ∃ (L : Type) (_ : Group L) (f : K →* L) (f' : K' →* L), Function.Surjective f ∧
    Function.Surjective f' ∧ f.ker = N.subgroupOf K ∧ f'.ker = N'.subgroupOf K'

end QuotientShapes

structure Sec4Setting (G : Type) [Group G] [Finite G] extends Sec3Setting G where
  mc : MinimalCounterexample G
  fusion : HasProductFusion S₁ S₂
  z₁ : G
  z₂ : G
  hz₁ : z₁ ∈ S₁ ∧ orderOf z₁ = 2 ∧ S₁ ≤ C z₁
  hz₂ : z₂ ∈ S₂ ∧ orderOf z₂ = 2 ∧ S₂ ≤ C z₂

namespace Sec4Setting

variable {G : Type} [Group G] [Finite G] (𝔖 : Sec4Setting G)

variable (A : Subgroup G)

@[expose] def X : Subgroup G := A ⊓ 𝔖.S₁
@[expose] def Y : Subgroup G := A ⊓ 𝔖.S₂
@[expose] def M : Subgroup G := centralizer (𝔖.X A : Set G)
@[expose] def N : Subgroup G := centralizer (𝔖.Y A : Set G)
@[expose] def M₀ : Subgroup G := ⁅O2 (𝔖.M A), O2 (𝔖.M A)⁆ ⊔ O (𝔖.M A)
@[expose] def N₀ : Subgroup G := ⁅O2 (𝔖.N A), O2 (𝔖.N A)⁆ ⊔ O (𝔖.N A)

variable {A} (hAS : A ≤ 𝔖.S) (hA : IsE16 A)

@[expose] def PConstrainedWrt (p : ℕ) (A H Z : Subgroup G) : Prop :=
  ∃ P : Subgroup G, CFSG.ABGLocalTools.IsSylowOf p P (O H) ∧ A ≤ normalizer (P : Set G) ∧
    ¬ Z ≤ centralizer (P : Set G)

@[expose] def IsPLocalA (p : ℕ) (A H : Subgroup G) : Prop :=
  CFSG.IsPLocal p H ∧ A ≤ H ∧ ∃ P : Subgroup G, IsMaxInvIn p A ⊤ P ∧ P ≤ H

@[expose] def IsCoveringFirst (p : ℕ) (A H : Subgroup G) : Prop :=
  IsPLocalA p A H ∧ Covers H (𝔖.M₀ A) (O (𝔖.M A))

@[expose] def IsCoveringSecond (p : ℕ) (A H : Subgroup G) : Prop :=
  IsPLocalA p A H ∧ Covers H (𝔖.N₀ A) (O (𝔖.N A))

@[expose] def IsCovering (p : ℕ) (A H : Subgroup G) : Prop :=
  IsPLocalA p A H ∧ Covers H (𝔖.M₀ A) (O (𝔖.M A)) ∧ Covers H (𝔖.N₀ A) (O (𝔖.N A))

variable (hAS : A ≤ 𝔖.S) (hA : IsE16 A) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)

end Sec4Setting

namespace Sec4Setting

variable {G : Type} [Group G] [Finite G] (𝔖 : Sec4Setting G) {A : Subgroup G}
  (hAS : A ≤ 𝔖.S) (hA : IsE16 A)

@[expose] def WA (A : Subgroup G) : Subgroup G :=
  ⨆ (a : G) (_ : a ∈ A) (_ : a ≠ 1), theta (𝔖.X A) (𝔖.Y A) a

@[expose] def IsM1 (A M₁ : Subgroup G) : Prop :=
  M₁ ≤ 𝔖.M A ∧ (M₁.subgroupOf (𝔖.M A)).Normal ∧ CFSG.Open.IsQuasisimple M₁ ∧
    CFSG.ABGLocalTools.IsSylowOf 2 𝔖.S₂ M₁ ∧ QuotIso M₁ (O M₁) (𝔖.M₀ A) (O (𝔖.M A)) ∧
    ∀ T₁ : Subgroup G, T₁ ≤ 𝔖.S₁ → T₁ ≠ ⊥ →
      M₁ ≤ normalizer (T₁ : Set G) ∧ (M₁.subgroupOf (normalizer (T₁ : Set G))).Normal

@[expose] def IsN1 (A N₁ : Subgroup G) : Prop :=
  N₁ ≤ 𝔖.N A ∧ (N₁.subgroupOf (𝔖.N A)).Normal ∧ CFSG.Open.IsQuasisimple N₁ ∧
    CFSG.ABGLocalTools.IsSylowOf 2 𝔖.S₁ N₁ ∧ QuotIso N₁ (O N₁) (𝔖.N₀ A) (O (𝔖.N A)) ∧
    ∀ T₂ : Subgroup G, T₂ ≤ 𝔖.S₂ → T₂ ≠ ⊥ →
      N₁ ≤ normalizer (T₂ : Set G) ∧ (N₁.subgroupOf (normalizer (T₂ : Set G))).Normal

variable (hAS : A ≤ 𝔖.S) (hA : IsE16 A)

end Sec4Setting

end CFSG.GH72

end

namespace CFSG.GH72.G4b
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_oddCore_iff {H : Subgroup G} (h : H) : h ∈ CFSG.oddCore H ↔ (h : G) ∈ O H := by
  constructor
  · intro hh
    exact ⟨h, hh, rfl⟩
  · rintro ⟨h', hh', he⟩
    rwa [← Subtype.ext he]

end CFSG.GH72.G4b

namespace CFSG.GH72.G4c
open Subgroup
variable {G : Type*} [Group G]

public theorem le_xySup {X Y : Subgroup G} {f : G → G → Subgroup G} {x y : G} (hx : x ∈ X) (hx1 : x ≠ 1)
    (hy : y ∈ Y) (hy1 : y ≠ 1) : f x y ≤ xySup X Y f :=
  le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le hx1
    (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hy1 le_rfl)))))

end CFSG.GH72.G4c

namespace CFSG.GH72.G5d
open Subgroup
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.GH72.exists_isMaxInvIn_le {p : ℕ} {A H Q : Subgroup G} (hQH : Q ≤ H) (hQ : IsPGroup p Q)
    (hAQ : A ≤ normalizer (Q : Set G)) : ∃ P, IsMaxInvIn p A H P ∧ Q ≤ P := by
  set 𝒮 : Set (Subgroup G) :=
    {P | P ≤ H ∧ IsPGroup p P ∧ A ≤ normalizer (P : Set G) ∧ Q ≤ P}
  obtain ⟨P, hQP, hP⟩ := (Set.toFinite 𝒮).exists_le_maximal
    (show Q ∈ 𝒮 from ⟨hQH, hQ, hAQ, le_rfl⟩)
  obtain ⟨⟨hPH, hPp, hAP, -⟩, hmax⟩ := hP
  refine ⟨P, ⟨hPH, hPp, hAP, fun R hRH hR hAR hPR => ?_⟩, hQP⟩
  exact le_antisymm (hmax ⟨hRH, hR, hAR, hQP.trans hPR⟩ hPR) hPR

end CFSG.GH72.G5d

namespace CFSG.GH72.G5d
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.GH72.G4b.bar_le_centralizer_bar {J X P : Subgroup G} (h : X ≤ centralizer (P : Set G)) :
    bar J X ≤ centralizer (bar J P : Set (Bar J)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_centralizer_iff]
  rintro _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (mem_centralizer_iff.mp (h hx) y hy)

end CFSG.GH72.G5d

namespace CFSG.GH72.G4b
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GH72.exists_isMaxInvIn_ge_of_le {p : ℕ} {A H R : Subgroup G} (hRH : R ≤ H) (hR : IsPGroup p R)
    (hAR : A ≤ normalizer (R : Set G)) : ∃ P, IsMaxInvIn p A H P ∧ R ≤ P := by
  set 𝓢 : Set (Subgroup G) :=
    {Q | Q ≤ H ∧ IsPGroup p Q ∧ A ≤ normalizer (Q : Set G) ∧ R ≤ Q} with h𝓢
  have hne : 𝓢.Nonempty := ⟨R, hRH, hR, hAR, le_rfl⟩
  obtain ⟨P, ⟨hPH, hPp, hAP, hRP⟩, hmax⟩ :=
    Set.exists_max_image 𝓢 (fun Q : Subgroup G => Nat.card Q) (Set.toFinite _) hne
  refine ⟨P, ⟨hPH, hPp, hAP, fun Q hQH hQp hAQ hPQ => ?_⟩, hRP⟩
  exact (eq_of_le_of_card_ge hPQ (hmax Q ⟨hQH, hQp, hAQ, hRP.trans hPQ⟩)).symm

end CFSG.GH72.G4b

namespace CFSG.GH72.G4c
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.GH72.G4b.O_le_self (H : Subgroup G) : O H ≤ H := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

end CFSG.GH72.G4c

namespace CFSG.GH72.Sec7
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH72.G5a.covers_mono {K J M₀ OM : Subgroup G} (h : Covers K M₀ OM) (hKJ : K ≤ J) :
    Covers J M₀ OM :=
  h.trans (sup_le_sup_right (inf_le_inf_right _ hKJ) _)

end CFSG.GH72.Sec7

namespace CFSG.GH72.G4b
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem bar_mono {H K L : Subgroup G} (hKL : K ≤ L) : bar H K ≤ bar H L :=
  map_mono (comap_mono hKL)

end CFSG.GH72.G4b

namespace CFSG.GH72
open Subgroup

public theorem card_O_odd {G : Type*} [Group G] [Finite G] (H : Subgroup G) : Odd (Nat.card (O H)) := by
  show Odd (Nat.card ((CFSG.oddCore H).map H.subtype))
  rw [card_map_of_injective H.subtype_injective]
  exact GH74.GLS.SP.Local.zstar_odd_card_oddCore

end CFSG.GH72

namespace CFSG.GH72.Sec4Setting
open Subgroup
variable {G : Type} [Group G] [Finite G] (𝔖 : Sec4Setting G)

public theorem S_le_C_z₁ : (𝔖.S : Subgroup G) ≤ C 𝔖.z₁ := by
  rw [← 𝔖.decomp.sup_eq]
  exact sup_le 𝔖.hz₁.2.2
    (𝔖.decomp.commute.trans (centralizer_le (Set.singleton_subset_iff.2 𝔖.hz₁.1)))

end CFSG.GH72.Sec4Setting

namespace CFSG.GH72.G4b
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_bar {H K : Subgroup G} (hK : IsPGroup 2 K) : IsPGroup 2 (bar H K) :=
  (hK.comap_subtype (K := H)).map _

end CFSG.GH72.G4b

namespace CFSG.GH72.G4c
open Subgroup
variable {G : Type*} [Group G]

public theorem le_normalizer_O (H : Subgroup G) : H ≤ normalizer (O H : Set G) :=
  le_normalizer_map_subtype' H (CFSG.oddCore H)

end CFSG.GH72.G4c

namespace CFSG.GH72.G4b
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem odd_card_bar {H K : Subgroup G} (hK : Odd (Nat.card K)) : Odd (Nat.card (bar H K)) := by
  refine Odd.of_dvd_nat ?_ (Subgroup.card_map_dvd _ _)
  have h : Nat.card (K.subgroupOf H) ∣ Nat.card K := by
    rw [← card_map_of_injective H.subtype_injective, subgroupOf_map_subtype]
    exact card_dvd_of_le inf_le_left
  exact Odd.of_dvd_nat hK h

end CFSG.GH72.G4b
