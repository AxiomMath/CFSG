module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront09

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F09

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open CFSG.Blueprint (LieModel)

variable {G : Type} [Group G] [Finite G]

@[expose] def I9 (H : Subgroup G) : Subgroup G := (CFSG.pPrimeCore 3 ↥H).map H.subtype

@[expose] def L9 (Y H : Subgroup G) : Subgroup G :=
  ⨆ h : ↥H, (Opp 3 Y).map (MulAut.conj (h : G)).toMonoidHom

abbrev Hbar9 (H : Subgroup G) : Type := ↥H ⧸ CFSG.pPrimeCore 3 ↥H

@[expose] def img9 (H K : Subgroup G) : Subgroup (Hbar9 H) :=
  (K.subgroupOf H).map (QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥H))

abbrev Lbar9 (Y H : Subgroup G) : Type := ↥(img9 H (L9 Y H))

abbrev BarO3 (X : Subgroup G) : Type := ↥X ⧸ CFSG.pPrimeCore 3 ↥X

@[expose] def InvStar9 (K X : Subgroup G) (p : ℕ) : Set (Subgroup G) :=
  {R | Maximal (· ∈ Inv9 K X p) R}

@[expose] def Shape92 (L : Type) [Group L] : Prop :=
  (IsCyclic L ∧ IsPGroup 3 L) ∨ IsSpor L .J1 ∨ (∃ p f : ℕ, LieModel L .PSL 2 p f) ∨
    (∃ p f : ℕ, p ^ f % 3 = 2 ∧ LieModel L .PSL 3 p f) ∨
    (∃ p f : ℕ, p ^ f % 3 = 1 ∧ LieModel L .PSU 3 p f)

@[expose] def IsSL2Cover (Q : Type) [Group Q] (p e : ℕ) : Prop :=
  IsQuasisimple Q ∧ Nat.card (center Q) = 2 ∧ LieModel (Q ⧸ center Q) .PSL 2 p e

@[expose] def R92 (D : Data G) : Prop :=
  ∀ Y H D₃ : Subgroup G, Hyp91 D Y H D₃ → H ≠ ⊤ →
    H = L9 Y H ⊔ (H ⊓ D.M) ∧ Shape92 (Lbar9 Y H)

@[expose] def R99 (D : Data G) : Prop :=
  ∀ Y ∈ calY2Star9 D, pCoreOf 2 Y ≠ ⊥ → Fstar Y = pCoreOf 2 Y

@[expose] def R910 (D : Data G) : Prop :=
  ∀ Y ∈ calY2Star9 D, ∀ B : Subgroup G, B ≠ ⊥ → B ≤ Y → (B.subgroupOf Y).Normal →
    (∃ S : Subgroup G, CFSG.ABGLocalTools.IsSylowOf 2 S Y ∧
      ¬ CFSG.ABGLocalTools.IsSylowOf 2 S (D.M ⊓ normalizer (B : Set G))) →
    UniqueMax D.M (D.M ⊓ normalizer (B : Set G))

@[expose] def R911 (D : Data G) : Prop :=
  ∀ Y ∈ calY2Star9 D, ¬ CFSG.RankThree.PartOne.InClassX ↥(Opp 3 Y)

@[expose] def R9R5 (D : Data G) : Prop :=
  ∀ Y H D₃ S : Subgroup G, Hyp97 D Y H D₃ S →
    ((Opp 3 Y).subgroupOf (H ⊓ D.M)).Normal ∧ CFSG.ABGLocalTools.IsSylowOf 2 S (H ⊓ D.M)

end CFSG.LocalAnalysis.UniquenessCase.UC22.F09

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F09
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem opp_le_L9 (Y W : Subgroup G) : Opp 3 Y ≤ L9 Y W := by
  intro x hx
  have h : (Opp 3 Y).map (MulAut.conj ((1 : ↥W) : G)).toMonoidHom ≤ L9 Y W :=
    le_iSup (fun w : ↥W => (Opp 3 Y).map (MulAut.conj (w : G)).toMonoidHom) 1
  simpa using h ⟨x, hx, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.F09

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_L9 (Y H : Subgroup G) : H ≤ normalizer (F09.L9 Y H : Set G) := by
  have key : ∀ g : ↥H, (F09.L9 Y H).map (MulAut.conj (g : G)).toMonoidHom ≤ F09.L9 Y H := by
    intro g
    unfold F09.L9
    rw [Subgroup.map_iSup]
    refine iSup_le fun h => ?_
    rw [Subgroup.map_map]
    have e : (MulAut.conj (g : G)).toMonoidHom.comp (MulAut.conj (h : G)).toMonoidHom =
        (MulAut.conj ((g * h : ↥H) : G)).toMonoidHom := by
      ext x
      simp [MulAut.conj_apply, mul_assoc]
    rw [e]
    exact le_iSup (fun h : ↥H => (Opp 3 Y).map (MulAut.conj (h : G)).toMonoidHom) (g * h)
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact key ⟨g, hg⟩ (Subgroup.mem_map.2 ⟨x, hx, rfl⟩)
  · intro hx
    have := key ⟨g⁻¹, H.inv_mem hg⟩ (Subgroup.mem_map.2 ⟨g * x * g⁻¹, hx, rfl⟩)
    simpa [MulAut.conj_apply, mul_assoc] using this

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem L9_le_of_le {Y H : Subgroup G} (hYH : Y ≤ H) : F09.L9 Y H ≤ H := by
  refine iSup_le fun h => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact H.mul_mem (H.mul_mem h.2 ((F09.opp_le_self 3 Y).trans hYH hx)) (H.inv_mem h.2)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
