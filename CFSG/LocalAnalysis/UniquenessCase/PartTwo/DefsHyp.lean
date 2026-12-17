module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsWeakClosure

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G]

@[expose] def InPStar (D : Data G) (V₀ X : Subgroup G) : Prop :=
  F11.InP11 D X ∧
    (V₀ = ⊥ → ∃ p : ℕ, p.Prime ∧ IsPGroup p X ∧
      (p ^ 2 < Nat.card X ∨
        (∃ a ∈ F11.Omega1p 2 D.T, F11.Omega1p 2 D.T =
          Subgroup.zpowers a ⊔ (F11.Omega1p 2 D.T ⊓ pCoreOf 2 (X ⊔ D.T))) ∨
        IrrOn (normalizer (X : Set G) ⊓ normalizer (D.T : Set G)) X))

theorem InPStar.inP11 {D : Data G} {V₀ X : Subgroup G} (h : InPStar D V₀ X) : F11.InP11 D X :=
  h.1

theorem inPStar_iff_of_ne_bot {D : Data G} {V₀ : Subgroup G} (h : V₀ ≠ ⊥) (X : Subgroup G) :
    InPStar D V₀ X ↔ F11.InP11 D X :=
  ⟨fun hX => hX.1, fun hX => ⟨hX, fun h0 => absurd h0 h⟩⟩

@[expose] def Hyp124Min (D : Data G) (H₀ : Subgroup G) : Prop :=
  H₀ ∈ RankThreeUC.hSet D.T D.M ∧ RankThreeUC.Hyp124 D.M H₀ ∧
    ∀ H ∈ RankThreeUC.hSet D.T D.M, RankThreeUC.Hyp124 D.M H → H ≤ H₀ → H = H₀

theorem exists_hyp124Min (D : Data G)
    (h : ∃ H₀ ∈ RankThreeUC.hSet D.T D.M, RankThreeUC.Hyp124 D.M H₀) : ∃ H₀, Hyp124Min D H₀ := by
  obtain ⟨H₁, hH₁, hH₁'⟩ := h
  obtain ⟨H₀, ⟨hH₀, hH₀'⟩, hmin⟩ :=
    Set.exists_min_image {H : Subgroup G | H ∈ RankThreeUC.hSet D.T D.M ∧ RankThreeUC.Hyp124 D.M H}
      (fun H => Nat.card H) (Set.toFinite _) ⟨H₁, hH₁, hH₁'⟩
  exact ⟨H₀, hH₀, hH₀', fun H hH hH' hle => Subgroup.eq_of_le_of_card_ge hle (hmin H ⟨hH, hH'⟩)⟩

theorem Hyp125.exists_hyp124Min {D : Data G} {V₀ V : Subgroup G} (h : Hyp125 D V₀ V) :
    ∃ H₀, Hyp124Min D H₀ :=
  PartTwo.exists_hyp124Min D h.2

structure Hyp141 (D : Data G) (L₁ L₂ X : Subgroup G) : Prop where
  sig : D.sig = {7}
  rank : evenRank G = 3
  mem₁ : L₁ ∈ calC D.M
  mem₂ : L₂ ∈ calC D.M
  ne : L₁ ≠ L₂
  shape₁ : IsL3 (Bar2 L₁) 1
  shape₂ : IsL3 (Bar2 L₂) 1
  sylow : CFSG.ABGLocalTools.IsSylowOf 3 X (L₁ ⊔ L₂)
  permutes : Permutes X D.T

section Sec15

variable (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (L : Subgroup G)

@[expose] noncomputable def wTil : Subgroup (Vtil V₀ V hV) :=
  commSub ⊤ (barSub V₀ V hV L)

@[expose] noncomputable def wSub : Subgroup G :=
  preTil V₀ V hV (wTil V₀ V hV L)

open Classical in
@[expose] noncomputable def v1Sub : Subgroup G :=
  if V₀ = ⊥ then ⨆ m : M, conjSubgroup (wSub V₀ V hV L ⊓ centralizer (L : Set G)) (m : G) else V₀

omit [Finite G] in
theorem v1Sub_of_ne_bot (h : V₀ ≠ ⊥) : v1Sub M V₀ V hV L = V₀ := by
  unfold v1Sub
  rw [ite_eq_right h]

omit [Finite G] in
theorem v1Sub_of_eq_bot (h : V₀ = ⊥) :
    v1Sub M V₀ V hV L =
      ⨆ m : M, conjSubgroup (wSub V₀ V hV L ⊓ centralizer (L : Set G)) (m : G) := by
  unfold v1Sub
  rw [ite_eq_left h]

@[expose] noncomputable def wConj : Set (Subgroup G) :=
  {X | ∃ m ∈ M, X = conjSubgroup (wSub V₀ V hV L) m}

abbrev vStar : Type :=
  Vtil (v1Sub M V₀ V hV L) V hV

@[expose] noncomputable def wStar : Subgroup (vStar M V₀ V hV L) :=
  imgTil (v1Sub M V₀ V hV L) V hV (wSub V₀ V hV L)

@[expose] noncomputable def gamma15 : ℕ :=
  rk ↥(wStar M V₀ V hV L)

@[expose] noncomputable def delta15 : ℕ :=
  mSub (v1Sub M V₀ V hV L ⊓ wSub V₀ V hV L)

@[expose] noncomputable def s15 : ℕ :=
  Set.ncard {X : Subgroup (MulAut (Vtil V₀ V hV)) |
    ∃ φ ∈ Mbar M V₀ V hV, X = (barSub V₀ V hV L).map (MulAut.conj φ).toMonoidHom}

@[expose] noncomputable def nBar : Subgroup G :=
  preBarSub M V₀ V hV (normalizer (barSub V₀ V hV L : Set (MulAut (Vtil V₀ V hV))))

end Sec15

structure Hyp151 (D : Data G) (V₀ V L : Subgroup G) : Prop where
  hyp125 : Hyp125 D V₀ V
  le : L ≤ D.M
  twoResidual_eq : twoResidual L = L
  fstar_eq : Fstar (barSub V₀ V hyp125.isElemAbelian L) = barSub V₀ V hyp125.isElemAbelian L
  commute : ∀ g ∈ D.M, g ∉ nBar D.M V₀ V hyp125.isElemAbelian L →
    ⁅barSub V₀ V hyp125.isElemAbelian L, barSub V₀ V hyp125.isElemAbelian (conjSubgroup L g)⁆ = ⊥ ∧
      commSub (wTil V₀ V hyp125.isElemAbelian L)
        (barSub V₀ V hyp125.isElemAbelian (conjSubgroup L g)) = ⊥

theorem Hyp151.isElemAbelian {D : Data G} {V₀ V L : Subgroup G} (h : Hyp151 D V₀ V L) :
    IsElemAbelian 2 V :=
  h.hyp125.isElemAbelian

structure Hyp154 (D : Data G) (V₀ V L : Subgroup G) : Prop where
  hyp151 : Hyp151 D V₀ V L
  unique₁ : ∀ w ∈ wSub V₀ V hyp151.isElemAbelian L ⊔ v1Sub D.M V₀ V hyp151.isElemAbelian L, w ≠ 1 →
    UniqueMax D.M (D.M ⊓ centralizer ({w} : Set G))
  unique₂ : ∀ x ∈ D.M, ∀ y ∈ D.M,
    conjSubgroup (wSub V₀ V hyp151.isElemAbelian L) x ≠
      conjSubgroup (wSub V₀ V hyp151.isElemAbelian L) y →
    ∀ w ∈ v1Sub D.M V₀ V hyp151.isElemAbelian L ⊔
      ⨆ X ∈ {X | X ∈ wConj D.M V₀ V hyp151.isElemAbelian L ∧
        X ≠ conjSubgroup (wSub V₀ V hyp151.isElemAbelian L) x ∧
        X ≠ conjSubgroup (wSub V₀ V hyp151.isElemAbelian L) y}, X,
    w ≠ 1 → UniqueMax D.M (D.M ⊓ centralizer ({w} : Set G))
  third : ∀ g : G, g ∉ D.M → ∀ X ∈ wConj D.M V₀ V hyp151.isElemAbelian L,
    ∀ Y ∈ wConj D.M V₀ V hyp151.isElemAbelian L, X ≠ Y →
    (X ⊔ Y ⊔ v1Sub D.M V₀ V hyp151.isElemAbelian L) ⊓
      conjSubgroup (wSub V₀ V hyp151.isElemAbelian L ⊔ v1Sub D.M V₀ V hyp151.isElemAbelian L) g ≠ ⊥ →
    s15 D.M V₀ V hyp151.isElemAbelian L = 2 ∧
      delta15 D.M V₀ V hyp151.isElemAbelian L < gamma15 D.M V₀ V hyp151.isElemAbelian L - 1

structure Hyp16 (D : Data G) (V₀ V : Subgroup G) : Prop where
  hyp125 : Hyp125 D V₀ V
  small : mSub V₀ ≤ 2
  not_gt : ¬ MBarGT D.M V₀ V 3

structure Setting16 (D : Data G) (V₀ V L : Subgroup G) : Prop where
  hyp16 : Hyp16 D V₀ V
  hyp151 : Hyp151 D V₀ V L

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s15_LP_le_normalizer_v1Sub {D : Data G} {V₀ V L : Subgroup G} (h : Hyp125 D V₀ V)
    (hV : IsElemAbelian 2 V) : D.M ≤ normalizer (v1Sub D.M V₀ V hV L : Set G) := by
  by_cases h0 : V₀ = ⊥
  · set X : Subgroup G := wSub V₀ V hV L ⊓ centralizer (L : Set G) with hX
    have hV₁ : v1Sub D.M V₀ V hV L = ⨆ m : ↥D.M, conjSubgroup X (m : G) :=
      v1Sub_of_eq_bot D.M V₀ V hV L h0
    have hmain : ∀ x ∈ D.M, conjSubgroup (v1Sub D.M V₀ V hV L) x ≤ v1Sub D.M V₀ V hV L := by
      intro x hx
      rw [hV₁]
      have hmap : conjSubgroup (⨆ m : ↥D.M, conjSubgroup X (m : G)) x =
          ⨆ m : ↥D.M, conjSubgroup (conjSubgroup X (m : G)) x := by
        simpa only [conjSubgroup] using
          (Subgroup.map_iSup (G := G) (N := G)
            (f := (MulAut.conj x⁻¹ : MulAut G).toMonoidHom)
            (s := fun m : ↥D.M => conjSubgroup X (m : G)))
      rw [hmap]
      refine iSup_le fun m => ?_
      rw [conjSubgroup_conjSubgroup]
      exact le_iSup (fun m' : ↥D.M => conjSubgroup X (m' : G)) ⟨(m : G) * x, D.M.mul_mem m.2 hx⟩
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    have h1 : conjSubgroup (v1Sub D.M V₀ V hV L) x ≤ v1Sub D.M V₀ V hV L := hmain x hx
    have h2 : conjSubgroup (v1Sub D.M V₀ V hV L) x⁻¹ ≤ v1Sub D.M V₀ V hV L :=
      hmain x⁻¹ (D.M.inv_mem hx)
    have h3 : conjSubgroup (conjSubgroup (v1Sub D.M V₀ V hV L) x⁻¹) x ≤
        conjSubgroup (v1Sub D.M V₀ V hV L) x := Subgroup.map_mono h2
    have h4 : v1Sub D.M V₀ V hV L ≤ conjSubgroup (v1Sub D.M V₀ V hV L) x := by
      rw [conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one] at h3
      exact h3
    have hEq : conjSubgroup (v1Sub D.M V₀ V hV L) x = v1Sub D.M V₀ V hV L :=
      le_antisymm h1 h4
    intro h
    rw [← mem_conjSubgroup_iff, hEq]
  · rw [v1Sub_of_ne_bot D.M V₀ V hV L h0]
    exact h.pairFacts.le_normalizer₀

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s16h_le_stabTil {D : Data G} {V₀ V L : Subgroup G} (h : Hyp151 D V₀ V L) :
    D.M ≤ stabTil V₀ V :=
  le_stabTil h.hyp125.pairFacts.le_normalizer h.hyp125.pairFacts.le_normalizer₀

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s15_LP_v1Sub_le {D : Data G} {V₀ V L : Subgroup G} (h : Hyp125 D V₀ V)
    (hV : IsElemAbelian 2 V) : v1Sub D.M V₀ V hV L ≤ V := by
  by_cases h0 : V₀ = ⊥
  · rw [v1Sub_of_eq_bot D.M V₀ V hV L h0]
    refine iSup_le fun m => ?_
    intro x hx
    rw [mem_conjSubgroup_iff] at hx
    have hxW : (m : G) * x * (m : G)⁻¹ ∈ wSub V₀ V hV L := hx.1
    have hxV : (m : G) * x * (m : G)⁻¹ ∈ V := preTil_le V₀ V hV _ hxW
    have hm : (m : G) ∈ normalizer (V : Set G) := h.pairFacts.le_normalizer m.2
    exact (Subgroup.mem_normalizer_iff.1 hm x).2 hxV
  · rw [v1Sub_of_ne_bot D.M V₀ V hV L h0]
    exact h.pairFacts.le

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s16h_e3_CycThreeCentA_wConj_le_v (D : Data G) {V₀ V L : Subgroup G}
    (h : Hyp151 D V₀ V L) (hV : IsElemAbelian 2 V) {X : Subgroup G}
    (hX : X ∈ wConj D.M V₀ V hV L) : X ≤ V := by
  obtain ⟨m, hm, rfl⟩ := hX
  have hW : wSub V₀ V hV L ≤ V := preTil_le V₀ V hV _
  have hVm : conjSubgroup V m = V :=
    conjSubgroup_eq_iff_mem_normalizer.mpr (h.hyp125.pairFacts.le_normalizer hm)
  exact (Subgroup.map_mono hW).trans (le_of_eq hVm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
