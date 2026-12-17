module

public import CFSG.LieType.Chevalley.StandardParabolic

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

variable (τ : Tag)

@[expose] def parabolicRoots (J : Set (Fin τ.rank)) : Set (Fin τ.rank → ℤ) :=
  {α | IsRoot τ α ∧ ∀ i ∉ J, α i = 0}

@[expose] def parabolicPosRoots (J : Set (Fin τ.rank)) : Set (Fin τ.rank → ℤ) :=
  parabolicRoots τ J ∩ {α | IsRoot τ α ∧ 0 < height α}

@[expose] def parabolicRadicalRoots (J : Set (Fin τ.rank)) : Set (Fin τ.rank → ℤ) :=
  {α | IsRoot τ α ∧ 0 < height α} \ parabolicPosRoots τ J

@[expose] def parabolicRadicalRootsGe (J : Set (Fin τ.rank)) (h : ℤ) : Set (Fin τ.rank → ℤ) :=
  {α ∈ parabolicRadicalRoots τ J | h ≤ height α}

open _root_.Classical in
@[expose] def parabolicDegree (J : Set (Fin τ.rank)) (v : Fin τ.rank → ℤ) : ℤ :=
  ∑ i, if i ∈ J then 0 else v i

variable (K : Type*) [Field K]

@[expose] def parabolicRadical
    (J : Set (Fin τ.rank)) : Subgroup (ModGL τ K) :=
  rootSpan τ K (parabolicRadicalRoots τ J)

@[expose] def parabolicLeviUnipotent
    (J : Set (Fin τ.rank)) : Subgroup (ModGL τ K) :=
  rootSpan τ K (parabolicPosRoots τ J)

@[expose] def parabolicLevi
    (J : Set (Fin τ.rank)) : Subgroup (ModGL τ K) :=
  torusGroup τ K ⊔ Subgroup.closure
    {g | ∃ j ∈ J, ∃ c : K, g = xUnit τ K j c ∨ g = yUnit τ K j c}

@[expose] def parabolicRadicalGe
    (J : Set (Fin τ.rank)) (h : ℤ) : Subgroup (ModGL τ K) :=
  rootSpan τ K (parabolicRadicalRootsGe τ J h)

@[expose] def parabolicGraded (J : Set (Fin τ.rank)) (d : ℤ) : Submodule K (RootModule τ K) :=
  Submodule.span K ({x | ∃ α, IsRoot τ α ∧ parabolicDegree τ J α = d ∧ x = rootVec τ K α} ∪
    {x | d = 0 ∧ ∃ i, x = hVec τ K i})

@[expose] def parabolicFiltration (J : Set (Fin τ.rank)) (d : ℤ) :
    Submodule K (RootModule τ K) :=
  ⨆ (s : ℤ) (_ : d ≤ s), parabolicGraded τ K J s

theorem parabolicLevi_le_adjointGroup
    (J : Set (Fin τ.rank)) :
    parabolicLevi τ K J ≤ adjointGroup τ K := by
  refine sup_le ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨⟨i, t⟩, rfl⟩
    exact torusElt_mem_adjointGroup i t
  · rintro _ ⟨j, -, c, rfl | rfl⟩
    · exact xUnit_mem_adjointGroup j c
    · exact yUnit_mem_adjointGroup j c

theorem parabolicFiltration_antitone (J : Set (Fin τ.rank)) {d d' : ℤ} (h : d ≤ d') :
    parabolicFiltration τ K J d' ≤ parabolicFiltration τ K J d :=
  iSup₂_le fun s hs => le_iSup₂_of_le s (h.trans hs) le_rfl

end CFSG.LieType.Chevalley

end

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {τ : Tag} {A : Set (Fin τ.rank)}

public theorem single_mem_parabolicRoots {i : Fin τ.rank} (hi : i ∈ A) :
    (Pi.single i 1 : Fin τ.rank → ℤ) ∈ parabolicRoots τ A :=
  ⟨isRoot_single τ i, fun k hk => by
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl
    exact hk hi⟩

end CFSG.LieType.Chevalley

namespace CFSG.SeitzReduction
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped commutatorElement

public theorem f4Desc_single_mem_parabolicPosRoots {τ : Tag} {J : Set (Fin τ.rank)} {i : Fin τ.rank}
    (hi : i ∈ J) : (Pi.single i 1 : Fin τ.rank → ℤ) ∈ parabolicPosRoots τ J :=
  ⟨⟨isRoot_single τ i, fun l hl => Pi.single_eq_of_ne (by rintro rfl; exact hl hi) 1⟩,
    isRoot_single τ i, by rw [height_single]; exact one_pos⟩

end CFSG.SeitzReduction

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {τ : Tag} {A : Set (Fin τ.rank)}

public theorem neg_mem_parabolicRoots
    {α : Fin τ.rank → ℤ} (hα : α ∈ parabolicRoots τ A) :
    -α ∈ parabolicRoots τ A :=
  ⟨IsRoot.neg hα.1, fun i hi => by rw [Pi.neg_apply, hα.2 i hi, neg_zero]⟩

end CFSG.LieType.Chevalley

namespace CFSG.HardMathSupport.Foote.Coordinator.AnisoCube
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped MatrixGroups
set_option linter.unusedSectionVars false

public theorem parabolicLevi_mono {τ : Tag} {K : Type} [Field K]
    {A B : Set (Fin τ.rank)} (h : A ⊆ B) :
    parabolicLevi τ K A ≤ parabolicLevi τ K B := by
  refine sup_le_sup_left (Subgroup.closure_mono ?_) _
  rintro g ⟨j, hj, c, hc⟩
  exact ⟨j, h hj, c, hc⟩

end CFSG.HardMathSupport.Foote.Coordinator.AnisoCube

namespace CFSG.SeitzReduction
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem twKill_perm_mem_parabolicPosRoots {J : Set (Fin TwistTag.E6.tag.rank)}
    (hJ : ∀ j ∈ J, TwistTag.E6.perm j ∈ J) {δ : Fin TwistTag.E6.tag.rank → ℤ}
    (hδ : δ ∈ parabolicPosRoots TwistTag.E6.tag J) :
    permLattice TwistTag.E6.perm δ ∈ parabolicPosRoots TwistTag.E6.tag J := by
  obtain ⟨⟨hδr, hδJ⟩, -, hδp⟩ := hδ
  have hr := hδr.permLattice TwistTag.E6.cartan_perm
  refine ⟨⟨hr, fun l hl => ?_⟩, hr, by rw [twKill_height_perm]; exact hδp⟩
  simp only [permLattice, Function.comp_apply, RankThree.PartOne.KE.e6_perm_symm_apply]
  refine hδJ _ fun h => hl ?_
  have := hJ _ h
  rwa [twistedE6_perm_perm] at this

end CFSG.SeitzReduction
