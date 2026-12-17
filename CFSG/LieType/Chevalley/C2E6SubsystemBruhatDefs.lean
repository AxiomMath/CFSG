module

public import CFSG.LieType.Chevalley.ParabolicRadicalLevi

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley
open scoped Pointwise

variable (τ : Tag) (K : Type) [Field K] (A : Set (Fin τ.rank))

@[expose] def subsystemGroup
    : Subgroup (ModGL τ K) :=
  Subgroup.closure {g | ∃ i ∈ A, ∃ c : K, g = xUnit τ K i c ∨ g = yUnit τ K i c}

@[expose] def subsystemTorus
    : Subgroup (ModGL τ K) :=
  Subgroup.closure {g | ∃ i ∈ A, ∃ t : Kˣ, g = torusElt τ K i t}

@[expose] def subsystemBorel
    : Subgroup (ModGL τ K) :=
  subsystemTorus τ K A ⊔ parabolicLeviUnipotent τ K A

@[expose] def subsystemCell
    (w : WeylGroup τ) : Set (ModGL τ K) :=
  (subsystemBorel τ K A : Set (ModGL τ K)) * {canonicalRep (coxeterSystem τ) K w} *
    (subsystemBorel τ K A : Set (ModGL τ K))

variable {τ K A}

theorem mem_subsystemCell
    {w : WeylGroup τ} {x : ModGL τ K} :
    x ∈ subsystemCell τ K A w ↔ ∃ b ∈ subsystemBorel τ K A, ∃ b' ∈ subsystemBorel τ K A,
      b * canonicalRep (coxeterSystem τ) K w * b' = x := by
  simp only [subsystemCell, Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨_, ⟨b, hb, _, rfl, rfl⟩, b', hb', rfl⟩
    exact ⟨b, hb, b', hb', rfl⟩
  · rintro ⟨b, hb, b', hb', rfl⟩
    exact ⟨_, ⟨b, hb, _, rfl, rfl⟩, b', hb', rfl⟩

theorem smul_mem_parabolicRoots
    {w : WeylGroup τ} (hw : w ∈ parabolicWeylGroup τ A)
    {α : Fin τ.rank → ℤ} (hα : α ∈ parabolicRoots τ A) : w • α ∈ parabolicRoots τ A :=
  ⟨IsRoot.smul hα.1 w, fun i hi => by rw [smul_apply_of_mem_parabolicWeylGroup hw α hi, hα.2 i hi]⟩

theorem mem_parabolicPosRoots_of {α : Fin τ.rank → ℤ} (hα : α ∈ parabolicRoots τ A)
    (hpos : 0 < height α) : α ∈ parabolicPosRoots τ A :=
  ⟨hα, hα.1, hpos⟩

theorem inversionSet_subset_parabolicPosRoots
    {w : WeylGroup τ}
    (hw : w ∈ parabolicWeylGroup τ A) : inversionSet w ⊆ parabolicPosRoots τ A := by
  rintro α ⟨hα, hpos, hwα, hneg⟩
  refine ⟨⟨hα, fun i hi => ?_⟩, hα, hpos⟩
  have h1 := (IsRoot.height_pos_iff hα).1 hpos i
  have h2 := (IsRoot.height_neg_iff hwα).1 hneg i
  rw [smul_apply_of_mem_parabolicWeylGroup hw α hi] at h2
  omega

theorem xUnit_mem_subsystemGroup
    {i : Fin τ.rank} (hi : i ∈ A) (c : K) :
    xUnit τ K i c ∈ subsystemGroup τ K A :=
  Subgroup.subset_closure ⟨i, hi, c, Or.inl rfl⟩

theorem yUnit_mem_subsystemGroup
    {i : Fin τ.rank} (hi : i ∈ A) (c : K) :
    yUnit τ K i c ∈ subsystemGroup τ K A :=
  Subgroup.subset_closure ⟨i, hi, c, Or.inr rfl⟩

theorem weylElt_eq_xUnit_mul
    (i : Fin τ.rank) (t : Kˣ) :
    weylElt τ K i t = xUnit τ K i t * yUnit τ K i (-((t⁻¹ : Kˣ) : K)) * xUnit τ K i t :=
  Units.ext rfl

theorem weylElt_mem_subsystemGroup
    {i : Fin τ.rank} (hi : i ∈ A) (t : Kˣ) :
    weylElt τ K i t ∈ subsystemGroup τ K A := by
  rw [weylElt_eq_xUnit_mul]
  exact mul_mem (mul_mem (xUnit_mem_subsystemGroup hi _) (yUnit_mem_subsystemGroup hi _))
    (xUnit_mem_subsystemGroup hi _)

theorem torusElt_mem_subsystemTorus
    {i : Fin τ.rank} (hi : i ∈ A) (t : Kˣ) :
    torusElt τ K i t ∈ subsystemTorus τ K A :=
  Subgroup.subset_closure ⟨i, hi, t, rfl⟩

theorem subsystemTorus_le_subsystemGroup
    : subsystemTorus τ K A ≤ subsystemGroup τ K A :=
  (Subgroup.closure_le _).2 fun _ ⟨_, hi, t, he⟩ =>
    he ▸ mul_mem (weylElt_mem_subsystemGroup hi t) (weylElt_mem_subsystemGroup hi (-1))

theorem subsystemTorus_le_torusGroup
    : subsystemTorus τ K A ≤ torusGroup τ K :=
  (Subgroup.closure_le _).2 fun _ ⟨i, _, t, he⟩ => he ▸ torusElt_mem_torusGroup i t

theorem canonicalRep_mem_subsystemGroup
    {w : WeylGroup τ} (hw : w ∈ parabolicWeylGroup τ A) :
    canonicalRep (coxeterSystem τ) K w ∈ subsystemGroup τ K A := by
  obtain ⟨ω, hω, rfl, hletters⟩ := (parabolic_Weyl_coordinate_stabilizer τ A).2.1 w hw
  rw [canonicalRep_wordProd hω]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact weylElt_mem_subsystemGroup (hletters i hi) 1

theorem parabolicLeviUnipotent_le_subsystemGroup :
    parabolicLeviUnipotent τ K A ≤ subsystemGroup τ K A := by
  refine iSup₂_le fun α hα => ?_
  obtain ⟨w, hw, j, hj, rfl⟩ := exists_mem_parabolicWeylGroup_smul _ α rfl hα
  rw [← (canonical_weyl_root_transport τ K).2.1 w _ (isRoot_single τ j)]
  rintro _ ⟨u, hu, rfl⟩
  have huS : u ∈ subsystemGroup τ K A := by
    refine (Subgroup.closure_le _).2 ?_ hu
    rintro _ ⟨c, rfl⟩
    rw [pinnedX_single]
    exact xUnit_mem_subsystemGroup hj c
  have hn := canonicalRep_mem_subsystemGroup (K := K) hw
  exact mul_mem (mul_mem hn huS) (inv_mem hn)

theorem subsystemBorel_le_subsystemGroup :
    subsystemBorel τ K A ≤ subsystemGroup τ K A :=
  sup_le subsystemTorus_le_subsystemGroup parabolicLeviUnipotent_le_subsystemGroup

theorem subsystemBorel_le_borelGroup
    : subsystemBorel τ K A ≤ borelGroup τ K :=
  sup_le (subsystemTorus_le_torusGroup.trans le_sup_left)
    ((parabolicLeviUnipotent_le_posUnipotent A).trans le_sup_right)

theorem subsystemCell_subset_subsystemGroup
    {w : WeylGroup τ}
    (hw : w ∈ parabolicWeylGroup τ A) : subsystemCell τ K A w ⊆ subsystemGroup τ K A := by
  intro x hx
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_subsystemCell.1 hx
  exact mul_mem (mul_mem (subsystemBorel_le_subsystemGroup hb)
    (canonicalRep_mem_subsystemGroup hw)) (subsystemBorel_le_subsystemGroup hb')

theorem subsystemCell_subset_bruhatCell
    (w : WeylGroup τ) :
    subsystemCell τ K A w ⊆ bruhatCell τ K w := by
  intro x hx
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_subsystemCell.1 hx
  exact mem_bruhatCell.2 ⟨b, subsystemBorel_le_borelGroup hb, b',
    subsystemBorel_le_borelGroup hb', rfl⟩

theorem subsystemTorus_le_normalizer :
    subsystemTorus τ K A ≤
      Subgroup.normalizer (parabolicLeviUnipotent τ K A : Set (ModGL τ K)) :=
  subsystemTorus_le_torusGroup.trans (torusGroup_le_normalizer_rootSpan fun _ hα => hα.1.1)

theorem coe_subsystemBorel :
    (subsystemBorel τ K A : Set (ModGL τ K)) =
      (subsystemTorus τ K A : Set (ModGL τ K)) * (parabolicLeviUnipotent τ K A : Set _) :=
  Subgroup.coe_mul_of_left_le_normalizer_right (subsystemTorus τ K A)
    (parabolicLeviUnipotent τ K A) subsystemTorus_le_normalizer

theorem eq_of_mul_eq_subsystem
    {t t' v v' : ModGL τ K} (ht : t ∈ subsystemTorus τ K A)
    (ht' : t' ∈ subsystemTorus τ K A) (hv : v ∈ parabolicLeviUnipotent τ K A)
    (hv' : v' ∈ parabolicLeviUnipotent τ K A) (h : t * v = t' * v') : t = t' ∧ v = v' :=
  (triangular_borel_structure.{0, 0} τ K).2.2.2.2.2.2.1 t (subsystemTorus_le_torusGroup ht) t'
    (subsystemTorus_le_torusGroup ht') v (parabolicLeviUnipotent_le_posUnipotent A hv) v'
    (parabolicLeviUnipotent_le_posUnipotent A hv') h

theorem weylElt_conj_mem_subsystemTorus
    {i : Fin τ.rank} (hi : i ∈ A) {t : ModGL τ K}
    (ht : t ∈ subsystemTorus τ K A) :
    weylElt τ K i 1 * t * (weylElt τ K i 1)⁻¹ ∈ subsystemTorus τ K A := by
  have hle : (subsystemTorus τ K A).map (MulAut.conj (weylElt τ K i 1)).toMonoidHom ≤
      subsystemTorus τ K A := by
    rw [subsystemTorus, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨j, hj, s, rfl⟩, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [weylElt_one_mul_torusElt_mul_inv]
    exact mul_mem (torusElt_mem_subsystemTorus hj s) (torusElt_mem_subsystemTorus hi _)
  exact hle ⟨t, ht, rfl⟩

theorem list_prod_weylElt_conj_mem_subsystemTorus :
    ∀ ω : List (Fin τ.rank), (∀ i ∈ ω, i ∈ A) → ∀ {t : ModGL τ K}, t ∈ subsystemTorus τ K A →
      (ω.map fun i => weylElt τ K i 1).prod * t * ((ω.map fun i => weylElt τ K i 1).prod)⁻¹ ∈
        subsystemTorus τ K A
  | [], _, t, ht => by simpa using ht
  | i :: ω, hω, t, ht => by
    have h1 := list_prod_weylElt_conj_mem_subsystemTorus ω
      (fun j hj => hω j (List.mem_cons_of_mem _ hj)) ht
    have h2 := weylElt_conj_mem_subsystemTorus (K := K) (hω i List.mem_cons_self) h1
    rw [List.map_cons, List.prod_cons, mul_inv_rev]
    simpa [mul_assoc] using h2

theorem canonicalRep_conj_mem_subsystemTorus
    {w : WeylGroup τ}
    (hw : w ∈ parabolicWeylGroup τ A) {t : ModGL τ K} (ht : t ∈ subsystemTorus τ K A) :
    canonicalRep (coxeterSystem τ) K w * t * (canonicalRep (coxeterSystem τ) K w)⁻¹ ∈
      subsystemTorus τ K A := by
  obtain ⟨ω, hω, rfl, hletters⟩ := (parabolic_Weyl_coordinate_stabilizer τ A).2.1 w hw
  rw [canonicalRep_wordProd hω]
  exact list_prod_weylElt_conj_mem_subsystemTorus ω hletters ht

end CFSG.LieType.Chevalley

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped Matrix
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω]

public theorem twLine_weylElt_mem_rootSpan {S : Set (Fin Tag.E6.rank → ℤ)} {i : Fin Tag.E6.rank}
    (h1 : (Pi.single i 1 : Fin Tag.E6.rank → ℤ) ∈ S)
    (h2 : (-Pi.single i 1 : Fin Tag.E6.rank → ℤ) ∈ S) (u : Ωˣ) :
    weylElt Tag.E6 Ω i u ∈ rootSpan Tag.E6 Ω S := by
  have hx : ∀ c, xUnit Tag.E6 Ω i c ∈ rootSpan Tag.E6 Ω S := fun c => by
    rw [← pinnedX_single]
    exact pinnedX_mem_rootSpan h1 c
  have hy : ∀ c, yUnit Tag.E6 Ω i c ∈ rootSpan Tag.E6 Ω S := fun c => by
    rw [← pinnedX_neg_single]
    exact pinnedX_mem_rootSpan h2 c
  rw [CFSG.LieType.Chevalley.weylElt_eq_xUnit_mul]
  exact mul_mem (mul_mem (hx _) (hy _)) (hx _)

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.RankThree.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem subsystemGroup_le_adjointGroup_of_any {τ : Tag} {L : Type} [Field L]
    (J : Set (Fin τ.rank)) : subsystemGroup τ L J ≤ adjointGroup τ L := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, -, c, rfl | rfl⟩
  exacts [xUnit_mem_adjointGroup i c, yUnit_mem_adjointGroup i c]

end CFSG.RankThree.Chevalley

namespace CFSG.RankThree.Chevalley.SteinbergBN
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped Pointwise
variable {τ : Tag} {K : Type} [Field K]

public theorem mem_of_mem_subsystemGroup_of_gen {X : Set (Fin τ.rank)}
    {M : Submodule K (RootModule τ K)}
    (hx : ∀ i ∈ X, ∀ c : K, ∀ v ∈ M, xOp τ K i c v ∈ M)
    (hy : ∀ i ∈ X, ∀ c : K, ∀ v ∈ M, yOp τ K i c v ∈ M)
    {g : ModGL τ K} (hg : g ∈ subsystemGroup τ K X) :
    ∀ v ∈ M, (g : Module.End K (RootModule τ K)) v ∈ M := by
  induction hg using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨i, hi, c, rfl | rfl⟩ := hg
    · exact hx i hi c
    · exact hy i hi c
  | inv_mem g hg =>
    obtain ⟨i, hi, c, rfl | rfl⟩ := hg
    · intro v hv
      rw [coe_xUnit_inv]
      exact hx i hi (-c) v hv
    · intro v hv
      rw [coe_yUnit_inv]
      exact hy i hi (-c) v hv
  | one => exact fun v hv => hv
  | mul g h _ _ hg hh => exact fun v hv => hg _ (hh v hv)

end CFSG.RankThree.Chevalley.SteinbergBN

namespace CFSG.LieType.Chevalley.RootTorus
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.K155X.rootDiagUnit_conj_mem_subsystemGroup
    (J : Set (Fin τ.rank))
    (a : Fin τ.rank → Kˣ) {g : ModGL τ K} (hg : g ∈ subsystemGroup τ K J) :
    rootDiagUnit τ a * g * (rootDiagUnit τ a)⁻¹ ∈ subsystemGroup τ K J := by
  have hle : subsystemGroup τ K J ≤ (subsystemGroup τ K J).comap
      (MulAut.conj (rootDiagUnit τ a)).toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, c, rfl | rfl⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        (root_diagonal_conjugation τ K a).1 i c]
      exact Subgroup.subset_closure ⟨i, hi, _, Or.inl rfl⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        (root_diagonal_conjugation τ K a).2.1 i c]
      exact Subgroup.subset_closure ⟨i, hi, _, Or.inr rfl⟩
  exact hle hg

end CFSG.LieType.Chevalley.RootTorus

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

public theorem peel_rootSpan_le_centralizer {L : Type} [Field L]
    (b : Fin TwistTag.E6.tag.rank → Lˣ) {S : Set (Fin TwistTag.E6.tag.rank → ℤ)}
    (hS : ∀ γ ∈ S, IsRoot TwistTag.E6.tag γ ∧ rootChar b γ = 1) :
    rootSpan TwistTag.E6.tag L S ≤
      Subgroup.centralizer ({rootDiagUnit TwistTag.E6.tag b} : Set (ModGL TwistTag.E6.tag L)) := by
  refine iSup₂_le fun γ hγ => ?_
  rw [rootSubgroup]
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨c, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  have h := rootDiagUnit_conj_pinnedX (K := L) b (hS γ hγ).1 c
  rw [(hS γ hγ).2, Units.val_one, one_mul] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
