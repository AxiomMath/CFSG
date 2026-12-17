module

public import CFSG.Blueprint.ChevalleyStrings
public import CFSG.LieType.RootSystem.Parabolic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
public import Certificates.Certificate113
public import Certificates.Certificate114

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley CFSG.LieType.RootSystem

theorem cartanE_eq (r : ℕ) : Tag.cartanE r = CartanMatrix.E r := by
  ext i j
  simp only [Tag.cartanE, CartanMatrix.E, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, ite_false]
    congr 1
    apply propext
    omega

theorem isFiniteType_cartan : ∀ τ : Tag, TauCeti.IsFiniteType τ.cartan
  | .G2 => by
    have h : Tag.cartan .G2 = CartanMatrix.G₂.transpose := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, ← TauCeti.DynkinType.cartanMatrix_G2]
    exact TauCeti.DynkinType.isFiniteType_cartanMatrix_G2
  | .F4 => by
    have h : Tag.cartan .F4 = CartanMatrix.F₄.transpose := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, ← TauCeti.DynkinType.cartanMatrix_F4]
    exact TauCeti.DynkinType.isFiniteType_cartanMatrix_F4.transpose
  | .D4 => by
    have h : Tag.cartan .D4 = CartanMatrix.D 4 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h]
    exact TauCeti.isFiniteType_cartanMatrix_D 4
  | .E6 => by
    change TauCeti.IsFiniteType (Tag.cartanE 6)
    rw [cartanE_eq, ← TauCeti.DynkinType.cartanMatrix_E6]
    exact TauCeti.DynkinType.isFiniteType_cartanMatrix_E6
  | .E7 => by
    change TauCeti.IsFiniteType (Tag.cartanE 7)
    rw [cartanE_eq, ← TauCeti.DynkinType.cartanMatrix_E7]
    exact TauCeti.DynkinType.isFiniteType_cartanMatrix_E7
  | .E8 => by
    change TauCeti.IsFiniteType (Tag.cartanE 8)
    rw [cartanE_eq, ← TauCeti.DynkinType.cartanMatrix_E8]
    exact TauCeti.DynkinType.isFiniteType_cartanMatrix_E8

theorem reflection_cartan (τ : Tag) (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    reflection τ.cartan i v = reflect τ i v := by
  rw [reflection_apply]
  rfl

abbrev WeylGroup (τ : Tag) : Type :=
  (coxeterMatrix (isFiniteType_cartan τ)).Group

abbrev coxeterSystem (τ : Tag) :
    CoxeterSystem (coxeterMatrix (isFiniteType_cartan τ)) (WeylGroup τ) :=
  (coxeterMatrix (isFiniteType_cartan τ)).toCoxeterSystem

abbrev simple (τ : Tag) (i : Fin τ.rank) : WeylGroup τ :=
  (coxeterSystem τ).simple i

variable {τ : Tag}

instance instDistribMulActionWeylGroup : DistribMulAction (WeylGroup τ) (Fin τ.rank → ℤ) :=
  DistribMulAction.compHom _ (weylAction (isFiniteType_cartan τ))

theorem smul_def (w : WeylGroup τ) (v : Fin τ.rank → ℤ) :
    w • v = weylAction (isFiniteType_cartan τ) w v :=
  rfl

@[simp] theorem simple_smul (i : Fin τ.rank) (v : Fin τ.rank → ℤ) :
    simple τ i • v = reflect τ i v := by
  rw [smul_def, weylAction_simple, reflection_cartan]

theorem ext_single {w w' : WeylGroup τ}
    (h : ∀ i, w • (Pi.single i 1 : Fin τ.rank → ℤ) = w' • (Pi.single i 1 : Fin τ.rank → ℤ)) :
    w = w' := by
  refine weylAction_injective (isFiniteType_cartan τ) (LinearMap.pi_ext fun i x => ?_)
  rw [← mul_one x, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul]
  exact congrArg (x • ·) (h i)

instance instFaithfulSMulWeylGroup : FaithfulSMul (WeylGroup τ) (Fin τ.rank → ℤ) :=
  ⟨fun h => ext_single fun _ => h _⟩

instance instFiniteWeylGroup : Finite (WeylGroup τ) :=
  finite_group (isFiniteType_cartan τ)

theorem isRoot_iff_exists_smul_single {v : Fin τ.rank → ℤ} :
    IsRoot τ v ↔ ∃ (w : WeylGroup τ) (j : Fin τ.rank), w • Pi.single j 1 = v := by
  constructor
  · intro h
    induction h with
    | basis j => exact ⟨1, j, one_smul _ _⟩
    | reflect i _ ih =>
      obtain ⟨w, j, rfl⟩ := ih
      exact ⟨simple τ i * w, j, by rw [mul_smul, simple_smul]⟩
  · rintro ⟨w, j, rfl⟩
    induction w using (coxeterSystem τ).simple_induction_left with
    | one => rw [one_smul]; exact .basis j
    | mul_simple_left w i ih => rw [mul_smul, simple_smul]; exact .reflect i ih

theorem isRoot_iff_mem_roots {v : Fin τ.rank → ℤ} :
    IsRoot τ v ↔ v ∈ roots (isFiniteType_cartan τ) ∅ := by
  rw [isRoot_iff_exists_smul_single]
  constructor
  · rintro ⟨w, j, rfl⟩
    exact Or.inl ⟨w, j, rfl⟩
  · rintro (⟨w, j, rfl⟩ | ⟨w, j, hj, -⟩)
    · exact ⟨w, j, rfl⟩
    · exact absurd hj (Set.notMem_empty j)

theorem IsRoot.smul {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) (w : WeylGroup τ) :
    IsRoot τ (w • v) := by
  obtain ⟨w', j, rfl⟩ := isRoot_iff_exists_smul_single.1 hv
  exact isRoot_iff_exists_smul_single.2 ⟨w * w', j, mul_smul _ _ _⟩

theorem isRoot_smul_iff (w : WeylGroup τ) {v : Fin τ.rank → ℤ} : IsRoot τ (w • v) ↔ IsRoot τ v :=
  ⟨fun h => by simpa using IsRoot.smul h w⁻¹, fun h => IsRoot.smul h w⟩

theorem IsRoot.neg {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) : IsRoot τ (-v) := by
  obtain ⟨w, j, rfl⟩ := isRoot_iff_exists_smul_single.1 hv
  rw [← smul_neg, ← reflect_single_self, ← simple_smul, ← mul_smul]
  exact isRoot_iff_exists_smul_single.2 ⟨_, j, rfl⟩

theorem isRoot_neg_iff {v : Fin τ.rank → ℤ} : IsRoot τ (-v) ↔ IsRoot τ v :=
  ⟨fun h => by simpa using IsRoot.neg h, IsRoot.neg⟩

instance instMulActionWeylGroupRoot :
    MulAction (WeylGroup τ) {v : Fin τ.rank → ℤ // IsRoot τ v} where
  smul w α := ⟨w • α.1, IsRoot.smul α.2 w⟩
  one_smul α := Subtype.ext (one_smul _ α.1)
  mul_smul w w' α := Subtype.ext (mul_smul w w' α.1)

@[simp] theorem coe_smul_root (w : WeylGroup τ) (α : {v : Fin τ.rank → ℤ // IsRoot τ v}) :
    ((w • α : {v : Fin τ.rank → ℤ // IsRoot τ v}) : Fin τ.rank → ℤ) = w • (α : Fin τ.rank → ℤ) :=
  rfl

instance instInvolutiveNegRoot : InvolutiveNeg {v : Fin τ.rank → ℤ // IsRoot τ v} where
  neg α := ⟨-α.1, IsRoot.neg α.2⟩
  neg_neg α := Subtype.ext (neg_neg α.1)

@[simp] theorem coe_neg_root (α : {v : Fin τ.rank → ℤ // IsRoot τ v}) :
    ((-α : {v : Fin τ.rank → ℤ // IsRoot τ v}) : Fin τ.rank → ℤ) = -(α : Fin τ.rank → ℤ) :=
  rfl

theorem smul_neg_root (w : WeylGroup τ) (α : {v : Fin τ.rank → ℤ // IsRoot τ v}) :
    w • (-α) = -(w • α) :=
  Subtype.ext (smul_neg w α.1)

@[simp] theorem height_neg (v : Fin τ.rank → ℤ) : height (-v) = -height v := by
  simp [height, Finset.sum_neg_distrib]

@[simp] theorem height_single (i : Fin τ.rank) : height (Pi.single i 1 : Fin τ.rank → ℤ) = 1 := by
  simp [height]

theorem IsRoot.height_pos_iff {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    0 < height α ↔ ∀ j, 0 ≤ α j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hα.nonneg_or_nonpos with hs | hs
    · exact hs
    · exact absurd h (not_lt.2 (Finset.sum_nonpos fun j _ => hs j))
  · exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ => h j) hα.height_ne_zero.symm

theorem IsRoot.height_neg_iff {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    height α < 0 ↔ ∀ j, α j ≤ 0 := by
  have h := IsRoot.height_pos_iff (IsRoot.neg hα)
  simp only [height_neg, Left.neg_pos_iff, Pi.neg_apply, Left.nonneg_neg_iff] at h
  exact h

theorem IsRoot.height_pos_or_neg {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    0 < height α ∨ height α < 0 :=
  hα.height_ne_zero.lt_or_gt.symm

theorem reflect_apply_of_ne (i : Fin τ.rank) {j : Fin τ.rank} (h : j ≠ i) (v : Fin τ.rank → ℤ) :
    reflect τ i v j = v j := by
  rw [← reflection_cartan]
  exact reflection_apply_of_ne _ h v

theorem height_reflect_pos {i : Fin τ.rank} {α : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hpos : 0 < height α) (hne : α ≠ Pi.single i 1) : 0 < height (reflect τ i α) := by
  have hnn := (IsRoot.height_pos_iff hα).1 hpos
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < α j := by
    by_contra! h
    have hα' : α = α i • Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, le_antisymm (h j hj) (hnn j)]
    have hroot : IsRoot τ (α i • Pi.single i 1) := by
      rw [← hα']
      exact hα
    rcases (isRoot_smul_single_iff i (α i)).1 hroot with h1 | h1
    · exact hne (by rw [hα', h1, one_smul])
    · have := hnn i
      omega
  have hr := (isRoot_reflect_iff i).2 hα
  rcases hr.nonneg_or_nonpos with h | h
  · exact (IsRoot.height_pos_iff hr).2 h
  · have := h j
    rw [reflect_apply_of_ne i hji] at this
    omega

theorem reflect_ne_single {i : Fin τ.rank} {α : Fin τ.rank → ℤ} (hpos : 0 < height α) :
    reflect τ i α ≠ Pi.single i 1 := by
  intro h
  have : α = -Pi.single i 1 := by rw [← reflect_reflect τ i α, h, reflect_single_self]
  rw [this, height_neg, height_single] at hpos
  omega

theorem bijOn_reflect (i : Fin τ.rank) :
    Set.BijOn (reflect τ i) {α | IsRoot τ α ∧ 0 < height α ∧ α ≠ Pi.single i 1}
      {α | IsRoot τ α ∧ 0 < height α ∧ α ≠ Pi.single i 1} := by
  have hmaps : Set.MapsTo (reflect τ i) {α | IsRoot τ α ∧ 0 < height α ∧ α ≠ Pi.single i 1}
      {α | IsRoot τ α ∧ 0 < height α ∧ α ≠ Pi.single i 1} := fun α ⟨hα, hpos, hne⟩ =>
    ⟨(isRoot_reflect_iff i).2 hα, height_reflect_pos hα hpos hne, reflect_ne_single hpos⟩
  exact Set.InvOn.bijOn ⟨fun α _ => reflect_reflect τ i α, fun α _ => reflect_reflect τ i α⟩
    hmaps hmaps

theorem height_smul_single_pos_or_neg (w : WeylGroup τ) (i : Fin τ.rank) :
    0 < height (w • (Pi.single i 1 : Fin τ.rank → ℤ)) ∨
      height (w • (Pi.single i 1 : Fin τ.rank → ℤ)) < 0 :=
  IsRoot.height_pos_or_neg (IsRoot.smul (isRoot_single τ i) w)

theorem eq_one_of_forall_nonneg {w : WeylGroup τ}
    (h : ∀ i, 0 ≤ w • (Pi.single i 1 : Fin τ.rank → ℤ)) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := (coxeterSystem τ).exists_rightDescent_of_ne_one hw
  exact weylAction_single_ne_zero _ w i
    (le_antisymm ((isRightDescent_iff _ w i).1 hi) (h i))

theorem eq_one_of_forall_height_pos {w : WeylGroup τ}
    (h : ∀ i, 0 < height (w • (Pi.single i 1 : Fin τ.rank → ℤ))) : w = 1 :=
  eq_one_of_forall_nonneg fun i =>
    (IsRoot.height_pos_iff (IsRoot.smul (isRoot_single τ i) w)).1 (h i)

theorem exists_height_neg_of_ne_one {w : WeylGroup τ} (hw : w ≠ 1) :
    ∃ i, height (w • (Pi.single i 1 : Fin τ.rank → ℤ)) < 0 := by
  by_contra! h
  exact hw (eq_one_of_forall_height_pos fun i =>
    lt_of_le_of_ne (h i) (IsRoot.smul (isRoot_single τ i) w).height_ne_zero.symm)

end CFSG.LieType.Chevalley

end

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.RootSystem

public theorem pnx_wordProd_smul {τ : Tag} (ω : List (Fin τ.rank))
    (v : Fin τ.rank → ℤ) :
    (coxeterSystem τ).wordProd ω • v = ω.foldr (fun i v => reflect τ i v) v := by
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil, one_smul]; rfl
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_smul, ih]
    exact simple_smul i _

end CFSG.StandardType

namespace CFSG.Quasithin.B42G2Cur
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem wordProd_smul_G2 (l : List (Fin Tag.G2.rank)) (v : Fin Tag.G2.rank → ℤ) :
    (coxeterSystem .G2).wordProd l • v = l.foldr (reflect .G2) v := by
  induction l with
  | nil => rw [CoxeterSystem.wordProd_nil, one_smul, List.foldr_nil]
  | cons i l ih => rw [CoxeterSystem.wordProd_cons, mul_smul, ih, simple_smul, List.foldr_cons]

end CFSG.Quasithin.B42G2Cur

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem closure_conj_subset {S T : Set (WeylGroup Tag.E6)} {u : WeylGroup Tag.E6}
    (h : ∀ s ∈ S, u * s * u⁻¹ ∈ T) :
    ∀ w ∈ Subgroup.closure S, u * w * u⁻¹ ∈ Subgroup.closure T := by
  have hle : Subgroup.closure S ≤
      (Subgroup.closure T).comap (MulAut.conj u).toMonoidHom := by
    rw [Subgroup.closure_le]
    intro s hs
    exact (Subgroup.mem_comap).2 (Subgroup.subset_closure (h s hs))
  intro w hw
  simpa [MulAut.conj_apply] using hle hw

end CFSG.StandardType.TablePThreeKG

namespace CFSG.LieType.SeitzGeneration.ExcHigh
open CFSG
open CFSG.LieType
open CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped MatrixGroups

public theorem smul_inv_neg_of {τ : Tag} {w0 : WeylGroup τ} (hw0 : ∀ u : Fin τ.rank → ℤ, w0 • u = -u)
    (u : Fin τ.rank → ℤ) : w0⁻¹ • u = -u := by
  have h := hw0 (w0⁻¹ • u)
  rw [smul_inv_smul] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end CFSG.LieType.SeitzGeneration.ExcHigh

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.CrossChar.wordProd_smul_E8 (ω : List (Fin Tag.E8.rank)) (v : Fin Tag.E8.rank → ℤ) :
    (coxeterSystem Tag.E8).wordProd ω • v = ω.foldr (reflect .E8) v := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_smul, ih, simple_smul]
    rfl

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectE8

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.RootSystem

public theorem pnx_mul_comm_of_neg {τ : Tag} {w₀ : WeylGroup τ}
    (hw₀ : ∀ v : Fin τ.rank → ℤ, w₀ • v = -v) (w : WeylGroup τ) : w * w₀ = w₀ * w := by
  refine ext_single fun i => ?_
  rw [mul_smul, mul_smul, hw₀, hw₀, smul_neg]

end CFSG.StandardType

namespace CFSG.StandardType.GGFinModel.G5
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.RootSystem

public theorem g5_wordProd_smul_foldr (ω : List (Fin (Tag.rank .F4)))
    (v : Fin (Tag.rank .F4) → ℤ) :
    (coxeterSystem Tag.F4).wordProd ω • v = ω.foldr (reflect Tag.F4) v := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_smul, ih, simple_smul]
    rfl

end CFSG.StandardType.GGFinModel.G5

namespace CFSG.StandardType.GGFinModel.G5
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.RootSystem

public lemma g5_edge_conj {τ : Tag} {i j : Fin τ.rank}
    (hij : τ.cartan i j = -1) (hji : τ.cartan j i = -1) :
    ∃ u : WeylGroup τ, u • (Pi.single i 1 : Fin τ.rank → ℤ) = Pi.single j 1 := by
  have hne : i ≠ j := by
    intro h
    subst h
    have hdiag := (isFiniteType_cartan τ).isGeneralizedCartan.diag i
    rw [hdiag] at hij
    norm_num at hij
  have h1 : reflect τ j (Pi.single i 1 : Fin τ.rank → ℤ) =
      Pi.single i 1 + Pi.single j 1 := by
    rw [← reflection_cartan, reflection_apply_coroot, coroot_single, hji]
    module
  have h2 : reflect τ i (Pi.single i 1 + Pi.single j 1 : Fin τ.rank → ℤ) = Pi.single j 1 := by
    rw [← reflection_cartan, reflection_apply_coroot]
    have hc : coroot τ.cartan i (Pi.single i 1 + Pi.single j 1 : Fin τ.rank → ℤ) = 1 := by
      rw [map_add, coroot_single, coroot_single, (isFiniteType_cartan τ).isGeneralizedCartan.diag i, hij]
      norm_num
    rw [hc, one_smul]
    module
  exact ⟨simple τ i * simple τ j, by rw [mul_smul, simple_smul, simple_smul, h1, h2]⟩

end CFSG.StandardType.GGFinModel.G5

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.RootSystem

public theorem pnx_smul_zsmul {τ : Tag} (w : WeylGroup τ) (n : ℤ) (x : Fin τ.rank → ℤ) :
    w • (n • x) = n • (w • x) :=
  AddMonoidHom.map_zsmul
    (DistribMulAction.toAddMonoidEnd (WeylGroup τ) (Fin τ.rank → ℤ) w) n x

end CFSG.StandardType

namespace CFSG.LieType.SeitzGeneration.ExcWideThree
open CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.LieType.SeitzGeneration.ExcWideThree.rf_wordProd_smul_eq_foldr
    (ω : List (Fin Tag.E6.rank)) (v : Fin Tag.E6.rank → ℤ) :
    ((coxeterSystem Tag.E6).wordProd ω) • v = ω.foldr (fun j x => reflect Tag.E6 j x) v := by
  induction ω with
  | nil => simp
  | cons j ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_smul, ih, List.foldr_cons, simple_smul]

end CFSG.LieType.SeitzGeneration.ExcWideThree

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem wordProd_inv_smul_E6 (ω : List (Fin Tag.E6.rank)) (v : Fin Tag.E6.rank → ℤ) :
    ((coxeterSystem Tag.E6).wordProd ω)⁻¹ • v = ω.foldl (fun x j => reflect Tag.E6 j x) v := by
  rw [← CoxeterSystem.wordProd_reverse]
  induction ω generalizing v with
  | nil => simp
  | cons j ω ih =>
    rw [List.reverse_cons, CoxeterSystem.wordProd_append, mul_smul, List.foldl_cons, ← ih,
      CoxeterSystem.wordProd_singleton, simple_smul]

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.LieType.SeitzGeneration.ExcWideThree.E6Order3
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.e6Conj_simple_inv (i : Fin Tag.E6.rank) : (simple Tag.E6 i)⁻¹ = simple Tag.E6 i :=
  inv_eq_of_mul_eq_one_right ((coxeterSystem Tag.E6).simple_mul_simple_self i)

end CFSG.LieType.SeitzGeneration.ExcWideThree.E6Order3

namespace CFSG.RankThree.PartOne.TCX.E
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped MatrixGroups Pointwise
variable {τ : Tag}

public theorem _root_.CFSG.LieType.AlgebraicGroups.pow_smul_mem_of_forall {w : WeylGroup τ} {S : Set (Fin τ.rank → ℤ)}
    (h : ∀ r ∈ S, w • r ∈ S) : ∀ (k : ℕ), ∀ r ∈ S, (w ^ k) • r ∈ S := by
  intro k
  induction k with
  | zero => intro r hr; simpa using hr
  | succ k ih =>
    intro r hr
    rw [pow_succ, mul_smul]
    exact ih _ (h r hr)

end CFSG.RankThree.PartOne.TCX.E

namespace CFSG.StandardType.WeylE8Bound
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.StandardType.l6m5_smul_int (w : WeylGroup .E8) (c : ℤ) (v : Fin Tag.E8.rank → ℤ) :
    w • (c • v) = c • (w • v) :=
  smul_comm w c v

end CFSG.StandardType.WeylE8Bound

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {τ : Tag}

public theorem orderOf_simple
    (i : Fin τ.rank) : orderOf (simple τ i) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime ((coxeterSystem τ).simple_sq i) fun h => ?_
  have := (coxeterSystem τ).length_simple i
  rw [show (coxeterSystem τ).simple i = 1 from h, (coxeterSystem τ).length_one] at this
  exact zero_ne_one this

end CFSG.LieType.Chevalley

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {τ : Tag}

public theorem smul_nsmul_add_nsmul
    (w : WeylGroup τ) (a b : ℕ) (α β : Fin τ.rank → ℤ) :
    w • (a • α + b • β) = a • (w • α) + b • (w • β) := by
  rw [smul_add, smul_comm w a α, smul_comm w b β]

end CFSG.LieType.Chevalley

namespace CFSG.StandardType.E6OutdiagPpd
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.HardMathSupport.Malle.SeitzCube.wordProd_smul_E6 (l : List (Fin Tag.E6.rank)) (v : Fin Tag.E6.rank → ℤ) :
    (coxeterSystem Tag.E6).wordProd l • v = l.foldr (reflect Tag.E6) v := by
  induction l with
  | nil => rw [CoxeterSystem.wordProd_nil, one_smul, List.foldr_nil]
  | cons i l ih => rw [CoxeterSystem.wordProd_cons, mul_smul, ih, simple_smul, List.foldr_cons]

end CFSG.StandardType.E6OutdiagPpd

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem mul_comm_of_smul_neg {τ : Tag} {w : WeylGroup τ} (hw : ∀ x : Fin τ.rank → ℤ, w • x = -x)
    (q : WeylGroup τ) : w * q = q * w := by
  refine eq_of_smul_eq_smul (α := Fin τ.rank → ℤ) fun x => ?_
  rw [mul_smul, mul_smul, hw (q • x), hw x, smul_neg]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc

namespace CFSG.LieType.SeitzGeneration.ExcWideThree
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem rf_smul_apply (w : WeylGroup Tag.E6) (v : Fin Tag.E6.rank → ℤ) (i : Fin Tag.E6.rank) :
    (w • v) i = ∑ j, v j * (w • (Pi.single j 1 : Fin Tag.E6.rank → ℤ)) i := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin Tag.E6.rank → ℤ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [smul_def, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

end CFSG.LieType.SeitzGeneration.ExcWideThree

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzExcOpenRest7Aux
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open scoped Matrix
set_option linter.unusedSectionVars false

public theorem smul_eq_neg_of_single {τ : Tag} {w : WeylGroup τ}
    (h : ∀ k : Fin τ.rank, w • (Pi.single k 1 : Fin τ.rank → ℤ) = -Pi.single k 1)
    (u : Fin τ.rank → ℤ) : w • u = -u := by
  classical
  have hu : u = ∑ k, u k • (Pi.single k 1 : Fin τ.rank → ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, h k, smul_neg]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.SeitzExcOpenRest7Aux

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LieType.RootSystem
variable {τ : Tag}

public theorem _root_.CFSG.StandardType.GGK0LC.KacPt.lk0xlcrefl_simple_mul_self
    (i : Fin τ.rank) : simple τ i * simple τ i = 1 :=
  (coxeterSystem τ).simple_mul_simple_self i

end CFSG.LieType.Chevalley

namespace CFSG.RankThree.Lattice
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem three_dvd_ncard_of_free {τ : Tag} {S : Set (Fin τ.rank → ℤ)} (hS : S.Finite)
    {w : WeylGroup τ} (hw3 : w ^ 3 = 1) (hmaps : ∀ x ∈ S, w • x ∈ S)
    (hfree : ∀ x ∈ S, w • x ≠ x) : 3 ∣ S.ncard := by
  classical
  have : Fintype S := hS.fintype
  have hthree : ∀ x : Fin τ.rank → ℤ, w • w • w • x = x := fun x => by
    rw [smul_smul, smul_smul, ← pow_three', hw3, one_smul]
  have hmem : ∀ x, w • x ∈ S ↔ x ∈ S := fun x =>
    ⟨fun h => by
      have h2 := hmaps _ (hmaps _ h)
      rwa [hthree] at h2, fun h => hmaps x h⟩
  let σ : Equiv.Perm S := (MulAction.toPerm w).subtypePerm fun x => hmem x
  have hσ : ∀ x : S, (σ x : Fin τ.rank → ℤ) = w • (x : Fin τ.rank → ℤ) := fun x => rfl
  have hσ3 : σ ^ 3 ^ 1 = 1 := by
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [pow_one, pow_succ, pow_succ, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ, hσ,
      hσ, hthree]
    rfl
  have hsupp : σ.supportFinsetᶜ.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_compl, Equiv.Perm.mem_supportFinset_iff, not_not] at hx
    exact hfree x x.2 (congrArg Subtype.val hx ▸ (hσ x).symm)
  have hmod := Equiv.Perm.card_compl_supportFinset_modEq (p := 3) (n := 1) hσ3
  rw [hsupp] at hmod
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Nat.modEq_zero_iff_dvd.1 hmod.symm)

end CFSG.RankThree.Lattice

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open scoped RealInnerProductSpace

public theorem _root_.CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.wordProd_smul' {τ : Tag} (ω : List (Fin τ.rank)) (v : Fin τ.rank → ℤ) :
    (coxeterSystem τ).wordProd ω • v = ω.foldr (reflect τ) v := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, mul_smul, ih, simple_smul]
    rfl

end CFSG.LieType.Chevalley

namespace CFSG.GF2Type.SmithTypeE.E8.F
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

public theorem isRoot_neg {β : Fin (Tag.rank .E7) → ℤ} (hβ : IsRoot .E7 β) : IsRoot .E7 (-β) :=
  CFSG.LieType.Chevalley.IsRoot.neg hβ

end CFSG.GF2Type.SmithTypeE.E8.F

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CoxeterSystem
set_option linter.unusedSectionVars false

public theorem wordProd_smul_neg_of_single
    {τ : Tag} {l : List (Fin τ.rank)}
    (h : ∀ i : Fin τ.rank, l.foldr (reflect τ) (Pi.single i 1) = -Pi.single i 1)
    (α : Fin τ.rank → ℤ) : (coxeterSystem τ).wordProd l • α = -α := by
  have hf : ∀ i : Fin τ.rank, ∀ c : ℤ,
      (coxeterSystem τ).wordProd l • (Pi.single i c : Fin τ.rank → ℤ) =
        -(Pi.single i c : Fin τ.rank → ℤ) := by
    intro i c
    have e : (Pi.single i c : Fin τ.rank → ℤ) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, smul_comm, wordProd_smul', h, smul_neg]
  conv_lhs => rw [← Finset.univ_sum_single α]
  rw [Finset.smul_sum]
  simp only [hf, Finset.sum_neg_distrib, Finset.univ_sum_single]

end CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc
