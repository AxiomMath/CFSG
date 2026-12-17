module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeSplitR
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeUniDefs
public import CFSG.LocalAnalysis.AGLEmbedding.ToralCensusUnitaryBasic

public section

namespace CFSG.StandardType.TablePThreeKG

open Matrix Module CFSG CFSG.Assembly CFSG.AGLEmbedding

abbrev PSUg (n : ℕ) (K : Type) [Field K] (q : ℕ) : Type :=
  LargeEvenProj (LargeEvenSUGroup (Fin n) K q)

@[expose] def IsConjBy {n : ℕ} {K : Type} [Field K] {q : ℕ} (d : GL (Fin n) K) (δ' : MulAut (PSUg n K q)) : Prop :=
  LargeEvenGraphAut (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q))
    (fun h h' => (h' : GL (Fin n) K) = d * h * d⁻¹) δ'

structure UniLift (n q : ℕ) (K : Type) [Field K] (Ā : Subgroup (MulAut (PSUg n K q)))
    (Ahat : Subgroup (GL (Fin n) K)) : Prop where
  iso : ∀ g ∈ Ahat, IsHermIsometry q (g : Matrix (Fin n) (Fin n) K)
  scalars : ∀ c : Kˣ, c ^ (q + 1) = 1 → Matrix.GeneralLinearGroup.scalar (Fin n) c ∈ Ahat
  induces : ∀ g ∈ Ahat, ∃ a ∈ Ā, IsConjBy g a
  onto : ∀ a ∈ Ā, ∃ g ∈ Ahat, IsConjBy g a
  ker : ∀ g ∈ Ahat, IsConjBy g (1 : MulAut (PSUg n K q)) →
    ∃ c : Kˣ, c ^ (q + 1) = 1 ∧ g = Matrix.GeneralLinearGroup.scalar (Fin n) c

@[expose] def Uni6KG7OnR : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 2] (q : ℕ), Nat.card K = q ^ 2 → 3 ∣ q + 1 →
    ∀ (Ā : Subgroup (MulAut (PSUg 6 K q))) (δ' : MulAut (PSUg 6 K q)) (J' : Subgroup (PSUg 6 K q)),
      RDatum Ā δ' J' → Nat.card Ā = 3 ^ 3 →
      (∀ a ∈ Ā, a ∈ LargeEvenMatConjImage (LargeEvenProjMk (LargeEvenSUGroup (Fin 6) K q))
        (LargeEvenGUSet (Fin 6) K q)) →
      (∃ (F : Type) (_ : Field F) (_ : Finite F), 4 ≤ Nat.card F ∧
        Nonempty (J' ⧸ Subgroup.center J' ≃* LargeEvenProj (LargeEvenSLGroup (Fin 2) F))) →
      ¬ ∃ U : Subgroup (MulAut (PSUg 6 K q)), U ≠ ⊥ ∧ IsPGroup 2 U ∧
        ∀ a ∈ Ā, ∀ u ∈ U, a * u * a⁻¹ ∈ U

@[expose] def Uni5KG7OnR : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 2] (q : ℕ), Nat.card K = q ^ 2 → 3 ∣ q + 1 →
    ∀ (Ā : Subgroup (MulAut (PSUg 5 K q))) (δ' : MulAut (PSUg 5 K q)) (J' : Subgroup (PSUg 5 K q)),
      RDatum Ā δ' J' → Nat.card Ā = 3 ^ 3 →
      (∀ a ∈ Ā, a ∈ LargeEvenMatConjImage (LargeEvenProjMk (LargeEvenSUGroup (Fin 5) K q))
        (LargeEvenGUSet (Fin 5) K q)) →
      (∃ (F : Type) (_ : Field F) (_ : Finite F) (q' : ℕ), Nat.card F = q' ^ 2 ∧ 4 ≤ q' ∧
        Nonempty (J' ⧸ Subgroup.center J' ≃* LargeEvenProj (LargeEvenSUGroup (Fin 3) F q'))) →
      ¬ ∃ U : Subgroup (MulAut (PSUg 5 K q)), U ≠ ⊥ ∧ IsPGroup 2 U ∧
        ∀ a ∈ Ā, ∀ u ∈ U, a * u * a⁻¹ ∈ U

end CFSG.StandardType.TablePThreeKG

end

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly
open Matrix
open CFSG.Assembly

public theorem uniCubeRank_isConjBy_mul {n q : ℕ} {K : Type} [Field K] {g g' : GL (Fin n) K}
    {a a' : MulAut (PSUg n K q)}
    (hnorm : ∀ k ∈ LargeEvenSUGroup (Fin n) K q,
      g' * k * g'⁻¹ ∈ LargeEvenSUGroup (Fin n) K q)
    (h1 : IsConjBy g a) (h2 : IsConjBy g' a') : IsConjBy (g * g') (a * a') := by
  intro x x' hx
  let x'' : ↥(LargeEvenSUGroup (Fin n) K q) :=
    ⟨g' * (x : GL (Fin n) K) * g'⁻¹, hnorm x x.2⟩
  have hx'' : (x'' : GL (Fin n) K) = g' * (x : GL (Fin n) K) * g'⁻¹ := rfl
  have h2' : a' (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x) =
      LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x'' := h2 x x'' hx''
  have h1' : a (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x'') =
      LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x' :=
    h1 x'' x' (by
      show (x' : GL (Fin n) K) = g * (x'' : GL (Fin n) K) * g⁻¹
      rw [hx, hx'']
      group)
  calc (a * a') (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x)
      = a (a' (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x)) := rfl
    _ = a (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x'') := by rw [h2']
    _ = LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x' := h1'

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LinearGroups

public theorem isHermIsometry_iff_stdHermForm {K : Type} [Field K] {f n : ℕ}
    (h : UnitaryFieldData 2 f K) {A : Matrix (Fin n) (Fin n) K} :
    IsHermIsometry (2 ^ f) A ↔
      ∀ x y, stdHermForm h n (A *ᵥ x) (A *ᵥ y) = stdHermForm h n x y := by
  simp only [IsHermIsometry, stdHermForm_apply, h.bar_apply]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly
open Matrix
open CFSG.Assembly

public theorem uniCubeRank_isConjBy_inv {n q : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {a : MulAut (PSUg n K q)} (h1 : IsConjBy g a) : IsConjBy g⁻¹ a⁻¹ := by
  intro x x' hx
  have hrel : (x : GL (Fin n) K) = g * (x' : GL (Fin n) K) * g⁻¹ := by rw [hx]; group
  have h := h1 x' x hrel
  calc a⁻¹ (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x)
      = a⁻¹ (a (LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x')) := by rw [← h]
    _ = LargeEvenProjMk (LargeEvenSUGroup (Fin n) K q) x' := by
          rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG

public theorem isConjBy_one {n q : ℕ} {K : Type} [Field K] :
    IsConjBy (1 : GL (Fin n) K) (1 : MulAut (PSUg n K q)) := by
  intro x x' hx
  have hxx : x' = x := Subtype.ext (by simpa using hx)
  subst hxx
  rw [MulAut.one_apply]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.Assembly

public theorem isConjBy_eq {n q : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {a a' : MulAut (PSUg n K q)}
    (hnorm : ∀ k ∈ LargeEvenSUGroup (Fin n) K q, g * k * g⁻¹ ∈ LargeEvenSUGroup (Fin n) K q)
    (h : IsConjBy g a) (h' : IsConjBy g a') : a = a' := by
  ext y
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective
    ((LargeEvenScalars (Fin n) K).subgroupOf (LargeEvenSUGroup (Fin n) K q)) y
  subst hx
  let x' : ↥(LargeEvenSUGroup (Fin n) K q) :=
    ⟨g * (x : GL (Fin n) K) * g⁻¹, hnorm x x.2⟩
  have hx' : (x' : GL (Fin n) K) = g * (x : GL (Fin n) K) * g⁻¹ := rfl
  rw [h x x' hx', h' x x' hx']

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.Assembly
open CFSG.StandardType

public theorem isConjBy_pow {n q : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {a : MulAut (PSUg n K q)}
    (hnorm : ∀ k ∈ LargeEvenSUGroup (Fin n) K q, g * k * g⁻¹ ∈ LargeEvenSUGroup (Fin n) K q)
    (h : IsConjBy g a) (m : ℕ) : IsConjBy (g ^ m) (a ^ m) := by
  induction m with
  | zero => simpa using (isConjBy_one (n := n) (q := q) (K := K))
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact uniCubeRank_isConjBy_mul hnorm ih h

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.AGLEmbedding
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LinearGroups

public theorem _root_.CFSG.StandardType.TablePThreeKG.uniCubeRank_isHermIsometry_inv {K : Type} [Field K] [Finite K] [CharP K 2] {q n : ℕ}
    (hK : Nat.card K = q ^ 2) {g : GL (Fin n) K}
    (hg : IsHermIsometry q (g : Matrix (Fin n) (Fin n) K)) :
    IsHermIsometry q ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨f, hf, hq⟩ := CFSG.AGLEmbedding.ToralCensus.exists_eq_two_pow_of_card_eq_sq hK
  subst hq
  have h : UnitaryFieldData 2 f K :=
    CFSG.AGLEmbedding.ToralCensus.unitaryFieldData_of_card_eq_sq hK hf
  rw [isHermIsometry_iff_stdHermForm h] at hg ⊢
  intro x y
  have h1 := hg ((g⁻¹ : GL (Fin n) K) *ᵥ x) ((g⁻¹ : GL (Fin n) K) *ᵥ y)
  have e1 : (g : Matrix (Fin n) (Fin n) K) *ᵥ ((g⁻¹ : GL (Fin n) K) *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  have e2 : (g : Matrix (Fin n) (Fin n) K) *ᵥ ((g⁻¹ : GL (Fin n) K) *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  rw [e1, e2] at h1
  exact h1.symm

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.Assembly

public theorem _root_.CFSG.StandardType.TablePThreeKG.uniCubeRank_isConjBy_zpow {n q : ℕ} {K : Type} [Field K] {g : GL (Fin n) K}
    {a : MulAut (PSUg n K q)}
    (hN : g ∈ Subgroup.normalizer (LargeEvenSUGroup (Fin n) K q : Set (GL (Fin n) K)))
    (h : IsConjBy g a) (m : ℤ) : IsConjBy (g ^ m) (a ^ m) := by
  have hnorm : ∀ k ∈ LargeEvenSUGroup (Fin n) K q,
      g * k * g⁻¹ ∈ LargeEvenSUGroup (Fin n) K q :=
    fun k hk => (Subgroup.mem_normalizer_iff.mp hN k).mp hk
  have hnorm_inv : ∀ k ∈ LargeEvenSUGroup (Fin n) K q,
      g⁻¹ * k * (g⁻¹)⁻¹ ∈ LargeEvenSUGroup (Fin n) K q :=
    fun k hk => (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hN) k).mp hk
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg m
  · rw [hk, zpow_natCast, zpow_natCast]
    exact isConjBy_pow hnorm h k
  · rw [hk, _root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast]
    exact uniCubeRank_isConjBy_inv (isConjBy_pow hnorm h k)

end CFSG.StandardType.TablePThreeKG
