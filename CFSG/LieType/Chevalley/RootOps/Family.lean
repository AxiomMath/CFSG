module

public import CFSG.LieType.Chevalley.NativeRoots
public import CFSG.Blueprint.ChevalleyInfinitesimals
public import CFSG.Blueprint.ChevalleyWeyl
public import Certificates.Certificate113
public import Certificates.Certificate114

public section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

structure RootOperatorFamily (τ : Tag) where
  D : (R : Type) → [CommRing R] → Root τ → ℕ → Module.End R (RootModule τ R)
  D_zero : ∀ (R : Type) [CommRing R] (α : Root τ), D R α 0 = 1
  D_eq_zero : ∀ (R : Type) [CommRing R] (α : Root τ) (k : ℕ), 4 ≤ k → D R α k = 0
  D_simple : ∀ (R : Type) [CommRing R] (j : Fin τ.rank) (k : ℕ),
    D R (simpleRoot τ j) k = xCoeff τ R j k
  D_neg_simple : ∀ (R : Type) [CommRing R] (j : Fin τ.rank) (k : ℕ),
    D R (-simpleRoot τ j) k = yCoeff τ R j k
  sign : Fin τ.rank → Root τ → ℤ
  sign_eq : ∀ (i : Fin τ.rank) (α : Root τ), sign i α = 1 ∨ sign i α = -1
  conj : ∀ (R : Type) [CommRing R] (i : Fin τ.rank) (α : Root τ) (k : ℕ),
    (weylElt τ R i 1 : Module.End R (RootModule τ R)) * D R α k =
      ((sign i α ^ k : ℤ) : R) • (D R (simple τ i • α) k *
        (weylElt τ R i 1 : Module.End R (RootModule τ R)))

end CFSG.LieType.Chevalley

end

namespace CFSG.LieType.Chevalley.E6A5Cube
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open scoped Pointwise
variable {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.E6.list_prod_weylElt_rootVec_E6
    (ω : List (Fin Tag.E6.rank)) {β : Fin Tag.E6.rank → ℤ}
    (hβ : IsRoot Tag.E6 β) : ∃ ε : K, ε ≠ 0 ∧
      (((ω.map fun i => weylElt Tag.E6 K i 1).prod : ModGL Tag.E6 K) :
        Module.End K (RootModule Tag.E6 K)) (rootVec Tag.E6 K β) =
      ε • rootVec Tag.E6 K ((coxeterSystem Tag.E6).wordProd ω • β) := by
  induction ω with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons i ω ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨ε * ((-1) ^ stringDown Tag.E6 i ((coxeterSystem Tag.E6).wordProd ω • β) *
      (((1 : Kˣ) ^ (-∑ j, Tag.E6.cartan i j * ((coxeterSystem Tag.E6).wordProd ω • β) j) : Kˣ) :
        K)), mul_ne_zero hε (by simp), ?_⟩
    have e : (coxeterSystem Tag.E6).wordProd (i :: ω) • β =
        reflect Tag.E6 i ((coxeterSystem Tag.E6).wordProd ω • β) := by
      rw [CoxeterSystem.wordProd_cons, mul_smul]
      exact simple_smul i _
    rw [e, List.map_cons, List.prod_cons, Units.val_mul, mul_apply_eq_comp, h, map_smul,
      weylElt_rootVec i 1 (IsRoot.smul hβ _), smul_smul]

end CFSG.LieType.Chevalley.E6A5Cube

namespace CFSG.RankThree.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem _root_.CFSG.RankThree.Chevalley.SteinbergBN.list_prod_weylElt_rootVec_unit {τ : Tag} {K : Type} [Field K] (ω : List (Fin τ.rank))
    {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) : ∃ ε : K, ε ≠ 0 ∧
      (((ω.map fun i => weylElt τ K i 1).prod : ModGL τ K) :
        Module.End K (RootModule τ K)) (rootVec τ K β) =
      ε • rootVec τ K ((coxeterSystem τ).wordProd ω • β) := by
  induction ω with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons i ω ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨ε * ((-1) ^ stringDown τ i ((coxeterSystem τ).wordProd ω • β) *
      (((1 : Kˣ) ^ (-∑ j, τ.cartan i j * ((coxeterSystem τ).wordProd ω • β) j) : Kˣ) :
        K)), mul_ne_zero hε (by simp), ?_⟩
    have e : (coxeterSystem τ).wordProd (i :: ω) • β =
        reflect τ i ((coxeterSystem τ).wordProd ω • β) := by
      rw [CoxeterSystem.wordProd_cons, mul_smul]
      exact simple_smul i _
    rw [e, List.map_cons, List.prod_cons, Units.val_mul, mul_apply_eq_comp, h, map_smul,
      weylElt_rootVec i 1 (IsRoot.smul hβ _), smul_smul]

end CFSG.RankThree.Chevalley
