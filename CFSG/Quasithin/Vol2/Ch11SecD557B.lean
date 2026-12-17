module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj
public import CFSG.Quasithin.Background.G25Eight
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.H13.Statements

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecD

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13
open CFSG.Quasithin.SL3Model
open scoped MatrixGroups commutatorElement

variable {G : Type} [Group G]

omit [Group G] in
theorem eq_one_of_forall_smul_eq {F : Type*} [Field F] (A : SL(3, F))
    (h : ∀ v : Fin 3 → F, A • v = v) : A = 1 := by
  ext i j
  have h1 := congrFun (h (Pi.single j 1)) i
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_single_one]
    at h1
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  simpa [Pi.single_apply, eq_comm] using h1

theorem eq_zero_of_isSumOfSL3ModulesVia {F : Type*} [Field F] {r : ℕ} {M Sx N : Subgroup G}
    {θ : ↥M →* SL(3, F)} {φ : ↥Sx →* Multiplicative (Fin r → Fin 3 → F)}
    (hφ : IsSumOfSL3ModulesVia r M Sx N θ φ) (a : ↥M)
    (haS : ∀ x ∈ Sx, (a : G) * x * (a : G)⁻¹ ∈ Sx)
    (htriv : ∀ x ∈ Sx, (a : G) * x * (a : G)⁻¹ * x⁻¹ ∈ N) (hθ : θ a ≠ 1) : r = 0 := by
  obtain ⟨hs, hk, he⟩ := hφ
  by_contra hr
  apply hθ
  apply eq_one_of_forall_smul_eq
  intro v
  set l₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  obtain ⟨x, hx⟩ := hs (Multiplicative.ofAdd (Pi.single l₀ v))
  let y : ↥Sx := ⟨(a : G) * x * (a : G)⁻¹, haS x x.2⟩
  have h1 := he a x y rfl
  have h2 : φ y = φ x := by
    have hyx := (hk (y * x⁻¹)).mpr (by simpa [y] using htriv x x.2)
    rw [map_mul, map_inv, mul_inv_eq_one] at hyx
    exact hyx
  rw [h2, hx] at h1
  have h3 := congrArg (fun w : Multiplicative (Fin r → Fin 3 → F) => Multiplicative.toAdd w l₀) h1
  simpa using h3.symm

end CFSG.Quasithin.Vol2.Ch11.SecD
