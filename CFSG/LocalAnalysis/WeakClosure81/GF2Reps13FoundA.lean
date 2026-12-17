module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Basic
public import CFSG.Quasithin.Background.D2Basic
import CFSG.Shared.Quasithin.Background.D2Basic

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.LocalAnalysis.UniquenessCase.PartTwo CFSG.Quasithin CFSG.Open Subgroup
open scoped commutatorElement

variable {W : Type} [CommGroup W] [Finite W]

private abbrev w16g_phiHom (b : MulAut W) : W →* W :=
  MonoidHom.mk' (fun w => b w * w⁻¹) (by
    intro x y
    simp only [map_mul, mul_inv_rev]
    ac_rfl)

omit [Finite W] in
private theorem w16g_phiHom_apply (b : MulAut W) (w : W) : w16g_phiHom b w = b w * w⁻¹ :=
  rfl

omit [Finite W] in
private theorem w16g_phi_gen (A B : Subgroup (MulAut W))
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    {b : MulAut W} (hb : b ∈ B) {a : MulAut W} (ha : a ∈ A)
    {U : Subgroup W} {u : W} (hu : u ∈ U) :
    w16g_phiHom b (a u * u⁻¹) ∈ commSub (commSub U B) A := by
  have hbu : w16g_phiHom b u ∈ commSub U B :=
    Subgroup.subset_closure ⟨b, hb, u, hu, (w16g_phiHom_apply b u).symm⟩
  have heq : w16g_phiHom b (a u * u⁻¹) = w16g_phiHom a (w16g_phiHom b u) := by
    have hab : a (b u) = b (a u) := by
      simpa [MulAut.mul_apply] using congrArg (fun f : MulAut W => f u) (hcomm a ha b hb)
    simp only [w16g_phiHom_apply, map_mul, map_inv, mul_inv_rev, inv_inv]
    rw [hab]
    simp only [mul_assoc]
    rw [mul_left_comm ((a u)⁻¹) u ((b u)⁻¹), mul_comm ((a u)⁻¹) ((b u)⁻¹),
      mul_left_comm ((b u)⁻¹) u ((a u)⁻¹)]
  rw [heq]
  exact Subgroup.subset_closure
    ⟨a, ha, w16g_phiHom b u, hbu, (w16g_phiHom_apply a (w16g_phiHom b u)).symm⟩

omit [Finite W] in
private theorem w16g_commSub_le (A B : Subgroup (MulAut W)) (hAB : ⁅A, B⁆ = ⊥) (U : Subgroup W) :
    commSub (commSub U A) B ≤ commSub (commSub U B) A := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    exact (Subgroup.mem_centralizer_iff.mp
      ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hAB) ha) b hb).symm
  rw [commSub, Subgroup.closure_le]
  rintro _ ⟨b, hb, c, hc, rfl⟩
  rw [commSub] at hc
  exact Subgroup.closure_induction
    (p := fun c _ => w16g_phiHom b c ∈ commSub (commSub U B) A)
    (fun x hx => by
      obtain ⟨a, ha, u, hu, hxu⟩ := hx
      rw [← hxu]
      exact w16g_phi_gen A B hcomm hb ha hu)
    (by simp [w16g_phiHom])
    (fun x y _ _ ihx ihy => by
      rw [map_mul]
      exact (commSub (commSub U B) A).mul_mem ihx ihy)
    (fun x _ ihx => by
      rw [map_inv]
      exact (commSub (commSub U B) A).inv_mem ihx)
    hc

omit [Finite W] in
theorem s13_commSub_comm (A B : Subgroup (MulAut W)) (hAB : ⁅A, B⁆ = ⊥) (U : Subgroup W) :
    commSub (commSub U A) B = commSub (commSub U B) A :=
  le_antisymm (w16g_commSub_le A B hAB U)
    (w16g_commSub_le B A (by rw [Subgroup.commutator_comm]; exact hAB) U)

omit [Finite W] in
theorem s13_perfect_chain (R : Subgroup (MulAut W)) (hR : ⁅R, R⁆ = R) (Y₀ Y₁ Y : Subgroup W)
    (h1 : commSub Y₁ R ≤ Y₀) (h2 : commSub Y R ≤ Y₁) : commSub Y R ≤ Y₀ := by
  rw [commSub, Subgroup.closure_le]
  rintro _ ⟨r, hr, y, hy, rfl⟩
  exact w16g_mem_perfect_chain R hR Y₀ Y₁ Y h1 h2 hr hy

end CFSG.LocalAnalysis.WeakClosure81
