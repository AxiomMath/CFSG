module

public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7EGen
public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7LemL
public import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23R7LemLLift

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.L7

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected.AschTight
  CFSG.ClassicalInvolution.Q3 CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
  CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp
  CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinDisc CFSG.ClassicalInvolution.Uniform
  CFSG.ClassicalInvolution.Q3.Q3NL CFSG.ClassicalInvolution.Q3.TC.Thin
  CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.LemL

section Twin

variable {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y}
  {K' W : Subgroup Y} {u e g : Y} {Z V : Subgroup Y}

end Twin

section Pullback

variable {Y : Type} [Group Y] [Finite Y]

theorem comm_mem_oddCoreOf_of_comm {X : Subgroup Y} (w x : ↥X)
    (h : QuotientGroup.mk' (classicalInvolutionOddCore ↥X) w *
        QuotientGroup.mk' (classicalInvolutionOddCore ↥X) x =
      QuotientGroup.mk' (classicalInvolutionOddCore ↥X) x *
        QuotientGroup.mk' (classicalInvolutionOddCore ↥X) w) :
    (w : Y) * (x : Y) * (w : Y)⁻¹ * (x : Y)⁻¹ ∈ oddCoreOf X := by
  refine mem_oddCoreOf_iff.mpr ⟨(w * x * w⁻¹ * x⁻¹ : ↥X).2, ?_⟩
  have h1 : QuotientGroup.mk' (classicalInvolutionOddCore ↥X) (w * x * w⁻¹ * x⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h]
    group
  exact (QuotientGroup.eq_one_iff _).mp h1

theorem conj_mem_oddCoreOf_of_eq {X : Subgroup Y} (w a b : ↥X)
    (h : QuotientGroup.mk' (classicalInvolutionOddCore ↥X) w *
        QuotientGroup.mk' (classicalInvolutionOddCore ↥X) a *
        (QuotientGroup.mk' (classicalInvolutionOddCore ↥X) w)⁻¹ =
      QuotientGroup.mk' (classicalInvolutionOddCore ↥X) b) :
    ((w : Y) * (a : Y) * (w : Y)⁻¹)⁻¹ * (b : Y) ∈ oddCoreOf X := by
  refine mem_oddCoreOf_iff.mpr ⟨((w * a * w⁻¹)⁻¹ * b : ↥X).2, ?_⟩
  have h1 : QuotientGroup.mk' (classicalInvolutionOddCore ↥X) ((w * a * w⁻¹)⁻¹ * b) = 1 := by
    simp only [map_mul, map_inv, h, inv_mul_cancel]
  exact (QuotientGroup.eq_one_iff _).mp h1

theorem mk_mem_secImage {X Q : Subgroup Y} {x : Y} (hx : x ∈ Q) (hxX : x ∈ X) :
    QuotientGroup.mk' (classicalInvolutionOddCore ↥X) ⟨x, hxX⟩ ∈ secImage X Q :=
  Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hx)

theorem mk_comm_secImage {X Q : Subgroup Y} {c : Y} (hcX : c ∈ X) (hcQ : ∀ x ∈ Q, c * x = x * c) :
    ∀ x ∈ secImage X Q, QuotientGroup.mk' (classicalInvolutionOddCore ↥X) ⟨c, hcX⟩ * x =
      x * QuotientGroup.mk' (classicalInvolutionOddCore ↥X) ⟨c, hcX⟩ := by
  rintro _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (hcQ y (Subgroup.mem_subgroupOf.mp hy))

end Pullback

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.L7
