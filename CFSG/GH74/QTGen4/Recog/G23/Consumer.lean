module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import Certificates.Data.G23RecogNativeInputs
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.GH74.QTGen4.Recog.G23

variable {G : Type} [Group G]

theorem inv_of_decomp {H K Q B : Subgroup G}
    (hKH : K ≤ H) (hQK : Q ≤ K) (hHK : H ≤ Subgroup.normalizer (K : Set G))
    (hQn : H ≤ Subgroup.normalizer (Q : Set G)) (hBH : B ≤ H) (hHKB : H ≤ K ⊔ B)
    (hKQ : ∀ a ∈ K, ∀ b ∈ K, a⁻¹ * b⁻¹ * a * b ∈ Q)
    (hwinv : ∀ w ∈ B, w ∉ Q → ∀ x ∈ K, w * x * w⁻¹ * x ∈ Q) :
    ∀ w ∈ H, w ∉ K → ∀ x ∈ K, w * x * w⁻¹ * x ∈ Q := by
  intro w hwH hwK x hx
  obtain ⟨k, hk, w', hw', rfl⟩ :=
    Quasithin.SBd8.mem_sup_of_le_normalizer (hBH.trans hHK) (hHKB hwH)
  have hkH : k ∈ H := hKH hk
  have hw'Q : w' ∉ Q := fun hq => hwK (K.mul_mem hk (hQK hq))
  have hy := hwinv w' hw' hw'Q x hx
  have hyk := (Subgroup.mem_normalizer_iff.mp (hQn hkH) _).mp hy
  have hc := hKQ k⁻¹ (K.inv_mem hk) x hx
  rw [inv_inv] at hc
  have e : k * w' * x * (k * w')⁻¹ * x =
      (k * (w' * x * w'⁻¹ * x) * k⁻¹) * (k * x⁻¹ * k⁻¹ * x) := by group
  rw [e]
  exact Q.mul_mem hyk hc

end CFSG.GH74.QTGen4.Recog.G23
