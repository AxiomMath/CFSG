module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
import CFSG.Mathlib.Algebra.Group.Basic

public section

namespace CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

open scoped commutatorElement Pointwise

@[expose] def HasInvolMod (H : Type) [Group H] (e : H) : Prop :=
  ∃ u : H, u ∉ CFSG.pCore 2 H ∧ u * u ∈ CFSG.pCore 2 H ∧ ⁅u, e⁆ ∈ CFSG.pCore 2 H

section Basic

variable {H : Type} [Group H]

theorem mem_pCore_two_iff (φ : H ≃* H) (g : H) :
    φ g ∈ CFSG.pCore 2 H ↔ g ∈ CFSG.pCore 2 H := by
  have h := Subgroup.characteristic_iff_map_eq.mp (CFSG.pCore_characteristic (p := 2) (G := H)) φ
  constructor
  · intro hg
    rw [← h] at hg
    obtain ⟨g', hg', hg'e⟩ := hg
    have : g' = g := φ.injective hg'e
    exact this ▸ hg'
  · intro hg
    rw [← h]
    exact ⟨g, hg, rfl⟩

theorem hasInvolMod_map (φ : H ≃* H) {e : H} (h : HasInvolMod H e) : HasInvolMod H (φ e) := by
  obtain ⟨u, hu, hu2, hc⟩ := h
  refine ⟨φ u, fun h' => hu ((mem_pCore_two_iff φ u).1 h'), ?_, ?_⟩
  · rw [← map_mul]; exact (mem_pCore_two_iff φ _).2 hu2
  · have : ⁅φ u, φ e⁆ = φ ⁅u, e⁆ := (map_commutatorElement φ.toMonoidHom u e).symm
    rw [this]; exact (mem_pCore_two_iff φ _).2 hc

theorem not_mem_pCore_two_of_pow_three {c : H} (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) :
    c ∉ CFSG.pCore 2 H := by
  intro hc
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := H)) ⟨c, hc⟩
  have h2 : orderOf c ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  have h3 : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime hc3 hc1
  rw [h3] at h2
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
  omega

theorem not_mem_pCore_two_of_inverts {x c : H} (hx2 : x * x = 1) (hxc : x * c * x = c⁻¹)
    (hc3 : c ^ 3 = 1) (hc1 : c ≠ 1) : x ∉ CFSG.pCore 2 H := by
  intro hx
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hn := (CFSG.pCore_normal (p := 2) (G := H)).conj_mem x hx c⁻¹
  have h1 : c * x * c⁻¹ * x⁻¹ ∈ CFSG.pCore 2 H :=
    (CFSG.pCore 2 H).mul_mem ((CFSG.pCore_normal (p := 2) (G := H)).conj_mem x hx c) ((CFSG.pCore 2 H).inv_mem hx)
  have h2 : c * x * c⁻¹ * x⁻¹ = c * c := by
    rw [hxi]
    have : x * c⁻¹ * x = c := by
      have := congrArg (·⁻¹) hxc
      simpa [mul_inv_rev, hxi, mul_assoc] using this
    calc c * x * c⁻¹ * x = c * (x * c⁻¹ * x) := by group
      _ = c * c := by rw [this]
  have hcc : c * c ∈ CFSG.pCore 2 H := h2 ▸ h1
  have hc : c ∈ CFSG.pCore 2 H := by
    have : c = (c * c) * (c * c) := by
      calc c = c ^ 4 * (c ^ 3)⁻¹ := by group
        _ = (c * c) * (c * c) := by
          rw [hc3, inv_one, mul_one]
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this]
    exact (CFSG.pCore 2 H).mul_mem hcc hcc
  exact not_mem_pCore_two_of_pow_three hc3 hc1 hc

end Basic

section Pair

variable {H : Type} [Group H]

end Pair

end CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData
