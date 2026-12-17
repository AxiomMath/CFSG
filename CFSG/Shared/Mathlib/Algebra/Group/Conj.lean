module

public import Mathlib.Algebra.Group.Conj

namespace CFSG.Wreathed.BrauerWong
universe u
variable {G : Type u} [Group G]

public theorem inv_conj_pow (s w : G) (k : ℕ) : (s⁻¹ * w * s) ^ k = s⁻¹ * w ^ k * s := by
  have h := conj_pow (a := s⁻¹) (b := w) (i := k)
  rwa [inv_inv] at h

end CFSG.Wreathed.BrauerWong

namespace CFSG

public theorem conj_inv_zpow {Γ : Type*} [Group Γ] (κ X : Γ) (n : ℤ) :
    (κ⁻¹ * X * κ) ^ n = κ⁻¹ * X ^ n * κ := by
  simpa using conj_zpow (a := κ⁻¹) (b := X) (i := n)

end CFSG

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.Pf52Aut
variable {Y : Type} [Group Y]

public theorem conj_zpow_fix {m x : Y} (hfix : m * x * m⁻¹ = x) (i : ℤ) :
    m * x ^ i * m⁻¹ = x ^ i := by
  rw [← conj_zpow, hfix]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3.Pf52Aut

namespace CFSG
variable {Γ : Type*} [Group Γ] {s : Γ} {c : Γ} {k : ℤ}

public theorem szb_conj_zpow (hs : s * c * s⁻¹ = c ^ k) (j : ℤ) : s * c ^ j * s⁻¹ = c ^ (k * j) := by
  rw [← conj_zpow, hs, ← zpow_mul]

end CFSG

namespace CFSG
variable {G : Type*} [Group G] {c : G} {t : G}

public theorem conj_zpow_inv_eq (h : t * c * t⁻¹ = c⁻¹) (k : ℤ) :
    t * c ^ k * t⁻¹ = (c ^ k)⁻¹ := by
  rw [← conj_zpow, h, inv_zpow]

end CFSG

namespace CFSG.Monster.GMS
variable {G : Type*} [Group G]

public theorem isConj_conj_self (c x : G) : IsConj x (c * x * c⁻¹) := isConj_iff.mpr ⟨c, rfl⟩

end CFSG.Monster.GMS
