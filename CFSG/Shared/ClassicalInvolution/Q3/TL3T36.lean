module

public import CFSG.ClassicalInvolution.Q3.TL3T10
import CFSG.ClassicalInvolution.Q3.TL3T36
import CFSG.ClassicalInvolution.Q3.TL3T44

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf19
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Q3.TC.Thin
open CFSG.ClassicalInvolution.Q3.TC.Thin.Amalg
open CFSG.ClassicalInvolution.Q3.AE
open CFSG.ClassicalInvolution.Q3.AE.Wr
variable {G : Type} [Group G] {P : Set (Subgroup G)} {n : ℕ}

public theorem _root_.CFSG.ClassicalInvolution.Q3.TC.Thin.AEIdent.exists_pow_five_not_comm (I : AEIdent P n) (hn : 5 ≤ n) (hk : IsPGroup 2 I.φ.ker) :
    ∃ x : ↥(pSpan P), x ^ 5 = 1 ∧ ∃ w : ↥(pSpan P), x * w ≠ w * x := by
  obtain ⟨h1, h2, h3, h4⟩ := fin5_facts
  set c : Fin 5 ↪ Fin n := Fin.castLEEmb hn with hc
  set σ := extPerm c (finRotate 5) with hσ
  set τ := extPerm c (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 2) with hτ
  have hσA : σ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, hσ, sign_extPerm, h2]
  have hτA : τ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, hτ, sign_extPerm, h3]
  have hrange : ∀ {ρ : Equiv.Perm (Fin n)}, ρ ∈ alternatingGroup (Fin n) →
      ∃ x : ↥(pSpan P), I.φ x = mkQ n (ofPerm ρ) := by
    intro ρ hρ
    have : mkQ n (ofPerm ρ) ∈ I.φ.range := by
      rw [I.range_eq]
      exact mem_aeModel_ofPerm hρ
    exact this
  obtain ⟨x₀, hx₀⟩ := hrange hσA
  obtain ⟨w, hw⟩ := hrange hτA
  have hx5 : I.φ x₀ ^ 5 = 1 := by
    rw [hx₀, ← map_pow, ofPerm_pow, hσ, ← map_pow, h1, map_one, ofPerm_one, map_one]
  obtain ⟨x, hx, hx1⟩ := exists_lift_pow_five I.φ hk x₀ hx5
  refine ⟨x, hx1, w, fun hxw => h4 (extPerm_injective c ?_)⟩
  have e := congrArg (fun y => permQ n (I.φ y)) hxw
  simp only [map_mul, hx, hx₀, hw, permQ_mkQ] at e
  have hστ : σ * τ = τ * σ := e
  calc extPerm c (finRotate 5 * (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 2)) = σ * τ :=
        map_mul _ _ _
    _ = τ * σ := hστ
    _ = extPerm c ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 2) * finRotate 5) :=
        (map_mul _ _ _).symm

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThinPf19
