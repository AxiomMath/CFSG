module

public import CFSG.CGT.T75P.IdentGen
public import CFSG.CGT.T75P.PermCent
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_3
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_2

public section

namespace CFSG.CGT.T75P

open Equiv Equiv.Perm

section AutCenter

variable {Y : Type*} [Group Y]

end AutCenter

section Nine

variable {Y : Type*} [Group Y]

theorem mulAut_eq_one_of_fixes_nine (hY : commutator Y = ⊤)
    (θ : Y ⧸ Subgroup.center Y ≃* alternatingGroup (Fin 9)) (α : MulAut Y) (T' H' : Subgroup Y)
    (hTH : T' ≤ H') (hcard : Nat.card T' = 8) (hab : ∀ a ∈ T', ∀ b ∈ T', a * b = b * a)
    (hTZ : T' ⊓ Subgroup.center Y = ⊥)
    (htrans : ∀ a ∈ T', a ≠ 1 → ∀ b ∈ T', b ≠ 1 → ∃ h ∈ H', h * a * h⁻¹ = b)
    (hfix : ∀ h ∈ H', α h = h) : α = 1 := by
  classical
  let q : Y →* alternatingGroup (Fin 9) :=
    θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center Y))
  let r : Y →* Perm (Fin 9) := (alternatingGroup (Fin 9)).subtype.comp q
  have hqker : ∀ y : Y, q y = 1 → y ∈ Subgroup.center Y := by
    intro y hy
    have h1 : θ (QuotientGroup.mk y) = 1 := hy
    have h2 : (QuotientGroup.mk y : Y ⧸ Subgroup.center Y) = 1 :=
      θ.injective (h1.trans (map_one θ).symm)
    exact (QuotientGroup.eq_one_iff y).1 h2
  have hrker : ∀ y : Y, r y = 1 → y ∈ Subgroup.center Y := fun y hy => hqker y (Subtype.ext hy)
  let ψ : Y ⧸ Subgroup.center Y ≃* Y ⧸ Subgroup.center Y :=
    QuotientGroup.congr (Subgroup.center Y) (Subgroup.center Y) α (map_center_mulAut α)
  let σ : MulAut (alternatingGroup (Fin 9)) := (θ.symm.trans ψ).trans θ
  have hσ : ∀ y : Y, σ (q y) = θ (QuotientGroup.mk (α y)) := by
    intro y
    show θ (ψ (θ.symm (θ (QuotientGroup.mk y)))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  obtain ⟨π, hπσ⟩ := (CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj 9
    (by norm_num) (by norm_num)).2 σ
  have hπfix : ∀ y : Y, α y = y → π * r y = r y * π := by
    intro y hy
    have h1 : σ (q y) = q y := by rw [hσ, hy]; rfl
    have h2 : (MulAut.conjNormal π : MulAut (alternatingGroup (Fin 9))) (q y) = q y := by
      rw [hπσ]; exact h1
    have h3 := congrArg Subtype.val h2
    rw [MulAut.conjNormal_apply] at h3
    exact mul_inv_eq_iff_eq_mul.1 h3
  have hTr : T'.map r ≤ H'.map r := Subgroup.map_mono hTH
  have hπ1 : π = 1 := by
    refine perm_centralizer_trivial (H'.map r) (T'.map r) hTr ?_ ?_ ?_ ?_
    · rw [Walter.Suzuki.card_map_of_inf_ker_eq_bot r T' (by
        rw [eq_bot_iff]
        intro y hy
        have h1 : y ∈ T' ⊓ Subgroup.center Y := ⟨hy.1, hrker y hy.2⟩
        rw [hTZ] at h1
        exact h1)]
      exact hcard
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, hab a ha b hb]
    · rintro _ ⟨a, ha, rfl⟩ ha1 _ ⟨b, hb, rfl⟩ hb1
      have ha1' : a ≠ 1 := fun h => ha1 (by rw [h, map_one])
      have hb1' : b ≠ 1 := fun h => hb1 (by rw [h, map_one])
      obtain ⟨h, hh, hhab⟩ := htrans a ha ha1' b hb hb1'
      exact ⟨r h, ⟨h, hh, rfl⟩, by rw [← map_mul, ← map_inv, ← map_mul, hhab]⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hπfix y (hfix y hy)
  have hσ1 : ∀ a : alternatingGroup (Fin 9), σ a = a := by
    intro a
    have : (MulAut.conjNormal π : MulAut (alternatingGroup (Fin 9))) a = a := by
      rw [hπ1, map_one]
      rfl
    rw [← hπσ]
    exact this
  apply AGLEmbedding.KFactProofs.CoverThree.SL3FourGen.eq_one_of_central_deviation hY
  intro x
  have h1 : θ (QuotientGroup.mk (α x)) = θ (QuotientGroup.mk x) := by
    rw [← hσ]
    exact hσ1 (q x)
  have h2 := θ.injective h1
  exact QuotientGroup.eq.1 h2.symm

end Nine

end CFSG.CGT.T75P
