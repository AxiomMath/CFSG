module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8Statements
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Sylow
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

@[expose] def Asc82Sec8B : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (t : G) (L S : Subgroup G) (z g : G) (B : Subgroup G),
    Sec8Base G t L S z g B → z ∈ B ∧ ∀ b ∈ B, b ≠ 1 → b ∈ conjClassIn L z

theorem asc82Lemma86_of (h68 : Asc82Lemma68) (h85 : Asc82Lemma85) (hB : Asc82Sec8B) :
    Asc82Lemma86 := by
  intro G _ _ t L S z g B hctx
  have hS : Sec3SettingLB G t L := hctx.toSec3SettingLB
  have hzB : z ∈ B := (hB G t L S z g B hctx.toSec8Base).1
  have hz2 : orderOf z = 2 := hctx.pocket.1
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz2
    omega
  have hne : g⁻¹ * t * g ≠ t := by
    intro h
    have htz : t * z = t := by rw [← hctx.tz, h]
    exact hz1 (mul_left_cancel (a := t) (by rw [htz, mul_one]))
  have hmem : g⁻¹ * t * g ∈ cosetSet t B := by
    rw [hctx.tz]
    exact ⟨z, hzB, rfl⟩
  have h85c : S ⊓ L = S ⊓ CFSG.conjugate L g := h85 G t L S z g B hctx
  have hBg : B ≤ CFSG.conjugate L g := fun x hx => by
    have hx' : x ∈ S ⊓ L := ⟨(hctx.B_le hx).2, (hctx.B_le hx).1⟩
    rw [h85c] at hx'
    exact hx'.2
  have h68res := h68 G t L hS hctx.omega6m B hctx.B_e16 (fun x hx => (hctx.B_le hx).1)
    g hne hmem hBg
  have hsyl : IsSylow2Of (zpowers t) (centralizer (L : Set G)) := h68res.1
  have htS : t ∈ S := sec4_t_mem_S hctx.sylow hS.involution
  refine IsSylow2Of.eq_of_le hsyl inf_le_right ?_ ?_
  · exact hctx.sylow.2.1.to_le inf_le_left
  · rw [zpowers_le]
    exact ⟨htS, hsyl.1 (Subgroup.mem_zpowers t)⟩

theorem asc82Lemma8B_of (h68 : Asc82Lemma68) (h84 : Asc82Lemma84Z) (h85 : Asc82Lemma85)
    (hB : Asc82Sec8B) : Asc82Lemma8B := by
  intro G _ _ t L S z g B hctx
  have hS : Sec3SettingLB G t L := hctx.toSec3SettingLB
  have hzB : z ∈ B := (hB G t L S z g B hctx.toSec8Base).1
  have hB1 : ∀ b ∈ B, b ≠ 1 → b ∈ conjClassIn L z :=
    (hB G t L S z g B hctx.toSec8Base).2
  have hz2 : orderOf z = 2 := hctx.pocket.1
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz2
    omega
  have hne : g⁻¹ * t * g ≠ t := by
    intro h
    have htz : t * z = t := by rw [← hctx.tz, h]
    exact hz1 (mul_left_cancel (a := t) (by rw [htz, mul_one]))
  have hmem : g⁻¹ * t * g ∈ cosetSet t B := by
    rw [hctx.tz]
    exact ⟨z, hzB, rfl⟩
  have h85c : S ⊓ L = S ⊓ CFSG.conjugate L g := h85 G t L S z g B hctx
  have hBg : B ≤ CFSG.conjugate L g := fun x hx => by
    have hx' : x ∈ S ⊓ L := ⟨(hctx.B_le hx).2, (hctx.B_le hx).1⟩
    rw [h85c] at hx'
    exact hx'.2
  have h68res := h68 G t L hS hctx.omega6m B hctx.B_e16 (fun x hx => (hctx.B_le hx).1)
    g hne hmem hBg
  have ht2 : t * t = 1 := by rw [← pow_two, ← hS.involution, pow_orderOf_eq_one]
  have hcommB : ∀ b ∈ B, b * t = t * b := fun b hb =>
    Subgroup.mem_centralizer_singleton_iff.mp (hS.component.le (hctx.B_le hb).1)
  refine ⟨?_, ?_⟩
  · simpa only [Nsub8, Asub8] using h68res.2
  · ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ?_⟩
      · by_cases hb1 : b = 1
        · simpa [hb1] using IsConj.refl t
        · obtain ⟨l, hlL, hlb⟩ := hB1 b hb hb1
          have hlt : l * t = t * l :=
            Subgroup.mem_centralizer_singleton_iff.mp (hS.component.le hlL)
          have htz : IsConj t (t * z) := isConj_iff.mpr ⟨g⁻¹, by simpa using hctx.tz⟩
          have hstep : l * (t * z) * l⁻¹ = t * (l * z * l⁻¹) := by
            have h1 : l * (t * z) * l⁻¹ = (l * t) * z * l⁻¹ := by group
            rw [h1, hlt]
            group
          have hstep' : IsConj (t * z) (t * b) := by
            rw [hlb]
            exact isConj_iff.mpr ⟨l, hstep⟩
          exact IsConj.trans htz hstep'
      · rw [Asub8]
        exact Subgroup.mul_mem_sup (Subgroup.mem_zpowers t) hb
    · rintro ⟨hxconj, hxA⟩
      have hxA' : x ∈ (zpowers t ⊔ B : Subgroup G) := hxA
      rcases sec68_mem_sup ht2 hcommB hxA' with hxB | ⟨b, hb, hxb⟩
      · exfalso
        have hxt : IsConj x t := IsConj.symm hxconj
        obtain ⟨c, hc⟩ := hxconj
        have hx2 : orderOf x = 2 := by
          have h := (SemiconjBy.orderOf_eq (c : G) hc).symm
          rwa [hS.involution] at h
        have hx1 : x ≠ 1 := by
          intro h
          rw [h, orderOf_one] at hx2
          omega
        obtain ⟨l, hlL, hlx⟩ := hB1 x hxB hx1
        have hzx : IsConj z x := isConj_iff.mpr ⟨l, by rw [hlx]⟩
        have hzt : IsConj z t := IsConj.trans hzx hxt
        have htmem : t ∈ conjClassIn L z := by
          have htinf : t ∈ {y : G | IsConj z y} ∩ (centralizer ({t} : Set G) : Set G) :=
            ⟨hzt, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
          rwa [h84 G t L S z g B hctx] at htinf
        obtain ⟨l', hl'L, hl't⟩ := htmem
        have hl't_comm : l' * t = t * l' :=
          Subgroup.mem_centralizer_singleton_iff.mp (hS.component.le hl'L)
        have hzt_eq : z = t := by
          have hz_eq : z = l'⁻¹ * t * l' := by rw [hl't]; group
          rw [hz_eq]
          calc l'⁻¹ * t * l' = l'⁻¹ * (t * l') := by group
            _ = l'⁻¹ * (l' * t) := by rw [← hl't_comm]
            _ = t := by group
        have hg1 : g⁻¹ * t * g = 1 := by rw [hctx.tz, hzt_eq, ht2]
        have ht1 : t = 1 := by
          have h : g⁻¹ * t = g⁻¹ := by
            calc g⁻¹ * t = g⁻¹ * t * g * g⁻¹ := by group
              _ = 1 * g⁻¹ := by rw [hg1]
              _ = g⁻¹ := by rw [one_mul]
          exact mul_left_cancel (a := g⁻¹) (by simpa using h)
        have h2 : orderOf t = 2 := hS.involution
        have h1 : orderOf t = 1 := by rw [ht1, orderOf_one]
        omega
      · exact ⟨b, hb, hxb⟩

end CFSG.OddStandard.SmallF3.Omega
