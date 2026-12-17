module

public import CFSG.ClassicalInvolution.Q3.Sec13StarCount
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.F94

open CFSG.ClassicalInvolution.Generic CFSG.ClassicalInvolution.Q3

variable {G : Type} [Group G] [Finite G]

section Q8

variable {L : Subgroup G} {s : G}

end Q8

theorem core_false {L L' : Subgroup G} {s z e : G}
    (hs : IsUniqueInvolution L s) (hs' : IsUniqueInvolution L' s)
    (h8 : Nat.card L = 8) (h8' : Nat.card L' = 8)
    (hnab : ∃ x ∈ L, ∃ y ∈ L, x * y ≠ y * x) (hnab' : ∃ x ∈ L', ∃ y ∈ L', x * y ≠ y * x)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L', x * y = y * x) (hinf : ∀ w ∈ L, w ∈ L' → w = 1 ∨ w = s)
    (hz2 : z * z = 1) (he2 : e * e = 1) (hze : z * e = e * z)
    (hzP : (conjSub z L = L ∧ conjSub z L' = L') ∨ (conjSub z L = L' ∧ conjSub z L' = L))
    (heP : (conjSub e L = L ∧ conjSub e L' = L') ∨ (conjSub e L = L' ∧ conjSub e L' = L))
    (hV : ∀ d ∈ L ⊔ L', d * z = z * d → d * e = e * d)
    (F3 : ∀ d ∈ L ⊔ L', d * (e * z) = (e * z) * d → d * z = z * d)
    (F1 : ∀ x ∈ L, orderOf x = 4 → x * e ≠ e * x)
    (F2 : ∀ x ∈ L, orderOf x = 4 → x * z ≠ z * x)
    (F2' : ∀ x ∈ L', orderOf x = 4 → x * z ≠ z * x) : False := by
  have hdec : ∀ a ∈ L, ∀ a' ∈ L, ∀ b ∈ L', ∀ b' ∈ L', a * b = a' * b' →
      a' = a ∨ a' = a * s := by
    intro a ha a' ha' b hb b' hb' h
    have h1 : a⁻¹ * a' = b * b'⁻¹ := by
      calc a⁻¹ * a' = a⁻¹ * (a' * b') * b'⁻¹ := by group
        _ = a⁻¹ * (a * b) * b'⁻¹ := by rw [h]
        _ = b * b'⁻¹ := by group
    have hL1 : a⁻¹ * a' ∈ L := L.mul_mem (L.inv_mem ha) ha'
    have hL2 : a⁻¹ * a' ∈ L' := h1 ▸ L'.mul_mem hb (L'.inv_mem hb')
    rcases hinf _ hL1 hL2 with h3 | h3
    · left
      calc a' = a * (a⁻¹ * a') := by group
        _ = a := by rw [h3, mul_one]
    · right
      calc a' = a * (a⁻¹ * a') := by group
        _ = a * s := by rw [h3]
  have hcz : ∀ y : G, ∀ M N : Subgroup G, conjSub y M = N → ∀ m ∈ M, y * m * y⁻¹ ∈ N :=
    fun y M N h m hm => h ▸ conj_mem_conjSub hm
  have hes : e * s * e⁻¹ = s := by
    rcases heP with ⟨h, -⟩ | ⟨h, -⟩
    · exact (hs.conj e).eq (by rw [h]; exact hs)
    · exact (hs.conj e).eq (by rw [h]; exact hs')
  have hw2 : e * z * (e * z) = 1 := by
    calc e * z * (e * z) = e * (z * e) * z := by group
      _ = e * e * (z * z) := by rw [hze]; group
      _ = 1 := by rw [he2, hz2, mul_one]
  rcases hzP with ⟨hzL, hzL'⟩ | ⟨hzL, hzL'⟩
  ·
    rcases heP with ⟨heL, heL'⟩ | ⟨heL, heL'⟩
    ·
      obtain ⟨x₁, hx₁, hx₁4, hzx₁⟩ := Sec13.L94.exists_fixed hs h8 hnab (hcz z L L hzL) hz2
      have hzx₁' : z * x₁ * z⁻¹ = x₁ * s :=
        hzx₁.resolve_left fun h => F2 x₁ hx₁ hx₁4 (Sec13.L94.comm_of_conj_eq h)
      obtain ⟨x₂, hx₂, hx₂4, hzx₂⟩ := Sec13.L94.exists_fixed hs' h8' hnab' (hcz z L' L' hzL') hz2
      have hzx₂' : z * x₂ * z⁻¹ = x₂ * s :=
        hzx₂.resolve_left fun h => F2' x₂ hx₂ hx₂4 (Sec13.L94.comm_of_conj_eq h)
      have hdz : x₁ * x₂ * z = z * (x₁ * x₂) := by
        apply Sec13.L94.comm_of_conj_eq
        calc z * (x₁ * x₂) * z⁻¹ = (z * x₁ * z⁻¹) * (z * x₂ * z⁻¹) := by group
          _ = x₁ * (s * x₂) * s := by rw [hzx₁', hzx₂']; group
          _ = x₁ * (x₂ * s) * s := by rw [Sec13.comm_uniqueInvolution hs' hx₂]
          _ = x₁ * x₂ * (s * s) := by group
          _ = x₁ * x₂ := by rw [hs.sq, mul_one]
      have hde : x₁ * x₂ * e = e * (x₁ * x₂) :=
        hV _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hx₁) (Subgroup.mem_sup_right hx₂)) hdz
      have hex : e * x₁ * e⁻¹ = x₁ ∨ e * x₁ * e⁻¹ = x₁ * s := by
        refine hdec x₁ hx₁ _ (hcz e L L heL x₁ hx₁) x₂ hx₂ _ (hcz e L' L' heL' x₂ hx₂) ?_
        calc x₁ * x₂ = e * (x₁ * x₂) * e⁻¹ := (conj_eq_of_comm' hde).symm
          _ = e * x₁ * e⁻¹ * (e * x₂ * e⁻¹) := by group
      rcases hex with h | h
      · exact F1 x₁ hx₁ hx₁4 (Sec13.L94.comm_of_conj_eq h)
      · refine F2 x₁ hx₁ hx₁4 (F3 x₁ (Subgroup.mem_sup_left hx₁) (Sec13.L94.comm_of_conj_eq ?_))
        calc e * z * x₁ * (e * z)⁻¹ = e * (z * x₁ * z⁻¹) * e⁻¹ := by group
          _ = e * x₁ * e⁻¹ * (e * s * e⁻¹) := by rw [hzx₁']; group
          _ = x₁ := by rw [h, hes, mul_assoc, hs.sq, mul_one]
    ·
      have hwL : conjSub (e * z) L = L' := by rw [conjSub_mul, hzL, heL]
      have key : ∀ l ∈ L, z * l * z⁻¹ = l ∨ z * l * z⁻¹ = l * s := by
        intro l hl
        have hl' : e * z * l * (e * z)⁻¹ ∈ L' := hcz (e * z) L L' hwL l hl
        have hd : l * (e * z * l * (e * z)⁻¹) * (e * z) =
            (e * z) * (l * (e * z * l * (e * z)⁻¹)) := by
          apply Sec13.L94.comm_of_conj_eq
          calc e * z * (l * (e * z * l * (e * z)⁻¹)) * (e * z)⁻¹ =
              (e * z * l * (e * z)⁻¹) * ((e * z * (e * z)) * l * (e * z * (e * z))⁻¹) := by
                group
            _ = e * z * l * (e * z)⁻¹ * l := by rw [hw2, one_mul, inv_one, mul_one]
            _ = l * (e * z * l * (e * z)⁻¹) := (hcomm l hl _ hl').symm
        have hdz := F3 _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hl)
          (Subgroup.mem_sup_right hl')) hd
        refine hdec l hl _ (hcz z L L hzL l hl) _ hl' _ (hcz z L' L' hzL' _ hl') ?_
        calc l * (e * z * l * (e * z)⁻¹) = z * (l * (e * z * l * (e * z)⁻¹)) * z⁻¹ :=
              (conj_eq_of_comm' hdz).symm
          _ = z * l * z⁻¹ * (z * (e * z * l * (e * z)⁻¹) * z⁻¹) := by group
      obtain ⟨x, hx, hx4, hxz⟩ := Sec13.exists_comm_orderOf_four hs h8 hnab key
      exact F2 x hx hx4 hxz.symm
  ·
    have hdle : ∀ l ∈ L, l * (z * l * z⁻¹) * e = e * (l * (z * l * z⁻¹)) := by
      intro l hl
      have hl' : z * l * z⁻¹ ∈ L' := hcz z L L' hzL l hl
      have hdz : l * (z * l * z⁻¹) * z = z * (l * (z * l * z⁻¹)) := by
        apply Sec13.L94.comm_of_conj_eq
        calc z * (l * (z * l * z⁻¹)) * z⁻¹ = (z * l * z⁻¹) * ((z * z) * l * (z * z)⁻¹) := by
              group
          _ = z * l * z⁻¹ * l := by rw [hz2, one_mul, inv_one, mul_one]
          _ = l * (z * l * z⁻¹) := (hcomm l hl _ hl').symm
      exact hV _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hl')) hdz
    rcases heP with ⟨heL, heL'⟩ | ⟨heL, heL'⟩
    ·
      have key : ∀ l ∈ L, e * l * e⁻¹ = l ∨ e * l * e⁻¹ = l * s := by
        intro l hl
        have hl' : z * l * z⁻¹ ∈ L' := hcz z L L' hzL l hl
        refine hdec l hl _ (hcz e L L heL l hl) _ hl' _ (hcz e L' L' heL' _ hl') ?_
        calc l * (z * l * z⁻¹) = e * (l * (z * l * z⁻¹)) * e⁻¹ :=
              (conj_eq_of_comm' (hdle l hl)).symm
          _ = e * l * e⁻¹ * (e * (z * l * z⁻¹) * e⁻¹) := by group
      obtain ⟨x, hx, hx4, hxe⟩ := Sec13.exists_comm_orderOf_four hs h8 hnab key
      exact F1 x hx hx4 hxe.symm
    ·
      have hwL : conjSub (e * z) L = L := by rw [conjSub_mul, hzL, heL']
      have key : ∀ l ∈ L, e * z * l * (e * z)⁻¹ = l ∨ e * z * l * (e * z)⁻¹ = l * s := by
        intro l hl
        have hl' : z * l * z⁻¹ ∈ L' := hcz z L L' hzL l hl
        have hel : e * l * e⁻¹ ∈ L' := hcz e L L' heL l hl
        have hwl : e * z * l * (e * z)⁻¹ ∈ L := hcz (e * z) L L hwL l hl
        refine hdec l hl _ hwl _ hl' _ hel ?_
        calc l * (z * l * z⁻¹) = e * (l * (z * l * z⁻¹)) * e⁻¹ :=
              (conj_eq_of_comm' (hdle l hl)).symm
          _ = e * l * e⁻¹ * (e * z * l * (e * z)⁻¹) := by group
          _ = e * z * l * (e * z)⁻¹ * (e * l * e⁻¹) := (hcomm _ hwl _ hel).symm
      obtain ⟨x, hx, hx4, hxw⟩ := Sec13.exists_comm_orderOf_four hs h8 hnab key
      exact F2 x hx hx4 (F3 x (Subgroup.mem_sup_left hx) hxw.symm)

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.F94
