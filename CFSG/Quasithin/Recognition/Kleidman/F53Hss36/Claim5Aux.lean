module

public import CFSG.Quasithin.Recognition.Kleidman.F53Hss36.Claim1
public import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin.Kleidman.F53Hss36

open CFSG.Open
open scoped commutatorElement

variable {G : Type} [Group G]

theorem relIndex_le_two_of_forall {H J : Subgroup G}
    (h : ∀ a ∈ J, ∀ b ∈ J, a ∉ H → b ∉ H → a * b⁻¹ ∈ H) : H.relIndex J ≤ 2 := by
  by_cases hJ : J ≤ H
  · rw [Subgroup.relIndex_eq_one.mpr hJ]; norm_num
  · rw [not_le_iff_exists_mem_notMem] at hJ
    obtain ⟨a, haJ, haH⟩ := hJ
    have : (H.subgroupOf J).index = 2 := by
      rw [Subgroup.index_eq_two_iff']
      refine ⟨⟨a, haJ⟩, fun b => ?_⟩
      by_cases hb : (b : G) ∈ H
      · have : a * (b : G) ∉ H := fun hab => haH (by simpa using H.mul_mem hab (H.inv_mem hb))
        simp [Subgroup.mem_subgroupOf, hb, this]
      · have hb' : (b : G)⁻¹ ∉ H := fun hh => hb (by simpa using H.inv_mem hh)
        have := h a haJ (b : G)⁻¹ (J.inv_mem b.2) haH hb'
        simp only [inv_inv] at this
        simp [Subgroup.mem_subgroupOf, hb, this]
    exact this.le

theorem commutator_mul_of_abelian {E : Subgroup G} (hE : IsElemAbelian 2 E) {x v w : G}
    (hx : x ∈ Subgroup.normalizer (E : Set G)) (hv : v ∈ E) (hw : w ∈ E) :
    ⁅v * w, x⁆ = ⁅w, x⁆ * ⁅v, x⁆ := by
  have h1 : ⁅v * w, x⁆ = v * ⁅w, x⁆ * v⁻¹ * ⁅v, x⁆ := by
    simp only [commutatorElement_def]; group
  have h2 := ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hE hv (RankThree.PartTwo.Sec16.Kd166.commutator_mem_of_mem_normalizer' hx hw)
  rw [h1, h2]; simp [mul_assoc]

def commKernel (E V Zm : Subgroup G) (x : G) (hE : IsElemAbelian 2 E)
    (hx : x ∈ Subgroup.normalizer (E : Set G)) (hV : V ≤ E) : Subgroup G where
  carrier := {v | v ∈ V ∧ ⁅v, x⁆ ∈ Zm}
  one_mem' := by simp [V.one_mem, Zm.one_mem]
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨V.mul_mem ha hb, ?_⟩
    rw [commutator_mul_of_abelian hE hx (hV ha) (hV hb)]
    exact Zm.mul_mem hb' ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨V.inv_mem ha, ?_⟩
    have := commutator_mul_of_abelian hE hx (hV (V.inv_mem ha)) (hV ha)
    rw [inv_mul_cancel] at this
    have h0 : ⁅(1 : G), x⁆ = 1 := by simp
    rw [h0] at this
    have h1 : ⁅(a⁻¹ : G), x⁆ = (⁅a, x⁆)⁻¹ := eq_inv_of_mul_eq_one_right this.symm
    rw [h1]; exact Zm.inv_mem ha'


theorem commutator_inv_of_abelian {E : Subgroup G} (hE : IsElemAbelian 2 E) {x v : G}
    (hx : x ∈ Subgroup.normalizer (E : Set G)) (hv : v ∈ E) : ⁅v⁻¹, x⁆ = (⁅v, x⁆)⁻¹ := by
  have := commutator_mul_of_abelian hE hx (E.inv_mem hv) hv
  rw [inv_mul_cancel] at this
  have h0 : ⁅(1 : G), x⁆ = 1 := by simp
  rw [h0] at this
  exact eq_inv_of_mul_eq_one_right this.symm


theorem eq_of_card_le_two {Z : Subgroup G} [Finite G] (hZ : Nat.card Z ≤ 2) {a b : G}
    (ha : a ∈ Z) (hb : b ∈ Z) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  by_contra hab
  let f : Fin 3 → Z := ![1, ⟨a, ha⟩, ⟨b, hb⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, Subtype.ext_iff] at hij ⊢ <;>
      (exfalso; simp_all)
  have := Nat.card_le_card_of_injective f hf
  simp at this
  omega

theorem exists_comm_kernel_relIndex_le_four [Finite G] {Wm W0 Zm Za V : Subgroup G} {x : G}
    (hWab : IsElemAbelian 2 Wm) (hx : x ∈ Subgroup.normalizer (Wm : Set G))
    (hW0i : W0.relIndex Wm ≤ 2) (hZm : Zm ≤ Wm) (hZa : Za ≤ Wm)
    (hZacard : Nat.card Za ≤ 2) (hcomm : ∀ w ∈ W0, ⁅w, x⁆ ∈ Zm ⊔ Za) (hV : V ≤ Wm) :
    ∃ K : Subgroup G, (∀ v, v ∈ K ↔ v ∈ V ∧ ⁅v, x⁆ ∈ Zm) ∧ K.relIndex V ≤ 4 := by
  refine ⟨commKernel Wm V Zm x hWab hx hV, fun v => Iff.rfl, ?_⟩
  set K := commKernel Wm V Zm x hWab hx hV with hK
  have hKmem : ∀ v, v ∈ K ↔ v ∈ V ∧ ⁅v, x⁆ ∈ Zm := fun v => Iff.rfl
  set K1 := K ⊓ W0 with hK1
  have hK1V : K1 ≤ V ⊓ W0 := fun v hv => ⟨((hKmem v).mp hv.1).1, hv.2⟩
  have h1 : K.relIndex V ≤ K1.relIndex V :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Stroth.s1_relIndex_ne_zero _ _))
      (Subgroup.relIndex_dvd_of_le_left V (inf_le_left : K1 ≤ K))
  have h2 : K1.relIndex (V ⊓ W0) * (V ⊓ W0).relIndex V = K1.relIndex V :=
    Subgroup.relIndex_mul_relIndex _ _ _ hK1V inf_le_left
  have h3 : (V ⊓ W0).relIndex V ≤ 2 := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
    exact (Subgroup.relIndex_le_of_le_right hV (Stroth.s1_relIndex_ne_zero _ _)).trans hW0i
  have h4 : K1.relIndex (V ⊓ W0) ≤ 2 := by
    apply relIndex_le_two_of_forall
    rintro a ⟨haV, haW⟩ b ⟨hbV, hbW⟩ haK hbK
    have haZ : ⁅a, x⁆ ∉ Zm := fun h => haK ⟨(hKmem a).mpr ⟨haV, h⟩, haW⟩
    have hbZ : ⁅b, x⁆ ∉ Zm := fun h => hbK ⟨(hKmem b).mpr ⟨hbV, h⟩, hbW⟩
    obtain ⟨ma, hma, ta, hta, hea⟩ := exists_mul_of_mem_sup_of_comm
      (fun m hm t ht => ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hWab (hZm hm) (hZa ht)) (hcomm a haW)
    obtain ⟨mb, hmb, tb, htb, heb⟩ := exists_mul_of_mem_sup_of_comm
      (fun m hm t ht => ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hWab (hZm hm) (hZa ht)) (hcomm b hbW)
    have hta1 : ta ≠ 1 := by
      rintro rfl; exact haZ (by rw [hea]; simpa using hma)
    have htb1 : tb ≠ 1 := by
      rintro rfl; exact hbZ (by rw [heb]; simpa using hmb)
    have htab := eq_of_card_le_two hZacard hta htb hta1 htb1
    have hbinv : ⁅b⁻¹, x⁆ = (⁅b, x⁆)⁻¹ := commutator_inv_of_abelian hWab hx (hV hbV)
    have hea' : ⁅a, x⁆ = ma * tb := by rw [hea, htab]
    have hc := ClassicalInvolution.Generic.DeltaClosure.comm_of_mem_elemAbelian hWab (hZm (Zm.mul_mem (Zm.inv_mem hmb) hma)) (hZa htb)
    refine ⟨(hKmem _).mpr ⟨V.mul_mem haV (V.inv_mem hbV), ?_⟩, W0.mul_mem haW (W0.inv_mem hbW)⟩
    rw [commutator_mul_of_abelian hWab hx (hV haV) (hV (V.inv_mem hbV)), hbinv, hea', heb]
    have : (mb * tb)⁻¹ * (ma * tb) = mb⁻¹ * ma := by
      calc (mb * tb)⁻¹ * (ma * tb) = tb⁻¹ * ((mb⁻¹ * ma) * tb) := by group
        _ = tb⁻¹ * (tb * (mb⁻¹ * ma)) := by rw [hc]
        _ = mb⁻¹ * ma := by group
    rw [this]
    exact Zm.mul_mem (Zm.inv_mem hmb) hma
  rw [← h2] at h1
  have := Nat.mul_le_mul h4 h3
  omega

end CFSG.Quasithin.Kleidman.F53Hss36
