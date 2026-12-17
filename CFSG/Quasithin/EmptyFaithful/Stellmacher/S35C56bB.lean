module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Std3
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35C56b
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.F7
open CFSG.Quasithin.F53Mod

namespace F53.Stellmacher

open CosetGeom F53
open scoped commutatorElement

namespace S35.C56

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}

omit [Finite G] in
theorem Lr_le_stab (β : Geo H M) : Lr β ≤ stab β := oTwoRes_le _

omit [Finite G] in
theorem Lr_normal (β : Geo H M) : stab β ≤ Subgroup.normalizer (Lr β : Set G) :=
  le_normalizer_oTwoRes _

omit [Finite G] in
theorem Q_conj (β : Geo H M) {x q : G} (hx : x ∈ stab β) (hq : q ∈ ⁅Qv β, Lr β⁆) :
    x * q * x⁻¹ ∈ ⁅Qv β, Lr β⁆ :=
  tools_conj_comm_mem (fun _ ha => conj_mem_of_normalizes (S34.stab_le_normQv β) hx ha)
    (fun _ ha => conj_mem_of_normalizes (Lr_normal β) hx ha) q hq

omit [Finite G] in
theorem Q_le_Qv (β : Geo H M) : ⁅Qv β, Lr β⁆ ≤ Qv β := by
  have := Subgroup.le_normalizer_iff_commutator_le_right.mp
    ((Lr_le_stab β).trans (S34.stab_le_normQv β))
  rw [Subgroup.commutator_comm] at this
  exact this

theorem comm_mem_Vn (hS : Sit H M S) {β : Geo H M} {E B : Subgroup G}
    (hE : stab β ≤ Subgroup.normalizer (E : Set G)) (hEW : E ≤ Wb β) (hEL : ⁅E, Lr β⁆ ≤ Vn β)
    (hBE : B ≤ E) {b q : G} (hb : b ∈ B) (hq : q ∈ ⁅Qv β, Lr β⁆) : ⁅b, q⁆ ∈ Vn β := by
  have hBs : B ≤ stab β := hBE.trans (hEW.trans ((Std.Wb_le_Qv hS β).trans (S29.S29Step5.Qv_le_stab_self β)))
  have h := commutator_commutator_le (X := Qv β) (Y := Lr β) (Z := B) (N := Vn β) (E := E)
    ((S29.S29Step5.Qv_le_stab_self β).trans (Std.Vn_normal β)) ((Lr_le_stab β).trans (Std.Vn_normal β))
    (hBs.trans (Std.Vn_normal β)) ((S29.S29Step5.Qv_le_stab_self β).trans hE) hBE hEL
  have h1 : ⁅q, b⁆ ∈ Vn β := h (Subgroup.commutator_mem_commutator hq hb)
  rw [← commutatorElement_inv]
  exact (Vn β).inv_mem h1

theorem normalizer_commSpan (hS : Sit H M S) {β : Geo H M} (hβ : vtype β = false) {E B : Subgroup G}
    (hE : stab β ≤ Subgroup.normalizer (E : Set G)) (hEW : E ≤ Wb β) (hEL : ⁅E, Lr β⁆ ≤ Vn β)
    (hBE : B ≤ E) {b : G} (hb : b ∈ B) :
    Lr β ≤ Subgroup.normalizer (commSpan (Zv β) ⁅Qv β, Lr β⁆ b : Set G) := by
  have key : ∀ x ∈ Lr β, ∀ u ∈ commSpan (Zv β) ⁅Qv β, Lr β⁆ b,
      x * u * x⁻¹ ∈ commSpan (Zv β) ⁅Qv β, Lr β⁆ b := by
    intro x hx
    refine conj_mem_commSpan (V := Vn β) (fun u hu w hw => Vn_comm hS β hu hw) ?_
      (fun q hq => Q_conj β (Lr_le_stab β hx) hq) ?_ ?_
      (fun q hq => comm_mem_Vn hS hE hEW hEL hBE hb hq)
    · intro z hz
      have hc := (Std.Zv_central hS hβ) hz
      have : x * z = z * x := (Subgroup.mem_centralizer_iff.mp hc.2) x (Lr_le_stab β hx)
      rwa [this, mul_assoc, mul_inv_cancel, mul_one]
    · have h1 : ⁅x, b⁆ ∈ ⁅Lr β, E⁆ := Subgroup.commutator_mem_commutator hx (hBE hb)
      rw [Subgroup.commutator_comm] at h1
      exact hEL h1
    · intro v hv q hq
      exact S34.comm_Vn_Qv_le hS.glob hβ (Subgroup.commutator_mem_commutator hv (Q_le_Qv β hq))
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨key x hx u, fun hu => ?_⟩
  have := key x⁻¹ ((Lr β).inv_mem hx) _ hu
  simpa [mul_assoc] using this

end S35.C56

end F53.Stellmacher

end CFSG.Quasithin

end

namespace CFSG.Quasithin.F53.Stellmacher.S35.C56
open CosetGeom
open F53
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {M : Subgroup G} {S : Subgroup G}

public theorem comm_mem_inter (hS : Sit H M S) {β l δ : Geo H M} (hlδ : l ∈ nbrs δ) {E : Subgroup G}
    (hbV : ∀ b ∈ Vn δ ⊓ E, ∀ q ∈ ⁅Qv β, Lr β⁆, ⁅b, q⁆ ∈ Vn β) {b q : G}
    (hb : b ∈ Vn δ ⊓ E) (hq : q ∈ ⁅Qv β, Lr β⁆) (hql : q ∈ Qv l) :
    ⁅b, q⁆ ∈ Vn β ⊓ Vn δ := by
  refine ⟨hbV b hb q hq, ?_⟩
  have hqs : q ∈ stab δ := Std.Qv_le_stab hS (Std.mem_nbrs_symm.mpr hlδ) hql
  have h1 : q * b⁻¹ * q⁻¹ ∈ Vn δ :=
    conj_mem_of_normalizes (Std.Vn_normal δ) hqs ((Vn δ).inv_mem hb.1)
  have e : ⁅b, q⁆ = b * (q * b⁻¹ * q⁻¹) := by
    simp only [commutatorElement_def, mul_assoc]
  rw [e]
  exact (Vn δ).mul_mem hb.1 h1

end CFSG.Quasithin.F53.Stellmacher.S35.C56
