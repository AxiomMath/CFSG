module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35LpBase
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Ch2Plane
public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Std3

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.F7
open CFSG.Quasithin.F53Mod
open scoped commutatorElement

namespace F53.Stellmacher

open CosetGeom F53 Equiv

namespace S35.Lp2

open S35.Ch2 S35.Fin S35.Lp
open S34 (Cb)

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}
  {β α' m γ' : Geo H M}

omit [Finite G] in
theorem fixSecIn_Zv_eq_Cb {δ : Geo H M} (hU : UC δ) (hZC : Zv δ ≤ Cb δ) {A : Subgroup G}
    (hA : A ≤ stab δ) : fixSecIn A (Zv δ) (Vn δ) = fixSecIn A (Cb δ) (Vn δ) := by
  unfold fixSecIn
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hx => forall₂_congr fun a ha => ⟨fun h => hZC h, fun h => hU ?_⟩
  refine ⟨?_, h⟩
  have h1 : ⁅a, x⁆ ∈ ⁅stab δ, Vn δ⁆ := Subgroup.commutator_mem_commutator (hA ha) hx
  rw [Subgroup.commutator_comm] at h1
  simpa [commutatorElement_def] using h1

omit [Finite G] in
theorem secIdx_Zv_eq_Cb {δ : Geo H M} (hU : UC δ) (hZC : Zv δ ≤ Cb δ) {x : G}
    (hx : x ∈ stab δ) :
    secIdx (Subgroup.zpowers x) (Zv δ) (Vn δ) = secIdx (Subgroup.zpowers x) (Cb δ) (Vn δ) := by
  unfold secIdx
  rw [fixSecIn_Zv_eq_Cb hU hZC (Subgroup.zpowers_le.mpr hx)]

theorem Zv_le_Cb' (hS : Sit H M S) {δ : Geo H M} (hδ : vtype δ = false) : Zv δ ≤ Cb δ :=
  S34.Zv_le_Cb hS.glob hδ

theorem hasTransp_iff {δ δ' : Geo H M} (hS : Sit H M S) (hp : S34.PD δ δ') (c : Chart2 δ')
    (hU : UC δ') {v : G} (hvs : v ∈ stab δ') :
    secIdx (Subgroup.zpowers v) (Zv δ') (Vn δ') = 2 ↔ (c.θ ⟨v, hvs⟩).IsSwap := by
  rw [secIdx_Zv_eq_Cb hU (Zv_le_Cb' hS hp.vδ') hvs, c.secIdx_eq_idx hvs,
    idx_orth_eq_two_iff]

theorem not_swap_of_neg (hS : Sit H M S) (hneg : ¬ ClaimLP H M) {δ δ' : Geo H M}
    (hp : S34.PD δ δ') (c : Chart2 δ') (hU : UC δ') {v : G} (hv : v ∈ Vn δ)
    (hvs : v ∈ stab δ') : ¬ (c.θ ⟨v, hvs⟩).IsSwap := fun hs =>
  hneg ⟨δ, δ', hp, v, hv, hvs, (hasTransp_iff hS hp c hU hvs).mpr hs⟩

theorem le_zpowers_of_card_two {Z : Subgroup G} (hZ : Nat.card Z = 2) {z : G} (hz : z ∈ Z)
    (hne : z ≠ 1) : Z ≤ Subgroup.zpowers z := by
  have hle : Subgroup.zpowers z ≤ Z := Subgroup.zpowers_le.mpr hz
  have h1 : orderOf z ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  have h2 : 0 < orderOf z := orderOf_pos z
  have h3 : Nat.card Z ≤ Nat.card (Subgroup.zpowers z) := by
    rw [Nat.card_zpowers, hZ]
    omega
  exact (Subgroup.eq_of_le_of_card_ge hle h3).symm.le

theorem Wb_le_stab_γ (hS : Sit H M S) (hp : S34.PD β α') (hb : Back H M β α' m γ') :
    Wb β ≤ stab γ' := by
  refine Std.Wb_le fun ρ hρ => Std.Vn_le_stab_dist hS ?_
  have h1 := dist_triangle rfl ρ β γ'
  have h2 := back_dist_γ hp hb
  omega

end S35.Lp2

end F53.Stellmacher

end CFSG.Quasithin
