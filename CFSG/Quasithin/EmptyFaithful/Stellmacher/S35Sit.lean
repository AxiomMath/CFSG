module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.Frontier7

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.F7 CFSG.Quasithin.F53Mod

namespace F53.Stellmacher

open CosetGeom F53

namespace S35

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}

structure Sit (H M S : Subgroup G) : Prop where
  glob : S34.Glob H M S
  b5 : 5 ≤ bMin H M
  orth : ∀ δ : Geo H M, vtype δ = false → IsOrthSec (stab δ) (S34.Cb δ) (Vn δ)
  cardZ5 : ∀ δ : Geo H M, vtype δ = false → Nat.card (Zv δ) = 2
  cardZ3 : ∀ l : Geo H M, vtype l = true → Nat.card (Zv l) = 4

theorem Sit.of_orth (hA : F53Amalgam H M S) (h26 : Hss26AAt H M) {α β α' : Geo H M}
    (hc : IsCritData α β α') (hα : vtype α = true) (hz : ⁅Zv α, Zv α'⁆ = ⊥)
    (ho : IsOrthSec (stab β) (Vn β ⊓ Subgroup.centralizer (oTwoRes (stab β) : Set G)) (Vn β))
    (hb : 5 ≤ bMin H M) : Sit H M S := by
  have h28 := hss28At_of_hss26A hA h26
  have h34 := hss34At_of_hss26A hA h26 α β α' hc hα hz
  have hG := S34.Glob.of_crit hA h28 hc hα hz
  have hvβ : vtype β = false := by
    cases h : vtype β
    · rfl
    · exact absurd (hα.trans h.symm) (vtype_ne_of_adj hc.adj)
  refine ⟨hG, hb, fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_of_vtype_eq (hvβ.trans hδ.symm)
    have := IsOrthSec.conj ho (g : G)
    rw [stab_smul, S34.Cb_smul, Vn_smul]
    exact this
  · obtain ⟨g, rfl⟩ := exists_smul_of_vtype_eq (hvβ.trans hδ.symm)
    rw [Zv_smul]
    exact (Subgroup.card_map_of_injective (MulAut.conj (g : G)).injective).trans h34.2.1
  · obtain ⟨g, rfl⟩ := exists_smul_of_vtype_eq (hα.trans hδ.symm)
    rw [Zv_smul]
    exact (Subgroup.card_map_of_injective (MulAut.conj (g : G)).injective).trans h34.1

end S35

end F53.Stellmacher

end CFSG.Quasithin

end

namespace CFSG.Quasithin.F53.Stellmacher.S35.Ch
open scoped commutatorElement
open CosetGeom
open F53
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {M : Subgroup G} {S : Subgroup G}

public theorem comm_mem_Zv_nbr (hS : Sit H M S) {δ l : Geo H M} (hδ : vtype δ = false)
    (hl : l ∈ nbrs δ) {a z : G} (ha : a ∈ stab δ ⊓ stab l) (hz : z ∈ Zv l) :
    a * z * a⁻¹ * z⁻¹ ∈ Zv δ := by
  have h1 := Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers a) hz
  rw [Subgroup.commutator_comm] at h1
  have h2 := S34.aon_edge hS.glob hδ hl (g := a) ⟨ha.2, ha.1⟩
  have h3 : ⁅Zv l, Subgroup.zpowers a⁆ ≤ Zv δ := by
    by_cases hq : a ∈ Qv l
    · rw [h2.1 hq]; exact bot_le
    · rw [h2.2 hq]
  have h4 := h3 h1
  rwa [commutatorElement_def] at h4

end CFSG.Quasithin.F53.Stellmacher.S35.Ch

namespace CFSG.Quasithin.F53.Stellmacher.S35.Lp
open scoped commutatorElement
open CosetGeom
open F53
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {M : Subgroup G} {S : Subgroup G}

public theorem central_comm (hS : Sit H M S) {δ : Geo H M} (hδ : vtype δ = false) {z y : G}
    (hz : z ∈ Zv δ) (hy : y ∈ stab δ) : y * z = z * y := by
  have := (Subgroup.mem_inf.mp (S34.Glob.central hS.glob δ hδ hz)).2
  exact Subgroup.mem_centralizer_iff.mp this y hy

end CFSG.Quasithin.F53.Stellmacher.S35.Lp

namespace CFSG.Quasithin.F53.Stellmacher.S35.C1
open CosetGeom
open F53
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {M : Subgroup G} {S : Subgroup G}

public theorem centerOf_stab_eq_bot (hS : Sit H M S) {l : Geo H M} (hl : vtype l = true) :
    centerOf (stab l) = ⊥ := by
  obtain ⟨e, he⟩ := exists_adj l
  have hv := Kleidman.F204.vtype_nbr_false hl (show e ∈ nbrs l from he)
  exact centerOf_eq_bot_of_Zv_central hS.glob.amalg (show l ∈ nbrs e from he.symm)
    (hS.glob.central e hv)

end CFSG.Quasithin.F53.Stellmacher.S35.C1
