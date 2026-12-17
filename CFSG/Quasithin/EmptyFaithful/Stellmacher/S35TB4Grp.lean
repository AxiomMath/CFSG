module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.S35Std1

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.F7 CFSG.Quasithin.F53Mod
open scoped commutatorElement

namespace F53.Stellmacher

open CosetGeom F53

namespace S35.TB4

open S35.Std

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}

theorem Qv_comm_Zv (hS : Sit H M S) {l : Geo H M} {q z : G} (hq : q ∈ Qv l) (hz : z ∈ Zv l) :
    q * z = z * q :=
  Subgroup.mem_centralizer_iff.mp (Zv_le_centerOf_Qv hS.glob.amalg l hz).2 q hq

theorem Qv_inf_Qv_eq (hS : Sit H M S) {γ l : Geo H M} (hγ : vtype γ = false) (hl : l ∈ nbrs γ) :
    Qv γ ⊓ Qv l = Qv γ ⊓ Subgroup.centralizer (Zv l : Set G) := by
  have hl' : vtype l = true := S34.cii_vtype_true hγ hl
  ext q
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun z hz => (Qv_comm_Zv hS h2 hz).symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hq : q ∈ stab l := Qv_le_stab hS hl h1
    obtain ⟨a, b, c, hnb, hab, -, -⟩ := nbrs_S3 hS hl'
    have ha : a ∈ nbrs l := by rw [hnb]; simp
    have hb : b ∈ nbrs l := by rw [hnb]; simp
    have hZ : ∀ ρ ∈ nbrs l, ∀ z ∈ Zv ρ, q * z = z * q := fun ρ hρ z hz => by
      have := Zv_le_Zv_of_nbr hS (Kleidman.F204.vtype_nbr_false hl' hρ) (mem_nbrs_symm.mp hρ) hz
      exact (h2 z this).symm
    exact mem_Qv_of_fix_two hS hl' ha hb hab hq (mem_stab_of_comm_Zv hS hl' ha hq (hZ a ha))
      (mem_stab_of_comm_Zv hS hl' hb hq (hZ b hb))

theorem Qv_inf_Qv_eq_of_Zv_eq (hS : Sit H M S) {γ l l' : Geo H M} (hγ : vtype γ = false)
    (hl : l ∈ nbrs γ) (hl' : l' ∈ nbrs γ) (h : Zv l = Zv l') : Qv γ ⊓ Qv l = Qv γ ⊓ Qv l' := by
  rw [Qv_inf_Qv_eq hS hγ hl, Qv_inf_Qv_eq hS hγ hl', h]

omit [Finite G] in
theorem conjSub_Qv_inf {γ l : Geo H M} {g : ↥(H ⊔ M)} (hg : (g : G) ∈ stab γ) :
    conjSub (g : G) (Qv γ ⊓ Qv l) = Qv γ ⊓ Qv (g • l) := by
  have h1 : Qv (g • γ) = conjSub (g : G) (Qv γ) := Qv_smul g γ
  rw [smul_eq_of_mem_stab hg] at h1
  rw [Qv_smul g l, conjSub_inf, ← h1]

end S35.TB4

end F53.Stellmacher

end CFSG.Quasithin
