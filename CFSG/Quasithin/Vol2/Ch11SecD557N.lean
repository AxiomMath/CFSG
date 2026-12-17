module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.G2L2
public import CFSG.Quasithin.H13.Statements
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecD

open CFSG.Open CFSG.Blueprint CFSG.Quasithin.H13

variable {G : Type} [Group G]

section Action

variable {U Z K : Subgroup G}

theorem map_conjAct_subgroupOf (hKU : K ≤ Subgroup.normalizer (U : Set G))
    (hKZ : K ≤ Subgroup.normalizer (Z : Set G)) (k : ↥K) :
    (Z.subgroupOf U).map ((conjAct U ⟨k, hKU k.2⟩ : MulAut ↥U) : ↥U →* ↥U) =
      Z.subgroupOf U := by
  ext ⟨w, hw⟩
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨⟨x, hxU⟩, hx, hxw⟩
    have h1 : (k : G) * x * (k : G)⁻¹ = w := by
      have h2 := congrArg Subtype.val hxw
      simp only [MonoidHom.coe_ofClass, AutOn.coe_conjAct_apply] at h2
      exact h2
    rw [← h1]
    exact (Subgroup.mem_normalizer_iff.mp (hKZ k.2) x).mp hx
  · intro hw'
    have hu : (k : G)⁻¹ * w * (k : G) ∈ U := by
      have := (Subgroup.mem_normalizer_iff.mp (hKU (K.inv_mem k.2)) w).mp hw
      simpa using this
    refine ⟨⟨(k : G)⁻¹ * w * k, hu⟩, ?_, ?_⟩
    · have := (Subgroup.mem_normalizer_iff.mp (hKZ (K.inv_mem k.2)) w).mp hw'
      simpa using this
    · apply Subtype.ext
      simp only [MonoidHom.coe_ofClass, AutOn.coe_conjAct_apply]
      group

variable [(Z.subgroupOf U).Normal]

noncomputable def quotAct (hKU : K ≤ Subgroup.normalizer (U : Set G))
    (hKZ : K ≤ Subgroup.normalizer (Z : Set G)) : ↥K →* MulAut (↥U ⧸ Z.subgroupOf U) where
  toFun k := QuotientGroup.congr (Z.subgroupOf U) (Z.subgroupOf U)
    (conjAct U ⟨k, hKU k.2⟩) (map_conjAct_subgroupOf hKU hKZ k)
  map_one' := by
    apply MulEquiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H w =>
      rw [QuotientGroup.congr_mk, MulAut.one_apply]
      congr 1
      apply Subtype.ext
      rw [AutOn.coe_conjAct_apply]
      simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H w =>
      rw [MulAut.mul_apply, QuotientGroup.congr_mk, QuotientGroup.congr_mk,
        QuotientGroup.congr_mk]
      congr 1
      apply Subtype.ext
      rw [AutOn.coe_conjAct_apply, AutOn.coe_conjAct_apply, AutOn.coe_conjAct_apply, Subgroup.coe_mul]
      group

theorem quotAct_mk (hKU : K ≤ Subgroup.normalizer (U : Set G))
    (hKZ : K ≤ Subgroup.normalizer (Z : Set G)) (k : ↥K) (u : ↥U) :
    quotAct hKU hKZ k (QuotientGroup.mk u) = QuotientGroup.mk (conjAct U ⟨k, hKU k.2⟩ u) :=
  QuotientGroup.congr_mk _ _ _ (map_conjAct_subgroupOf hKU hKZ k) u

theorem quotAct_eq_one_iff (hUZ : U ≤ Subgroup.normalizer (Z : Set G))
    (hKU : K ≤ Subgroup.normalizer (U : Set G)) (hKZ : K ≤ Subgroup.normalizer (Z : Set G))
    (k : ↥K) :
    quotAct hKU hKZ k = 1 ↔ ∀ u ∈ U, (k : G) * u * (k : G)⁻¹ * u⁻¹ ∈ Z := by
  constructor
  · intro h1 u hu
    have h2 := congrArg (fun φ : MulAut (↥U ⧸ Z.subgroupOf U) =>
      φ (QuotientGroup.mk ⟨u, hu⟩)) h1
    simp only [quotAct_mk, MulAut.one_apply] at h2
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
      AutOn.coe_conjAct_apply] at h2
    have h3 := (Subgroup.mem_normalizer_iff.mp (hUZ hu) _).mp (Z.inv_mem h2)
    convert h3 using 1
    group
  · intro h1
    apply MulEquiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H w =>
      rw [quotAct_mk, MulAut.one_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf,
        Subgroup.coe_mul, Subgroup.coe_inv, AutOn.coe_conjAct_apply]
      have h2 := Z.inv_mem (h1 w w.2)
      have h3 := (Subgroup.mem_normalizer_iff.mp (hUZ (U.inv_mem w.2)) _).mp h2
      convert h3 using 1
      group

end Action

end CFSG.Quasithin.Vol2.Ch11.SecD
