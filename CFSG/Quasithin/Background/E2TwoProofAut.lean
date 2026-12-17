module

public import CFSG.Quasithin.Background.E2TwoProofFactor
import CFSG.FeitThompson.OddOrderTheorem

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique B6

namespace E2P

section Inner

variable {Y : Type} [Group Y]

theorem innAut_conj (L : Subgroup Y) (φ : MulAut L) (x : L) :
    φ * innAut L x * φ⁻¹ = innAut L (φ x) := by
  ext y
  simp only [MulAut.mul_apply, ← indAut_eq_innAut,
    coe_indAut_apply (Subgroup.le_normalizer (φ x).2)]
  have h1 : ((indAut L (x : Y) (φ⁻¹ y) : L) : Y) = x * (φ⁻¹ y : Y) * x⁻¹ :=
    coe_indAut_apply (Subgroup.le_normalizer x.2) _
  have h2 : indAut L (x : Y) (φ⁻¹ y) = x * φ⁻¹ y * x⁻¹ := Subtype.ext (by rw [h1]; rfl)
  rw [h2, map_mul, map_mul, map_inv, MulAut.apply_inv_self]
  rfl

theorem range_innAut_le (L : Subgroup Y) : (innAut L).range ≤ autOn ⊤ L := by
  rintro _ ⟨x, rfl⟩
  rw [← indAut_eq_innAut]
  exact indAut_mem_autOn (Subgroup.mem_top _) (Subgroup.le_normalizer x.2)

theorem innAut_range_normal (L : Subgroup Y) : (innAut L).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨x, rfl⟩ φ
  exact ⟨φ x, (innAut_conj L φ x).symm⟩

end Inner

section Aut

variable {Y : Type} [Group Y] [Finite Y] {T M L : Subgroup Y}

namespace Factor

variable (hF : Factor T M L)
include hF

theorem even_card : Even (Nat.card L) := by
  by_contra hodd
  have hsolv : Group.IsSolvable L := CFSG.FeitThompson.isSolvable_of_odd_natCard L (Nat.not_even_iff_odd.mp hodd)
  have := hF.simple
  exact hF.nonab (IsMulCommutative.of_comm ((IsSimpleGroup.comm_iff_isSolvable).mpr hsolv))

theorem exists_autData : ∃ C, AutData T L (twoResidual (⊤ : Subgroup Y)) C := by
  have hKn := Factor.twoResidual_normal (Y := Y)
  exact B6.exists_autData hF.minPar.isSylow.2.1 hKn (sup_twoResidual_eq hF.minPar.isSylow)
    (isSylowTwoOf_inf_normal hF.minPar.isSylow le_top (le_normalizer_twoResidual ⊤)) hF.simple
    hF.nonab hF.even_card hF.le hF.gen hF.ind hF.normal

theorem autOn_top_le_sup : autOn ⊤ L ≤ (innAut L).range ⊔ autOn T L := by
  obtain ⟨C, d⟩ := hF.exists_autData
  exact d.autOn_top_le le_sup_right fun x => Subgroup.mem_sup_left ⟨x, rfl⟩

theorem isSylowTwoOf_autOn : IsSylowTwoOf (autOn T L) (autOn ⊤ L) := by
  obtain ⟨C, d⟩ := hF.exists_autData
  have hInn : (innAut L).range.Normal := innAut_range_normal L
  refine ⟨AutOn.autOn_mono le_top, isPGroup_autOn hF.minPar.isSylow.2.1 L, ?_⟩
  have hsup : autOn ⊤ L = autOn T L ⊔ (innAut L).range :=
    le_antisymm (by rw [sup_comm]; exact hF.autOn_top_le_sup)
      (sup_le (AutOn.autOn_mono le_top) (range_innAut_le L))
  have h1 : ((autOn T L).subgroupOf (autOn ⊤ L)).index =
      (autOn T L ⊓ (innAut L).range).relIndex (innAut L).range := by
    rw [hsup]
    exact (relIndex_inf_eq_relIndex_sup
      (fun x _ => Subgroup.le_normalizer_of_normal (Subgroup.mem_top x))).symm
  have h2 : (autOn T L ⊓ (innAut L).range).relIndex (innAut L).range =
      ((autOn T L).comap (innAut L)).index := by
    rw [Subgroup.index_comap]
    exact Subgroup.inf_relIndex_right _ _
  have h3 : (T ⊓ L).subgroupOf L ≤ (autOn T L).comap (innAut L) := by
    intro x hx
    rw [Subgroup.mem_comap, ← indAut_eq_innAut]
    exact indAut_mem_autOn (Subgroup.mem_subgroupOf.mp hx).1 (Subgroup.le_normalizer x.2)
  rw [h1, h2]
  intro hd
  exact d.sylow_TL.2.2 (hd.trans (Subgroup.index_dvd_of_le h3))

theorem minParabolic_autOn : MinParabolic (autOn ⊤ L) (autOn T L) (autOn M L) := by
  obtain ⟨hA1, hA2⟩ := aut_clause hF.minPar hF.simple hF.nonab hF.even_card hF.le hF.gen hF.ind
    hF.normal
  exact ⟨hF.isSylowTwoOf_autOn, hA1.2, hA2⟩

theorem asHyp_autOn :
    ASHyp ((innAut L).range.subgroupOf (autOn ⊤ L)) ((autOn T L).subgroupOf (autOn ⊤ L))
      ((autOn M L).subgroupOf (autOn ⊤ L)) := by
  have hinj := innAut_injective hF.simple hF.nonab
  have hInn : (innAut L).range.Normal := innAut_range_normal L
  have e : ↥L ≃* ↥((innAut L).range.subgroupOf (autOn ⊤ L)) :=
    (MonoidHom.ofInjective hinj).trans (Subgroup.subgroupOfEquivOfLe (range_innAut_le L)).symm
  have := hF.simple
  refine ⟨hF.minParabolic_autOn.subgroupOf, hInn.subgroupOf _,
    (MulEquiv.isSimpleGroup_congr e).mp hF.simple, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hF.exists_ne_comm
    exact ⟨e a, e b, fun h => hab (e.injective (by rw [map_mul, map_mul, h]))⟩
  · rw [← Subgroup.subgroupOf_sup (range_innAut_le L) (AutOn.autOn_mono le_top)]
    exact Subgroup.subgroupOf_eq_top.mpr hF.autOn_top_le_sup
  · rw [eq_bot_iff]
    intro α hα
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    rw [Subgroup.coe_one]
    ext x
    have hx : (⟨innAut L x, (range_innAut_le L) ⟨x, rfl⟩⟩ : ↥(autOn ⊤ L)) ∈
        (innAut L).range.subgroupOf (autOn ⊤ L) := ⟨x, rfl⟩
    have hc := Subgroup.mem_centralizer_iff.mp hα _ hx
    have hc' : (α : MulAut L) * innAut L x = innAut L x * α := (congrArg Subtype.val hc).symm
    have h1 : innAut L ((α : MulAut L) x) = innAut L x := by
      rw [← innAut_conj, hc', mul_inv_cancel_right]
    rw [hinj h1, MulAut.one_apply]

end Factor

end Aut

end E2P

end CFSG.Quasithin
