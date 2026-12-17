module

public import CFSG.Quasithin.Background.Module

public section

namespace CFSG.Quasithin

variable {V : Type*} [CommGroup V]

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13.S125L5a
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.ChH.mem_fixV_zpowers_iff_of_involution {M : Type*} [CommGroup M] {a : MulAut M} (_ha : a * a = 1) {v : M} :
    v ∈ fixV (Subgroup.zpowers a) ↔ a v = v :=
  CFSG.Quasithin.mem_fixV_zpowers_iff_apply

end CFSG.Quasithin.H13.S125L5a

namespace CFSG.Quasithin.H13.A5.M22Hat
open CFSG.Quasithin
open scoped Matrix commutatorElement
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem fixV_zpowers_le_mul (a b : MulAut W) :
    fixV (Subgroup.zpowers a) ⊓ fixV (Subgroup.zpowers b) ≤ fixV (Subgroup.zpowers (a * b)) :=
  fun w hw => mem_fixV_zpowers_iff_apply.mpr (by
    rw [MulAut.mul_apply, mem_fixV_zpowers_iff_apply.mp hw.2,
      mem_fixV_zpowers_iff_apply.mp hw.1])

end CFSG.Quasithin.H13.A5.M22Hat

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type} [CommGroup T] [Finite T]

omit [Finite T] in
public theorem s16c1610_eq_one_of_fix_summands {ι : Type} {Y : ι → Subgroup T}
    (hsup : ⨆ i, Y i = ⊤) {x : MulAut T} (h : ∀ i, ∀ v ∈ Y i, x v = v) : x = 1 := by
  have hle : (⨆ i, Y i) ≤ fixV (Subgroup.zpowers x) :=
    iSup_le fun i v hv => mem_fixV_zpowers_iff_apply.2 (h i v hv)
  rw [hsup] at hle
  ext v
  exact mem_fixV_zpowers_iff_apply.1 (hle (Subgroup.mem_top v))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.MultSpace
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem mul_inv_mem_fixV_zpowers_of_sq (hW : ∀ w : W, w ^ 2 = 1) {b : MulAut W}
    (hb2 : b ^ 2 = 1) (d : W) : b d * d⁻¹ ∈ fixV (Subgroup.zpowers b) := by
  rw [mem_fixV_zpowers_iff_apply]
  have hbb : b (b d) = d := by
    have h : b * b = 1 := by rw [← pow_two, hb2]
    calc b (b d) = (b * b) d := (MulAut.mul_apply W b b d).symm
      _ = d := by rw [h]; rfl
  have hd : d⁻¹ = d := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hW d)
  have hB : (b d)⁻¹ = b d :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hW (b d))
  calc b (b d * d⁻¹) = b (b d) * b (d⁻¹) := map_mul b _ _
    _ = d * (b d)⁻¹ := by rw [hbb, map_inv]
    _ = b d * d⁻¹ := by rw [hd, hB, mul_comm]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.MultSpace

namespace CFSG.Quasithin.H13.Q511
open CFSG.Quasithin
variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem mem_fix_of_comm {r g : MulAut V} (hc : g * r = r * g) {u : V}
    (hu : u ∈ fixV (Subgroup.zpowers r)) : g u ∈ fixV (Subgroup.zpowers r) := by
  rw [mem_fixV_zpowers_iff_apply] at hu ⊢
  have := congrArg (fun h : MulAut V => h u) hc
  simp only [MulAut.mul_apply] at this
  rw [← this, hu]

end CFSG.Quasithin.H13.Q511

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s1614_bl_map_fixV {W : Type} [CommGroup W] (h y : MulAut W) :
    (fixV (Subgroup.zpowers h)).map y.toMonoidHom =
      fixV (Subgroup.zpowers (y * h * y⁻¹)) := by
  ext w
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_fixV_zpowers_iff_apply] at hv ⊢
    change (y * h * y⁻¹) (y v) = y v
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, hv]
  · intro hw
    rw [mem_fixV_zpowers_iff_apply] at hw
    refine ⟨y⁻¹ w, ?_, ?_⟩
    · rw [mem_fixV_zpowers_iff_apply]
      have h := congrArg (fun u => y⁻¹ u) hw
      simpa only [MulAut.mul_apply, MulAut.inv_apply_self] using h
    · change y (y⁻¹ w) = w
      simp

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
