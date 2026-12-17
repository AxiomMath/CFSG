module

public import CFSG.LocalAnalysis.StandardType.GGSixTCWP5LiftO
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.StandardType.TableCRes

open CFSG.Open

open scoped commutatorElement

section TwFrame

variable {X Y : Type} [Group X] [Group Y] {G₀ B : Subgroup X} (fr : GGTCUFrameO G₀ B Y)

theorem GGTCUFrameO.JimgO_mono {J L : Subgroup X} (hJL : J ≤ L) : fr.JimgO J ≤ fr.JimgO L := by
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  exact ⟨_, ⟨j, hJL hj, rfl⟩, rfl⟩

theorem GGTCUFrameO.ν_mem_DimgO {D : Subgroup X} (hDB : D ≤ B) {x : X} (hx : x ∈ D) :
    fr.ν ⟨x, hDB hx⟩ ∈ fr.DimgO D :=
  ⟨⟨x, hDB hx⟩, Subgroup.mem_subgroupOf.2 hx, rfl⟩

theorem GGTCUFrameO.DimgO_zpowers_le {x : X} (hx : x ∈ B) :
    fr.DimgO (Subgroup.zpowers x) ≤ Subgroup.zpowers (fr.ν ⟨x, hx⟩) := by
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hb)
  refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
  have hb' : b = ⟨x, hx⟩ ^ n := Subtype.ext (by simpa using hn.symm)
  rw [hb', map_zpow]

theorem GGTCUFrameO.centralizer_DimgO_zpowers {x : X} (hx : x ∈ B) :
    Subgroup.centralizer ((fr.DimgO (Subgroup.zpowers x) : Subgroup Y) : Set Y) =
      Subgroup.centralizer {fr.ν ⟨x, hx⟩} := by
  have hDB : Subgroup.zpowers x ≤ B := Subgroup.zpowers_le.2 hx
  have h1 : fr.ν ⟨x, hx⟩ ∈ fr.DimgO (Subgroup.zpowers x) :=
    fr.ν_mem_DimgO hDB (Subgroup.mem_zpowers x)
  apply le_antisymm
  · exact Subgroup.centralizer_le (Set.singleton_subset_iff.2 h1)
  · calc Subgroup.centralizer {fr.ν ⟨x, hx⟩}
        = Subgroup.centralizer ((Subgroup.zpowers (fr.ν ⟨x, hx⟩) : Subgroup Y) : Set Y) :=
          (centralizer_zpowers_om _).symm
      _ ≤ _ := Subgroup.centralizer_le (SetLike.coe_subset_coe.2 (fr.DimgO_zpowers_le hx))

theorem GGTCUFrameO.le_centralizer_of_langO_commute
    (hBN : B ≤ Subgroup.normalizer (G₀ : Set X)) {D L : Subgroup X} (hDB : D ≤ B)
    (hLG : L ≤ G₀) (hL : commutator ↥L = ⊤)
    (hcomm : fr.JimgO L ≤ Subgroup.centralizer ((fr.DimgO D : Subgroup Y) : Set Y)) :
    D ≤ Subgroup.centralizer (L : Set X) := by
  have hZ := w5L_commutator_mem_center_of_lang_commute fr hBN hDB hLG hcomm
  have hZJ : ∀ z ∈ (Subgroup.center ↥G₀).map G₀.subtype, ∀ j ∈ L, z * j = j * z := by
    rintro _ ⟨c, hc, rfl⟩ j hj
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 hc ⟨j, hLG hj⟩)).symm
  have hZZ : ∀ z ∈ (Subgroup.center ↥G₀).map G₀.subtype,
      ∀ z' ∈ (Subgroup.center ↥G₀).map G₀.subtype, z * z' = z' * z := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 hc c')).symm
  intro d hd
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  exact (commute_of_central_commutator' hL hZJ hZZ (hZ d hd) l hl).symm

theorem GGTCUFrameO.le_of_JimgO_le {J K : Subgroup X} (hJG : J ≤ G₀)
    (hJperf : commutator ↥J = ⊤) (h : fr.JimgO J ≤ fr.JimgO K) : J ≤ K := by
  have hperfJ : Group.IsPerfect ↥J := Group.isPerfect_def.mpr hJperf
  set J₀ : Subgroup ↥G₀ := J.subgroupOf G₀
  set K₀ : Subgroup ↥G₀ := K.subgroupOf G₀
  have hperf0 : Group.IsPerfect ↥J₀ :=
    Group.IsPerfect.ofSurjective (f := (Subgroup.subgroupOfEquivOfLe hJG).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hJG).symm.surjective
  have hJ₀perf := Subgroup.isPerfect_iff.mp hperf0
  have hle : J₀ ≤ K₀ ⊔ Subgroup.center ↥G₀ := by
    intro j hj
    have hjL : fr.Θ (QuotientGroup.mk j) ∈ fr.JimgO J := ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨_, ⟨k₀, hk₀, rfl⟩, hq⟩ := h hjL
    have hq' : fr.langHom k₀ = fr.langHom j := hq
    have hc : k₀⁻¹ * j ∈ Subgroup.center ↥G₀ := by
      refine fr.langHom_ker _ ?_
      rw [map_mul, map_inv, hq', inv_mul_cancel]
    exact Subgroup.mem_sup_of_normal_right.2 ⟨k₀, hk₀, k₀⁻¹ * j, hc, by simp⟩
  have hJK := ggTBJsudB_le_of_le_sup_center hJ₀perf hle
  intro x hx
  have hxG : (⟨x, hJG hx⟩ : ↥G₀) ∈ J₀ := Subgroup.mem_subgroupOf.2 hx
  exact Subgroup.mem_subgroupOf.1 (hJK hxG)

end TwFrame

end CFSG.StandardType.TableCRes

end
