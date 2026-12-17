module

public import CFSG.RankThree.PartTwo.Sec18.Item18ResProofTools
public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.ONanS6.WS6
import CFSG.HardMathSupport.Solomon.Coordinator.ONCSylow
public import CFSG.GroupTheory.ConjActionModPCore
public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.CComponents
import CFSG.Shared.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.ONanS6.WS6

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.ONan
section
open CFSG.Open
open CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Data IsSpor)
variable {G : Type} [Group G] [Finite G]
variable {D : Data G}

noncomputable abbrev Lz (c : Ctx82E3 D) (x : G) : Subgroup G :=
  inSubgroup perfectResidual (c.L ⊓ Subgroup.centralizer ({x} : Set G))

theorem zSub_commutator_le_pCoreOf
    (c : Ctx82E3 D)
    (hON : UCK.ThreeCover (fun Y _ => IsSpor Y .ONan) c.Lbar)
    {P : Subgroup G} (hP : CFSG.ABGLocalTools.IsSylowOf 3 P D.M)
    {x : G} (hx : x ∈ zSub P c.L) :
    ∀ k ∈ c.L, x * k * x⁻¹ * k⁻¹ ∈ CFSG.Open.pCoreOf 2 c.L := by
  classical
  intro k hk
  have hxL : x ∈ c.L := (Subgroup.mem_inf.mp hx).1.2
  let xL : ↥c.L := ⟨x, hxL⟩
  let kL : ↥c.L := ⟨k, hk⟩
  have hxcen : QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) xL ∈
      Subgroup.center c.Lbar :=
    zSub_map_le_center c hON hP ⟨xL, Subgroup.mem_subgroupOf.mpr hx, rfl⟩
  have hcomm : QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) xL *
      QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) kL =
      QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) kL *
      QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) xL :=
    (Subgroup.mem_center_iff.mp hxcen _).symm
  have h1 : QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L)
      (xL * kL * xL⁻¹ * kL⁻¹) = 1 := by
    rw [show QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) (xL * kL * xL⁻¹ * kL⁻¹) =
        QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) xL *
          QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) kL *
          (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) xL)⁻¹ *
          (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) kL)⁻¹ by
      simp only [map_mul, map_inv]]
    rw [hcomm]
    group
  have hmem : (xL * kL * xL⁻¹ * kL⁻¹ : ↥c.L) ∈ CFSG.Open.pCore 2 ↥c.L :=
    (QuotientGroup.eq_one_iff _).mp h1
  exact ⟨_, hmem, rfl⟩

noncomputable abbrev Cbar (c : Ctx82E3 D) : Subgroup G :=
  (CFSG.GroupTheory.conjModPCore 2 c.L D.M c.le_normalizer_L).ker.map D.M.subtype

theorem Lz_sup_pCore_eq
    (c : Ctx82E3 D)
    (hON : UCK.ThreeCover (fun Y _ => IsSpor Y .ONan) c.Lbar)
    {P A : Subgroup G} (hP : CFSG.ABGLocalTools.IsSylowOf 3 P D.M)
    (hA : CFSG.Open.IsElemAbelian 3 A) (hZA : zSub P c.L ≤ A)
    {x : G} (hx : x ∈ zSub P c.L) (_hx1 : x ≠ 1)
    (hC : Subgroup.centralizer ({x} : Set G) ≤ D.M) :
    c.L = Lz c x ⊔ CFSG.Open.pCoreOf 2 c.L := by
  have hxL : x ∈ c.L := (Subgroup.mem_inf.mp hx).1.2
  have hxM : x ∈ D.M := c.hyp81.1 hxL
  have hx3 : x ^ 3 = 1 := hA.2 x (hZA hx)
  have hq : CFSG.IsQuasisimple c.Lbar :=
    (CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native c.Lbar).mp hON.1
  have hK : c.L ∈ CFSG.RankThree.PartTwo.oTwoComponentsIn D.M :=
    CFSG.RankThree.PartTwo.Sec18.mem_oTwoComponentsIn_of_quasisimple c.hyp81.1
      ((CFSG.Open.IsSubnormal.iff_subgroupOf c.hyp81.1).mp c.hyp81.2.1)
      c.hyp81.2.2.1 (by simpa [Ctx82E3.Lbar] using hq)
  have hKsn : x ∈ Subgroup.normalizer (c.L : Set G) := c.le_normalizer_L hxM
  have hcc := zSub_commutator_le_pCoreOf c hON hP hx
  exact (CFSG.RankThree.PartTwo.Sec18.Item18ResProof.mem_thetaComponentsAt_perfectResidual
    (K := c.L) (X := D.M) (c := x) hK hC hKsn hx3 hcc).2.2

theorem Lz_image_eq_top
    (c : Ctx82E3 D)
    (hON : UCK.ThreeCover (fun Y _ => IsSpor Y .ONan) c.Lbar)
    {P A : Subgroup G} (hP : CFSG.ABGLocalTools.IsSylowOf 3 P D.M)
    (hA : CFSG.Open.IsElemAbelian 3 A) (hZA : zSub P c.L ≤ A)
    {x : G} (hx : x ∈ zSub P c.L) (hx1 : x ≠ 1)
    (hC : Subgroup.centralizer ({x} : Set G) ≤ D.M) :
    ((Lz c x).subgroupOf c.L).map (QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L)) = ⊤ := by
  have hsup := Lz_sup_pCore_eq c hON hP hA hZA hx hx1 hC
  have hLzL : Lz c x ≤ c.L := (Subgroup.map_subtype_le _).trans inf_le_left
  have hOL : CFSG.Open.pCoreOf 2 c.L ≤ c.L :=
    CFSG.LieType.BorelTits.pCoreOf_le 2 c.L
  refine eq_top_iff.mpr ?_
  rintro q -
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (CFSG.Open.pCore 2 ↥c.L) q
  have hlG : (l : G) ∈ Lz c x ⊔ CFSG.Open.pCoreOf 2 c.L := by
    rw [← hsup]
    exact l.2
  have hl : (l : ↥c.L) ∈ (Lz c x).subgroupOf c.L ⊔
      ((CFSG.Open.pCoreOf 2 c.L).subgroupOf c.L) := by
    rw [← Subgroup.subgroupOf_sup hLzL hOL]
    exact Subgroup.mem_subgroupOf.mpr hlG
  have hOeq : (CFSG.Open.pCoreOf 2 c.L).subgroupOf c.L = CFSG.Open.pCore 2 ↥c.L := by
    ext u
    simp [CFSG.Open.pCoreOf]
  have hOsub : ((CFSG.Open.pCoreOf 2 c.L).subgroupOf c.L).Normal := by
    rw [hOeq]
    exact CFSG.pCore_normal
  let := hOsub
  rw [Subgroup.mem_sup_of_normal_right] at hl
  obtain ⟨lz, hlz, o, ho, hlo⟩ := hl
  refine Subgroup.mem_map.mpr ⟨lz, hlz, ?_⟩
  have ho' : o ∈ CFSG.Open.pCore 2 ↥c.L := by
    rw [← hOeq]
    exact ho
  have ho1 : QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) o = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ho'
  calc QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) lz =
      QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) lz *
        QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) o := by
        rw [ho1, mul_one]
    _ = QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) (lz * o) := (map_mul _ _ _).symm
    _ = QuotientGroup.mk' (CFSG.Open.pCore 2 ↥c.L) l := by rw [hlo]

theorem Lz_mem_thetaComponentsAt
    (c : Ctx82E3 D)
    (hON : UCK.ThreeCover (fun Y _ => IsSpor Y .ONan) c.Lbar)
    {P A : Subgroup G} (hP : CFSG.ABGLocalTools.IsSylowOf 3 P D.M)
    (hA : CFSG.Open.IsElemAbelian 3 A) (hZA : zSub P c.L ≤ A)
    {x : G} (hx : x ∈ zSub P c.L) (_hx1 : x ≠ 1)
    (hC : Subgroup.centralizer ({x} : Set G) ≤ D.M) :
    Lz c x ∈ thetaComponentsAt 3 x := by
  have hxL : x ∈ c.L := (Subgroup.mem_inf.mp hx).1.2
  have hxM : x ∈ D.M := c.hyp81.1 hxL
  have hx3 : x ^ 3 = 1 := hA.2 x (hZA hx)
  have hq : CFSG.IsQuasisimple c.Lbar :=
    (CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native c.Lbar).mp hON.1
  have hK : c.L ∈ CFSG.RankThree.PartTwo.oTwoComponentsIn D.M :=
    CFSG.RankThree.PartTwo.Sec18.mem_oTwoComponentsIn_of_quasisimple c.hyp81.1
      ((CFSG.Open.IsSubnormal.iff_subgroupOf c.hyp81.1).mp c.hyp81.2.1)
      c.hyp81.2.2.1 (by simpa [Ctx82E3.Lbar] using hq)
  have hKsn : x ∈ Subgroup.normalizer (c.L : Set G) := c.le_normalizer_L hxM
  have hcc := zSub_commutator_le_pCoreOf c hON hP hx
  exact (CFSG.RankThree.PartTwo.Sec18.Item18ResProof.mem_thetaComponentsAt_perfectResidual
    (K := c.L) (X := D.M) (c := x) hK hC hKsn hx3 hcc).1

end
end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.ONan
