module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC1677Glue
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC1Std
public import CFSG.LocalAnalysis.RankThreeTheoremC.StrongEmbeddingCase
public import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC165Model
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC34Ten

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

structure S168e3Std (D : Data G) : Prop where
  hx : DataExt D
  h3 : CFSG.Open.evenRank G = 3
  hSg : UC6S846.SigmaStd D
  h61 : UC6.R6_1 D
  h127 : R127 D
  h1214 : F12.R1214 D
  h638 : UC6.R6_38 D
  h1110 : R1110Core D
  h63 : UC6.R6_3 D
  h126 : R126 D
  h1211 : R1211_1 D
  h111 : W3Thm111 G
  h6161ii : W3Lem616_1ii G
  h77 : F07.R77Eq D
  h1219 : ∀ V₀ V : Subgroup G, Hyp125 D V₀ V → D.sig = D.sig1
  h119 : F11.R119 D
  hSigThree : SigmaThree D

theorem S168e3Std.sig_eq_three_of_mem {D : Data G} (h : S168e3Std D) (h3 : 3 ∈ D.sig) :
    D.sig = {3} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨h3, fun _ hp =>
    CFSG.LocalAnalysis.RankThreeTheoremC.eq_three_of_three_mem_sigmaA h.h3
      (h.hSigThree h.h3 h3) (h.hSigThree h.h3 hp)⟩

theorem S168e3Std.h1217 {D : Data G} (h : S168e3Std D) : R1217 D :=
  r1217_of_twelve_seventeen D h.hx h.h61 h.h127 h.h1214

theorem S168e3Std.pRank_eq_three {D : Data G} (h : S168e3Std D) {p : ℕ} (hp : p ∈ D.sig) :
    CFSG.Open.pRank p D.M = 3 := by
  have hle : CFSG.Open.pRank p D.M ≤ CFSG.Open.evenRank G :=
    CFSG.RankThreeCoreUniqueness.Helpers.local_pRank_le_evenRank p (D.sig_prime p hp).1
      (D.sig_prime p hp).2 D.M D.maxLocal.1
  have h3 := h.hx.three_le p hp
  have h4 := h.h3
  omega

structure S168e3Ctx (D : Data G) (V₀ V L : Subgroup G) (hV : IsElemAbelian 2 V) : Prop where
  std : S168e3Std D
  setting : Setting16 D V₀ V L
  ne : barSub V₀ V hV L ≠ ⊥
  conc : Conc4_136 D V₀ V hV L

theorem S168e3Ctx.m_le_stabTil {D : Data G} {V₀ V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (c : S168e3Ctx D V₀ V L hV) : D.M ≤ stabTil V₀ V :=
  le_stabTil c.setting.hyp16.hyp125.pairFacts.le_normalizer
    c.setting.hyp16.hyp125.pairFacts.le_normalizer₀

@[expose] noncomputable def Final168F (D : Data G) (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (L : Subgroup G) : Prop :=
  Concl167F D V₀ V hV L ∨ Concl168 D V₀ V hV L

@[expose] noncomputable def Choice168F (D : Data G) (V₀ V : Subgroup G)
    (hV : IsElemAbelian 2 V) : Prop :=
  ∃ L' : Subgroup G, Setting16 D V₀ V L' ∧ barSub V₀ V hV L' ≠ ⊥ ∧
    Conc4_136 D V₀ V hV L' ∧ Final168F D V₀ V hV L'

theorem Choice168F.of_final {D : Data G} {V₀ V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (c : S168e3Ctx D V₀ V L hV) (h : Final168F D V₀ V hV L) : Choice168F D V₀ V hV :=
  ⟨L, c.setting, c.ne, c.conc, h⟩

theorem r16_8F_of_choice {D : Data G}
    (h : ∀ (V₀ V L : Subgroup G) (hV : IsElemAbelian 2 V), Setting16 D V₀ V L →
      barSub V₀ V hV L ≠ ⊥ → Conc4_136 D V₀ V hV L → Choice168F D V₀ V hV) : R16_8F D := by
  intro V₀ V L hV hS hne hc hall
  obtain ⟨L', h1, h2, h3, h4 | h4⟩ := h V₀ V L hV hS hne hc
  · exact absurd h4 (hall L' h1 h2 h3)
  · exact ⟨L', h1, h2, h3, h4⟩

@[expose] noncomputable def Case163_8F (D : Data G) (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (L : Subgroup G) : Prop :=
  (∃ (X : Type) (_ : Group X), IsL3 X 1 ∧
      Nonempty (↥(fstarBar D.M V₀ V hV) ≃* (X × X))) ∧
    NatTensor (fstarBar D.M V₀ V hV) (wTil V₀ V hV L) ⊥ 3 1 ∧ s15 D.M V₀ V hV L = 1 ∧
    D.sig = {7}

@[expose] noncomputable def Concl163F (D : Data G) (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (L : Subgroup G) : Prop :=
  Concl162 D V₀ V hV L ∨ Case163_1 D V₀ V hV L ∨ Case163_2 D V₀ V hV L ∨ Case163_3 D V₀ V hV L ∨
    Case163_4 D V₀ V hV L ∨ Case163_5 D V₀ V hV L ∨ Case163_6 D V₀ V hV L ∨
    Case163_7 D V₀ V hV L ∨ Case163_8F D V₀ V hV L ∨ Case163_9 D V₀ V hV L ∨
    Case163_10 V₀ V hV L ∨ Case163_11 V₀ V hV L ∨ Case163_12 D V₀ V hV L

@[expose] def R16_3FE (D : Data G) : Prop :=
  ∀ (V₀ V L : Subgroup G) (hV : IsElemAbelian 2 V),
    Setting16 D V₀ V L → barSub V₀ V hV L ≠ ⊥ →
    Conc4_136 D V₀ V hV L →
    ∃ L' : Subgroup G, Setting16 D V₀ V L' ∧
      barSub V₀ V hV L' ≠ ⊥ ∧ Conc4_136 D V₀ V hV L' ∧
      Concl163F D V₀ V hV L'

theorem case163_8F_of_case163_8 {D : Data G} {V₀ V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (hS : Setting16 D V₀ V L) (hne : barSub V₀ V hV L ≠ ⊥) (hconc : Conc4_136 D V₀ V hV L)
    (h : Case163_8 D V₀ V hV L) : Case163_8F D V₀ V hV L := by
  have hwT := wTil_eq_top_of_case163_2 hconc h.2.2.1
  have h7 : Case167_7 D V₀ V hV L := by
    refine ⟨h.1, ?_, h.2.2.2⟩
    have := h.2.1
    rw [hwT] at this
    exact this
  have h7F := case167_7F_of_case167_7 D hS.hyp151 hne h7
  refine ⟨h7F.1, ?_, h.2.2.1, h.2.2.2⟩
  rw [hwT]
  exact h7F.2.1

theorem concl163F_of_concl163 {D : Data G} {V₀ V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (hS : Setting16 D V₀ V L) (hne : barSub V₀ V hV L ≠ ⊥) (hconc : Conc4_136 D V₀ V hV L)
    (h : Concl163 D V₀ V hV L) : Concl163F D V₀ V hV L := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (case163_8F_of_case163_8 hS hne hconc h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr h)))))))))))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_wSub_eq {D : Data G} {V L : Subgroup G} {hV : IsElemAbelian 2 V}
    (c : S168e3Ctx D ⊥ V L hV) (hs : s15 D.M ⊥ V hV L = 1) : wSub ⊥ V hV L = V := by
  have hcomm : commSub ⊤ (barSub ⊥ V hV L) = ⊤ := wTil_eq_top_of_case163_2 c.conc hs
  unfold wSub wTil
  rw [hcomm, preTil_top]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_stableUnder_fixV {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (_c : S168e3Ctx D ⊥ V L hV) (hs : s15 D.M ⊥ V hV L = 1) :
    StableUnder (Mbar D.M ⊥ V hV) (fixV (lBar ⊥ V hV L)) := by
  intro φ hφ v hv
  have hmap : (fixV (lBar ⊥ V hV L)).map φ.toMonoidHom = fixV (lBar ⊥ V hV L) := by
    rw [← fixV_map_conj_eq (lBar ⊥ V hV L) φ, lBar_conj_eq_of_s15_eq_one hs hφ]
  rw [← hmap]
  exact Subgroup.mem_map.mpr ⟨v, hv, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_le_stabTil {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (c : S168e3Ctx D ⊥ V L hV) : D.M ≤ stabTil ⊥ V :=
  le_stabTil c.setting.hyp151.hyp125.pairFacts.le_normalizer
    c.setting.hyp151.hyp125.pairFacts.le_normalizer₀

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_mBar_le_normalizer {D : Data G} {V₀ V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (_c : S168e3Ctx D V₀ V L hV) (hs : s15 D.M V₀ V hV L = 1) :
    Mbar D.M V₀ V hV ≤ Subgroup.normalizer
      (lBar V₀ V hV L : Set (MulAut (Vtil V₀ V hV))) :=
  fun _ hg => Subgroup.mem_normalizer_iff_map_conj_eq.2 (lBar_conj_eq_of_s15_eq_one hs hg)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_inf_le_preTil_fixV {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (_c : S168e3Ctx D ⊥ V L hV) (_hs : s15 D.M ⊥ V hV L = 1) :
    V ⊓ centralizer (L : Set G) ≤ preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) := by
  rintro g ⟨hgV, hgC⟩
  rw [mem_preTil_iff_of_mem ⊥ V hV _ hgV, mem_fixV]
  intro φ hφ
  obtain ⟨⟨l, hlstab⟩, hlL, hlact⟩ := (mem_barSub ⊥ V hV L φ).1 hφ
  rw [← hlact, actTil_mk, mkTil_eq_iff, actStab_apply_val, Subgroup.mem_bot, mul_inv_eq_one]
  change l * g * l⁻¹ = g
  have hc := Subgroup.mem_centralizer_iff.1 hgC l hlL
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_conjSubgroup_preTil_fixV {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (c : S168e3Ctx D ⊥ V L hV) (hs : s15 D.M ⊥ V hV L = 1)
    {m : G} (hm : m ∈ D.M) :
    conjSubgroup (preTil ⊥ V hV (fixV (lBar ⊥ V hV L))) m =
      preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) :=
  conjSubgroup_eq_iff_mem_normalizer.mpr
    (TwelveSeventeen.le_normalizer_preTil hV (s168e3_star_le_stabTil c)
      (s168e3_star_stableUnder_fixV c hs) hm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_preTil_fixV_le_inf {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (c : S168e3Ctx D ⊥ V L hV) (_hs : s15 D.M ⊥ V hV L = 1) :
    preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) ≤ V ⊓ centralizer (L : Set G) := by
  refine le_inf (preTil_le ⊥ V hV _) fun g hg => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro l hlL
  have hgV : g ∈ V := preTil_le ⊥ V hV _ hg
  have hq : mkTil ⊥ V hV (IntMod.mk hV ⟨g, hgV⟩) ∈ fixV (lBar ⊥ V hV L) :=
    (mem_preTil_iff_of_mem ⊥ V hV _ hgV).1 hg
  have hlM : l ∈ D.M := c.setting.hyp151.le hlL
  have hls : l ∈ stabTil ⊥ V := s168e3_star_le_stabTil c hlM
  have hfix := (mem_fixV.1 hq) (actTil ⊥ V hV ⟨l, hls⟩)
    (actTil_mem_barSub ⊥ V hV hlL hls)
  rw [actTil_mk, mkTil_eq_iff, actStab_apply_val, Subgroup.mem_bot, mul_inv_eq_one] at hfix
  change l * g * l⁻¹ = g at hfix
  exact (mul_inv_eq_iff_eq_mul).1 hfix

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s168e3_star_v1Sub_eq_preTil_fixV {D : Data G} {V L : Subgroup G}
    {hV : IsElemAbelian 2 V} (c : S168e3Ctx D ⊥ V L hV) (hs : s15 D.M ⊥ V hV L = 1) :
    v1Sub D.M ⊥ V hV L = preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) := by
  have hw := s168e3_star_wSub_eq c hs
  have hV₁ := v1Sub_of_eq_bot D.M ⊥ V hV L rfl
  rw [hw] at hV₁
  rw [hV₁]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m => ?_
    calc conjSubgroup (V ⊓ centralizer (L : Set G)) (m : G)
        ≤ conjSubgroup (preTil ⊥ V hV (fixV (lBar ⊥ V hV L))) (m : G) :=
          Subgroup.map_mono (s168e3_star_inf_le_preTil_fixV c hs)
      _ = preTil ⊥ V hV (fixV (lBar ⊥ V hV L)) :=
          s168e3_star_conjSubgroup_preTil_fixV c hs m.2
  · calc preTil ⊥ V hV (fixV (lBar ⊥ V hV L))
        ≤ V ⊓ centralizer (L : Set G) := s168e3_star_preTil_fixV_le_inf c hs
      _ = conjSubgroup (V ⊓ centralizer (L : Set G)) 1 := (conjSubgroup_one _).symm
      _ ≤ ⨆ m : D.M, conjSubgroup (V ⊓ centralizer (L : Set G)) (m : G) := by
          simpa [conjSubgroup_one] using
            (le_iSup (fun m : D.M =>
              conjSubgroup (V ⊓ centralizer (L : Set G)) (m : G)) (1 : D.M))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
