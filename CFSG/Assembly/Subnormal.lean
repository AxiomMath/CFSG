module

public import CFSG.Assembly.Defs
public import CFSG.Open.Defs

public section

namespace CFSG.Assembly

variable {G G' : Type*} [Group G] [Group G']

theorem isSubnormal_iff_open {H K : Subgroup G} : IsSubnormal H K ↔ CFSG.Open.IsSubnormal H K := by
  constructor
  · intro h
    induction h with
    | refl H => exact .refl H
    | step hHM hN _ ih => exact .step hHM hN ih
  · intro h
    induction h with
    | refl H => exact .refl H
    | step hHM hN _ ih => exact .step hHM hN ih

namespace IsSubnormal

theorem le {H K : Subgroup G} (h : IsSubnormal H K) : H ≤ K := by
  induction h with
  | refl => exact le_rfl
  | step hle _ _ ih => exact hle.trans ih

theorem trans {L M K : Subgroup G} (hLM : IsSubnormal L M) (hMK : IsSubnormal M K) :
    IsSubnormal L K := by
  induction hLM with
  | refl => exact hMK
  | step hle hnormal _ ih => exact .step hle hnormal (ih hMK)

theorem map (f : G →* G') {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (H.map f) (K.map f) := by
  induction h with
  | refl => exact .refl _
  | @step H M K hle hnormal _ ih =>
    refine .step (Subgroup.map_mono hle) ?_ ih
    rw [Subgroup.normal_subgroupOf_iff (Subgroup.map_mono hle)]
    rintro _ _ ⟨h, hh, rfl⟩ ⟨m, hm, rfl⟩
    rw [Subgroup.normal_subgroupOf_iff hle] at hnormal
    exact ⟨m * h * m⁻¹, hnormal h m hh hm, by simp⟩

theorem comap (f : G →* G') {H K : Subgroup G'} (h : IsSubnormal H K) :
    IsSubnormal (H.comap f) (K.comap f) := by
  induction h with
  | refl => exact .refl _
  | @step H M K hle hnormal _ ih =>
    refine .step (Subgroup.comap_mono hle) ?_ ih
    rw [Subgroup.normal_subgroupOf_iff (Subgroup.comap_mono hle)]
    intro h m hh hm
    rw [Subgroup.normal_subgroupOf_iff hle] at hnormal
    change f (m * h * m⁻¹) ∈ H
    rw [map_mul, map_mul, map_inv]
    exact hnormal _ _ hh hm

theorem inf {L K : Subgroup G} (h : IsSubnormal L K) (H : Subgroup G) :
    IsSubnormal (L ⊓ H) (K ⊓ H) := by
  induction h with
  | refl => exact .refl _
  | @step L M K hle hnormal _ ih =>
    refine .step (inf_le_inf_right H hle) ?_ ih
    rw [Subgroup.normal_subgroupOf_iff (inf_le_inf_right H hle)]
    intro x g hx hg
    exact ⟨(Subgroup.normal_subgroupOf_iff hle).1 hnormal x g hx.1 hg.1,
      H.mul_mem (H.mul_mem hg.2 hx.2) (H.inv_mem hg.2)⟩

theorem subgroupOf {L K : Subgroup G} (h : IsSubnormal L K) : (L.subgroupOf K).IsSubnormal := by
  induction h with
  | refl H =>
    rw [Subgroup.subgroupOf_self]
    exact Subgroup.IsSubnormal.top
  | @step L M K hle hnormal _ ih =>
    have hle' : L.subgroupOf K ≤ M.subgroupOf K := Subgroup.comap_mono hle
    refine Subgroup.IsSubnormal.step (L.subgroupOf K) (M.subgroupOf K) hle' ih ?_
    rw [Subgroup.normal_subgroupOf_iff hle']
    intro x g hx hg
    exact (Subgroup.normal_subgroupOf_iff hle).1 hnormal x g hx hg

theorem of_mathlib {L : Subgroup G} (h : L.IsSubnormal) : IsSubnormal L ⊤ := by
  induction h with
  | top => exact .refl ⊤
  | step lower upper hle _ hnormal ih => exact .step hle hnormal ih

theorem mathlib {L K : Subgroup G} (h : IsSubnormal L K) (hK : K.IsSubnormal) :
    L.IsSubnormal := by
  induction h with
  | refl => exact hK
  | @step L M K hle hnormal _ ih => exact Subgroup.IsSubnormal.step L M hle (ih hK) hnormal

theorem top_iff {L : Subgroup G} : IsSubnormal L ⊤ ↔ L.IsSubnormal :=
  ⟨fun h => h.mathlib Subgroup.IsSubnormal.top, of_mathlib⟩

theorem iff_subgroupOf {L K : Subgroup G} (hLK : L ≤ K) :
    IsSubnormal L K ↔ (L.subgroupOf K).IsSubnormal := by
  refine ⟨subgroupOf, fun h => ?_⟩
  simpa only [Subgroup.map_subgroupOf_eq_of_le hLK, Subgroup.map_top, Subgroup.range_subtype]
    using (of_mathlib h).map K.subtype

theorem eq_bot_or_eq_of_isSimpleGroup {K H : Subgroup G} (h : IsSubnormal K H)
    (hH : IsSimpleGroup H) : K = ⊥ ∨ K = H := by
  rcases Subgroup.IsSubnormal.eq_bot_or_top_of_isSimpleGroup hH h.subgroupOf with h1 | h1
  · exact Or.inl ((Subgroup.subgroupOf_eq_bot.1 h1).eq_bot_of_le h.le)
  · exact Or.inr (le_antisymm h.le (Subgroup.subgroupOf_eq_top.1 h1))

theorem eq_bot_or_top [IsSimpleGroup G] {H : Subgroup G} (h : IsSubnormal H ⊤) :
    H = ⊥ ∨ H = ⊤ :=
  Subgroup.IsSubnormal.eq_bot_or_top_of_isSimpleGroup inferInstance (top_iff.1 h)

theorem inf_of_le {H K L : Subgroup G} (h : IsSubnormal H K) (hL : L ≤ K) :
    IsSubnormal (H ⊓ L) L := by
  have h' := h.inf L
  rwa [inf_eq_right.2 hL] at h'

end IsSubnormal

theorem isComponentOf_iff_open {L K : Subgroup G} :
    IsComponentOf L K ↔ CFSG.Open.IsComponentOf L K :=
  and_congr_right' (and_congr_left' isSubnormal_iff_open)

theorem IsComponentOf.of_le_of_le {L K H : Subgroup G} (hL : IsComponentOf L K) (hLH : L ≤ H)
    (hHK : H ≤ K) : IsComponentOf L H := by
  refine ⟨hLH, ?_, hL.2.2⟩
  have h := hL.2.1.inf H
  rwa [inf_eq_left.2 hLH, inf_eq_right.2 hHK] at h

end CFSG.Assembly

namespace CFSG.Open.IsSubnormal

open CFSG.Assembly (isSubnormal_iff_open)

variable {G G' : Type*} [Group G] [Group G']

theorem le {H K : Subgroup G} (h : IsSubnormal H K) : H ≤ K :=
  (isSubnormal_iff_open.2 h).le

theorem trans {L M K : Subgroup G} (hLM : IsSubnormal L M) (hMK : IsSubnormal M K) :
    IsSubnormal L K :=
  isSubnormal_iff_open.1 ((isSubnormal_iff_open.2 hLM).trans (isSubnormal_iff_open.2 hMK))

theorem map (f : G →* G') {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (H.map f) (K.map f) :=
  isSubnormal_iff_open.1 ((isSubnormal_iff_open.2 h).map f)

theorem comap (f : G →* G') {H K : Subgroup G'} (h : IsSubnormal H K) :
    IsSubnormal (H.comap f) (K.comap f) :=
  isSubnormal_iff_open.1 ((isSubnormal_iff_open.2 h).comap f)

theorem inf {L K : Subgroup G} (h : IsSubnormal L K) (H : Subgroup G) :
    IsSubnormal (L ⊓ H) (K ⊓ H) :=
  isSubnormal_iff_open.1 ((isSubnormal_iff_open.2 h).inf H)

theorem subgroupOf {L K : Subgroup G} (h : IsSubnormal L K) : (L.subgroupOf K).IsSubnormal :=
  (isSubnormal_iff_open.2 h).subgroupOf

theorem of_mathlib {L : Subgroup G} (h : L.IsSubnormal) : IsSubnormal L ⊤ :=
  isSubnormal_iff_open.1 (Assembly.IsSubnormal.of_mathlib h)

theorem mathlib {L K : Subgroup G} (h : IsSubnormal L K) (hK : K.IsSubnormal) :
    L.IsSubnormal :=
  (isSubnormal_iff_open.2 h).mathlib hK

theorem top_iff {L : Subgroup G} : IsSubnormal L ⊤ ↔ L.IsSubnormal :=
  isSubnormal_iff_open.symm.trans Assembly.IsSubnormal.top_iff

theorem iff_subgroupOf {L K : Subgroup G} (hLK : L ≤ K) :
    IsSubnormal L K ↔ (L.subgroupOf K).IsSubnormal :=
  isSubnormal_iff_open.symm.trans (Assembly.IsSubnormal.iff_subgroupOf hLK)

theorem eq_bot_or_eq_of_isSimpleGroup {K H : Subgroup G} (h : IsSubnormal K H)
    (hH : IsSimpleGroup H) : K = ⊥ ∨ K = H :=
  (isSubnormal_iff_open.2 h).eq_bot_or_eq_of_isSimpleGroup hH

theorem eq_bot_or_top [IsSimpleGroup G] {H : Subgroup G} (h : IsSubnormal H ⊤) :
    H = ⊥ ∨ H = ⊤ :=
  (isSubnormal_iff_open.2 h).eq_bot_or_top

theorem inf_of_le {H K L : Subgroup G} (h : IsSubnormal H K) (hL : L ≤ K) :
    IsSubnormal (H ⊓ L) L :=
  isSubnormal_iff_open.1 ((isSubnormal_iff_open.2 h).inf_of_le hL)

end CFSG.Open.IsSubnormal


namespace CFSG

variable {G H : Type*} [Group G] [Group H]

theorem Open.IsQuasisimple.of_mulEquiv (e : G ≃* H) (h : Open.IsQuasisimple H) :
    Open.IsQuasisimple G := by
  have : Group.IsPerfect H := ⟨h.1⟩
  have : IsSimpleGroup (H ⧸ Subgroup.center H) := h.2
  have hperfect : Group.IsPerfect G :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact ⟨hperfect.commutator_eq_top,
    (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e
      (Subgroup.map_center_eq e)).isSimpleGroup⟩

theorem Open.IsQuasisimple.congr (e : G ≃* H) : Open.IsQuasisimple G ↔ Open.IsQuasisimple H :=
  ⟨fun h => h.of_mulEquiv e.symm, fun h => h.of_mulEquiv e⟩

theorem Assembly.IsQuasisimple.of_mulEquiv (e : G ≃* H) (h : Assembly.IsQuasisimple H) :
    Assembly.IsQuasisimple G :=
  Open.IsQuasisimple.of_mulEquiv e h

theorem Assembly.IsQuasisimple.congr (e : G ≃* H) :
    Assembly.IsQuasisimple G ↔ Assembly.IsQuasisimple H :=
  Open.IsQuasisimple.congr e

end CFSG

end

namespace CFSG.Quasithin.A3
open CFSG.Open
variable {G : Type*} [Group G]

public theorem subnormal_inf_right {H K : Subgroup G} (h : IsSubnormal H K) :
    ∀ {L : Subgroup G}, L ≤ K → IsSubnormal (H ⊓ L) L :=
  fun hL => h.inf_of_le hL

end CFSG.Quasithin.A3

namespace CFSG.Quasithin.G11.Comp
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.L32A.isSubnormal_of_open_top {H : Subgroup G} (h : CFSG.Open.IsSubnormal H ⊤) : H.IsSubnormal :=
  CFSG.Open.IsSubnormal.top_iff.1 h

end CFSG.Quasithin.G11.Comp

namespace CFSG.CGT.Foote82
open CFSG.Open
open scoped commutatorElement Pointwise
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.StandardType.TwE6Coroot.isComponentOf_map_conj' {L X : Subgroup Γ} (hL : IsComponentOf L X) (k : Γ) :
    IsComponentOf (L.map (MulAut.conj k).toMonoidHom) (X.map (MulAut.conj k).toMonoidHom) :=
  ⟨Subgroup.map_mono hL.1, hL.2.1.map _,
    CFSG.Open.IsQuasisimple.of_mulEquiv
      (L.equivMapOfInjective _ (MulAut.conj k).injective).symm hL.2.2⟩

end CFSG.CGT.Foote82

namespace CFSG.Quasithin.He9.W5
open CFSG.Open

public theorem _root_.CFSG.Quasithin.H13.eq_bot_or_eq_of_subnormal_simple {G : Type*} [Group G] {A K : Subgroup G} (hA : IsSimpleGroup ↥A)
    (h : IsSubnormal K A) : K = ⊥ ∨ K = A :=
  h.eq_bot_or_eq_of_isSimpleGroup hA

end CFSG.Quasithin.He9.W5

namespace CFSG.QuasithinUnique.Vol2Native.L239
open CFSG.Open

public theorem isSubnormal_of_simple {A : Type*} [Group A] [IsSimpleGroup A] {H K : Subgroup A}
    (h : IsSubnormal H K) (hK : K = ⊥ ∨ K = ⊤) : H = ⊥ ∨ H = ⊤ :=
  by
    rcases hK with rfl | rfl
    · exact Or.inl (le_bot_iff.1 h.le)
    · exact h.eq_bot_or_top

end CFSG.QuasithinUnique.Vol2Native.L239

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem normal_big_of_not_L3_aux_comp {Y : Type} [Group Y] {Ls Js : Subgroup Y}
    (hLs : CFSG.Open.IsComponentOf Ls ⊤) (hle : Ls ≤ Js) :
    CFSG.Open.IsComponentOf (Ls.subgroupOf Js) (⊤ : Subgroup ↥Js) := by
  obtain ⟨-, hsub, hqs⟩ := hLs
  refine ⟨le_top, ?_, ?_⟩
  · have hJ : CFSG.Open.IsSubnormal Ls Js := by
      have h := hsub.inf_of_le (le_top : Js ≤ ⊤)
      rwa [inf_eq_left.2 hle] at h
    exact CFSG.Open.IsSubnormal.of_mathlib hJ.subgroupOf
  · exact CFSG.Open.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle) hqs

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.StandardType

public theorem dictTr_isComponentOf_comap {X' Y' : Type*} [Group X'] [Group Y']
    (φ : X' →* Y') (hφ : Function.Injective φ) {F : Subgroup X'} {L : Subgroup Y'}
    (hL : CFSG.Open.IsComponentOf L (F.map φ)) :
    CFSG.Open.IsComponentOf (L.comap φ) F := by
  obtain ⟨hLK, hsub, hq⟩ := hL
  have hLr : L ≤ φ.range := hLK.trans (Subgroup.map_le_range φ F)
  have hLmap : (L.comap φ).map φ = L := Subgroup.map_comap_eq_self hLr
  have hcomapF : (F.map φ).comap φ = F := Subgroup.comap_map_eq_self_of_injective hφ F
  have hLF : L.comap φ ≤ F := by
    have h1 : L.comap φ ≤ (F.map φ).comap φ := Subgroup.comap_mono hLK
    rwa [hcomapF] at h1
  have hsubF : CFSG.Open.IsSubnormal (L.comap φ) F := by
    have h1 := CFSG.Open.IsSubnormal.comap φ hsub
    rwa [hcomapF] at h1
  have e : ↥(L.comap φ) ≃* ↥L :=
    (Subgroup.equivMapOfInjective (L.comap φ) φ hφ).trans (MulEquiv.subgroupCongr hLmap)
  exact ⟨hLF, hsubF, CFSG.Open.IsQuasisimple.of_mulEquiv e hq⟩

end CFSG.StandardType

namespace CFSG.Quasithin.A3
open CFSG.Open
variable {G : Type*} [Group G]

public theorem subnormal_map {G' : Type*} [Group G'] (f : G →* G') {H K : Subgroup G}
    (h : IsSubnormal H K) : IsSubnormal (H.map f) (K.map f) :=
  h.map f

end CFSG.Quasithin.A3

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec19.Item194Proof
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.M.isSubnormal_subgroupOf_top' {M Y : Subgroup G} (hY : CFSG.Open.IsSubnormal Y M) :
    (Y.subgroupOf M).IsSubnormal := by
  have h := Open.IsSubnormal.comap M.subtype hY
  have hM : M.comap M.subtype = ⊤ := Subgroup.subgroupOf_self M
  rw [hM] at h
  exact Open.IsSubnormal.mathlib h
    Subgroup.IsSubnormal.top

end CFSG.RankThree.PartTwo.Sec19.Item194Proof

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp
open CFSG.Open
variable {G : Type*} [Group G]

public theorem mathlibSubnormal_of_open_top {H : Subgroup G} (h : CFSG.Open.IsSubnormal H ⊤) :
    H.IsSubnormal :=
  CFSG.Open.IsSubnormal.top_iff.1 h

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent.TwoComp

namespace CFSG.AGLEmbeddingD2.Tits.GN516
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isSubnormal_of_mathlib {H K : Subgroup G} (hKH : K ≤ H)
    (h : (K.subgroupOf H).IsSubnormal) : IsSubnormal K H :=
  (CFSG.Open.IsSubnormal.iff_subgroupOf hKH).2 h

end CFSG.AGLEmbeddingD2.Tits.GN516

namespace CFSG.CGT.PushingUpLit.BHS6
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.ClassicalInvolution.Q3.isSubnormal_subgroupOf_unary {X K : Subgroup Γ} (h : CFSG.Open.IsSubnormal K X) :
    (K.subgroupOf X).IsSubnormal :=
  CFSG.Open.IsSubnormal.subgroupOf h

end CFSG.CGT.PushingUpLit.BHS6

namespace CFSG.StandardType.TableCRes
open CFSG.Assembly

public theorem _root_.CFSG.StandardType.QTwo.plh_isComponentOf_subgroupOf_top {X : Type*} [Group X] {A K : Subgroup X}
    (h : IsComponentOf A K) : CFSG.Open.IsComponentOf (A.subgroupOf K) ⊤ := by
  refine ⟨le_top, CFSG.Open.IsSubnormal.of_mathlib h.2.1.subgroupOf, ?_⟩
  exact CFSG.Assembly.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe h.1) h.2.2

end CFSG.StandardType.TableCRes

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.fourFive_isComponentOf_map {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {L K : Subgroup G} (h : CFSG.Open.IsComponentOf L K) :
    CFSG.Open.IsComponentOf (L.map e.toMonoidHom) (K.map e.toMonoidHom) := by
  obtain ⟨hLK, hsub, hq⟩ := h
  exact ⟨Subgroup.map_mono hLK, hsub.map e.toMonoidHom,
    CFSG.Open.IsQuasisimple.of_mulEquiv
      (Subgroup.equivMapOfInjective L e.toMonoidHom e.injective).symm hq⟩

end CFSG

namespace CFSG.Goldschmidt.G3a

public theorem open_isSubnormal_comap {Y Z : Type*} [Group Y] [Group Z] (f : Z →* Y)
    {M N : Subgroup Y} (h : CFSG.Open.IsSubnormal M N) :
    CFSG.Open.IsSubnormal (M.comap f) (N.comap f) :=
  h.comap f

end CFSG.Goldschmidt.G3a

namespace CFSG.LocalAnalysis.GLTheoremA.S12
open CFSG.Open
open scoped commutatorElement

end CFSG.LocalAnalysis.GLTheoremA.S12

namespace CFSG.CGT.Foote82.BranchAAux
open CFSG.Open

public theorem isComponentOf_subgroupOf_of {Γ : Type*} [Group Γ] {Q H G : Subgroup Γ}
    (hQ : IsComponentOf Q H) (hQG : Q ≤ G) : IsComponentOf (Q.subgroupOf G) (H.subgroupOf G) :=
  ⟨Subgroup.comap_mono hQ.1, hQ.2.1.comap G.subtype,
    CFSG.Open.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hQG) hQ.2.2⟩

end CFSG.CGT.Foote82.BranchAAux

namespace CFSG.Goldschmidt
open CFSG.Open
open scoped commutatorElement

public theorem isComponentOf_top_of {Q : Type*} [Group Q] (hq : CFSG.Open.IsQuasisimple Q) :
    IsComponentOf (⊤ : Subgroup Q) ⊤ :=
  ⟨le_rfl, CFSG.Open.IsSubnormal.refl ⊤, Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv hq⟩

end CFSG.Goldschmidt

namespace CFSG.Goldschmidt
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.open_isSubnormal_of_subnormal {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    (h : (H.subgroupOf K).IsSubnormal) : CFSG.Open.IsSubnormal H K := by
  have h1 := IsSubnormal.map K.subtype (IsSubnormal.of_mathlib h)
  rwa [Subgroup.map_subgroupOf_eq_of_le hHK, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h1

end CFSG.Goldschmidt

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.StandardType.pjb_isComponentOf_subgroupOf {H : Type} [Group H] {J K X : Subgroup H} (hKJ : K ≤ J)
    (hK : IsComponentOf K X) : IsComponentOf (K.subgroupOf J) (X.subgroupOf J) := by
  refine ⟨fun y hy => hK.1 hy, ?_, ?_⟩
  · exact CFSG.Open.IsSubnormal.comap J.subtype hK.2.1
  · have hiso : ↥(K.subgroupOf J) ≃* ↥K := Subgroup.subgroupOfEquivOfLe hKJ
    exact (IsQuasisimple.congr hiso).mpr hK.2.2

end CFSG.LocalAnalysis.GLTheoremA.HSubT

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm
open CFSG.Open
open Subgroup
variable {Z : Type} [Group Z] [Finite Z]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P64Asm

namespace CFSG.ClassicalInvolution.A7Q.Vertex
open CFSG.Open
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.a7s_isSubnormal_of_open {M K : Subgroup G} (h : IsSubnormal M K) (hK : K.IsSubnormal) :
    M.IsSubnormal :=
  h.mathlib hK

end CFSG.ClassicalInvolution.A7Q.Vertex

namespace CFSG.ComponentClassification.GSThmB.Eight2.Three
open CFSG
open Subgroup
open scoped MatrixGroups
variable {X : Type} [Group X]

public theorem _root_.CFSG.ClassicalInvolution.Q3.exc3_isSubnormal_subgroupOf {N C : Subgroup X} (h : Open.IsSubnormal N C) :
    (N.subgroupOf C).IsSubnormal :=
  h.subgroupOf

end CFSG.ComponentClassification.GSThmB.Eight2.Three

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT
open CFSG.Open

public theorem _root_.CFSG.RankThree.GF2n.Tim77.cor2Beta_b4_isComponentOf_top {G : Type} [Group G] {L X : Subgroup G}
    (h : IsComponentOf L X) : IsComponentOf (L.subgroupOf X) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · exact CFSG.Open.IsSubnormal.of_mathlib (h.2.1.subgroupOf)
  · have hiso : ↥(L.subgroupOf X) ≃* ↥L := Subgroup.subgroupOfEquivOfLe h.1
    exact (CFSG.Open.IsQuasisimple.congr hiso).mpr h.2.2

end CFSG.LocalAnalysis.GLTheoremA.HSubT

namespace CFSG.Quasithin.H13.L14413
open CFSG.Open
open scoped IsMulCommutative

public theorem subnormal_eq_bot_or_top {S : Type*} [Group S] [IsSimpleGroup S] {A B : Subgroup S}
    (h : IsSubnormal A B) (hB : B = ⊤) : A = ⊥ ∨ A = ⊤ :=
  by subst hB; exact h.eq_bot_or_top

end CFSG.Quasithin.H13.L14413

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup

public theorem isComponentOf_of_normal_inf {G : Type*} [Group G] {T H B : Subgroup G} (hT : T.Normal)
    (hB : CFSG.Assembly.IsComponentOf B (T ⊓ H)) : CFSG.Assembly.IsComponentOf B H := by
  refine ⟨hB.1.trans inf_le_right, Assembly.IsSubnormal.trans hB.2.1
    (CFSG.Assembly.IsSubnormal.step inf_le_right ?_ (CFSG.Assembly.IsSubnormal.refl H)), hB.2.2⟩
  rw [inf_subgroupOf_right]
  exact hT.subgroupOf H

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.StandardType
open CFSG.Assembly

public theorem isComponentOf_subgroupOf_aux {Γ : Type*} [Group Γ] {A K H : Subgroup Γ}
    (h : IsComponentOf A K) (hAH : A ≤ H) :
    IsComponentOf (A.subgroupOf H) (K.subgroupOf H) := by
  refine ⟨Subgroup.subgroupOf_mono H h.1, ?_, ?_⟩
  · simpa only [Subgroup.subgroupOf] using h.2.1.comap H.subtype
  · exact CFSG.Assembly.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hAH) h.2.2

end CFSG.StandardType

namespace CFSG.CGT.Foote82.BAS
open CFSG.Open
open scoped Matrix

end CFSG.CGT.Foote82.BAS

namespace CFSG.StandardType

public theorem ggRCS_isComponentOf_map_mulAut {A : Type} [Group A] (α : MulAut A) {C : Subgroup A}
    (hC : CFSG.Open.IsComponentOf C ⊤) :
    CFSG.Open.IsComponentOf (C.map α.toMonoidHom) ⊤ := by
  have hsub : CFSG.Open.IsSubnormal (C.map α.toMonoidHom) ⊤ := by
    have h := hC.2.1.map α.toMonoidHom
    rwa [Subgroup.map_top_of_surjective α.toMonoidHom α.surjective] at h
  have hq : CFSG.Open.IsQuasisimple ↥(C.map α.toMonoidHom) :=
    Open.IsQuasisimple.of_mulEquiv
      (C.equivMapOfInjective α.toMonoidHom α.injective).symm hC.2.2
  exact ⟨le_top, hsub, hq⟩

end CFSG.StandardType

namespace CFSG.Quasithin.RonanF615

public theorem _root_.CFSG.ASVolI.burnside_isComponentOf_subgroupOf {X : Type*} [Group X] {H L : Subgroup X}
    (h : CFSG.Open.IsComponentOf L H) : CFSG.Open.IsComponentOf (L.subgroupOf H) ⊤ :=
  ⟨le_top, CFSG.Open.IsSubnormal.of_mathlib h.2.1.subgroupOf,
    CFSG.Open.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe h.1) h.2.2⟩

end CFSG.Quasithin.RonanF615

namespace CFSG.StandardType.LayerCores
open CFSG.Assembly
variable {G : Type*} [Group G] {G' : Type*} [Group G']

public theorem ggSubnormal_map (f : G →* G') {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (H.map f) (K.map f) :=
  h.map f

end CFSG.StandardType.LayerCores

namespace CFSG.StandardType.LayerCores
open CFSG.Assembly
variable {G : Type*} [Group G] {G' : Type*} [Group G']

public theorem ggSubnormal_comap (f : G →* G') {H K : Subgroup G'} (h : IsSubnormal H K) :
    IsSubnormal (H.comap f) (K.comap f) :=
  h.comap f

end CFSG.StandardType.LayerCores

namespace CFSG.LocalAnalysis.GLTheoremA.S172B.Cent

end CFSG.LocalAnalysis.GLTheoremA.S172B.Cent

namespace CFSG.StandardType.ClassicalPosition
open CFSG.Assembly

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType
variable {A : Type} [Group A]

public theorem ggRCS_isComponentOf_map_subtype {V : Subgroup A} {E : Subgroup ↥V}
    (hE : CFSG.Open.IsComponentOf E ⊤) :
    CFSG.Open.IsComponentOf (E.map V.subtype) V := by
  have htop : Subgroup.map V.subtype (⊤ : Subgroup ↥V) = V := by
    rw [← Subgroup.subgroupOf_self V, Subgroup.map_subgroupOf_eq_of_le le_rfl]
  have hsub : CFSG.Assembly.IsSubnormal (E.map V.subtype) V := by
    have h := (CFSG.Assembly.isSubnormal_iff_open).2 hE.2.1
    have hm := h.map V.subtype
    rwa [htop] at hm
  have hq : CFSG.Open.IsQuasisimple ↥(E.map V.subtype) :=
    (CFSG.Open.IsQuasisimple.congr
      (Subgroup.equivMapOfInjective E V.subtype V.subtype_injective)).mp hE.2.2
  exact ⟨Subgroup.map_subtype_le E, (CFSG.Assembly.isSubnormal_iff_open).1 hsub, hq⟩

end CFSG.StandardType

namespace CFSG.LocalAnalysis.GLTheoremA.S11

public theorem y10xD_comp_top {Γ : Type} [Group Γ] {X L : Subgroup Γ}
    (hL : CFSG.Open.IsComponentOf L X) : CFSG.Open.IsComponentOf (L.subgroupOf X) ⊤ := by
  obtain ⟨hLX, hsub, hq⟩ := hL
  exact ⟨le_top, CFSG.Open.IsSubnormal.top_iff.2 hsub.subgroupOf,
    CFSG.Open.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hLX) hq⟩

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc.E6

public theorem assembly_isSubnormal {G : Type*} [Group G] {H K : Subgroup G}
    (h : CFSG.Assembly.IsSubnormal H K) : CFSG.Open.IsSubnormal H K := by
  induction h with
  | refl H => exact .refl _
  | step hHM hN _ ih => exact .step hHM hN ih

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.X1Exc.E6

namespace CFSG.StandardType
open CFSG.Assembly

public theorem isComponentOf_of_map_map {H G : Type*} [Group H] [Group G]
    (f : H →* G) (hf : Function.Injective f) (L K : Subgroup H)
    (h : IsComponentOf (L.map f) (K.map f)) : IsComponentOf L K := by
  obtain ⟨hle, hsub, hq⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, hfk⟩ := Subgroup.mem_map.mp (hle (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩))
    rwa [hf hfk] at hk
  · have h' := hsub.comap f
    rwa [Subgroup.comap_map_eq_self_of_injective hf L,
      Subgroup.comap_map_eq_self_of_injective hf K] at h'
  · exact (CFSG.Assembly.IsQuasisimple.congr (L.equivMapOfInjective f hf)).2 hq

end CFSG.StandardType

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem perfect_le_normalizer_component_aux4 {Y : Type} [Group Y] (Chat : Subgroup Y) [Chat.Normal]
    {K : Subgroup Y} (hK : CFSG.Open.IsComponentOf K Chat) : CFSG.Open.IsComponentOf K ⊤ :=
  ⟨le_top, hK.2.1.trans (CFSG.Open.IsSubnormal.step le_top inferInstance
    (CFSG.Open.IsSubnormal.refl ⊤)), hK.2.2⟩

end CFSG.LocalAnalysis.RankThreeUC.S15

namespace CFSG.StandardType.SporadicShape
open CFSG
open CFSG.Assembly

public theorem gkbf_isComponent_conj {W : Type} [Group W] {H : Subgroup W} {L : Subgroup W}
    (hL : IsComponentOf L H) {x : W} (hx : x ∈ H) :
    IsComponentOf (L.map (MulAut.conj x).toMonoidHom) H := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.mp hy
    have hxl : x * l * x⁻¹ ∈ H := H.mul_mem (H.mul_mem hx (hL.1 hl)) (H.inv_mem hx)
    simpa [MulAut.conj_apply] using hxl
  · have hmap := hL.2.1.map (MulAut.conj x).toMonoidHom
    have hfix : H.map (MulAut.conj x).toMonoidHom = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hx)
    rwa [hfix] at hmap
  · exact CFSG.Assembly.IsQuasisimple.of_mulEquiv
      (L.equivMapOfInjective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective).symm hL.2.2

end CFSG.StandardType.SporadicShape

namespace CFSG.StandardType.TableBSymp
open CFSG.Assembly
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.Id2519.assemblySubnormal_of_normal {A B C : Subgroup G} (hAB : IsSubnormal A B) (hBC : B ≤ C)
    (hn : (B.subgroupOf C).Normal) : IsSubnormal A C :=
  hAB.trans (.step hBC hn (.refl C))

end CFSG.StandardType.TableBSymp

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

public theorem k328dps2_comp_map {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) {L K : Subgroup G} (h : CFSG.Assembly.IsComponentOf L K) :
    CFSG.Assembly.IsComponentOf (L.map f) (K.map f) :=
  ⟨Subgroup.map_mono h.1, CFSG.Assembly.IsSubnormal.map f h.2.1,
    (CFSG.Assembly.IsQuasisimple.congr (L.equivMapOfInjective f hf)).1 h.2.2⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.K328

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isComponentOf_map_conj_crit {C K : Subgroup G} (hK : IsComponentOf K C) {c : G}
    (hc : c ∈ C) : IsComponentOf (K.map (MulAut.conj c).toMonoidHom) C := by
  have hC : C.map (MulAut.conj c).toMonoidHom = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact C.mul_mem (C.mul_mem hc hy) (C.inv_mem hc)
    · intro hx
      refine ⟨c⁻¹ * x * c, C.mul_mem (C.mul_mem (C.inv_mem hc) hx) hc, ?_⟩
      simp [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hC]
    exact Subgroup.map_mono hK.1
  · have := hK.2.1.map (MulAut.conj c).toMonoidHom
    rwa [hC] at this
  · exact CFSG.Open.IsQuasisimple.of_mulEquiv
      (K.equivMapOfInjective _ (MulAut.conj c).injective).symm hK.2.2

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.Goldschmidt.G37

end CFSG.Goldschmidt.G37

namespace CFSG.Quasithin.A3
open CFSG.Open
variable {G : Type*} [Group G]

public theorem subnormal_of_le_of_le {H K L : Subgroup G} (h : IsSubnormal H K) (hHL : H ≤ L)
    (hLK : L ≤ K) : IsSubnormal H L := by
  simpa [inf_eq_left.mpr hHL] using subnormal_inf_right h hLK

end CFSG.Quasithin.A3

namespace CFSG.HardMathSupport.Solomon.Coordinator.LyNoPumpup
open CFSG.Open
open scoped commutatorElement

public theorem _root_.S2MathAs3_1619Final.ltrspb3b_isComponentOf_map {G H : Type*} [Group G] [Group H] (φ : G ≃* H)
    {K C : Subgroup G} (h : IsComponentOf K C) :
    IsComponentOf (K.map φ.toMonoidHom) (C.map φ.toMonoidHom) :=
  ⟨Subgroup.map_mono h.1, h.2.1.map φ.toMonoidHom,
    CFSG.Open.IsQuasisimple.of_mulEquiv (K.equivMapOfInjective _ φ.injective).symm h.2.2⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LyNoPumpup

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs
open CFSG.Open

public theorem heis_isComponentOf_top {L : Type} [Group L] (hq : CFSG.Open.IsQuasisimple L) :
    IsComponentOf (⊤ : Subgroup L) ⊤ :=
  ⟨le_rfl, IsSubnormal.refl _,
    Open.IsQuasisimple.of_mulEquiv Subgroup.topEquiv hq⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

namespace CFSG.StandardType.LayerCC
open CFSG.Assembly
variable {G : Type*} [Group G]

public theorem _root_.CFSG.StandardType.ggIsSubnormal_of_le_of_le {A B D : Subgroup G} (h : IsSubnormal A B) (hAD : A ≤ D)
    (hDB : D ≤ B) : IsSubnormal A D := by
  have h1 := IsSubnormal.inf h D
  rwa [inf_eq_left.mpr hAD, inf_eq_right.mpr hDB] at h1

end CFSG.StandardType.LayerCC

namespace CFSG.CGT.Foote82
open CFSG.Open

public theorem isComponentOf_of_le_of_le {Γ : Type*} [Group Γ] {L K H : Subgroup Γ}
    (hL : IsComponentOf L K) (hLH : L ≤ H) (hHK : H ≤ K) : IsComponentOf L H :=
  CFSG.Assembly.isComponentOf_iff_open.1
    ((CFSG.Assembly.isComponentOf_iff_open.2 hL).of_le_of_le hLH hHK)

end CFSG.CGT.Foote82

namespace CFSG.Fischer.Classification.Recognition
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.isSubnormal_map_mulEquiv (φ : G ≃* H) {A B : Subgroup G} (h : IsSubnormal A B) :
    IsSubnormal (A.map φ.toMonoidHom) (B.map φ.toMonoidHom) :=
  CFSG.Open.IsSubnormal.map φ.toMonoidHom h

end CFSG.Fischer.Classification.Recognition

namespace CFSG.ComponentClassification.LBalance
open CFSG.Open
variable {G : Type*} [Group G]

public theorem subnormal_subgroupOf {L K : Subgroup G} (h : IsSubnormal L K) (Y : Subgroup G) :
    IsSubnormal (L.subgroupOf Y) (K.subgroupOf Y) :=
  h.comap Y.subtype

end CFSG.ComponentClassification.LBalance

namespace CFSG.Quasithin.B15P4
open CFSG.Open
open scoped commutatorElement
variable {M : Type*} [Group M]

public theorem isSubnormal_subgroupOf {L X : Subgroup M} (S : Subgroup M) (h : IsSubnormal L X) :
    IsSubnormal (L.subgroupOf S) (X.subgroupOf S) :=
  h.comap S.subtype

end CFSG.Quasithin.B15P4

namespace CFSG.StandardType.E6ThreeModel
open CFSG
open CFSG.Assembly

public theorem isComponentOf_map_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) {K L : Subgroup G}
    (h : IsComponentOf K L) : IsComponentOf (K.map f) (L.map f) := by
  obtain ⟨hKL, hs, hq⟩ := h
  exact ⟨Subgroup.map_mono hKL, CFSG.Assembly.IsSubnormal.map f hs,
    CFSG.Assembly.IsQuasisimple.of_mulEquiv (K.equivMapOfInjective f hf).symm hq⟩

end CFSG.StandardType.E6ThreeModel
