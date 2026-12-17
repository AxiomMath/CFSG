module

public import CFSG.Quasithin.Background.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin

open CFSG.Open

variable {G : Type*} [Group G]

theorem isElemAbelian_map_mulEquiv {p : ℕ} (φ : G ≃* G) {E : Subgroup G} :
    IsElemAbelian p (E.map φ.toMonoidHom) ↔ IsElemAbelian p E := by
  unfold IsElemAbelian
  rw [wsup_isMulCommutative_iff, wsup_isMulCommutative_iff]
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨fun x hx y hy => φ.injective ?_, fun x hx => φ.injective ?_⟩
    · simpa using hc (φ x) (Subgroup.mem_map_of_mem _ hx) (φ y) (Subgroup.mem_map_of_mem _ hy)
    · simpa using hp (φ x) (Subgroup.mem_map_of_mem _ hx)
  · rintro ⟨hc, hp⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp [← map_mul, hc x hx y hy]
    · rintro _ ⟨x, hx, rfl⟩
      simp [← map_pow, hp x hx]

theorem omegaOneOf_map_mulEquiv (φ : G ≃* G) (X : Subgroup G) :
    (omegaOneOf X).map φ.toMonoidHom = omegaOneOf (X.map φ.toMonoidHom) := by
  unfold omegaOneOf
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
    exact ⟨Subgroup.mem_map_of_mem _ hx, by simp [← map_pow, hx2]⟩
  · rintro ⟨⟨x, hx, rfl⟩, h2⟩
    refine ⟨x, ⟨hx, φ.injective ?_⟩, rfl⟩
    simpa using h2

theorem centerOf_map_mulEquiv (φ : G ≃* G) (X : Subgroup G) :
    (centerOf X).map φ.toMonoidHom = centerOf (X.map φ.toMonoidHom) := by
  unfold centerOf
  rw [Subgroup.map_inf _ _ _ φ.injective, map_centralizer_mulAut]

theorem omegaOneCenterOf_map_mulEquiv (φ : G ≃* G) (X : Subgroup G) :
    (omegaOneCenterOf X).map φ.toMonoidHom = omegaOneCenterOf (X.map φ.toMonoidHom) := by
  unfold omegaOneCenterOf
  rw [omegaOneOf_map_mulEquiv, centerOf_map_mulEquiv]

theorem isMaxElemAbelian_map_mulEquiv (φ : G ≃* G) {H A : Subgroup G} :
    IsMaxElemAbelian (H.map φ.toMonoidHom) (A.map φ.toMonoidHom) ↔ IsMaxElemAbelian H A := by
  unfold IsMaxElemAbelian
  rw [map_le_map_mulEquiv_iff, isElemAbelian_map_mulEquiv, QuasithinUnique.card_map_equiv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun B hB hBe => ?_⟩
    have := h3 (B.map φ.toMonoidHom) ((map_le_map_mulEquiv_iff φ).mpr hB)
      ((isElemAbelian_map_mulEquiv φ).mpr hBe)
    rwa [QuasithinUnique.card_map_equiv] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun B hB hBe => ?_⟩
    have hB' : B.map φ.symm.toMonoidHom ≤ H := by
      rw [← SignalizerFunctorTheorem.Glauberman.map_map_symm φ H]
      exact Subgroup.map_mono hB
    have hBe' : IsElemAbelian 2 (B.map φ.symm.toMonoidHom) := by
      rw [← isElemAbelian_map_mulEquiv φ, map_equiv_map_equiv_symm]
      exact hBe
    have := h3 _ hB' hBe'
    rwa [QuasithinUnique.card_map_equiv] at this

theorem thompsonJ_map_mulEquiv (φ : G ≃* G) (H : Subgroup G) :
    (thompsonJ H).map φ.toMonoidHom = thompsonJ (H.map φ.toMonoidHom) := by
  unfold thompsonJ
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine iSup₂_le fun A hA => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_iSup₂_of_le (f := fun (B : Subgroup G) (_ : IsMaxElemAbelian (H.map φ.toMonoidHom) B) => B)
      (A.map φ.toMonoidHom) ((isMaxElemAbelian_map_mulEquiv φ).mpr hA) le_rfl
  · refine iSup₂_le fun B hB => ?_
    have hB' : IsMaxElemAbelian H (B.map φ.symm.toMonoidHom) := by
      rw [← isMaxElemAbelian_map_mulEquiv φ, map_equiv_map_equiv_symm]
      exact hB
    rw [← map_equiv_map_equiv_symm φ B]
    exact Subgroup.map_mono (le_iSup₂_of_le
      (f := fun (A : Subgroup G) (_ : IsMaxElemAbelian H A) => A) _ hB' le_rfl)

theorem baum_map_mulEquiv (φ : G ≃* G) (H : Subgroup G) :
    (baum H).map φ.toMonoidHom = baum (H.map φ.toMonoidHom) := by
  unfold baum
  rw [Subgroup.map_inf _ _ _ φ.injective, map_centralizer_mulAut,
    omegaOneCenterOf_map_mulEquiv, thompsonJ_map_mulEquiv]

theorem normalizer_le_normalizer_of_map_mulEquiv {F : Subgroup G → Subgroup G}
    (hF : ∀ (φ : G ≃* G) (X : Subgroup G), (F X).map φ.toMonoidHom = F (X.map φ.toMonoidHom))
    (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) ≤ Subgroup.normalizer (F R : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have h := hF (MulAut.conj g) R
  rw [map_conj_eq_of_mem_normalizer' hg] at h
  intro x
  constructor
  · intro hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← h, Subgroup.mem_map_equiv] at hx
    simpa [mul_assoc] using hx

theorem normalizer_le_normalizer_thompsonJ (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) ≤ Subgroup.normalizer (thompsonJ R : Set G) :=
  normalizer_le_normalizer_of_map_mulEquiv thompsonJ_map_mulEquiv R

theorem normalizer_le_normalizer_baum (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) ≤ Subgroup.normalizer (baum R : Set G) :=
  normalizer_le_normalizer_of_map_mulEquiv baum_map_mulEquiv R

end CFSG.Quasithin

end

namespace CFSG.AGLEmbedding
open CFSG.Open
open CFSG.Quasithin

end CFSG.AGLEmbedding

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem pRank_two_map_mulEquiv151 (φ : G ≃* G) (H : Subgroup G) :
    CFSG.Open.pRank 2 (H.map φ.toMonoidHom) = CFSG.Open.pRank 2 H := by
  unfold CFSG.Open.pRank
  have key : ∀ (ψ : G ≃* G) (K : Subgroup G) (k : ℕ),
      (∃ E : Subgroup G, E ≤ K ∧ IsElemAbelian 2 E ∧ Nat.card E = 2 ^ k) →
      (∃ E : Subgroup G, E ≤ K.map ψ.toMonoidHom ∧ IsElemAbelian 2 E ∧ Nat.card E = 2 ^ k) := by
    rintro ψ K k ⟨E, hEK, hE, hk⟩
    exact ⟨E.map ψ.toMonoidHom, (map_le_map_mulEquiv_iff ψ).mpr hEK,
      (isElemAbelian_map_mulEquiv ψ).mpr hE, by rw [QuasithinUnique.card_map_equiv, hk]⟩
  congr 1
  ext k
  constructor
  · intro hk
    have := key φ.symm (H.map φ.toMonoidHom) k hk
    rwa [SignalizerFunctorTheorem.Glauberman.map_map_symm] at this
  · exact key φ H k

end CFSG.Quasithin

namespace CFSG.Quasithin.Vol2.Ch11.SecA
open scoped Matrix
variable {G : Type} [Group G]

end CFSG.Quasithin.Vol2.Ch11.SecA

namespace CFSG.Quasithin.H13.A5BaumHyp
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem T_le_normalizer_thompsonJ (T : Subgroup G) :
    T ≤ Subgroup.normalizer (thompsonJ T : Set G) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_thompsonJ T)

end CFSG.Quasithin.H13.A5BaumHyp

namespace CFSG.HardMathSupport.Malle.LocalAction
open CFSG.Quasithin
variable {Y : Type} [Group Y]

public lemma centerOf_map_conj (g : Y) (H : Subgroup Y) :
    centerOf (H.map (MulAut.conj g).toMonoidHom) =
      (centerOf H).map (MulAut.conj g).toMonoidHom := by
  unfold centerOf
  rw [s39a1_conj_r_centralizer_map, Subgroup.map_inf _ _ _ (MulAut.conj g).injective]

end CFSG.HardMathSupport.Malle.LocalAction

namespace CFSG.CGT.PushingUpLit.BHS7
open CFSG.Quasithin
open scoped commutatorElement
variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
public theorem le_normalizer_baum (T : Subgroup Γ) : T ≤ Subgroup.normalizer (baum T : Set Γ) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_baum T)

end CFSG.CGT.PushingUpLit.BHS7

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
open Subgroup
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.normalizer_le_normalizer_quasithinOmegaOneCenter (Y : Subgroup G) :
    normalizer (Y : Set G) ≤ normalizer (quasithinOmegaOneCenter Y : Set G) :=
  normalizer_le_normalizer_of_map_mulEquiv (F := quasithinOmegaOneCenter)
    (fun φ X => by
      have h := omegaOneCenterOf_map_mulEquiv φ X
      rw [omegaOneCenterOf_eq, omegaOneCenterOf_eq] at h
      exact h) Y

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_thompsonJ' (Y : Subgroup G) :
    normalizer (Y : Set G) ≤ normalizer (thompsonJ Y : Set G) :=
  CFSG.Quasithin.normalizer_le_normalizer_thompsonJ Y

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K64
open CFSG.Open
open Subgroup
open CFSG.Quasithin
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
public theorem _root_.CFSG.CGT.PushingUpLit.BHS.isElemAbelian_omegaOneCenterOf' (O : Subgroup A) :
    IsElemAbelian 2 (omegaOneCenterOf O) :=
  RankThree.PartTwo.Sec15.SimsBaumann.sbred_isElemAbelian O

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K64

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G] [Finite G]

public theorem normalizer_le_normalizer_thompsonSubgroup_D4 (P : Subgroup G) :
    normalizer (P : Set G) ≤ normalizer (CFSG.Open.thompsonSubgroup P : Set G) := by
  intro g hg
  have hle : CFSG.Open.thompsonSubgroup P ≤
      (CFSG.Open.thompsonSubgroup P).comap (MulAut.conj g).toMonoidHom := by
    refine thompsonSubgroup_le_D1 fun A hA hAc hAmax => ?_
    have hAg : A.map (MulAut.conj g).toMonoidHom ≤ CFSG.Open.thompsonSubgroup P := by
      refine le_thompsonSubgroup_D1 ?_ ?_ fun B hB hBc => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (mem_normalizer_iff.1 hg x).1 (hA hx)
      · exact ⟨⟨fun a b => Subtype.ext (mul_comm_of_mem_map_conj_D4
          (cls_comm_of hAc) g a a.2 b b.2)⟩⟩
      · rw [card_map_of_injective (MulAut.conj g).injective]
        exact hAmax B hB hBc
    exact fun a ha => hAg ⟨a, ha, rfl⟩
  exact mem_normalizer_fintype fun x hx => hle hx

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.Quasithin.H13
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecA.normalizer_le_normalizer_omegaOneCenterOf (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤
      Subgroup.normalizer (CFSG.Quasithin.omegaOneCenterOf X : Set G) :=
  normalizer_le_normalizer_of_map_mulEquiv omegaOneCenterOf_map_mulEquiv X

end CFSG.Quasithin.H13

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_map_subtype {R : Subgroup G} {J : Subgroup R} {n : R}
    (hn : n ∈ Subgroup.normalizer (J : Set R)) :
    (n : G) ∈ Subgroup.normalizer ((J.map R.subtype : Subgroup G) : Set G) := by
  have key : ∀ {n : R}, n ∈ Subgroup.normalizer (J : Set R) → ∀ y ∈ J.map R.subtype,
      (n : G) * y * (n : G)⁻¹ ∈ J.map R.subtype := by
    rintro n hn _ ⟨j, hj, rfl⟩
    exact ⟨n * j * n⁻¹, (Subgroup.mem_normalizer_iff.1 hn j).1 hj, by simp⟩
  exact mem_normalizer_of_both (key hn) (fun y hy => by
    simpa using key (inv_mem hn) y hy)

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8

namespace CFSG.Quasithin.H13.NQCat.G2Rad
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_normalizer_centerOf {X : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    g ∈ Subgroup.normalizer (centerOf X : Set G) :=
  Subgroup.inf_normalizer_le_normalizer_inf ⟨hg, mem_normalizer_centralizer_of_mem hg⟩

end CFSG.Quasithin.H13.NQCat.G2Rad

namespace CFSG.CGT.PushingUpLit.T2K
open CFSG
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_thompsonJ_of_forall {Q : Subgroup G} {g : G}
    (hg : ∀ D, IsMaxElemAbelian Q D → IsMaxElemAbelian Q (D.map (MulAut.conj g).toMonoidHom)) :
    g ∈ Subgroup.normalizer (thompsonJ Q : Set G) := by
  have h1 : (thompsonJ Q).map (MulAut.conj g).toMonoidHom ≤ thompsonJ Q := by
    unfold thompsonJ
    rw [Subgroup.map_iSup]
    refine iSup_le fun A => ?_
    rw [Subgroup.map_iSup]
    refine iSup_le fun hA => ?_
    exact le_iSup₂_of_le _ (hg A hA) le_rfl
  exact mem_normalizer_of_map_conj_eq_self
    (Subgroup.eq_of_le_of_card_ge h1 (by rw [card_map_mulAutConj]))

end CFSG.CGT.PushingUpLit.T2K
