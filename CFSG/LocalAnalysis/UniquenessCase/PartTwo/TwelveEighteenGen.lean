module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveEighteenNine
public import CFSG.LocalAnalysis.WeakClosure81.EightTwelveBridge
public import CFSG.LocalAnalysis.WeakClosure81.SixThirteenGen

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
  CFSG.LocalAnalysis.WeakClosure81
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G]

namespace TwelveEighteen

variable {M V₀ V : Subgroup G}

theorem commutator_twoResidual_cClos_eq_bot_of_no_calO1_gen (hH : Hyp6H M V₀ V)
    (hV₀ : V₀ ≠ ⊥) {i n k : ℕ} (hink : i + n ≤ k) (hkr : (k : ℕ∞) < rMV M V)
    (hkm : k < mBar M V₀ V hH.elemAbelian) (hno : ∀ g : G, ¬ InCalO1 k M V₀ V g)
    {H S A K : Subgroup G} (hS : IsSylowIn 2 S H) (hA : A ∈ E3.gammaSet V i S)
    (hK : E1.IsE n H S A K) :
    ⁅twoResidual K, E3.cClos V k S⁆ = ⊥ := by
  by_contra hne
  obtain ⟨-, g, hg⟩ := exists_inCalO1_of_commutator_ne_bot_gen hH.elemAbelian hH.le
    hH.normalizer_eq.symm.le hH.le_normalizer₀ hH.normalizer_eq (hH.normalizer₀ hV₀)
    (forall_conjSubgroup_eq_of_isTI (hH.isTI hV₀)) hS hink hA hK
    (hkm.trans_le (mBar_le_rk hH.elemAbelian hH.le))
    (by rwa [← rMV_eq_rParam hH.normalizer_eq]) hkm hne
  exact hno g hg

theorem eGen_le_sup_of_no_calO1_gen (hH : Hyp6H M V₀ V) (hV₀ : V₀ ≠ ⊥) {i n k : ℕ}
    (hink : i + n ≤ k) (hkr : (k : ℕ∞) < rMV M V) (hkm : k < mBar M V₀ V hH.elemAbelian)
    (hno : ∀ g : G, ¬ InCalO1 k M V₀ V g) {H S : Subgroup G} (hS : IsSylowIn 2 S H) :
    E1.eGen n H S (E3.gammaSet V i H) ≤ (H ⊓ centralizer (E3.cClos V k S : Set G)) ⊔ S := by
  refine iSup₂_le fun A hA => iSup_le fun hAS => iSup₂_le fun K hK => ?_
  have hAΓ : A ∈ E3.gammaSet V i S := ⟨hAS, hA.2⟩
  have hSK : IsSylowIn 2 (S ⊓ K) K := hK.2.2.1
  have hKeq : K = (S ⊓ K) ⊔ twoResidual K := (sup_twoResidual_eq hSK).symm
  have hcomm := commutator_twoResidual_cClos_eq_bot_of_no_calO1_gen hH hV₀ hink hkr hkm
    hno hS hAΓ hK
  have h1 : S ⊓ K ≤ S := inf_le_left
  have h2 : twoResidual K ≤ H ⊓ centralizer (E3.cClos V k S : Set G) :=
    le_inf ((twoResidual_le K).trans hK.1)
      (Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm)
  rw [hKeq]
  exact sup_le (h1.trans le_sup_right) (h2.trans le_sup_left)

theorem six_thirteen_two_of_no_calO1_gen (hH : Hyp6H M V₀ V) (hV₀ : V₀ ≠ ⊥) {i n k : ℕ}
    (hink : i + n ≤ k) (hkr : (k : ℕ∞) < rMV M V) (hkm : k < mBar M V₀ V hH.elemAbelian)
    (hno : ∀ g : G, ¬ InCalO1 k M V₀ V g) {H S : Subgroup G} (hS : IsSylowIn 2 S H)
    (hE : E1.InE n H) :
    (H ⊓ normalizer (E3.wClos V i S : Set G)) ⊔ (H ⊓ centralizer (E3.cClos V k S : Set G)) =
      H := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  have hV := hH.elemAbelian
  have hEF := (E1.inE_iff_inEFor hS).1 hE (E3.gammaSet V i H) (E3.isInvColl_gammaSet hV i H)
  rw [E3.weakClosure_gammaSet hS.le] at hEF
  have hSN : S ≤ H ⊓ normalizer (E3.wClos V i S : Set G) :=
    le_inf hS.le (Subgroup.le_normalizer.trans (E3.normalizer_le_normalizer_wClos S))
  calc H = E1.eGen n H S (E3.gammaSet V i H) ⊔
        (H ⊓ normalizer (E3.wClos V i S : Set G)) := hEF.symm
    _ ≤ ((H ⊓ centralizer (E3.cClos V k S : Set G)) ⊔ S) ⊔
        (H ⊓ normalizer (E3.wClos V i S : Set G)) :=
      sup_le_sup_right (eGen_le_sup_of_no_calO1_gen hH hV₀ hink hkr hkm hno hS) _
    _ ≤ _ := sup_le (sup_le le_sup_right (hSN.trans le_sup_left)) le_sup_left

theorem exists_gammaSet_not_le_pCoreOf {V H S : Subgroup G} {i : ℕ} (hS : IsSylowIn 2 S H)
    (hHN : ¬ H ≤ normalizer (E3.wClos V i S : Set G)) :
    ∃ A ∈ E3.gammaSet V i S, ¬ A ≤ pCoreOf 2 H := by
  by_contra hc
  apply hHN
  have hle : ∀ A ∈ E3.gammaSet V i S, A ≤ pCoreOf 2 H := by
    intro A hA
    by_contra hA'
    exact hc ⟨A, hA, hA'⟩
  have hW : E3.wClos V i S = E3.wClos V i (pCoreOf 2 H) := by
    refine le_antisymm ?_ (E3.wClos_mono (E1.pCoreOf_two_le_of_isSylowIn hS))
    exact E3.wClos_le_of_forall fun A hA => E3.le_wClos ⟨hle A hA, hA.2⟩
  rw [hW]
  exact (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H).trans
    (E3.normalizer_le_normalizer_wClos (V := V) (i := i) (pCoreOf 2 H))

theorem twelve_eighteen_three_of_no_calO1 (hH : Hyp6H M V₀ V) (hV₀ : V₀ ≠ ⊥) {i n k : ℕ}
    (hink : i + n ≤ k) (hkr : (k : ℕ∞) < rMV M V) (hkm : k < mBar M V₀ V hH.elemAbelian)
    (hno : ∀ g : G, ¬ InCalO1 k M V₀ V g) {H S : Subgroup G} (hS : IsSylowIn 2 S H)
    (hF : InFSq n H) :
    H ≤ normalizer (E3.wClos V i S : Set G) ∨ ⁅E3.cClos V k S, twoResidual H⁆ = ⊥ := by
  by_cases hHN : H ≤ normalizer (E3.wClos V i S : Set G)
  · exact Or.inl hHN
  right
  set J := H ⊓ centralizer (E3.cClos V k S : Set G) with hJ
  have hSJ : S ≤ normalizer (J : Set G) :=
    A1a.le_normalizer_inf (hS.le.trans Subgroup.le_normalizer)
      (le_normalizer_centralizer_of
        (Subgroup.le_normalizer.trans (E3.normalizer_le_normalizer_cClos (V := V) (i := k) S)))
  suffices hres : twoResidual H ≤ J by
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.2 (hres.trans inf_le_right)
  by_cases hHM : H ≤ J ⊔ S
  · exact twoResidual_le_of_le_sup_two hSJ hS.isPGroup hHM
  · exfalso
    obtain ⟨A, hA, -, K, hK, hKM⟩ := exists_isE_not_le_of_inF2 hH.elemAbelian hS hF
      le_sup_right hHM (exists_gammaSet_not_le_pCoreOf hS hHN)
    have hcomm := commutator_twoResidual_cClos_eq_bot_of_no_calO1_gen hH hV₀ hink hkr hkm
      hno hS hA hK
    apply hKM
    have hSK : IsSylowIn 2 (S ⊓ K) K := hK.2.2.1
    rw [← sup_twoResidual_eq hSK]
    refine sup_le (inf_le_left.trans le_sup_right) (le_sup_of_le_left (le_inf ?_ ?_))
    · exact (twoResidual_le K).trans hK.1
    · exact Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm

end TwelveEighteen

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_barSub_comap_map {V₀ V : Subgroup G} (hV : IsElemAbelian 2 V) {Y : Subgroup G}
    (hY : Y ≤ stabTil V₀ V) (ψ : Bar2 Y →* MulAut (Vtil V₀ V hV))
    (hψ : ∀ y : ↥Y, ψ (QuotientGroup.mk y) = actTil V₀ V hV ⟨y, hY y.2⟩)
    (C : Subgroup (Bar2 Y)) :
    barSub V₀ V hV ((C.comap (QuotientGroup.mk' (CFSG.pCore 2 ↥Y))).map Y.subtype) =
      C.map ψ := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨g, hg, rfl⟩ := (mem_barSub V₀ V hV _ φ).1 hφ
    obtain ⟨y, hyC, hyg⟩ := Subgroup.mem_map.1 hg
    refine Subgroup.mem_map.2 ⟨QuotientGroup.mk' (CFSG.pCore 2 ↥Y) y, hyC, ?_⟩
    change ψ (QuotientGroup.mk y) = actTil V₀ V hV g
    rw [hψ y]
    exact congrArg (actTil V₀ V hV) (Subtype.ext (by
      change y.1 = (g : G)
      exact hyg))
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥Y) c
    refine (mem_barSub V₀ V hV _ (ψ c)).2 ⟨⟨(y : G), hY y.2⟩, ?_, ?_⟩
    · refine Subgroup.mem_map.2 ⟨y, ?_, rfl⟩
      rw [Subgroup.mem_comap, hy]
      exact hc
    · rw [← hy]
      change actTil V₀ V hV ⟨(y : G), hY y.2⟩ = ψ (QuotientGroup.mk y)
      rw [hψ y]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem k2_layer_top_of_O2E_eq {Y : Subgroup G} (hYE : F11.O2E Y = Y) :
    CFSG.Open.rankThreeLayer (⊤ : Subgroup (Bar2 Y)) = ⊤ := by
  have hπ : Function.Surjective (QuotientGroup.mk' (CFSG.pCore 2 ↥Y)) :=
    QuotientGroup.mk'_surjective _
  have hTop : (⊤ : Subgroup ↥Y).map Y.subtype = Y := by
    rw [Subgroup.map_top, Subgroup.range_subtype]
  have hcomap : (CFSG.Open.rankThreeLayer (⊤ : Subgroup (Bar2 Y))).comap
      (QuotientGroup.mk' (CFSG.pCore 2 ↥Y)) = ⊤ := by
    apply Subgroup.map_injective Y.subtype_injective
    change F11.O2E Y = (⊤ : Subgroup ↥Y).map Y.subtype
    rw [hYE, hTop]
  have h := Subgroup.map_comap_eq_self_of_surjective hπ
    (CFSG.Open.rankThreeLayer (⊤ : Subgroup (Bar2 Y)))
  rw [hcomap, Subgroup.map_top_of_surjective _ hπ] at h
  exact h.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_barLift_exists {V₀ V : Subgroup G} (hV : IsElemAbelian 2 V) {Y : Subgroup G}
    (hY : Y ≤ stabTil V₀ V) (h2 : barSub V₀ V hV (pCoreOf 2 Y) = ⊥) :
    ∃ ψ : Bar2 Y →* MulAut (Vtil V₀ V hV),
      ∀ y : ↥Y, ψ (QuotientGroup.mk y) = actTil V₀ V hV ⟨y, hY y.2⟩ := by
  let f : ↥Y →* MulAut (Vtil V₀ V hV) := (actTil V₀ V hV).comp (Subgroup.inclusion hY)
  have hker : CFSG.pCore 2 ↥Y ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    have hxP : (x : G) ∈ pCoreOf 2 Y := ⟨x, hx, rfl⟩
    have h1 : actTil V₀ V hV ⟨(x : G), hY x.2⟩ ∈ barSub V₀ V hV (pCoreOf 2 Y) :=
      actTil_mem_barSub V₀ V hV hxP (hY x.2)
    rw [h2, Subgroup.mem_bot] at h1
    exact h1
  refine ⟨QuotientGroup.lift (CFSG.pCore 2 ↥Y) f hker, ?_⟩
  intro y
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
