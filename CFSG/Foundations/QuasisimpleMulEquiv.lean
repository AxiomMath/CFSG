module

public import CFSG.Foundations.Basic

public section

namespace CFSG

variable {G H : Type*} [Group G] [Group H]

theorem IsQuasisimple.of_mulEquiv (e : G ≃* H) (h : CFSG.IsQuasisimple H) :
    CFSG.IsQuasisimple G := by
  obtain ⟨hperfect, hsimple, a, b, hab⟩ := h
  let f := QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e (Subgroup.map_center_eq e)
  refine ⟨Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective,
    f.isSimpleGroup, f.symm a, f.symm b, fun hcomm => hab ?_⟩
  simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg f hcomm

theorem IsQuasisimple.congr (e : G ≃* H) : CFSG.IsQuasisimple G ↔ CFSG.IsQuasisimple H :=
  ⟨fun h => h.of_mulEquiv e.symm, fun h => h.of_mulEquiv e⟩

end CFSG

end

namespace CFSG.RankThree.PartTwo.Sec21.FF79

public theorem _root_.CFSG.Quasithin.E6.Spor.isComponent_map_mulEquiv' {A B : Type*} [Group A] [Group B] (φ : A ≃* B) {R : Subgroup A}
    (h : IsComponent R) : IsComponent (R.map φ.toMonoidHom) :=
  ⟨(IsQuasisimple.congr (R.equivMapOfInjective φ.toMonoidHom φ.injective)).1 h.1,
    h.2.map φ.surjective⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.Quasithin.Vol2.Ch11.O10
open scoped IsMulCommutative commutatorElement

public theorem _root_.CFSG.Quasithin.H13.S126T2.isQuasisimple_of_simple_nc {Y : Type*} [Group Y] (hs : IsSimpleGroup Y)
    (hnc : ∃ a b : Y, a * b ≠ b * a) : CFSG.IsQuasisimple Y := by
  obtain ⟨a, b, hab⟩ := hnc
  have hZ : Subgroup.center Y = ⊥ := by
    rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
    · exact h
    · exact absurd ((Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b)) a) hab
  have hperf : Group.IsPerfect Y := by
    rcases hs.eq_bot_or_eq_top_of_normal (commutator Y) with h | h
    · exfalso
      apply hab
      have : ⁅a, b⁆ ∈ commutator Y :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact ⟨h⟩
  let e : Y ⧸ Subgroup.center Y ≃* Y :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  refine ⟨hperf, e.isSimpleGroup, e.symm a, e.symm b, fun h => hab ?_⟩
  have := congrArg e h
  simpa using this

end CFSG.Quasithin.Vol2.Ch11.O10

namespace CFSG.ComponentClassification.UnbalancedLayer
open CFSG
open Subgroup
open scoped commutatorElement Pointwise
variable {H : Type*} [Group H]

public theorem _root_.CFSG.ComponentClassification.SolAltLit.mem_conjugate_iff_conj {K : Subgroup H} {g x : H} :
    x ∈ conjugate K g ↔ g * x * g⁻¹ ∈ K := by
  unfold conjugate
  rw [mem_map_equiv, MulAut.conj_symm_apply, inv_inv]

end CFSG.ComponentClassification.UnbalancedLayer

namespace CFSG.RankThree.PartTwo.Sec16.ProofDeltaSz166
open CFSG
open scoped commutatorElement
variable {H : Type*} [Group H] [Finite H]

public theorem map_pPrimeCore_le_pPrimeCore_of_isSubnormal {p : ℕ} [Fact p.Prime] {Z : Subgroup H}
    (hZ : Z.IsSubnormal) : (CFSG.pPrimeCore p Z).map Z.subtype ≤ CFSG.pPrimeCore p H := by
  have key : ∀ {X Y : Subgroup H}, X ≤ Y → Y ≤ Subgroup.normalizer (X : Set H) →
      (CFSG.pPrimeCore p X).map X.subtype ≤ (CFSG.pPrimeCore p Y).map Y.subtype := by
    intro X Y hXY hYN
    have hLY : (CFSG.pPrimeCore p X).map X.subtype ≤ Y := (Subgroup.map_subtype_le _).trans hXY
    have hle : ((CFSG.pPrimeCore p X).map X.subtype).subgroupOf Y ≤ CFSG.pPrimeCore p Y := by
      apply le_sSup
      refine ⟨⟨fun l hl y => ?_⟩, ?_⟩
      · rw [Subgroup.mem_subgroupOf] at hl ⊢
        obtain ⟨x, hx, hxl⟩ := hl
        have hyN : (y : H) ∈ Subgroup.normalizer (X : Set H) := hYN y.2
        let φ := Subgroup.normalizerMonoidHom X ⟨(y : H), hyN⟩
        have hfix : (CFSG.pPrimeCore p X).map φ.toMonoidHom = CFSG.pPrimeCore p X :=
          (Subgroup.characteristic_iff_map_eq.mp inferInstance) φ
        refine ⟨φ x, ?_, ?_⟩
        · rw [← hfix]
          exact Subgroup.mem_map_of_mem _ hx
        · rw [Subgroup.coe_subtype, Subgroup.normalizerMonoidHom_apply_apply_coe]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          rw [← hxl]
          rfl
      · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLY).toEquiv,
          Subgroup.card_map_of_injective X.subtype_injective]
        exact CFSG.pPrimeCore_coprime_card
    calc (CFSG.pPrimeCore p X).map X.subtype
        = (((CFSG.pPrimeCore p X).map X.subtype).subgroupOf Y).map Y.subtype :=
          (Subgroup.map_subgroupOf_eq_of_le hLY).symm
      _ ≤ (CFSG.pPrimeCore p Y).map Y.subtype := Subgroup.map_mono hle
  induction hZ with
  | top =>
    apply le_sSup
    refine ⟨⟨fun l hl g => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hl
      let φ := Subgroup.normalizerMonoidHom (⊤ : Subgroup H) ⟨g, by
        rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; exact Subgroup.mem_top g⟩
      have hfix : (CFSG.pPrimeCore p (⊤ : Subgroup H)).map φ.toMonoidHom =
          CFSG.pPrimeCore p _ :=
        (Subgroup.characteristic_iff_map_eq.mp inferInstance) φ
      refine ⟨φ x, ?_, ?_⟩
      · rw [← hfix]
        exact Subgroup.mem_map_of_mem _ hx
      · rw [Subgroup.coe_subtype, Subgroup.normalizerMonoidHom_apply_apply_coe]
    · rw [Subgroup.card_map_of_injective (⊤ : Subgroup H).subtype_injective]
      exact CFSG.pPrimeCore_coprime_card
  | step X Y hXY hY hN ih =>
    exact (key hXY ((Subgroup.normal_subgroupOf_iff_le_normalizer hXY).mp hN)).trans ih

end CFSG.RankThree.PartTwo.Sec16.ProofDeltaSz166

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement Pointwise
variable {G : Type} [Group G]

end CFSG.Quasithin.H13

namespace CFSG.CGT.PushingUpLit.ThreeFromEight
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.CGT.PushingUpLit.ThreeFromEight

namespace CFSG.ClassicalInvolution.Balance.LocalBalance
open CFSG
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.GH74.GLS.Th2.HY.exists_not_commute_of_isQuasisimple {L : Subgroup X} (hL : IsQuasisimple L) :
    ∃ x ∈ L, ∃ y ∈ L, x * y ≠ y * x := by
  obtain ⟨-, -, a, b, hab⟩ := hL
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  refine ⟨x, x.2, y, y.2, fun h => hab ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext h)

end CFSG.ClassicalInvolution.Balance.LocalBalance

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613
open CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.AGL81C.isSimpleGroup_of_isComponent_center_eq_bot {K : Subgroup Y} (hK : IsComponent K)
    (hc : Subgroup.center ↥K = ⊥) : IsSimpleGroup ↥K := by
  have : IsSimpleGroup (↥K ⧸ Subgroup.center ↥K) := hK.1.2.1
  let e : ↥K ⧸ Subgroup.center ↥K ≃* ↥K :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans (QuotientGroup.quotientBot (G := ↥K))
  have : Nontrivial ↥K := e.symm.surjective.nontrivial
  exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L613

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open scoped commutatorElement
variable {W : Type*} [Group W]

public theorem shiftQs_commutator_self {N : Subgroup W} (hN : CFSG.IsQuasisimple N) : ⁅N, N⁆ = N := by
  have h := congrArg (Subgroup.map N.subtype) hN.1.commutator_eq_top
  have e2 : Subgroup.map N.subtype (⊤ : Subgroup ↥N) = N := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have e1 : Subgroup.map N.subtype (_root_.commutator ↥N) = ⁅N, N⁆ := by
    have : _root_.commutator ↥N = ⁅(⊤ : Subgroup ↥N), ⊤⁆ := rfl
    rw [this, Subgroup.map_commutator, e2]
  rw [e1, e2] at h
  exact h

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.ASVolI

public theorem burnsideJ4_cen_conjugate {G : Type*} [Group G] (s g : G) :
    Subgroup.centralizer ({g⁻¹ * s * g} : Set G) =
      CFSG.conjugate (Subgroup.centralizer ({s} : Set G)) g := by
  ext y
  rw [ComponentClassification.SolAltLit.mem_conjugate_iff_conj, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc g * y * g⁻¹ * s = g * (y * (g⁻¹ * s * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * s * g) * y) * g⁻¹ := by rw [h]
      _ = s * (g * y * g⁻¹) := by group
  · intro h
    calc y * (g⁻¹ * s * g) = g⁻¹ * ((g * y * g⁻¹) * s) * g := by group
      _ = g⁻¹ * (s * (g * y * g⁻¹)) * g := by rw [h]
      _ = (g⁻¹ * s * g) * y := by group

end CFSG.ASVolI
