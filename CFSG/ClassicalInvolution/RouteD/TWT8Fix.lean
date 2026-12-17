module

public import CFSG.ClassicalInvolution.RouteD.TWT8Model
public import CFSG.ClassicalInvolution.RouteD.TWT8Class
public import CFSG.ClassicalInvolution.RouteD.TypeTwistedDChain
public import CFSG.ClassicalInvolution.RouteD.GapsFrMinusNodesImg
public import CFSG.ClassicalInvolution.RouteD.GapsFrBLast
public import CFSG.ClassicalInvolution.RouteD.GapsFrMinusFix
public import CFSG.ClassicalInvolution.RouteD.TypeELocal
public import CFSG.ClassicalInvolution.RouteD.ExoticSingleMinus
public import CFSG.ClassicalInvolution.RouteD.TypeF4Lift
public import Certificates.Certificate45
public import Certificates.Certificate46
public import Certificates.Certificate47
public import Certificates.Certificate48
public import Certificates.Certificate49
public import Certificates.Certificate50
public import Certificates.Certificate51
public import Certificates.Certificate52
public import Certificates.Certificate53
public import Certificates.Certificate54
public import Certificates.Certificate55
public import Certificates.Certificate56
public import Certificates.Certificate57
public import Certificates.Certificate58
public import Certificates.Certificate59
public import Certificates.Certificate60
public import Certificates.Certificate61
public import Certificates.Certificate62
public import Certificates.Certificate63
public import Certificates.Certificate64
public import Certificates.Certificate65
public import Certificates.Certificate66
public import Certificates.Certificate67
public import Certificates.Certificate68
public import Certificates.Certificate69
public import Certificates.Certificate70
public import Certificates.Certificate71
public import Certificates.Certificate72
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate76
public import Certificates.Certificate77
public import Certificates.Certificate78
public import Certificates.Certificate79
public import Certificates.Certificate80
public import Certificates.Certificate81
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate115
public import Certificates.Certificate116
public import Certificates.Certificate117
public import Certificates.Certificate118
public import Certificates.Certificate119
public import Certificates.Certificate120
public import Certificates.Certificate121
public import Certificates.Certificate122
public import Certificates.Certificate123
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ClassicalInvolution.RouteD.TWT8

open CFSG.ClassicalInvolution.Generic CFSG.ClassicalInvolution.WeakCT
  CFSG.ClassicalInvolution.RouteD CFSG.ClassicalInvolution.RouteD.Gaps CFSG.Assembly.LowTwoRank
  CFSG.LieType CFSG.LieType.Universal CFSG.LieType.Universal.Spin
  CFSG.LieType.Universal.Spin.Twisted
  CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution.Models.OrthogonalPairs
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.RouteD.TWE.B6
  CFSG.ClassicalInvolution.Models.TwistedPairs
open QuadraticMap

set_option linter.unusedSectionVars false

section Model

variable {F : Type} [Field F] [Finite F] {n : ℕ} {b c : F}


theorem transvection_zero_one_eq {K : Type} [Field K] (c : K) :
    Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) c = upperSL2 c :=
  Subtype.ext (by rw [Frame.coe_transvection_zero_one]; rfl)

theorem transvection_one_zero_eq {K : Type} [Field K] (c : K) :
    Matrix.SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) c = lowerSL2 c :=
  Subtype.ext (by rw [Frame.coe_transvection_one_zero]; rfl)

theorem rankOne_fix_vec_zero_minus (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0) (h0 : 0 < n - 1)
    {a : Fin (n - 1)} (ha : 0 < a.val) {s : spinGroup (quadMinus n F b c)}
    (hs : s ∈ rankOne (minusDatum n hirr).rootGroup a) (r : Bool) :
    spinAction (quadMinus n F b c) s ((minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r) =
      (minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r := by
  classical
  have := fact_shortField hirr
  have := finite_shortField (b := b) (c := c)
  let Stab : Subgroup (spinGroup (quadMinus n F b c)) :=
    { carrier := {g | ∀ r, spinAction (quadMinus n F b c) g
        ((minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r) =
        (minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r}
      mul_mem' := fun {g h} hg hh r => by
        rw [map_mul, mul_apply_eq_comp, hh r, hg r]
      one_mem' := fun r => by simp
      inv_mem' := fun {g} hg r => by
        calc spinAction (quadMinus n F b c) g⁻¹ ((minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r)
            = spinAction (quadMinus n F b c) g⁻¹ (spinAction (quadMinus n F b c) g
                ((minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r)) := by rw [hg r]
          _ = (minusFrame n b c).toHypFrame.vec ⟨0, h0⟩ r := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
            rfl }
  have hne : (⟨0, h0⟩ : Fin (n - 1)) ≠ a := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  by_cases hk : a.val + 1 < n - 1
  · rw [rankOne_minusDatum_of_lt hirr hk] at hs
    unfold rootSL2 at hs
    obtain ⟨A, rfl⟩ := hs
    have hb : (⟨0, h0⟩ : Fin (n - 1)) ≠ ⟨a.val + 1, hk⟩ := fun h => by
      have := congrArg Fin.val h
      simp at this
    refine Frame.sl2_apply_mem
      ((minusFrame n b c).toHypFrame.longSL2 (i := a) (j := ⟨a.val + 1, hk⟩)
        (Fin.ne_of_val_ne (by simp)) true false) Stab (fun c' => ?_) (fun c' => ?_) A r
    · rw [transvection_zero_one_eq, HypFrame.longSL2_upperSL2]
      intro r'
      exact (minusFrame n b c).toHypFrame.spinAction_longRoot_vec_of_ne (Fin.ne_of_val_ne (by simp))
        true false c' hne hb r'
    · rw [transvection_one_zero_eq, HypFrame.longSL2_lowerSL2]
      intro r'
      exact (minusFrame n b c).toHypFrame.spinAction_longRoot_vec_of_ne
        (Fin.ne_of_val_ne (by simp)).symm (!false) (!true) c' hb hne r'
  · rw [rankOne_minusDatum_short hirr hk] at hs
    obtain ⟨A, rfl⟩ := hs
    refine Frame.sl2_apply_mem (shortBlock hirr n a) Stab (fun c' => ?_) (fun c' => ?_) A r
    · have h1 : shortBlock hirr n a (Matrix.SpecialLinearGroup.transvection
          (show (0 : Fin 2) ≠ 1 by decide) c') =
          twShortRoot n hirr a true (.ofAdd (fieldCoord c')) := by
        rw [transvection_zero_one_eq]
        exact shortBlock_upper hirr n a c'
      rw [h1]
      intro r'
      exact spinAction_twShortRoot_vec_of_ne n hirr hne true (fieldCoord c') r'
    · have h1 : shortBlock hirr n a (Matrix.SpecialLinearGroup.transvection
          (show (1 : Fin 2) ≠ 0 by decide) c') =
          twShortRoot n hirr a false (.ofAdd (starCoord c')) := by
        rw [transvection_one_zero_eq]
        exact shortBlock_lower hirr n a c'
      rw [h1]
      intro r'
      exact spinAction_twShortRoot_vec_of_ne n hirr hne false (starCoord c') r'

theorem rankOne_minus_perfect (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0) (h4 : 4 ≤ Nat.card F)
    (a : Fin (n - 1)) :
    rankOne (minusDatum n hirr).rootGroup a ≤
      ⁅rankOne (minusDatum n hirr).rootGroup a, rankOne (minusDatum n hirr).rootGroup a⁆ := by
  classical
  have := fact_shortField hirr
  have := finite_shortField (b := b) (c := c)
  by_cases hk : a.val + 1 < n - 1
  · rw [rankOne_minusDatum_of_lt hirr hk]
    unfold rootSL2
    exact range_perfect_of_sl2 h4 _
  · rw [rankOne_minusDatum_short hirr hk]
    exact range_perfect_of_sl2 (four_le_card_shortField' (b := b) (c := c)) _

end Model

section Group

variable {p f : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}
  {K : Subgroup G} {z : G}


local macro "td5_idx" : tactic =>
  `(tactic| first
    | (simp [DNodes.adj_def]; done)
    | (simp [DNodes.adj_def]; omega)
    | (simp; done)
    | (simp; omega)
    | omega)

theorem pattern_td5 (c : TCtx p f .POmegaMinus 5 Ω K z) {β : Subgroup G} {t : G}
    (htz : t * z * t⁻¹ = z) {M : Subgroup G}
    (nd : DNodes p f 4 Ω M) (h0 : nd.J ⟨0, by omega⟩ = K) (h1 : nd.J ⟨1, by omega⟩ = β)
    {b : Fin 4} (hb : 2 ≤ b.val)
    {x : spinGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2)}
    {α : spinGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) ≃*
      spinGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2)}
    {g₀ : Vm 5 (GaloisField p f) ≃ₗ[GaloisField p f] Vm 5 (GaloisField p f)}
    {ε : GaloisField p f}
    (hn2 : locImg Ω z (nd.J b) =
      ((rootSL2 (minusFrame 5 (minusCoeffs p f).1 (minusCoeffs p f).2).toHypFrame 0 1
        (by omega) (by omega) (by omega) true false).map (MulAut.conj x).toMonoidHom).map c.d.ψ)
    (hαθ : ∀ y, c.d.ψ (α y) = locAut c.hΩ.conjInvariant htz (c.d.ψ y))
    (hg₀O : g₀ ∈ TauCeti.QuadraticMap.orthogonalGroup (quadMinus 5 (GaloisField p f)
      (minusCoeffs p f).1 (minusCoeffs p f).2))
    (hconj : ∀ y v, spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
      (minusCoeffs p f).2) (α y) (g₀ v) =
      g₀ (spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) y v))
    (hε : ε * ε = 1)
    (hscal : ∀ y,
      polar (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2)
        (spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) x
        ((minusFrame 5 (minusCoeffs p f).1 (minusCoeffs p f).2).toHypFrame.vec ⟨0, by omega⟩
          true)) y = 0 →
      polar (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2)
        (spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) x
        ((minusFrame 5 (minusCoeffs p f).1 (minusCoeffs p f).2).toHypFrame.vec ⟨0, by omega⟩
          false)) y = 0 →
      g₀ y = ε • y) :
    PartnerPatternMinus p f 5 Ω K β t := by
  classical
  have hΩ := c.hΩ
  have h2 : (2 : GaloisField p f) ≠ 0 :=
    CFSG.ClassicalInvolution.ModelFacts.two_ne_zero_galoisField f c.hp2
  have hirr := minusCoeffs_irr p f
  have hF4 : 4 ≤ Nat.card (GaloisField p f) := c.h4
  have hQ : (polarBilin (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
      (minusCoeffs p f).2)).Nondegenerate :=
    nondegenerate_polarBilin_quadMinus_of_finite 5 (GaloisField p f) hirr
  obtain ⟨j, hjK, hjperf, hjY, hjΩ, hjc, hjp, hjtw, hjimg⟩ :=
    exists_nodes_typeTwistedD_img (m := 5) (by omega) (spinMinus6Generated_galois c.hp2)
      (spinMinus6_noCover_galois c.hp2 c.hq) c
  obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective (c.d.ψ x)
  have hy : (y' : G) ∈ locLayer Ω z := y'.2
  have hyz : (y' : G) * z * (y' : G)⁻¹ = z := by
    have := Subgroup.mem_centralizer_singleton_iff.mp
      (centralizingLayer_le_centralizer Ω {z} hy)
    rw [mul_inv_eq_iff_eq_mul]
    exact this
  have hlocmk : locMk Ω z y' = c.d.ψ x := hy'
  let ψ' : ↥(spinGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
    (minusCoeffs p f).2)) →* locQuot Ω z := c.d.ψ
  set F₀ : HypFrame (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2)
    (5 - 1) := (minusFrame 5 (minusCoeffs p f).1 (minusCoeffs p f).2).toHypFrame with hF₀
  have hg : spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) x ∈
      TauCeti.QuadraticMap.orthogonalGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
        (minusCoeffs p f).2) :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun v => map_spinAction _ x v
  have hRfix : ∀ a : Fin (5 - 1), 1 ≤ a.val → ∀ r ∈ (rankOne (minusDatum 5 hirr).rootGroup
      a).map (MulAut.conj x).toMonoidHom, α r = r := by
    intro a ha
    have hperf : ⁅(rankOne (minusDatum 5 hirr).rootGroup a).map (MulAut.conj x).toMonoidHom,
        (rankOne (minusDatum 5 hirr).rootGroup a).map (MulAut.conj x).toMonoidHom⁆ =
        (rankOne (minusDatum 5 hirr).rootGroup a).map (MulAut.conj x).toMonoidHom := by
      rw [← Subgroup.map_commutator]
      exact congrArg (Subgroup.map _) (Subgroup.isPerfect_iff.mp (perfect_of_le_commutator
        (rankOne_minus_perfect hirr hF4 a)))
    refine eq_of_fixed_of_perfect (spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
      (minusCoeffs p f).2)) (ker_spinAction_le_center _) α (MulAut.conj g₀) (fun y => ?_) hperf ?_
    · refine LinearEquiv.ext fun v => ?_
      show spinAction _ (α y) v = g₀ (spinAction _ y (g₀⁻¹ v))
      have e1 : g₀ (g₀⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, mul_inv_cancel]
        rfl
      have := hconj y (g₀⁻¹ v)
      rw [e1] at this
      exact this
    · rintro _ ⟨s, hs, rfl⟩
      have hshs : (MulAut.conj x).toMonoidHom s = x * s * x⁻¹ := rfl
      have hhO : spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
          (minusCoeffs p f).2) ((MulAut.conj x).toMonoidHom s) ∈
          TauCeti.QuadraticMap.orthogonalGroup (quadMinus 5 (GaloisField p f)
            (minusCoeffs p f).1 (minusCoeffs p f).2) :=
        TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun v => map_spinAction _ _ v
      have hfixv : ∀ r, spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
          (minusCoeffs p f).2) ((MulAut.conj x).toMonoidHom s)
          (spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
            (minusCoeffs p f).2) x (F₀.vec ⟨0, by omega⟩ r)) =
          spinAction (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2) x
            (F₀.vec ⟨0, by omega⟩ r) := by
        intro r
        rw [hshs, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
          ← mul_apply_eq_comp (spinAction _ x⁻¹), ← map_mul, inv_mul_cancel, map_one]
        show spinAction _ x (spinAction _ s (F₀.vec ⟨0, by omega⟩ r)) = _
        exact congrArg (spinAction _ x) (rankOne_fix_vec_zero_minus hirr (by omega)
          (by omega : 0 < a.val) hs r)
      have hcomm := commute_of_scalar_on_perp hQ (imgPair F₀ ⟨0, by omega⟩ hg) hg₀O hhO hε
        (fun y hy => hscal y (HypPair.mem_perp.mp hy).1 (HypPair.mem_perp.mp hy).2)
        (fun q hq => by
          obtain ⟨a₁, b₁, rfl⟩ := (mem_hypPlane_iff _).mp hq
          rw [map_add, map_smul, map_smul]
          exact congrArg₂ (· + ·) (congrArg (a₁ • ·) (hfixv true))
            (congrArg (b₁ • ·) (hfixv false)))
      show g₀ * spinAction _ _ * g₀⁻¹ = _
      rw [hcomm]
      group
  have hfix : ∀ a : Fin (5 - 1), 1 ≤ a.val → ∀ u ∈ locImg Ω z (conjSub (y' : G) (j a)),
      locAut hΩ.conjInvariant htz u = u := by
    intro a ha u hu
    rw [locImg_conjSub_layer (j a) y', hjimg a] at hu
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hu
    obtain ⟨s, hs, rfl⟩ : ∃ s : ↥(spinGroup (quadMinus 5 (GaloisField p f) (minusCoeffs p f).1
        (minusCoeffs p f).2)), s ∈ rankOne (minusDatum 5 hirr).rootGroup a ∧ c.d.ψ s = v :=
      Subgroup.mem_map.mp hv
    rw [hlocmk]
    have hαs : α (x * s * x⁻¹) = x * s * x⁻¹ := hRfix a ha _ ⟨s, hs, rfl⟩
    have hu1 : (MulAut.conj (c.d.ψ x)).toMonoidHom (c.d.ψ s) = c.d.ψ (x * s * x⁻¹) := by
      change (MulAut.conj (ψ' x)).toMonoidHom (ψ' s) = ψ' (x * s * x⁻¹)
      simp [map_mul, map_inv]
    rw [hu1, ← hαθ, hαs]
  have hKJ2 : Commutes K (nd.J b) := by
    rw [← h0]
    have hb4 := b.isLt
    exact nd.commutes_of_not_adj (Fin.ne_of_val_ne (by td5_idx)) (by td5_idx)
  have hn2z : nd.J b ∈ centralizingMembers Ω {z} :=
    mem_centralizingMembers_of_commutes (nd.mem _) c.hz.mem (Commutes.symm hKJ2)
  have hr0 : rankOne (minusDatum 5 hirr).rootGroup (⟨0, by norm_num⟩ : Fin (5 - 1)) =
      rootSL2 (minusFrame 5 (minusCoeffs p f).1 (minusCoeffs p f).2).toHypFrame 0 1 (by omega)
        (by omega) (by omega) true false :=
    rankOne_minusDatum_of_lt hirr (k := ⟨0, by norm_num⟩) (by norm_num)
  have hpair0 : ∀ a : Fin (5 - 1), a.val = 0 →
      ∃ W, LinearBlockStandardPair (GaloisField p f) W β (conjSub (y' : G) (j a)) := by
    intro a ha
    have ha0 : a = (⟨0, by norm_num⟩ : Fin (5 - 1)) := Fin.ext ha
    rw [ha0]
    have hmemy : conjSub (y' : G) (j ⟨0, by norm_num⟩) ∈ centralizingMembers Ω {z} := by
      have := centralizingMembers_conj hΩ.conjInvariant (y' : G) z
      rw [hyz] at this
      rw [this]
      exact ⟨j ⟨0, by norm_num⟩, mem_centralizingMembers_of_commutes (hjΩ _ (by simp)) c.hz.mem
        (Commutes.symm (hjK _)), rfl⟩
    have heq : conjSub (y' : G) (j ⟨0, by norm_num⟩) = nd.J b := by
      refine c.eq_of_locImg_eq hmemy hn2z ?_
      rw [locImg_conjSub_layer (j ⟨0, by norm_num⟩) y', hjimg ⟨0, by norm_num⟩, hn2, hlocmk, hr0]
      change Subgroup.map (MulAut.conj (ψ' x)).toMonoidHom (Subgroup.map ψ' _) =
        Subgroup.map ψ' (Subgroup.map (MulAut.conj x).toMonoidHom _)
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
      ext s
      simp [map_mul, map_inv]
    rw [heq]
    have hb4 := b.isLt
    obtain ⟨W, hW⟩ := nd.pair_of_adj (a := ⟨1, by omega⟩) (b := b) (by td5_idx)
    rw [h1] at hW
    exact ⟨W, hW⟩
  exact PartnerPatternMinus.of_locAut c hjK hjperf hjY hjΩ hjc hjp hjtw hy htz hfix hpair0

end Group

end CFSG.ClassicalInvolution.RouteD.TWT8
