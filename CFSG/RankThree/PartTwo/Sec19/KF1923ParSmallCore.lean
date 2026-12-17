module

public import CFSG.RankThree.PartTwo.Sec19.Item1923Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.GH74.Uniqueness.Section4Simple
import CFSG.Mathlib.Algebra.Star.SelfAdjoint
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.RankThree.PartTwo.Late

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.RankThree.PartTwo.Sec19 (starIm IsList194 IsSmall194 IsTripleA6 IsProperParabolic
  Item194UsedWide3 Item316)

theorem ksm_comap_card {X : Type} [Group X] (hZ : Subgroup.center X = ⊥)
    {D : Subgroup (MulAut X)} (hDH : ∀ d ∈ D, ∃ x : X, MulAut.conj x = d) :
    Nat.card (D.comap (MulAut.conj : X →* MulAut X)) = Nat.card D := by
  have hinj := conj_inj_of_center_bot hZ
  have hmap : (D.comap (MulAut.conj : X →* MulAut X)).map (MulAut.conj : X →* MulAut X) = D := by
    ext d
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hd
      obtain ⟨x, rfl⟩ := hDH d hd
      exact ⟨x, hd, rfl⟩
  have h1 : Nat.card ↥((D.comap (MulAut.conj : X →* MulAut X)).map (MulAut.conj : X →* MulAut X))
      = Nat.card ↥(D.comap (MulAut.conj : X →* MulAut X)) :=
    Subgroup.card_map_of_injective hinj
  rw [hmap] at h1
  exact h1.symm

theorem ksm_comap_isElemAbelian {X : Type} [Group X] (hZ : Subgroup.center X = ⊥)
    {D : Subgroup (MulAut X)} (hD3 : CFSG.Open.IsElemAbelian 3 D) :
    CFSG.Open.IsElemAbelian 3 (D.comap (MulAut.conj : X →* MulAut X)) := by
  have hinj := conj_inj_of_center_bot hZ
  have hcomm : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hD3.1.is_comm.comm (⟨a, ha⟩ : D) ⟨b, hb⟩)
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · apply Subtype.ext
    apply hinj
    show MulAut.conj ((a : X) * (b : X)) = MulAut.conj ((b : X) * (a : X))
    rw [map_mul, map_mul]
    exact hcomm _ (Subgroup.mem_comap.1 a.2) _ (Subgroup.mem_comap.1 b.2)
  · apply hinj
    rw [map_pow, map_one]
    exact hD3.2 _ (Subgroup.mem_comap.1 hx)

@[expose] def KSmNoHyp (X : Type) [Group X] [Finite X] : Prop :=
  ∀ U D E : Subgroup X, IsSylowOf 2 U ⊤ → U ≤ D → Group.IsSolvable ↥D → E ≤ D →
    CFSG.Open.IsElemAbelian 3 E → Nat.card E = 9 →
    ¬ ∃ u ∈ U ⊓ Subgroup.normalizer (E : Set X), ∀ e ∈ E, u * e * u⁻¹ = e⁻¹

theorem ksm_reduction {X : Type} [Group X] [Finite X]
    {P : Subgroup X} (hP : ParabolicShape X P) {D : Subgroup (MulAut X)}
    (_hDH : D ≤ P.map (MulAut.conj : X →* MulAut X))
    (hDO : D ≤ (Sec4.oTwoP 3 ↥(P.map (MulAut.conj : X →* MulAut X))).map
      (P.map (MulAut.conj : X →* MulAut X)).subtype)
    {w : X} (hwP : w ∈ P) (hw : IsPGroup 2 (Subgroup.zpowers w)) :
    ∃ U S : Subgroup X, IsSylowOf 2 U ⊤ ∧ w ∈ U ∧ Group.IsSolvable ↥S ∧ U ≤ S ∧
      D.comap (MulAut.conj : X →* MulAut X) ≤ S := by
  obtain ⟨Q, hQP, hwQ⟩ := ksm_exists_sylow_containing hwP hw
  have hQ2 : IsSylowOf 2 Q ⊤ := kfPar_isSylow_top_of_parabolic hP hQP
  have hCH : Q.map (MulAut.conj : X →* MulAut X) ≤ P.map (MulAut.conj : X →* MulAut X) :=
    Subgroup.map_mono hQP.le
  have hCQ2 : IsPGroup 2 (Q.map (MulAut.conj : X →* MulAut X)) := hQP.isPGroup.map _
  obtain ⟨S, -, hSsolv, hCS, hDS⟩ := ksm_exists_solv_overgroup hCH hCQ2 hDO
  have := hSsolv
  refine ⟨Q, S.comap (MulAut.conj : X →* MulAut X), hQ2, hwQ,
    ksm_solvable_comap_conj S, ?_, ?_⟩
  · intro q hq
    exact Subgroup.mem_comap.2 (hCS (Subgroup.mem_map_of_mem _ hq))
  · intro x hx
    exact Subgroup.mem_comap.2 (hDS hx)

theorem ksm_noInv_of_noHyp {X : Type} [Group X] [Finite X] (hZ : Subgroup.center X = ⊥)
    (hNH : KSmNoHyp X) {P : Subgroup X} (hP : ParabolicShape X P)
    {D : Subgroup (MulAut X)} (hD3 : CFSG.Open.IsElemAbelian 3 D) (hD9 : Nat.card D = 9)
    (hDH : D ≤ P.map (MulAut.conj : X →* MulAut X))
    (hDO : D ≤ (Sec4.oTwoP 3 ↥(P.map (MulAut.conj : X →* MulAut X))).map
      (P.map (MulAut.conj : X →* MulAut X)).subtype)
    {w : X} (hwP : w ∈ P) (hw : IsPGroup 2 (Subgroup.zpowers w))
    (hwinv : ∀ d ∈ D, MulAut.conj w * d * (MulAut.conj w)⁻¹ = d⁻¹) : False := by
  obtain ⟨U, S, hU, hwU, hSsolv, hUS, hES⟩ := ksm_reduction hP hDH hDO hwP hw
  have := hSsolv
  have hsurj : ∀ d ∈ D, ∃ x : X, MulAut.conj x = d := fun d hd => by
    obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 (hDH hd)
    exact ⟨y, hy⟩
  have hcard := ksm_comap_card hZ hsurj
  apply hNH U S (D.comap (MulAut.conj : X →* MulAut X)) hU hUS inferInstance hES
    (ksm_comap_isElemAbelian hZ hD3) (by rw [hcard, hD9])
  refine ⟨w, Subgroup.mem_inf.2 ⟨hwU, ?_⟩, ?_⟩
  · apply ksm_mem_normalizer_of_map_le
    intro x hx
    have hx' : MulAut.conj x ∈ D := Subgroup.mem_comap.1 hx
    rw [Subgroup.mem_comap]
    simp only [map_mul, map_inv]
    rw [hwinv _ hx']
    exact D.inv_mem hx'
  · intro e he
    apply conj_inj_of_center_bot hZ
    have he' : MulAut.conj e ∈ D := Subgroup.mem_comap.1 he
    simp only [map_mul, map_inv]
    exact hwinv _ he'

theorem ksm_both_of_noHyp {X : Type} [Group X] [Finite X] (hZ : Subgroup.center X = ⊥)
    (hNH : KSmNoHyp X) : NoInvertingInParabolic X ∧ NoSquareInvertingInParabolic X := by
  unfold NoInvertingInParabolic NoSquareInvertingInParabolic
  refine ⟨fun P D hP hDH hD3 hD9 hDO t htP _ hinv => ?_,
    fun P D hP hDH hD3 hD9 hDO t htP _ hinv => ?_⟩
  · obtain ⟨y, hyP, rfl⟩ := Subgroup.mem_map.1 htP
    obtain ⟨m, hm, hw⟩ := ksm_two_part y
    have hwP : y ^ m ∈ P := pow_mem hyP m
    have hwinv : ∀ d ∈ D, MulAut.conj (y ^ m) * d * (MulAut.conj (y ^ m))⁻¹ = d⁻¹ := by
      rw [map_pow]
      exact ksm_pow_odd_inverts hinv hm
    exact ksm_noInv_of_noHyp hZ hNH hP hD3 hD9 hDH hDO hwP hw hwinv
  · obtain ⟨y, hyP, rfl⟩ := Subgroup.mem_map.1 htP
    obtain ⟨m, hm, hw⟩ := ksm_two_part (y ^ 2)
    have hwP : (y ^ 2) ^ m ∈ P := pow_mem (pow_mem hyP 2) m
    have hwinv : ∀ d ∈ D, MulAut.conj ((y ^ 2) ^ m) * d * (MulAut.conj ((y ^ 2) ^ m))⁻¹ = d⁻¹ := by
      rw [map_pow, map_pow]
      exact ksm_pow_odd_inverts hinv hm
    exact ksm_noInv_of_noHyp hZ hNH hP hD3 hD9 hDH hDO hwP hw hwinv

@[expose] def KSmNoNineMap (X : Type) [Group X] : Prop :=
  ∀ P : Subgroup X, ParabolicShape X P → ¬ 9 ∣ Nat.card (P.map (MulAut.conj : X →* MulAut X))

theorem ksm_both_of_map {X : Type} [Group X] [Finite X] (h : KSmNoNineMap X) :
    NoInvertingInParabolic X ∧ NoSquareInvertingInParabolic X := by
  have key : ∀ (P : Subgroup X) (D : Subgroup (MulAut X)), ParabolicShape X P →
      D ≤ P.map (MulAut.conj : X →* MulAut X) → Nat.card D = 9 → False := by
    intro P D hP hDH hD9
    apply h P hP
    rw [← hD9]
    exact Subgroup.card_dvd_of_le hDH
  unfold NoInvertingInParabolic NoSquareInvertingInParabolic
  exact ⟨fun P D hP hDH _ hD9 _ t _ _ _ => (key P D hP hDH hD9).elim,
    fun P D hP hDH _ hD9 _ t _ _ _ => (key P D hP hDH hD9).elim⟩

@[expose] def KSmNoNine (X : Type) [Group X] : Prop :=
  ∀ P : Subgroup X, ParabolicShape X P → ¬ 9 ∣ Nat.card P

theorem ksm_map_of_nine {X : Type} [Group X] (h : KSmNoNine X) : KSmNoNineMap X := by
  intro P hP hdvd
  exact h P hP (dvd_trans hdvd (Subgroup.card_map_dvd (H := P) (MulAut.conj : X →* MulAut X)))

end CFSG.RankThree.PartTwo.Late
