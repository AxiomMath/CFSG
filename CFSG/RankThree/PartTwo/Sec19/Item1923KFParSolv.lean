module

public import CFSG.RankThree.PartTwo.Sec19.Item1923Defs
import CFSG.Mathlib.Algebra.Group.Int.Units
import CFSG.Mathlib.Algebra.Star.SelfAdjoint
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.RankThree.PartTwo.Late

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
open CFSG.ABGLocalTools (IsSylowOf)
open CFSG.Assembly.RankThreeEven (projSL)
open CFSG.ComponentClassification.OuterAutomorphisms (inner Outer)
open CFSG.RankThree.PartTwo.Sec19 (starIm IsList194 IsSmall194 IsTripleA6 IsProperParabolic
  Item194UsedWide3 Item316)

variable {G : Type} [Group G] [Finite G] {A M N L K : Subgroup G} {c : G}

private theorem kfPar_solvable_map_subtype {X : Type} [Group X] (H : Subgroup X)
    (T : Subgroup ↥H) [Group.IsSolvable ↥T] : Group.IsSolvable ↥(T.map H.subtype) :=
  Group.isSolvable_of_surjective
    (f := (Subgroup.equivMapOfInjective T H.subtype H.subtype_injective).toMonoidHom)
    (Subgroup.equivMapOfInjective T H.subtype H.subtype_injective).surjective

private theorem kfPar_normalizes {X : Type} [Group X]
    (h : ∀ T D : Subgroup X, IsSylowOf 2 T ⊤ → T ≤ D → Group.IsSolvable ↥D →
      D ≤ Subgroup.normalizer (T : Set X))
    {P Q : Subgroup X} (hQ : IsSylowOf 2 Q ⊤) (_hQP : Q ≤ P)
    {S : Subgroup (MulAut X)} (hSP : S ≤ P.map (MulAut.conj : X →* MulAut X))
    [Group.IsSolvable ↥S] (hQS : Q.map (MulAut.conj : X →* MulAut X) ≤ S)
    {e : MulAut X} (he : e ∈ S) :
    ∀ c ∈ Q.map (MulAut.conj : X →* MulAut X),
      e * c * e⁻¹ ∈ Q.map (MulAut.conj : X →* MulAut X) := by
  have hDX : Q ≤ S.comap (MulAut.conj : X →* MulAut X) := fun q hq =>
    Subgroup.mem_comap.2 (hQS (Subgroup.mem_map_of_mem _ hq))
  have hN := h Q _ hQ hDX (ksm_solvable_comap_conj S)
  obtain ⟨y, hyP, hye⟩ := Subgroup.mem_map.1 (hSP he)
  have hyD : y ∈ S.comap (MulAut.conj : X →* MulAut X) :=
    Subgroup.mem_comap.2 (by rw [hye]; exact he)
  have hyq : ∀ q ∈ Q, y * q * y⁻¹ ∈ Q := fun q hq =>
    (Subgroup.mem_normalizer_iff.1 (hN hyD) q).1 hq
  intro c hc
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hc
  rw [← hye]
  have hid : MulAut.conj y * MulAut.conj q * (MulAut.conj y)⁻¹ =
      MulAut.conj (y * q * y⁻¹) := by
    simp only [map_mul, map_inv]
  rw [hid]
  exact Subgroup.mem_map_of_mem _ (hyq q hq)

private theorem kfPar_noInv_core {X : Type} [Group X] [Finite X]
    (h : ∀ T D : Subgroup X, IsSylowOf 2 T ⊤ → T ≤ D → Group.IsSolvable ↥D →
      D ≤ Subgroup.normalizer (T : Set X))
    {P : Subgroup X} (hP : ParabolicShape X P) {D : Subgroup (MulAut X)}
    (hD3 : CFSG.Assembly.IsElemAbelian 3 D) (hD9 : Nat.card D = 9)
    (_hDH : D ≤ P.map (MulAut.conj : X →* MulAut X))
    (hDO : D ≤ (Sec4.oTwoP 3 ↥(P.map (MulAut.conj : X →* MulAut X))).map
      (P.map (MulAut.conj : X →* MulAut X)).subtype)
    {z : X} (hzP : z ∈ P) {k : ℕ} (hzk : z ^ 2 ^ k = 1)
    (hz : ∀ d ∈ D, MulAut.conj z * d * (MulAut.conj z)⁻¹ = d⁻¹) : False := by
  obtain ⟨Q, hQP, hzQ⟩ := ksm_exists_sylow_containing hzP (ksm_isPGroup_zpowers hzk)
  have hQ2 : IsSylowOf 2 Q ⊤ := kfPar_isSylow_top_of_parabolic hP hQP
  have hQle : Q ≤ P := hQP.le
  have hCH : Q.map (MulAut.conj : X →* MulAut X) ≤ P.map (MulAut.conj : X →* MulAut X) :=
    Subgroup.map_mono hQle
  have hCQ2 : IsPGroup 2 (Q.map (MulAut.conj : X →* MulAut X)) := hQP.isPGroup.map _
  obtain ⟨S, hSP, hSsolv, hCS, hDS⟩ := ksm_exists_solv_overgroup hCH hCQ2 hDO
  obtain ⟨e, heD, he1⟩ : ∃ e ∈ D, e ≠ 1 := by
    have hD1 : D ≠ ⊥ := by
      intro hb
      rw [hb] at hD9
      simp at hD9
    obtain ⟨⟨e, he⟩, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hD1
    exact ⟨e, he, fun h1 => hne (Subtype.ext h1)⟩
  have hnorm := kfPar_normalizes h hQ2 hQle hSP hCS (hDS heD)
  have hzCQ : MulAut.conj z ∈ Q.map (MulAut.conj : X →* MulAut X) :=
    Subgroup.mem_map_of_mem _ hzQ
  have hconj : MulAut.conj z * e * (MulAut.conj z)⁻¹ = e⁻¹ := hz e heD
  have hee : e⁻¹ * e⁻¹ ∈ Q.map (MulAut.conj : X →* MulAut X) := by
    have h1 : e⁻¹ * e⁻¹ = MulAut.conj z * (e * (MulAut.conj z)⁻¹ * e⁻¹) := by
      calc e⁻¹ * e⁻¹ = (MulAut.conj z * e * (MulAut.conj z)⁻¹) * e⁻¹ := by rw [hconj]
        _ = MulAut.conj z * (e * (MulAut.conj z)⁻¹ * e⁻¹) := by group
    rw [h1]
    exact (Q.map (MulAut.conj : X →* MulAut X)).mul_mem hzCQ
      (hnorm _ ((Q.map (MulAut.conj : X →* MulAut X)).inv_mem hzCQ))
  have heCQ : e ∈ Q.map (MulAut.conj : X →* MulAut X) := by
    have h2 : e⁻¹ * e⁻¹ * e ^ 3 = e := by group
    rw [hD3.2 e heD, mul_one] at h2
    rw [← h2]
    exact hee
  obtain ⟨j, hj⟩ := isPGroup_iff_pow_pow_eq_one.1 hCQ2 ⟨e, heCQ⟩
  have hj' : e ^ 2 ^ j = 1 := congrArg Subtype.val hj
  exact he1 (eq_one_of_pow_three_of_pow_two_pow (hD3.2 e heD) hj')

private theorem kfPar_noInv_of_inverts {X : Type} [Group X] [Finite X]
    (h : ∀ T D : Subgroup X, IsSylowOf 2 T ⊤ → T ≤ D → Group.IsSolvable ↥D →
      D ≤ Subgroup.normalizer (T : Set X))
    {P : Subgroup X} (hP : ParabolicShape X P) {D : Subgroup (MulAut X)}
    (hD3 : CFSG.Assembly.IsElemAbelian 3 D) (hD9 : Nat.card D = 9)
    (hDH : D ≤ P.map (MulAut.conj : X →* MulAut X))
    (hDO : D ≤ (Sec4.oTwoP 3 ↥(P.map (MulAut.conj : X →* MulAut X))).map
      (P.map (MulAut.conj : X →* MulAut X)).subtype)
    {w : X} (hwP : w ∈ P)
    (hw : ∀ d ∈ D, MulAut.conj w * d * (MulAut.conj w)⁻¹ = d⁻¹) : False := by
  obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos w).ne'
  have hzk : (w ^ m) ^ 2 ^ k = 1 := by
    rw [← pow_mul, mul_comm m, ← hk, pow_orderOf_eq_one]
  refine kfPar_noInv_core h hP hD3 hD9 hDH hDO (pow_mem hwP m) hzk ?_
  intro d hd
  rw [map_pow]
  exact ksm_pow_odd_inverts hw hm d hd

theorem noInverting_of_solvOver {X : Type} [Group X] [Finite X]
    (h : ∀ T D : Subgroup X, IsSylowOf 2 T ⊤ → T ≤ D → Group.IsSolvable ↥D →
      D ≤ Subgroup.normalizer (T : Set X)) :
    NoInvertingInParabolic X ∧ NoSquareInvertingInParabolic X := by
  unfold NoInvertingInParabolic NoSquareInvertingInParabolic
  refine ⟨fun P D hP hDH hD3 hD9 hDO t htP _ hinv => ?_,
    fun P D hP hDH hD3 hD9 hDO t htP _ hinv => ?_⟩
  · obtain ⟨y, hyP, rfl⟩ := Subgroup.mem_map.1 htP
    exact kfPar_noInv_of_inverts h hP hD3 hD9 hDH hDO hyP hinv
  · obtain ⟨y, hyP, rfl⟩ := Subgroup.mem_map.1 htP
    exact kfPar_noInv_of_inverts h hP hD3 hD9 hDH hDO (pow_mem hyP 2)
      (fun d hd => by rw [map_pow]; exact hinv d hd)

end CFSG.RankThree.PartTwo.Late
