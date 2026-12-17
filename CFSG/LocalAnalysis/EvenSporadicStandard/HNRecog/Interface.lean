module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Defs
public import CFSG.SignalizerFunctorTheorem.Inheritance.Basic
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.EvenSporadicStandard.HNRecog

open Subgroup CFSG.Blueprint CFSG.Blueprint.NativeSporadic
open scoped commutatorElement

abbrev Elem2 (n : ℕ) : Type := Multiplicative (Fin n → ZMod 2)

@[expose] def IsExtensionShape (X : Type*) [Group X] (A B : Type*) [Group A] [Group B] : Prop :=
  ∃ (N : Subgroup X) (_ : N.Normal), Nonempty (N ≃* A) ∧ Nonempty (X ⧸ N ≃* B)

@[expose] def IsShapeTwoTwoSixS5 (X : Type*) [Group X] : Prop :=
  ∃ (V N : Subgroup X) (_ : V.Normal) (_ : N.Normal), V ≤ N ∧ Nonempty (V ≃* Elem2 2) ∧
    Nonempty (N ⧸ V.subgroupOf N ≃* Elem2 6) ∧ Nonempty (X ⧸ N ≃* Equiv.Perm (Fin 5))

@[expose] def IsShapeTwoTwoTimesA8 (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* Elem2 2 × alternatingGroup (Fin 8))

@[expose] def IsShapeTwoTwoTimesTwoFourA5 (X : Type*) [Group X] : Prop :=
  ∃ (Y : Type) (_ : Group Y), IsExtensionShape Y (Elem2 4) (alternatingGroup (Fin 5)) ∧
    Nonempty (X ≃* Elem2 2 × Y)

@[expose] def IsNonsplitDoubleCoverOfS5 (Y : Type*) [Group Y] : Prop :=
  ∃ (Z : Subgroup Y) (_ : Z.Normal), Nat.card Z = 2 ∧ Nonempty (Y ⧸ Z ≃* Equiv.Perm (Fin 5)) ∧
    Z ≤ commutator Y

theorem IsNonsplitDoubleCoverOfS5.no_complement_of_le_commutator {Y : Type*} [Group Y]
    {Z : Subgroup Y} (hZ : Z.Normal) (hcard : Nat.card Z = 2) (hc : Z ≤ commutator Y) :
    ¬ ∃ S : Subgroup Y, Z.IsComplement' S := by
  rintro ⟨S, hS⟩
  have hcen : ∀ z ∈ Z, ∀ y : Y, z * y = y * z := by
    intro z hz y
    by_cases h1 : z = 1
    · simp [h1]
    · obtain ⟨w, _, hw⟩ := (Nat.card_eq_two_iff' (1 : Z)).mp hcard
      have h2 : y * z * y⁻¹ ∈ Z := hZ.conj_mem z hz y
      have h3 : y * z * y⁻¹ ≠ 1 := by
        intro h
        rw [mul_inv_eq_one] at h
        exact h1 (by simpa using h)
      have e1 := hw ⟨z, hz⟩ (fun h => h1 (congrArg Subtype.val h))
      have e2 := hw ⟨y * z * y⁻¹, h2⟩ (fun h => h3 (congrArg Subtype.val h))
      have e3 : y * z * y⁻¹ = z := congrArg Subtype.val (e2.trans e1.symm)
      calc z * y = (y * z * y⁻¹) * y := by rw [e3]
        _ = y * z := by group
  have hcomm_le : commutator Y ≤ S := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro y1 _ y2 _
    obtain ⟨⟨⟨z1, hz1⟩, ⟨s1, hs1⟩⟩, h1⟩ := hS.2 y1
    obtain ⟨⟨⟨z2, hz2⟩, ⟨s2, hs2⟩⟩, h2⟩ := hS.2 y2
    rw [← h1, ← h2]
    rw [commutatorElement_central_mul_left_ch615 (f := z1) (u := s1) (v := z2 * s2) (hcen z1 hz1),
      commutator_mul_right_of_central (z := z2) (s := s2) (t := s1) (hcen z2 hz2)]
    exact mul_mem (mul_mem (mul_mem hs1 hs2) (inv_mem hs1)) (inv_mem hs2)
  have hdisj : Disjoint Z S := hS.disjoint
  have hbot : Z = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall Z).mpr fun z hz => ?_
    simpa using hdisj.le_bot ⟨hz, hcomm_le (hc hz)⟩
  rw [hbot, Subgroup.card_bot] at hcard
  omega

theorem IsNonsplitDoubleCoverOfS5.not_complement {Y : Type*} [Group Y]
    (h : IsNonsplitDoubleCoverOfS5 Y) :
    ∃ (Z : Subgroup Y) (_ : Z.Normal), Nat.card Z = 2 ∧ Nonempty (Y ⧸ Z ≃* Equiv.Perm (Fin 5)) ∧
      ¬ ∃ S : Subgroup Y, Z.IsComplement' S := by
  obtain ⟨Z, hZ, hcard, hiso, hc⟩ := h
  exact ⟨Z, hZ, hcard, hiso,
    IsNonsplitDoubleCoverOfS5.no_complement_of_le_commutator hZ hcard hc⟩

@[expose] def IsShapeCentralizerThree (X : Type*) [Group X] : Prop :=
  ∃ (Y : Type) (_ : Group Y),
    IsExtensionShape Y (Elem2 2 × alternatingGroup (Fin 5)) (Multiplicative (ZMod 2)) ∧
      Nonempty (X ≃* Multiplicative (ZMod 3) × Y)

@[expose] def IsShapeCentralizerFiveA (X : Type*) [Group X] : Prop :=
  ∃ (N S : Subgroup X) (_ : N.Normal), CFSG.IsExtraspecial 5 ↥N ∧ Nat.card N = 5 ^ 3 ∧
    (∀ x : N, x ^ 5 = 1) ∧ Nonempty (S ≃* Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      N.IsComplement' S

@[expose] def IsShapeCentralizerFiveB (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* Multiplicative (ZMod 5) × Multiplicative (ZMod 2) × DihedralGroup 5)

@[expose] def IsShapeCentralizerFiveC (X : Type*) [Group X] : Prop :=
  ∃ (Y : Type) (_ : Group Y), IsNonsplitDoubleCoverOfS5 Y ∧
    Nonempty (X ≃* Multiplicative (ZMod 5) × Y)

@[expose] def IsShapeCentralizerSeven (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* Multiplicative (ZMod 7) × Elem2 2)

@[expose] def IsShapeCentralizerEleven (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* Multiplicative (ZMod 11) × Multiplicative (ZMod 2))

@[expose] def IsShapeK (K : Type*) [Group K] : Prop :=
  ∃ (N : Subgroup K) (_ : N.Normal), IsPGroup 2 N ∧ Nat.card N = 2 ^ 7 ∧
    Nonempty (K ⧸ N ≃* Equiv.Perm (Fin 5)) ∧
    Nonempty (center N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ∧
    ∃ Q : Subgroup N, IsPlusExtraspecial 2 Q ∧ center N ⊔ Q = ⊤ ∧
      Nat.card (center N ⊓ Q : Subgroup N) = 2

structure TwoHSFacts (H : Type) [Group H] (a z b z₁ : H) : Prop where
  center_eq : center H = zpowers a
  orderOf_a : orderOf a = 2
  orderOf_z : orderOf z = 2
  orderOf_b : orderOf b = 2
  orderOf_z₁ : orderOf z₁ = 2
  not_isConj : ∀ i j : Fin 5, i ≠ j →
    ¬ IsConj (![a, z, a * z, b, z₁] i) (![a, z, a * z, b, z₁] j)
  involution_cover : ∀ x : H, orderOf x = 2 → ∃ i : Fin 5, IsConj (![a, z, a * z, b, z₁] i) x
  cent_z : IsShapeTwoTwoSixS5 (centralizer ({z} : Set H))
  cent_az : IsShapeTwoTwoSixS5 (centralizer ({a * z} : Set H))
  cent_b : IsShapeTwoTwoTimesA8 (centralizer ({b} : Set H))
  cent_z₁ : IsShapeTwoTwoTimesTwoFourA5 (centralizer ({z₁} : Set H))
  mem_commutator : a ∈ commutator H ∧ z ∈ commutator H ∧ a * z ∈ commutator H
  not_mem_commutator : b ∉ commutator H ∧ z₁ ∉ commutator H
  K_shape : IsShapeK ↥(commutator H ⊓ centralizer ({z} : Set H))
  center_K : ∀ g : ↥(commutator H ⊓ centralizer ({z} : Set H)),
    g ∈ center ↥(commutator H ⊓ centralizer ({z} : Set H)) ↔ (g : H) ∈ zpowers a ⊔ zpowers z
  exists_sq_eq : ∃ g : H, g ^ 2 = a
  isConj_of_sq_eq : ∀ g g' : H, g ^ 2 = a → g' ^ 2 = a → IsConj g g'
  not_isSectionOf_A8 : ∀ g : H, g ^ 2 = a →
    ¬ CFSG.SignalizerFunctorTheorem.IsSectionOf (alternatingGroup (Fin 8))
      (centralizer ({g} : Set H))
  card_eq : Nat.card H = 2 ^ 11 * 3 ^ 2 * 5 ^ 3 * 7 * 11
  table_three : ∀ x : H, orderOf x = 3 → IsShapeCentralizerThree (centralizer ({x} : Set H))
  table_five : ∀ x : H, orderOf x = 5 →
    IsShapeCentralizerFiveA (centralizer ({x} : Set H)) ∨
      IsShapeCentralizerFiveB (centralizer ({x} : Set H)) ∨
        IsShapeCentralizerFiveC (centralizer ({x} : Set H))
  table_seven : ∀ x : H, orderOf x = 7 → IsShapeCentralizerSeven (centralizer ({x} : Set H))
  table_eleven : ∀ x : H, orderOf x = 11 → IsShapeCentralizerEleven (centralizer ({x} : Set H))
  sl25_le_centralizer : ∀ ρ : H, orderOf ρ = 5 →
    IsShapeCentralizerFiveC (centralizer ({ρ} : Set H)) →
      ∃ S : Subgroup ↥(centralizer ({ρ} : Set H)),
        Nonempty (S ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))
  sylow_two_five : ∀ ρ : H, orderOf ρ = 5 → IsShapeCentralizerFiveB (centralizer ({ρ} : Set H)) →
    ∀ T : Sylow 2 ↥(centralizer ({ρ} : Set H)), ∃ u : H, IsConj z₁ u ∧
      (T : Subgroup ↥(centralizer ({ρ} : Set H))).map (centralizer ({ρ} : Set H)).subtype =
        closure {a, u}
  m11_unique_class : (∃ M : Subgroup H, IsSporadic ↥M .M11) ∧
    ∀ M M' : Subgroup H, IsSporadic ↥M .M11 → IsSporadic ↥M' .M11 →
      ∃ g : H, M' = M.map (MulAut.conj g).toMonoidHom
  m11_centralizer_five : ∀ M : Subgroup H, IsSporadic ↥M .M11 → ∀ ρ ∈ M, orderOf ρ = 5 →
    IsShapeCentralizerFiveB (centralizer ({ρ} : Set H))
  centralizer_five_of_A8 : ∀ c : H, orderOf c = 2 →
    IsShapeTwoTwoTimesA8 (centralizer ({c} : Set H)) →
      ∀ ρ : H, orderOf ρ = 5 → ρ * c = c * ρ → IsShapeCentralizerFiveC (centralizer ({ρ} : Set H))

structure TwoHSInterface : Prop where
  nonempty_mulEquiv : ∀ (H H' : Type) [Group H] [Group H'] (E : Subgroup H) (E' : Subgroup H'),
    TwoHS.IsF5Centralizer H E → TwoHS.IsF5Centralizer H' E' → Nonempty (H ≃* H')
  facts : ∀ (H : Type) [Group H] (E : Subgroup H), TwoHS.IsF5Centralizer H E →
    ∃ a z b z₁ : H, TwoHSFacts H a z b z₁

@[expose] def centerOf {C : Type*} [Group C] (Q : Subgroup C) : Subgroup C :=
  Q ⊓ centralizer (Q : Set C)

structure AschbacherHyp (C : Type) [Group C] (Q : Subgroup C) [Q.Normal] : Prop
    extends IsExtraspecialPlusByA5WrTwoWith C Q where
  irreducible : ∀ W : Subgroup C, centerOf Q ≤ W → W ≤ Q →
    (∀ g ∈ commutator C, ∀ w ∈ W, g * w * g⁻¹ ∈ W) → W = centerOf Q ∨ W = Q
  no_involution : ∀ t ∈ commutator C, t ^ 2 = 1 →
    ¬ Nonempty (↥(centralizer ({(t : C ⧸ Q)} : Set (C ⧸ Q)) ⊓
      (commutator C).map (QuotientGroup.mk' Q)) ≃* Elem2 2 × alternatingGroup (Fin 5))
  exists_involution : ∃ t : C, t ∉ commutator C ∧ t ^ 2 = 1 ∧ ∀ T : Sylow 2 C, t ∈ T →
    ∃ x ∈ Q, (∀ s ∈ (T : Subgroup C) ⊓ commutator C, ⁅x, s⁆ ∈ centerOf Q) ∧
      ⁅t, x⁆ ∉ centerOf Q

@[expose] def AschbacherDichotomy : Prop :=
  ∀ (L : Type) [Group L] (Q : Subgroup L) [Q.Normal], IsPlusExtraspecial 4 Q →
    centralizer (Q : Set L) ≤ Q →
    Nonempty (L ⧸ Q ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) →
      ((∀ W : Subgroup L, centerOf Q ≤ W → W ≤ Q → (∀ g : L, ∀ w ∈ W, g * w * g⁻¹ ∈ W) →
          W = centerOf Q ∨ W = Q) ↔
        ∃ q ∈ Q, q ∉ centerOf Q ∧ ∃ S : Subgroup (L ⧸ Q),
          (∀ x : L ⧸ Q, x ∈ S ↔ ∃ g : L, (g : L ⧸ Q) = x ∧ ⁅g, q⁆ ∈ centerOf Q) ∧
            Nonempty (S ≃* alternatingGroup (Fin 5)))

@[expose] def HaradaHalf : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    CFSG.Assembly.KProper CFSG.Blueprint.Catalog G → ∀ t : G, orderOf t = 2 →
      ∀ E : Subgroup (centralizer ({t} : Set G)),
        TwoHS.IsF5Centralizer (centralizer ({t} : Set G)) E →
          ∃ z : G, orderOf z = 2 ∧ IsExtraspecialPlusByA5WrTwo (centralizer ({z} : Set G))

structure HNSideFacts : Prop where
  finite : Finite (Carrier .HN)
  isSimpleGroup : IsSimpleGroup (Carrier .HN)
  isF5Type : ∃ a z : Carrier .HN, IsF5Type a z
  isF5Centralizer_of_component : ∀ z₀ : Carrier .HN, orderOf z₀ = 2 →
    (∃ K : Subgroup (centralizer ({z₀} : Set (Carrier .HN))), CFSG.IsComponent K) →
      ∃ E : Subgroup (centralizer ({z₀} : Set (Carrier .HN))),
        TwoHS.IsF5Centralizer (centralizer ({z₀} : Set (Carrier .HN))) E

end CFSG.EvenSporadicStandard.HNRecog

end

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
open scoped commutatorElement

public theorem commutator_prod_eq :
    _root_.commutator (Elem2 2 × alternatingGroup (Fin 8)) =
      (⊥ : Subgroup (Elem2 2)).prod ⊤ := by
  apply le_antisymm
  · rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_prod]
    refine ⟨?_, Subgroup.mem_top _⟩
    have hxy : ⁅x, y⁆ = (⁅x.1, y.1⁆, ⁅x.2, y.2⁆) := by
      ext <;> simp [commutatorElement_def]
    rw [hxy]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all x.1 y.1)
  · have hcommB : _root_.commutator (alternatingGroup (Fin 8)) = ⊤ :=
      commutator_alternatingGroup_eq_top (by rw [Nat.card_fin]; norm_num)
    have hran : (MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8))).range =
        (⊥ : Subgroup (Elem2 2)).prod ⊤ := by
      ext p; constructor
      · rintro ⟨b, rfl⟩
        exact ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top b⟩
      · rintro ⟨hp1, -⟩
        exact ⟨p.2, by ext <;> simp [Subgroup.mem_bot.mp hp1]⟩
    rw [← hran]
    intro x hx
    rw [MonoidHom.mem_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have hb : b ∈ _root_.commutator (alternatingGroup (Fin 8)) := by rw [hcommB]; trivial
    have hmapcomm : (_root_.commutator (alternatingGroup (Fin 8))).map
        (MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8))) =
        ⁅(MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8))).range,
          (MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8))).range⁆ := by
      rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top]
    have hmem : MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8)) b ∈
        (_root_.commutator (alternatingGroup (Fin 8))).map
          (MonoidHom.inr (Elem2 2) (alternatingGroup (Fin 8))) :=
      Subgroup.mem_map.mpr ⟨b, hb, rfl⟩
    rw [hmapcomm] at hmem
    exact Subgroup.commutator_mono le_top le_top hmem

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem card_Elem2_eq (n : ℕ) : Nat.card (Elem2 n) = 2 ^ n := by
  change Nat.card (Multiplicative (Fin n → ZMod 2)) = 2 ^ n
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section4

public theorem natCard_elem2_two : Nat.card (Elem2 2) = 4 := by
  show Nat.card (Multiplicative (Fin 2 → ZMod 2)) = 4
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  norm_num

end CFSG.EvenSporadicStandard.HNRecog.Section4

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem elem2_sq (g : Elem2 2) : g * g = 1 := by
  apply Multiplicative.ext
  rw [toAdd_mul, toAdd_one]
  funext i
  exact CharTwo.add_self_eq_zero (g.toAdd i)

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem centerOf_eq_map_center {C : Type*} [Group C] (X : Subgroup C) :
    centerOf X = (Subgroup.center ↥X).map X.subtype := by
  ext g
  constructor
  · rintro ⟨hgX, hgC⟩
    refine ⟨⟨g, hgX⟩, Subgroup.mem_center_iff.mpr fun h => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hgC h h.2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨h, hh⟩)

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public lemma fiberLe_conj_mem_centerOf {C : Type*} [Group C] {Q : Subgroup C} [Q.Normal]
    {x : C} (hx : x ∈ centerOf Q) (t : C) : t * x * t⁻¹ ∈ centerOf Q := by
  obtain ⟨hxQ, hxc⟩ := Subgroup.mem_inf.mp hx
  refine Subgroup.mem_inf.mpr ⟨Subgroup.Normal.conj_mem x hxQ t, ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hxc ⊢
  intro h hh
  have hh' : t⁻¹ * h * t ∈ Q := by
    have := Subgroup.Normal.conj_mem h hh t⁻¹
    simpa using this
  have h1 := hxc _ hh'
  calc h * (t * x * t⁻¹) = t * ((t⁻¹ * h * t) * x) * t⁻¹ := by group
    _ = t * (x * (t⁻¹ * h * t)) * t⁻¹ := by rw [h1]
    _ = (t * x * t⁻¹) * h := by group

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog
open Subgroup
open scoped commutatorElement
variable {C : Type} [Group C] {Q : Subgroup C} [Q.Normal]

public theorem centerOf_conj_mem (g : C) {z : C} (hz : z ∈ centerOf Q) :
    g * z * g⁻¹ ∈ centerOf Q := by
  obtain ⟨hzQ, hzc⟩ := Subgroup.mem_inf.mp hz
  refine Subgroup.mem_inf.mpr ⟨(inferInstance : Q.Normal).conj_mem z hzQ g, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hxQ : g⁻¹ * x * g ∈ Q := by
    simpa using (inferInstance : Q.Normal).conj_mem x hx g⁻¹
  have h1 : (g⁻¹ * x * g) * z = z * (g⁻¹ * x * g) :=
    (Subgroup.mem_centralizer_iff.mp hzc) (g⁻¹ * x * g) hxQ
  calc x * (g * z * g⁻¹) = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by rw [h1]
    _ = (g * z * g⁻¹) * x := by group

end CFSG.EvenSporadicStandard.HNRecog

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem natCard_of_isShapeTwoTwoTimesA8 {X : Type} [Group X]
    (h : IsShapeTwoTwoTimesA8 X) : Nat.card X = 4 * 20160 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_Elem2_eq 2, nat_card_alternatingGroup,
    Nat.card_fin]
  norm_num

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem card_of_isShapeTwoTwoTimesTwoFourA5 {X : Type*} [Group X]
    (h : IsShapeTwoTwoTimesTwoFourA5 X) : Nat.card X = 3840 := by
  obtain ⟨Y, _, hshape, hiso⟩ := h
  obtain ⟨e⟩ := hiso
  have hY : Nat.card Y = 16 * 60 := by
    obtain ⟨N, hN, hNiso, hQiso⟩ := hshape
    have : N.Normal := hN
    obtain ⟨eN⟩ := hNiso
    obtain ⟨eQ⟩ := hQiso
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, Nat.card_congr eQ.toEquiv,
      Nat.card_congr eN.toEquiv, card_Elem2_eq 4, nat_card_alternatingGroup, Nat.card_fin]
    norm_num
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_Elem2_eq 2, hY]
  norm_num

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public lemma fiberLe_sq_mem_centerOf {C : Type*} [Group C] {Q : Subgroup C}
    (hQ : IsPlusExtraspecial 4 Q) {q : C} (hq : q ∈ Q) : q ^ 2 ∈ centerOf Q := by
  have hExt : CFSG.IsExtraspecial 2 ↥Q := hQ.1
  have : CFSG.IsElementaryAbelian 2 (↥Q ⧸ Subgroup.center ↥Q) :=
    hExt.quotient_elementary_abelian
  have hexp : ∀ g : (↥Q ⧸ Subgroup.center ↥Q), g ^ 2 = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (CFSG.IsElementaryAbelian.exponent_dvd_p 2 (↥Q ⧸ Subgroup.center ↥Q))
  have hq2 : (⟨q, hq⟩ : ↥Q) ^ 2 ∈ Subgroup.center ↥Q := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact hexp (⟨q, hq⟩ : ↥Q)
  rw [centerOf_eq_map_center]
  exact Subgroup.mem_map.mpr ⟨(⟨q, hq⟩ : ↥Q) ^ 2, hq2, by simp⟩

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem natCard_of_isShapeTwoTwoTimesTwoFourA5 {X : Type} [Group X]
    (h : IsShapeTwoTwoTimesTwoFourA5 X) : Nat.card X = 4 * (16 * 60) := by
  obtain ⟨Y, _, hshape, hiso⟩ := h
  obtain ⟨e⟩ := hiso
  have hY : Nat.card Y = 16 * 60 := by
    obtain ⟨N, hN, hNiso, hQiso⟩ := hshape
    have : N.Normal := hN
    obtain ⟨eN⟩ := hNiso
    obtain ⟨eQ⟩ := hQiso
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, Nat.card_congr eQ.toEquiv,
      Nat.card_congr eN.toEquiv, card_Elem2_eq 4, nat_card_alternatingGroup, Nat.card_fin]
    norm_num
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_Elem2_eq 2, hY]
  norm_num

end CFSG.EvenSporadicStandard.HNRecog.Section3
