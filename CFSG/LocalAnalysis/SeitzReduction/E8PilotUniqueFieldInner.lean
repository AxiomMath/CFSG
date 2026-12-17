module

public import CFSG.LocalAnalysis.SeitzReduction.E6PilotUniqueFieldInner
public import CFSG.LocalAnalysis.SeitzReduction.E8PilotPositionCenter
public import CFSG.LocalAnalysis.SeitzReduction.HypothesisOneClassListE8
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.SeitzReduction.E8Pilot

open Subgroup CFSG.Open CFSG.EvenSmallLie CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.ComponentClassification (OuterAutomorphisms.inner OuterAutomorphisms.Outer)

@[expose] def e8Frame : Fin 3 → List (Fin Tag.E8.rank → ℤ) :=
  ![oddDerivE8YFrame, oddDerivE8ZFrame, oddDerivE8UFrame]

@[expose] def e8CentList : Fin 3 → List (Fin Tag.E8.rank → ℤ) :=
  ![
    [![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1],
      ![0, 0, 0, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0],
      ![1, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0],
      ![0, 1, 1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0],
      ![1, 0, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 0],
      ![0, 1, 1, 2, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 0, 0],
      ![1, 1, 1, 2, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 1, 1, 0],
      ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 0],
      ![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0], ![0, 1, 1, 2, 1, 1, 1, 1],
      ![0, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 1, 0],
      ![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 1, 1],
      ![0, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 0],
      ![1, 1, 2, 2, 1, 1, 1, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 1, 1],
      ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 2, 2, 1, 1, 1, 1],
      ![1, 1, 2, 2, 2, 1, 1, 0], ![1, 1, 2, 3, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 1],
      ![1, 1, 1, 2, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 2, 1, 0],
      ![1, 1, 2, 3, 2, 1, 1, 0], ![1, 2, 2, 3, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 2, 1],
      ![1, 1, 2, 2, 2, 2, 1, 1], ![1, 1, 2, 3, 2, 1, 1, 1], ![1, 1, 2, 3, 2, 2, 1, 0],
      ![1, 2, 2, 3, 2, 1, 1, 0], ![1, 1, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 2, 1, 1],
      ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 0]],
    [![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 1, 1, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 0],
      ![0, 0, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0],
      ![0, 1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 1, 1, 1, 0],
      ![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 2, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 0, 0],
      ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 0],
      ![1, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 1],
      ![0, 1, 1, 2, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 0],
      ![1, 1, 1, 2, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 1, 1], ![0, 1, 1, 2, 2, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 1, 0], ![0, 1, 1, 2, 2, 1, 1, 1],
      ![1, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 2, 2, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 1, 0],
      ![1, 1, 2, 2, 2, 1, 1, 0], ![1, 1, 2, 3, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 1],
      ![1, 1, 1, 2, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 2, 1, 0],
      ![1, 1, 2, 3, 2, 1, 1, 0], ![1, 2, 2, 3, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 2, 1],
      ![1, 1, 2, 2, 2, 2, 1, 1], ![1, 1, 2, 3, 2, 1, 1, 1], ![1, 1, 2, 3, 2, 2, 1, 0],
      ![1, 2, 2, 3, 2, 1, 1, 0], ![1, 1, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 2, 1, 1],
      ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 0],
      ![1, 1, 2, 3, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 1],
      ![1, 2, 2, 3, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 3, 2, 2, 2, 1],
      ![1, 2, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 4, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 3, 2, 1],
      ![1, 2, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 4, 3, 2, 1, 1], ![1, 2, 3, 4, 3, 2, 1, 0],
      ![1, 2, 2, 3, 3, 3, 2, 1], ![1, 2, 2, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 3, 2, 1, 1],
      ![2, 2, 3, 4, 3, 2, 1, 0], ![1, 2, 2, 4, 3, 3, 2, 1], ![1, 2, 3, 4, 3, 2, 2, 1]],
    [![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 0],
      ![0, 1, 1, 2, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 1, 0], ![0, 1, 1, 2, 2, 1, 0, 0],
      ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 1, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 1, 0],
      ![1, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 2, 2, 1, 1, 1, 0], ![1, 1, 1, 2, 2, 1, 1, 1],
      ![1, 1, 2, 2, 1, 1, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 0], ![1, 1, 1, 2, 2, 2, 1, 1],
      ![1, 1, 2, 2, 2, 1, 1, 1], ![1, 2, 2, 3, 2, 1, 0, 0], ![1, 1, 2, 3, 2, 2, 1, 0],
      ![1, 2, 2, 3, 2, 1, 1, 0], ![1, 1, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 2, 1, 1],
      ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 0],
      ![1, 1, 2, 3, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 1],
      ![1, 2, 2, 3, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 3, 2, 2, 2, 1],
      ![1, 2, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 4, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 3, 2, 1],
      ![1, 2, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 4, 3, 2, 1, 1], ![1, 2, 3, 4, 3, 2, 1, 0],
      ![1, 2, 2, 3, 3, 3, 2, 1], ![1, 2, 2, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 3, 2, 1, 1],
      ![2, 2, 3, 4, 3, 2, 1, 0], ![1, 2, 2, 4, 3, 3, 2, 1], ![1, 2, 3, 4, 3, 2, 2, 1],
      ![2, 2, 3, 4, 3, 2, 1, 1], ![1, 2, 2, 4, 4, 3, 2, 1], ![1, 2, 3, 4, 3, 3, 2, 1],
      ![2, 2, 3, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 4, 3, 2, 1], ![2, 2, 3, 4, 3, 3, 2, 1],
      ![1, 2, 3, 5, 4, 3, 2, 1], ![2, 2, 3, 4, 4, 3, 2, 1], ![1, 3, 3, 5, 4, 3, 2, 1],
      ![2, 2, 3, 5, 4, 3, 2, 1], ![2, 2, 4, 5, 4, 3, 2, 1], ![2, 3, 3, 5, 4, 3, 2, 1],
      ![2, 3, 4, 5, 4, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1], ![2, 3, 4, 6, 5, 3, 2, 1],
      ![2, 3, 4, 6, 5, 4, 2, 1], ![2, 3, 4, 6, 5, 4, 3, 1], ![2, 3, 4, 6, 5, 4, 3, 2]]
  ]

theorem e8CentList_check (κ : Fin 3) :
    (e8CentList κ).Nodup ∧ (∀ γ ∈ e8CentList κ, oddDerivIsRootB .E8 γ = true ∧ 0 < height γ) ∧
      (∀ γ ∈ e8CentList κ, ∀ σ ∈ e8Frame κ,
        γ = σ ∨ (γ ≠ -σ ∧ oddDerivNotRootB .E8 (γ + σ) = true)) ∧
      (∀ σ ∈ e8Frame κ, oddDerivIsRootB .E8 σ = true) ∧ (e8CentList κ).length = 72 := by
  revert κ
  decide +kernel


section Bounds

variable {K : Type} [Field K]

theorem commute_pinnedX_e8Frame (κ : Fin 3) {γ : Fin Tag.E8.rank → ℤ}
    (hγ : γ ∈ e8CentList κ) (c : K) :
    Commute (pinnedX .E8 K γ c) (((e8Frame κ).map fun σ => pinnedX .E8 K σ 1).prod) := by
  obtain ⟨-, hroot, hcomm, hframe, -⟩ := e8CentList_check κ
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hy
  have hσr : IsRoot .E8 σ := isRoot_of_oddDerivIsRootB (hframe σ hσ)
  refine E6Pilot.commute_pinnedX_of_eq_or_not_isRoot (Or.inr (Or.inr (Or.inr rfl)))
    (isRoot_of_oddDerivIsRootB (hroot γ hγ).1) hσr ?_ c 1
  rcases hcomm γ hγ σ hσ with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, not_isRoot_of_oddDerivNotRootB h2⟩

variable [Finite K]

theorem pow_dvd_card_centralizer_e8Frame {f : ℕ} (hK : Nat.card K = 2 ^ f) (κ : Fin 3) :
    2 ^ (f * 72) ∣ Nat.card (centralizer ({(⟨((e8Frame κ).map fun σ => pinnedX .E8 K σ 1).prod,
      list_prod_map_pinnedX_mem_adjointGroup _⟩ : adjointGroup .E8 K)} :
        Set (adjointGroup .E8 K))) := by
  obtain ⟨hnodup, hroot, -, -, hlen⟩ := e8CentList_check κ
  have hinj : Function.Injective (e8CentList κ).get := List.nodup_iff_injective_get.1 hnodup
  have hpos : ∀ i, IsRoot .E8 ((e8CentList κ).get i) ∧ 0 < height ((e8CentList κ).get i) :=
    fun i => ⟨isRoot_of_oddDerivIsRootB (hroot _ (List.get_mem _ _)).1,
      (hroot _ (List.get_mem _ _)).2⟩
  obtain ⟨hU, hψ⟩ := positive_root_product_injectivity .E8 K _ hinj hpos
  refine E6Pilot.pow_dvd_card_centralizer_of_injective Nat.prime_two hK _
    (X := Fin (e8CentList κ).length → K) ?_ _ hψ hU fun c => ?_
  · rw [Nat.card_fun, Nat.card_fin, hK, ← pow_mul, hlen]
  · refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact commute_pinnedX_e8Frame κ (List.get_mem _ _) (c i)

theorem pow_dvd_card_centralizer_highRoot_E8 {f : ℕ} (hK : Nat.card K = 2 ^ f) :
    2 ^ (f * 120) ∣ Nat.card (centralizer ({(⟨pinnedX .E8 K (highRoot .E8) 1,
      pinnedX_mem_adjointGroup _ _⟩ : adjointGroup .E8 K)} : Set (adjointGroup .E8 K))) := by
  have : Finite (ModGL Tag.E8 K) := finite_modGL
  refine E6Pilot.pow_dvd_card_centralizer_of_injective Nat.prime_two hK _
    (X := posUnipotent .E8 K) ?_ (fun u => (u : ModGL .E8 K)) Subtype.val_injective
    (fun u => u.2) fun u => ?_
  · rw [card_posUnipotent, hK, ← pow_mul, CFSG.Timmesfeld.ExceptionalOrders.ncard_posRoots_E8]
  · exact mem_centralizer_singleton_iff.1 (posUnipotent_le_centralizer_pinnedX_highRoot 1 u.2)

theorem two_pow_dvd_card_centralizer_E8 {f : ℕ} (hK : Nat.card K = 2 ^ f)
    {w : adjointGroup .E8 K} (hw : orderOf w = 2) :
    2 ^ (72 * f) ∣ Nat.card (centralizer ({w} : Set (adjointGroup .E8 K))) := by
  have : CharP K 2 := charTwo_of_natCard_eq_two_pow hK
  have hw2 : w ^ 2 = 1 := hw ▸ pow_orderOf_eq_one w
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hw
    exact absurd hw (by norm_num)
  obtain ⟨g, hg⟩ := classListE8_exists_conj_mem_innerRepsE8 hw2 hw1
  have hcard : ∀ v : adjointGroup .E8 K, g * w * g⁻¹ = v →
      Nat.card (centralizer ({w} : Set (adjointGroup .E8 K))) =
        Nat.card (centralizer ({v} : Set (adjointGroup .E8 K))) := by
    rintro v rfl
    have hmap : (centralizer ({w} : Set (adjointGroup .E8 K))).map (MulAut.conj g).toMonoidHom =
        centralizer ({g * w * g⁻¹} : Set (adjointGroup .E8 K)) := by
      ext x
      simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        mem_centralizer_singleton_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        calc g * y * g⁻¹ * (g * w * g⁻¹) = g * (y * w) * g⁻¹ := by group
          _ = g * (w * y) * g⁻¹ := by rw [hy]
          _ = g * w * g⁻¹ * (g * y * g⁻¹) := by group
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, by group⟩
        calc g⁻¹ * x * g * w = g⁻¹ * (x * (g * w * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * w * g⁻¹) * x) * g := by rw [hx]
          _ = w * (g⁻¹ * x * g) := by group
    rw [← hmap, card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective]
  simp only [innerRepsE8, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h | h
  · rw [hcard _ h]
    exact (pow_dvd_pow 2 (by omega)).trans (pow_dvd_card_centralizer_highRoot_E8 hK)
  · rw [hcard _ h]
    exact (pow_dvd_pow 2 (by omega)).trans (pow_dvd_card_centralizer_e8Frame hK 0)
  · rw [hcard _ h]
    exact (pow_dvd_pow 2 (by omega)).trans (pow_dvd_card_centralizer_e8Frame hK 1)
  · rw [hcard _ h]
    exact (pow_dvd_pow 2 (by omega)).trans (pow_dvd_card_centralizer_e8Frame hK 2)

end Bounds

section TwoParts

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

theorem factorization_card_le_of_le_centralizer_E8 (hL : standardComponentIsStandard L) {f : ℕ}
    {K : Type} [Field K] (hK : Nat.card K = 2 ^ f) (e : L ≃* adjointGroup .E8 K) {t : G}
    (ht : orderOf t = 2)
    (hKt : centralizer (L : Set G) ⊓ centralizer ({t} : Set G) = zpowers t) {X : Subgroup G}
    (hXt : X ≤ centralizer ({t} : Set G)) :
    (Nat.card X).factorization 2 ≤ 120 * f + 1 + f.factorization 2 := by
  have hf := F4Pilot.one_le_of_natCard_eq_two_pow hK
  have := finite_of_card_eq_two_pow hK
  have := charTwo_of_natCard_eq_two_pow hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (adjointGroup .E8 K) := by
    have : Finite (ModGL Tag.E8 K) := finite_modGL
    infer_instance
  have h1 := E6Pilot.card_dvd_two_mul_card_mulAut_of_le_centralizer hL e ht hKt hXt
  have h2 := E6Pilot.card_mulAut_dvd_card_mul_card_outer (adjointGroup .E8 K)
  have h3 := (ordinary_E_outer_order_Cartan_divisor Tag.E8 (Or.inr (Or.inr rfl)) Nat.prime_two hf
    K hK 1 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).1
  rw [one_mul, one_mul] at h3
  have h4 : Nat.card X ∣ 2 * (Nat.card (adjointGroup .E8 K) * f) :=
    h1.trans (Nat.mul_dvd_mul_left 2 (h2.trans (Nat.mul_dvd_mul_left _ h3)))
  have hC0 : Nat.card (adjointGroup .E8 K) ≠ 0 := Nat.card_pos.ne'
  have hf0 : f ≠ 0 := by omega
  have hN0 : Nat.card (adjointGroup .E8 K) * f ≠ 0 := mul_ne_zero hC0 hf0
  have h5 := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_ne_zero two_ne_zero hN0)).2 h4 2
  rw [Nat.factorization_mul two_ne_zero hN0, add_apply, Nat.factorization_mul hC0 hf0,
    add_apply, Nat.Prime.factorization_self Nat.prime_two,
    E6Pilot.factorization_card_adjointGroup hK,
    CFSG.Timmesfeld.ExceptionalOrders.ncard_posRoots_E8] at h5
  omega

end TwoParts

section Inner

variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

theorem not_exists_inner_E8_field (hset : StandardSetting G L)
    {f : ℕ} {K : Type} [Field K] (hK : Nat.card K = 2 ^ f) (e : L ≃* adjointGroup .E8 K) {t : G}
    (ht : orderOf t = 2)
    (hKt : centralizer (L : Set G) ⊓ centralizer ({t} : Set G) = zpowers t) {M : Subgroup G}
    {K₂ : Type} [Field K₂] (hK₂ : Nat.card K₂ = 2 ^ (2 * f)) (eM : M ≃* adjointGroup .E8 K₂) :
    ¬ ∃ m ∈ M, ∀ x ∈ M, t * x * t⁻¹ = m * x * m⁻¹ := by
  have := finite_of_card_eq_two_pow hK₂
  have := charTwo_of_natCard_eq_two_pow hK₂
  have hf := F4Pilot.one_le_of_natCard_eq_two_pow hK
  refine E6Pilot.not_exists_inner_of_two_pow_dvd_centralizer ht eM
    (center_adjointGroup_eq_bot_field _ K₂)
    (E6Pilot.orderOf_pinnedX_one_adjointGroup (τ := .E8) (Pi.single (0 : Fin 8) 1))
    (a := 72 * (2 * f)) (fun w hw => two_pow_dvd_card_centralizer_E8 hK₂ hw) fun hdvd => ?_
  have hb := factorization_card_le_of_le_centralizer_E8 hset.standard hK e ht hKt
    (le_refl (centralizer ({t} : Set G)))
  have h1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').1 hdvd
  have hlt : f.factorization 2 < f := Nat.factorization_lt 2 (by omega)
  omega

theorem not_mem_E8_field (hset : StandardSetting G L) {f : ℕ}
    {K : Type} [Field K] (hK : Nat.card K = 2 ^ f) (e : L ≃* adjointGroup .E8 K) {t : G}
    (ht : orderOf t = 2)
    (hKt : centralizer (L : Set G) ⊓ centralizer ({t} : Set G) = zpowers t) {M : Subgroup G}
    {K₂ : Type} [Field K₂] (hK₂ : Nat.card K₂ = 2 ^ (2 * f)) (eM : M ≃* adjointGroup .E8 K₂) :
    t ∉ M :=
  fun htM => not_exists_inner_E8_field hset hK e ht hKt hK₂ eM ⟨t, htM, fun _ _ => rfl⟩

end Inner

end CFSG.SeitzReduction.E8Pilot
