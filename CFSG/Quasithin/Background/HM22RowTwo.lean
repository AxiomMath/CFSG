module

public import CFSG.Quasithin.Background.HM22RowT0
public import CFSG.Quasithin.Background.HM22RowAbs
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin.H.Mathieu.M22Row

open CFSG.Quasithin.H13.MatNCert CFSG.Quasithin.H.Mathieu.H12Cert Matrix

theorem inv_mulVec_mulVec (c : GL (Fin 12) (ZMod 2)) (u : Fin 12 → ZMod 2) :
    ((c⁻¹ : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ
      (((c : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u) = u := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

theorem mulVec_conj (c t : GL (Fin 12) (ZMod 2)) (u : Fin 12 → ZMod 2) :
    ((c * t * c⁻¹ : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ
        (((c : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u) =
      ((c : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ
        (((t : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u) := by
  simp only [Units.val_mul, ← mulVec_mulVec]
  rw [inv_mulVec_mulVec]

theorem exists_conj_T0 {E : Subgroup ↥G} (hE : IsPGroup 2 E) :
    ∃ c : ↥G, ∀ x ∈ E, (c : GL (Fin 12) (ZMod 2))⁻¹ * x * c ∈ T0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : Nat.card ↥(T0.subgroupOf G) = 2 ^ 7 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe T0_le_G).toEquiv, card_T0]
    norm_num
  obtain ⟨c, hc⟩ := exists_conj_le hP (by rw [card_G]; norm_num) hE
  exact ⟨c, fun x hx => Subgroup.mem_subgroupOf.mp (hc x hx)⟩

theorem card_fix_le_of_inv {g : GL (Fin 12) (ZMod 2)}
    (hg : g ∈ G) (hg2 : g * g = 1) (hg1 : g ≠ 1) :
    Nat.card {u : Fin 12 → ZMod 2 //
      ((g : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u = u} ≤ 256 := by
  have h2 : (⟨g, hg⟩ : ↥G) * ⟨g, hg⟩ = 1 := Subtype.ext hg2
  obtain ⟨c, hc⟩ := exists_conj_T0 (isPGroup_two_closure_pair h2 h2 rfl)
  have ht := hc _ (Subgroup.subset_closure (Set.mem_insert _ _))
  rw [← card_fix_conj (c : GL (Fin 12) (ZMod 2)) g]
  have ht2 : ((c : GL (Fin 12) (ZMod 2))⁻¹ * g * c) * ((c : GL (Fin 12) (ZMod 2))⁻¹ * g * c) =
      1 := by
    calc ((c : GL (Fin 12) (ZMod 2))⁻¹ * g * c) * ((c : GL (Fin 12) (ZMod 2))⁻¹ * g * c) =
        (c : GL (Fin 12) (ZMod 2))⁻¹ * (g * g) * c := by group
      _ = 1 := by rw [hg2, mul_one, inv_mul_cancel]
  refine card_fix_le_of_mem_T0 ht ht2 fun h => hg1 ?_
  calc g = (c : GL (Fin 12) (ZMod 2)) * ((c : GL (Fin 12) (ZMod 2))⁻¹ * g * c) *
        (c : GL (Fin 12) (ZMod 2))⁻¹ := by group
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

theorem exists_fix_of_inv {g g' : GL (Fin 12) (ZMod 2)}
    (hg : g ∈ G) (hg' : g' ∈ G) (hg2 : g * g = 1) (hg'2 : g' * g' = 1) (hg1 : g ≠ 1)
    (hg'1 : g' ≠ 1) (hgg' : g * g' = g' * g) (hne : g ≠ g') :
    ∃ u : Fin 12 → ZMod 2,
      ((g : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u = u ∧
        ((g' : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u ≠ u := by
  have h2 : (⟨g, hg⟩ : ↥G) * ⟨g, hg⟩ = 1 := Subtype.ext hg2
  have h2' : (⟨g', hg'⟩ : ↥G) * ⟨g', hg'⟩ = 1 := Subtype.ext hg'2
  have h3 : (⟨g, hg⟩ : ↥G) * ⟨g', hg'⟩ = ⟨g', hg'⟩ * ⟨g, hg⟩ := Subtype.ext hgg'
  obtain ⟨c, hc⟩ := exists_conj_T0 (isPGroup_two_closure_pair h2 h2' h3)
  set d : GL (Fin 12) (ZMod 2) := (c : GL (Fin 12) (ZMod 2)) with hd
  have ht := hc _ (Subgroup.subset_closure (Set.mem_insert _ _))
  have ht' := hc _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  change d⁻¹ * g * d ∈ T0 at ht
  change d⁻¹ * g' * d ∈ T0 at ht'
  have hconj : ∀ x : GL (Fin 12) (ZMod 2), x = d * (d⁻¹ * x * d) * d⁻¹ := fun x => by group
  have hinv2 : ∀ x : GL (Fin 12) (ZMod 2), x * x = 1 → (d⁻¹ * x * d) * (d⁻¹ * x * d) = 1 :=
    fun x hx => by
      calc (d⁻¹ * x * d) * (d⁻¹ * x * d) = d⁻¹ * (x * x) * d := by group
        _ = 1 := by rw [hx, mul_one, inv_mul_cancel]
  have hne1 : ∀ x : GL (Fin 12) (ZMod 2), x ≠ 1 → d⁻¹ * x * d ≠ 1 := fun x hx h => hx (by
    rw [hconj x, h, mul_one, mul_inv_cancel])
  obtain ⟨u, hu, hu'⟩ := exists_fix_of_mem_T0 ht ht' (hinv2 g hg2) (hinv2 g' hg'2) (hne1 g hg1)
    (hne1 g' hg'1) (fun h => hne (by rw [hconj g, h, ← hconj g']))
  refine ⟨((d : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ u, ?_, ?_⟩
  · conv_lhs => rw [hconj g]
    rw [mulVec_conj, hu]
  · conv_lhs => rw [hconj g']
    rw [mulVec_conj]
    intro h
    apply hu'
    have h4 := congrArg
      (fun t => ((d⁻¹ : GL (Fin 12) (ZMod 2)) : Matrix (Fin 12) (Fin 12) (ZMod 2)) *ᵥ t) h
    simpa only [inv_mulVec_mulVec] using h4

end CFSG.Quasithin.H.Mathieu.M22Row
