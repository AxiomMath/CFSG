module

public import CFSG.Sporadic.Schreier.LyCover
public import CFSG.Sporadic.Schreier.LyCoverPres

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Native CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.He.Native

@[expose] def carC (hLySeed : LySeed) (i : Fin 9) : lyC hLySeed :=
  FreeGroup.lift (cC hLySeed) (carT i)

theorem coe_carC (hLySeed : LySeed) (i : Fin 9) :
    (carC hLySeed i : J hLySeed) = evalWord (cStar hLySeed) (carWords i) := by
  rw [carC, carT, ← Subgroup.coe_subtype, map_evalWord, map_evalWord]
  exact evalWord_congr fun l _ => lift_cC_strongF hLySeed _

theorem repM_carMat (hLySeed : LySeed) (i : Fin 9) :
    RepM hLySeed (carMat csArr i) (carC hLySeed i : J hLySeed) := by
  rw [coe_carC hLySeed]
  exact repM_evalWordM hLySeed (fun k => (repM_csArr hLySeed k).1)
    (fun k => (repM_csArr hLySeed k).2) _

theorem repM_carFoldM (hLySeed : LySeed) (w : List (Fin 9)) :
    RepM hLySeed (carFoldM (carMat csArr) w)
      ((w.map fun n => (carC hLySeed n : J hLySeed)).prod) := by
  suffices h : ∀ (X : Mat) (x : J hLySeed), RepM hLySeed X x →
      RepM hLySeed (w.foldl (fun X n => mulM 5 111 X (carMat csArr n)) X)
        (x * (w.map fun n => (carC hLySeed n : J hLySeed)).prod) by
    simpa [carFoldM] using h _ _ (repM_id hLySeed)
  induction w with
  | nil => intro X x hX; simpa using hX
  | cons n w ih =>
    intro X x hX
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _ _ (RepM.mul hLySeed hX (repM_carMat hLySeed n))

theorem eq_of_oneOrA (hLySeed : LySeed) {X : Mat} {x : J hLySeed}
    (hX : RepM hLySeed X x) (h : oneOrA X = true) : x = 1 ∨ x = lyz hLySeed := by
  unfold oneOrA at h
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with h | h
  · rw [h] at hX
    exact Or.inl (RepM.unique hLySeed hX (repM_id hLySeed))
  · rw [h] at hX
    exact Or.inr (RepM.unique hLySeed hX (repM_matA hLySeed))

theorem car_rels (hLySeed : LySeed) (h : carPresOK csArr = true) :
    (∀ i, ((carC hLySeed i ^ 3 : lyC hLySeed) : J hLySeed) = 1 ∨
      ((carC hLySeed i ^ 3 : lyC hLySeed) : J hLySeed) = lyz hLySeed) ∧
    (∀ i j, i < j →
      (((carC hLySeed i * carC hLySeed j) ^ 2 : lyC hLySeed) : J hLySeed) = 1 ∨
      (((carC hLySeed i * carC hLySeed j) ^ 2 : lyC hLySeed) : J hLySeed) =
        lyz hLySeed) ∧
    (∀ k : Fin 2, ((carGenWords k).map fun n => (carC hLySeed n : J hLySeed)).prod =
        cStar hLySeed k ∨
      ((carGenWords k).map fun n => (carC hLySeed n : J hLySeed)).prod =
        cStar hLySeed k * lyz hLySeed) ∧
    (((carC hLySeed 0 * carC hLySeed 1) ^ 2 : lyC hLySeed) : J hLySeed) = lyz hLySeed := by
  unfold carPresOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, beq_iff_eq] at h
  obtain ⟨⟨⟨h3, h2⟩, hu⟩, hz⟩ := h
  refine ⟨fun i => ?_, fun i j hij => ?_, fun k => ?_, ?_⟩
  rotate_left 3
  · have hp := RepM.mul hLySeed (repM_carMat hLySeed 0) (repM_carMat hLySeed 1)
    have hr := RepM.mul hLySeed hp hp
    rw [hz] at hr
    simp only [sq, Subgroup.coe_mul]
    exact RepM.unique hLySeed hr (repM_matA hLySeed)
  · have hr := RepM.mul hLySeed
      (RepM.mul hLySeed (repM_carMat hLySeed i) (repM_carMat hLySeed i))
      (repM_carMat hLySeed i)
    rw [Subgroup.coe_pow, pow_three, ← mul_assoc]
    exact eq_of_oneOrA hLySeed hr (h3 i)
  · have hp := RepM.mul hLySeed (repM_carMat hLySeed i) (repM_carMat hLySeed j)
    simp only [sq, Subgroup.coe_mul]
    rcases h2 i j with h | h
    · exact absurd hij (not_lt.2 h)
    · exact eq_of_oneOrA hLySeed (RepM.mul hLySeed hp hp) h
  · have hk := (repM_csArr hLySeed k).1
    rcases hu k with e | e
    · exact Or.inl (RepM.unique hLySeed (repM_carFoldM hLySeed _) (e ▸ hk))
    · refine Or.inr (RepM.unique hLySeed (repM_carFoldM hLySeed _) ?_)
      rw [e]
      exact RepM.mul hLySeed hk (repM_matA hLySeed)

end CFSG.Sporadic.LySchreier
