module

public import CFSG.LocalAnalysis.StandardType.GGInnerD4Regimes
public import CFSG.LocalAnalysis.StandardType.GGK1ScMain
public import CFSG.LocalAnalysis.StandardType.GGMultTableCl
public import CFSG.LocalAnalysis.StandardType.GGLabelRigid

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

private def ltrd4a_Sunion (lab : LargeEvenLabel) : Prop :=
  ((lab.tag = .A ∧ ¬ (3 ∣ lab.rank + 1 ∧ 3 ∣ 2 ^ lab.n - 1)) ∨
    (lab.tag = .twA ∧ ¬ (3 ∣ lab.rank + 1 ∧ 3 ∣ 2 ^ lab.n + 1))) ∨
  ((lab.tag = .D ∨ lab.tag = .twD) ∧ lab.rank ≤ 3)

private theorem ltrd4a_generic {lab : LargeEvenLabel} (hS : ltrd4a_Sunion lab) :
    GGKacGenericCl lab 3 := by
  refine ⟨by norm_num, by norm_num, ltqS1_three_dvd lab.n, ?_, ?_, ?_⟩
  · rcases hS with (h | h) | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · rcases h.1 with hD | htwD
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hD))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htwD))))
  · rintro ⟨hA, h1, h2⟩
    rcases hS with (h | h) | h
    · exact h.2 ⟨h1, h2⟩
    · exact absurd (hA.symm.trans h.1) (by decide)
    · rcases h.1 with hD | htwD
      · exact absurd (hA.symm.trans hD) (by decide)
      · exact absurd (hA.symm.trans htwD) (by decide)
  · rintro ⟨hA, h1, h2⟩
    rcases hS with (h | h) | h
    · exact absurd (hA.symm.trans h.1) (by decide)
    · exact h.2 ⟨h1, h2⟩
    · rcases h.1 with hD | htwD
      · exact absurd (hA.symm.trans hD) (by decide)
      · exact absurd (hA.symm.trans htwD) (by decide)

private theorem ltrd4a_datumA_tag {p nf d : ℕ} {tw : Bool} {m : List ℕ} {o : GGKacOrbit}
    (ho : o ∈ (ggMultDatumA p nf d tw m).orbits) :
    o.lab.tag = .A ∨ o.lab.tag = .twA := by
  unfold ggMultDatumA at ho
  dsimp only at ho
  by_cases htriv : (tw = false ∧ d = 1) ∨ (tw = true ∧ d = 2)
  · rw [ite_eq_left htriv] at ho
    dsimp only at ho
    rw [List.mem_map] at ho
    obtain ⟨j, -, rfl⟩ := ho
    exact ltrd4a_blockA_tag _ _ _
  · rw [ite_eq_right htriv] at ho
    dsimp only at ho
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · by_cases hhead : 2 ≤ m.headD 0
      · rw [ite_eq_left hhead] at ho
        by_cases htw : tw = false
        · rw [ite_eq_left htw] at ho
          rw [List.mem_singleton] at ho
          subst ho
          exact Or.inl rfl
        · rw [ite_eq_right htw] at ho
          rw [List.mem_singleton] at ho
          subst ho
          exact ltrd4a_blockA_tag _ _ _
      · rw [ite_eq_right hhead] at ho
        simp at ho
    · rw [List.mem_map] at ho
      obtain ⟨j, -, rfl⟩ := ho
      exact Or.inl rfl

private theorem ltrd4a_A_table_no_D {r p n : ℕ} {tw : Bool} {D : GGKacDatum}
    (hmem : D ∈ ggMultTableCl (.A r) tw p n) {o : GGKacOrbit} (ho : o ∈ D.orbits) :
    o.lab.tag ≠ .D := by
  have hd : ggMultOrd p n ≠ 0 := by
    intro h0
    have hnil : ggMultTableCl (.A r) tw p n = [] := by
      simp [ggMultTableCl, h0]
    rw [hnil] at hmem
    simp at hmem
  obtain ⟨m', -, -, -, hD'⟩ := (mem_ggMultTableCl_A hd).mp hmem
  rw [hD'] at ho
  rcases ltrd4a_datumA_tag ho with h | h <;> rw [h] <;> decide

private theorem ltrd4a_typeCl_A {lab : LargeEvenLabel} (hΛ : LargeEvenInLambda2 lab)
    (hS : ltrd4a_Sunion lab) {T : GGKacTypeCl} {tw : Bool} {m : ℕ}
    (hT : ggKacTypeClOfLabel lab = some (T, tw, m)) :
    ∃ r' : ℕ, T = .A r' := by
  obtain ⟨tag, r, n⟩ := lab
  rcases hS with (h | h) | h
  · have ht : tag = .A := h.1
    subst ht
    simp [ggKacTypeClOfLabel] at hT
    exact ⟨r, hT.1.symm⟩
  · have ht : tag = .twA := h.1
    subst ht
    simp [ggKacTypeClOfLabel] at hT
    exact ⟨r, hT.1.symm⟩
  · have hrk : r ≤ 3 := h.2
    rcases h.1 with hD | htwD
    · have ht : tag = .D := hD
      subst ht
      have hrank : 3 ≤ r := hΛ.2
      have hr3 : r = 3 := by omega
      subst hr3
      simp [ggKacTypeClOfLabel] at hT
      exact ⟨3, hT.1.symm⟩
    · have ht : tag = .twD := htwD
      subst ht
      have hrank : 2 ≤ r := hΛ.2
      have hr : r = 2 ∨ r = 3 := by omega
      rcases hr with hr2 | hr3
      · subst hr2
        simp [ggKacTypeClOfLabel] at hT
        exact ⟨1, hT.1.symm⟩
      · subst hr3
        simp [ggKacTypeClOfLabel] at hT
        exact ⟨3, hT.1.symm⟩

private theorem ltrd4a_no_D {lab : LargeEvenLabel} (hΛ : LargeEvenInLambda2 lab)
    (hS : ltrd4a_Sunion lab) {D : GGKacDatum} (hD : GGMultValidCl lab 3 D)
    {o : GGKacOrbit} (ho : o ∈ D.orbits) : o.lab.tag ≠ .D := by
  obtain ⟨T, tw, m, hT, hmem⟩ := hD
  obtain ⟨r', hr'⟩ := ltrd4a_typeCl_A hΛ hS hT
  subst hr'
  exact ltrd4a_A_table_no_D hmem ho

private theorem ltrd4a_vacuous :
    GGInnerOnD4On ltrd4a_Sunion := by
  intro X _ _ A σ J hA hσ hJ hN hmark labJ hΛJ htag hrk hlab a ha
  exfalso
  obtain ⟨hX, lab', hΛlab', hrawS⟩ := hmark
  have hraw : LargeEvenRawDatum lab' (fun R _ I F =>
      IsSimpleGroup R ∧ (∃ a b : R, a * b ≠ b * a) ∧
        ∃ θ : X ⧸ Subgroup.center X ≃* R, GGInducedInn A θ I) :=
    largeEvenRawDatum_mono (fun R _ I F h => by
      obtain ⟨hs, hna, θ, -, hInd⟩ := h
      exact ⟨hs, hna, θ, hInd⟩) hrawS
  have hS : ltrd4a_Sunion lab' := by
    obtain ⟨R₀, _, I₀, F₀, hQR₀⟩ := largeEvenRawDatum_exists hrawS
    obtain ⟨-, -, -, hS, -⟩ := hQR₀
    exact hS
  have hgen : GGKacGenericCl lab' 3 := ltrd4a_generic hS
  have hσ3 : σ ^ 3 = 1 := hA.2 σ hσ
  obtain ⟨D, hDval, o, ho, hΛo, hHasO⟩ :=
    ltrd4a_datum ggK0MainBS_cl hΛlab' hgen hX hraw hσ hσ3 hJ
  have hiso : GGLabelIso o.lab labJ :=
    ggLabelRigidInput_holds o.lab labJ (J ⧸ Subgroup.center J) hΛo hΛJ hHasO hlab
  have hoeq : o.lab = labJ := ltrd4a_iso_eq htag hrk hiso
  have hnoD : o.lab.tag ≠ .D := ltrd4a_no_D hΛlab' hS hDval ho
  have htagD : o.lab.tag = .D := by rw [hoeq]; exact htag
  exact hnoD htagD

theorem ggInnerOnD4_tagAGen :
    GGInnerOnD4On fun _lab =>
      (_lab.tag = .A ∧ ¬ (3 ∣ _lab.rank + 1 ∧ 3 ∣ 2 ^ _lab.n - 1)) ∨
        (_lab.tag = .twA ∧ ¬ (3 ∣ _lab.rank + 1 ∧ 3 ∣ 2 ^ _lab.n + 1)) :=
  GGInnerOnD4On.mono (fun _lab h => Or.inl h) ltrd4a_vacuous

theorem ggInnerOnD4_tagDLow :
    GGInnerOnD4On fun _lab => (_lab.tag = .D ∨ _lab.tag = .twD) ∧ _lab.rank ≤ 3 :=
  GGInnerOnD4On.mono (fun _lab h => Or.inr h) ltrd4a_vacuous

end CFSG.StandardType

end
