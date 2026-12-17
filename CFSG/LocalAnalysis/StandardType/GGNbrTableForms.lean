module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveRest
public import CFSG.LocalAnalysis.StandardType.GGTableBNoncyclic
public import CFSG.LocalAnalysis.StandardType.GGTableBRank
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyUDefs
public import CFSG.LocalAnalysis.StandardType.GGFixSub

public section

namespace CFSG.StandardType

open CFSG.Assembly TableB

@[expose] def GGHasLabel (lab : LargeEvenLabel) (R : Type) [Group R] : Prop :=
  CFSG.StandardType.LargeEvenRawDatum lab fun R' _ _ _ => Nonempty (R ≃* R')

@[expose] def GGLabelIso (lab lab' : LargeEvenLabel) : Prop :=
  lab = lab' ∨
    ((lab.tag = .B ∨ lab.tag = .C) ∧ (lab'.tag = .B ∨ lab'.tag = .C) ∧ lab.rank = lab'.rank ∧
      lab.n = lab'.n) ∨
    (lab = ⟨.D, 3, lab.n⟩ ∧ lab' = ⟨.A, 3, lab.n⟩) ∨
    (lab = ⟨.A, 3, lab.n⟩ ∧ lab' = ⟨.D, 3, lab.n⟩) ∨
    (lab = ⟨.twD, 3, lab.n⟩ ∧ lab' = ⟨.twA, 3, lab.n⟩) ∨
    (lab = ⟨.twA, 3, lab.n⟩ ∧ lab' = ⟨.twD, 3, lab.n⟩) ∨
    (lab = ⟨.twD, 2, lab.n⟩ ∧ lab' = ⟨.A, 1, 2 * lab.n⟩) ∨
    (lab' = ⟨.twD, 2, lab'.n⟩ ∧ lab = ⟨.A, 1, 2 * lab'.n⟩)

@[expose] def GGLabelRigidInput : Prop :=
  ∀ (lab lab' : LargeEvenLabel) (R : Type) [Group R], LargeEvenInLambda2 lab →
    LargeEvenInLambda2 lab' → GGHasLabel lab R → GGHasLabel lab' R → GGLabelIso lab lab'

@[expose] def GGNbrSplitLabel (p : ℕ) (lab : LargeEvenLabel) : Prop :=
  LargeEvenUntwisted lab.tag ∧ 2 ≤ lab.n ∧ p ∣ 2 ^ lab.n - 1

theorem GGNbrSplitLabel.halfSplit {p : ℕ} {lab : LargeEvenLabel} {c : Prop}
    (h : GGNbrSplitLabel p lab) : LargeEvenHalfSplit p lab c :=
  Or.inl (Or.inl ⟨h.1, h.2.2⟩)

@[expose] def GGTablePRow (p : ℕ) (J X : LargeEvenLabel) : Prop :=
  (J.tag = .A ∧ p ∣ 2 ^ J.n - 1 ∧ 2 ≤ J.rank ∧
    (X = ⟨.A, J.rank + 1, J.n⟩ ∨ (X = ⟨.A, J.rank + 2, J.n⟩ ∧ p ∣ J.rank + 3) ∨
      X = ⟨.C, J.rank + 1, J.n⟩ ∨ X = ⟨.D, J.rank + 1, J.n⟩ ∨ X = ⟨.twD, J.rank + 2, J.n⟩ ∨
      (J.rank = 5 ∧ X = ⟨.E6, 0, J.n⟩) ∨ (J.rank = 6 ∧ X = ⟨.E7, 0, J.n⟩) ∨
      (J.rank = 7 ∧ p ≠ 3 ∧ X = ⟨.E8, 0, J.n⟩) ∨ (J.rank = 8 ∧ p = 3 ∧ X = ⟨.E8, 0, J.n⟩) ∨
      (J.rank = 2 ∧ X.tag = .twA ∧ X.rank = 5 ∧ 2 * X.n = J.n ∧ p ∣ 2 ^ X.n - 1) ∨
      (X.tag = .A ∧ (X.rank = 2 * J.rank + 1 ∨ X.rank = 2 * J.rank + 2) ∧
        2 * X.n = J.n ∧ p ∣ 2 ^ X.n + 1))) ∨
  (J.tag = .A ∧ p ∣ 2 ^ J.n + 1 ∧ 3 ≤ J.rank ∧
    (X = ⟨.A, J.rank + 2, J.n⟩ ∨ (J.rank = 5 ∧ X = ⟨.E6, 0, J.n⟩))) ∨
  (J = ⟨.A, 2, 3⟩ ∧ p = 7 ∧ X = ⟨.A, 8, 1⟩) ∨ (J = ⟨.A, 2, 4⟩ ∧ p = 5 ∧ X = ⟨.A, 5, 2⟩) ∨
  (J = ⟨.A, 8, 1⟩ ∧ p = 7 ∧ X = ⟨.A, 11, 1⟩) ∨
  (J = ⟨.A, 5, 1⟩ ∧ p = 7 ∧ X = ⟨.A, 8, 1⟩) ∨
  (J.tag = .twA ∧ p ∣ 2 ^ J.n - 1 ∧ 3 ≤ J.rank ∧
    (X = ⟨.twA, J.rank + 2, J.n⟩ ∨ (J.rank = 3 ∧ X = ⟨.twD, 4, J.n⟩) ∨
      (J.rank = 5 ∧ X = ⟨.twE6, 0, J.n⟩))) ∨
  (J.tag = .twA ∧ p ∣ 2 ^ J.n + 1 ∧ 2 ≤ J.rank ∧
    (X = ⟨.twA, J.rank + 1, J.n⟩ ∨ (X = ⟨.twA, J.rank + 2, J.n⟩ ∧ p ∣ J.rank + 3) ∨
      X = ⟨.C, J.rank + 1, J.n⟩ ∨ (Odd J.rank ∧ X = ⟨.D, J.rank + 1, J.n⟩) ∨
      (Odd J.rank ∧ X = ⟨.D, J.rank + 2, J.n⟩) ∨ (Even J.rank ∧ X = ⟨.twD, J.rank + 1, J.n⟩) ∨
      (Even J.rank ∧ X = ⟨.twD, J.rank + 2, J.n⟩) ∨ (J.rank = 5 ∧ X = ⟨.twE6, 0, J.n⟩) ∨
      (X.tag = .twE6 ∧ 3 * X.n = J.n) ∨ (J.rank = 6 ∧ X = ⟨.E7, 0, J.n⟩) ∨
      (J.rank = 8 ∧ p = 3 ∧ X = ⟨.E8, 0, J.n⟩) ∨ (J.rank = 7 ∧ p ≠ 3 ∧ X = ⟨.E8, 0, J.n⟩))) ∨
  ((J.tag = .B ∨ J.tag = .C) ∧ (p ∣ 2 ^ J.n - 1 ∨ p ∣ 2 ^ J.n + 1) ∧ 2 ≤ J.rank ∧
    (X = ⟨.C, J.rank + 1, J.n⟩ ∨ (J.rank = 3 ∧ X = ⟨.F4, 0, J.n⟩))) ∨
  (J = ⟨.B2der, 0, 1⟩ ∧ p = 3 ∧ X = ⟨.C, 3, 1⟩) ∨
  (J.tag = .D ∧ p ∣ 2 ^ J.n - 1 ∧
    (X = ⟨.D, J.rank + 1, J.n⟩ ∨ (J.rank = 5 ∧ X = ⟨.E6, 0, J.n⟩) ∨
      (J.rank = 6 ∧ X = ⟨.E7, 0, J.n⟩) ∨ (J.rank = 7 ∧ X = ⟨.E8, 0, J.n⟩) ∨
      (J.rank = 4 ∧ p = 3 ∧ X = ⟨.E6, 0, J.n⟩))) ∨
  (J.tag = .D ∧ p ∣ 2 ^ J.n + 1 ∧
    (X = ⟨.twD, J.rank + 1, J.n⟩ ∨ (J.rank = 4 ∧ p = 3 ∧ X = ⟨.twE6, 0, J.n⟩) ∨
      (J.rank = 6 ∧ X = ⟨.E7, 0, J.n⟩))) ∨
  (J.tag = .twD ∧ p ∣ 2 ^ J.n - 1 ∧ 3 ≤ J.rank ∧
    (X = ⟨.twD, J.rank + 1, J.n⟩ ∨ (J.rank = 4 ∧ X = ⟨.twE6, 0, J.n⟩))) ∨
  (J.tag = .twD ∧ p ∣ 2 ^ J.n + 1 ∧ 3 ≤ J.rank ∧
    (X = ⟨.D, J.rank + 1, J.n⟩ ∨ (J.rank = 4 ∧ X = ⟨.E6, 0, J.n⟩) ∨
      (J.rank = 5 ∧ X = ⟨.twE6, 0, J.n⟩) ∨ (J.rank = 7 ∧ X = ⟨.E8, 0, J.n⟩))) ∨
  (J.tag = .triD4 ∧ p = 3 ∧ X = ⟨.D, 4, 3 * J.n⟩) ∨
  (J.tag = .triD4 ∧ p = 3 ∧ 3 ∣ 2 ^ J.n + 1 ∧ X = ⟨.twE6, 0, J.n⟩) ∨
  (J.tag = .triD4 ∧ p ∣ 2 ^ (2 * J.n) + 2 ^ J.n + 1 ∧ X = ⟨.E6, 0, J.n⟩ ∧ p = 7 ∧ J.n = 1) ∨
  (J.tag = .triD4 ∧ p ∣ 2 ^ (2 * J.n) - 2 ^ J.n + 1 ∧ X = ⟨.twE6, 0, J.n⟩ ∧ p = 7 ∧ J.n = 1) ∨
  (J.tag = .E6 ∧ p ∣ 2 ^ J.n - 1 ∧ X = ⟨.E7, 0, J.n⟩) ∨
  (J.tag = .E6 ∧ p ∣ 2 ^ (2 * J.n) + 2 ^ J.n + 1 ∧ X = ⟨.E8, 0, J.n⟩) ∨
  (J.tag = .twE6 ∧ p ∣ 2 ^ J.n + 1 ∧ X = ⟨.E7, 0, J.n⟩) ∨
  (J.tag = .E7 ∧ (p ∣ 2 ^ J.n - 1 ∨ p ∣ 2 ^ J.n + 1) ∧ X = ⟨.E8, 0, J.n⟩) ∨
  (J.tag = .G2 ∧ (p ∣ 2 ^ J.n - 1 ∨ p ∣ 2 ^ J.n + 1) ∧ p = 3 ∧ X = ⟨.D, 4, J.n⟩)

section TableP

variable {G : Type} [Group G] [Finite G]

@[expose] def GGNbrTablePConfig (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G) : Prop :=
  GGConfig p B Bs x L D J → GGInnerDiagAll p B Bs x L D J →
    ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K →
      ∀ labJ labK : LargeEvenLabel, LargeEvenInLambda2 labJ → LargeEvenInLambda2 labK →
        GGHasLabel labJ (J ⧸ Subgroup.center J) → GGHasLabel labK (K ⧸ Subgroup.center K) →
        ∃ labJ' labK' : LargeEvenLabel, LargeEvenInLambda2 labJ' ∧ LargeEvenInLambda2 labK' ∧
          GGTablePRow p labJ' labK' ∧
          GGHasLabel labJ' (J ⧸ Subgroup.center J) ∧ GGHasLabel labK' (K ⧸ Subgroup.center K)

end TableP

@[expose] def GGTCJKnown : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ lab : LargeEvenLabel, LargeEvenInLambda2 lab →
    LargeEvenLabelAll lab fun R _ I _ =>
      ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R), Function.Surjective ψ →
        ψ.ker ≤ Subgroup.center L' → commutator L' = ⊤ →
        ∀ e : MulAut L', e ^ p = 1 → (∃ φ ∈ I, ∀ l : L', φ (ψ l) = ψ (e l)) →
          ∀ J : Subgroup L', CFSG.Assembly.IsComponentOf J (ggFixSub e) →
            ∃ labJ : LargeEvenLabel, LargeEvenInLambda2 labJ ∧ lab.n ∣ labJ.n ∧
              GGHasLabel labJ (J ⧸ Subgroup.center J)

@[expose] def ggTorusReflSet (p : ℕ) {L' : Type} [Group L'] (A : Subgroup (MulAut L')) :
    Set (MulAut ↥A) :=
  {φ | ∃ (n : L') (hn : MulAut.conj n ∈ Subgroup.normalizer (A : Set (MulAut L'))),
    GGTorusWeylElt p A n ∧ φ = ggConjAut A hn ∧ GGIsReflection p φ}

section TorusForms

variable (p r : ℕ) (R : Type) [Group R] (I : Set (MulAut R))

@[expose] def GGTorusTBGroup (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R)
    (A : Subgroup (MulAut L')) : Prop :=
  Function.Surjective ψ ∧ ψ.ker ≤ Subgroup.center L' ∧ commutator L' = ⊤ ∧ IsElemAbelian p A ∧
    (∀ a ∈ A, ∃ φ ∈ I, ∀ l : L', φ (ψ l) = ψ (a l)) ∧ p ^ r ≤ Nat.card A ∧
    p ^ 3 ≤ Nat.card A ∧ GGTorusSelfCent p A

@[expose] def GGTorusReflGenSCr : Prop :=
  ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R) (A : Subgroup (MulAut L')),
    GGTorusTBGroup p r R I L' ψ A →
      GGReflGenerated p (ggAutomizer (MulAut.conj : L' →* MulAut L').range A)

@[expose] def GGTorusReflGenW : Prop :=
  ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R) (A : Subgroup (MulAut L')),
    GGTorusTBGroup p r R I L' ψ A →
      ggAutomizer (MulAut.conj : L' →* MulAut L').range A ≤ Subgroup.closure (ggTorusReflSet p A)

@[expose] def GGTorusTypeASCr : Prop :=
  ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R) (A : Subgroup (MulAut L')),
    GGTorusTBGroup p r R I L' ψ A → ∀ m : ℕ,
      GGWeylOfType p (CoxeterMatrix.A m) (ggAutomizer (MulAut.conj : L' →* MulAut L').range A) →
      ∃ lab : LargeEvenLabel, (lab.tag = .A ∨ lab.tag = .twA) ∧ lab.rank = m ∧ GGHasLabel lab R

@[expose] def GGTorusAutCardSCr (N : ℕ) : Prop :=
  ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R) (A : Subgroup (MulAut L')),
    GGTorusTBGroup p r R I L' ψ A →
      Nat.card (ggAutomizer (MulAut.conj : L' →* MulAut L').range A) = N

end TorusForms

theorem GGTorusReflGenW.toSCr {p r : ℕ} {R : Type} [Group R] {I : Set (MulAut R)}
    (h : GGTorusReflGenW p r R I) : GGTorusReflGenSCr p r R I := by
  intro L' _ _ ψ A hA
  refine le_antisymm ((h L' ψ A hA).trans (Subgroup.closure_mono ?_)) ?_
  · rintro φ ⟨n, hn, -, rfl, hrefl⟩
    exact show _ ∧ _ from
      ⟨ggConjAut_mem_ggAutomizer (H := (MulAut.conj : L' →* MulAut L').range)
        (MonoidHom.mem_range.mpr ⟨n, rfl⟩) hn, hrefl⟩
  · exact (Subgroup.closure_le _).mpr fun φ hφ => hφ.1

theorem ggNbrLabelAll_mono {lab : LargeEvenLabel} {P₁ P₂ : LargeEvenRawCont}
    (h : ∀ (R : Type) [Group R] (I F : Set (MulAut R)), P₁ R I F → P₂ R I F)
    (h₁ : LargeEvenLabelAll lab P₁) : LargeEvenLabelAll lab P₂ := by
  intro Q hQ
  exact largeEvenRawDatum_mono (fun R _ I F h' => ⟨h'.1, h R I F h'.2⟩) (h₁ Q hQ)

@[expose] def GGNbrTableBWeylInput : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ lab : LargeEvenLabel, LargeEvenInLambda2 lab →
    LargeEvenHalfSplit p lab True → GGNbrSplitLabel p lab →
      LargeEvenLabelAll lab fun R _ I _ => ∃ r, GGTorusLift p r R ∧ GGTorusReflGenW p r R I

theorem GGNbrTableBWeylInput.toTableB (h : GGNbrTableBWeylInput) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ lab : LargeEvenLabel, LargeEvenInLambda2 lab →
      LargeEvenHalfSplit p lab True → GGNbrSplitLabel p lab →
        LargeEvenLabelAll lab fun R _ I _ => ∃ r, GGTorusLift p r R ∧ GGTorusReflGenSCr p r R I :=
  fun p hp hp2 lab hlab hhs hsp =>
    ggNbrLabelAll_mono (fun _ _ _ _ ⟨r, hl, hW⟩ => ⟨r, hl, hW.toSCr⟩)
      (h p hp hp2 lab hlab hhs hsp)

@[expose] def GGNbrTableBCardInput : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ n f : ℕ, LargeEvenInLambda2 ⟨.A, n, f⟩ → p ∣ 2 ^ f - 1 →
    LargeEvenLabelAll ⟨.A, n, f⟩ fun R _ I _ =>
      ∃ r, GGTorusLift p r R ∧ GGTorusAutCardSCr p r R I (n + 1).factorial

end CFSG.StandardType

end

namespace CFSG.StandardType.TwE6TwA2K
open CFSG.Assembly
open scoped MatrixGroups

public theorem ggHasLabel_of_centerQuotEquiv {G H : Type} [Group G] [Group H]
    {X : Subgroup G} {Y : Subgroup H} {lab : LargeEvenLabel}
    (θ : ↥X ⧸ Subgroup.center ↥X ≃* ↥Y ⧸ Subgroup.center ↥Y)
    (h : GGHasLabel lab (↥X ⧸ Subgroup.center ↥X)) :
    GGHasLabel lab (↥Y ⧸ Subgroup.center ↥Y) := by
  unfold GGHasLabel at h ⊢
  refine largeEvenRawDatum_mono ?_ h
  rintro R' _ I F ⟨ψ⟩
  exact ⟨θ.symm.trans ψ⟩

end CFSG.StandardType.TwE6TwA2K

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltqSl_iso_A22 {labJ : LargeEvenLabel} (h : GGLabelIso labJ ⟨.A, 2, 2⟩) :
    labJ = ⟨.A, 2, 2⟩ := by
  unfold GGLabelIso at h
  rcases h with h | h | h | h | h | h | h | h
  · exact h
  · exact absurd h.2.1 (by simp)
  · exact absurd (congrArg LargeEvenLabel.rank h.2) (by simp)
  · exact absurd h.2 (by simp)
  · exact absurd h.2 (by simp)
  · exact absurd h.2 (by simp)
  · exact absurd (congrArg LargeEvenLabel.rank h.2) (by simp)
  · exact absurd h.1 (by simp)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ltqD4s_row_twE6 {n : ℕ} (h : 3 ∣ 2 ^ n + 1) :
    GGTablePRow 3 ⟨.D, 4, n⟩ ⟨.twE6, 0, n⟩ := by
  unfold GGTablePRow
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))))
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · exact h
  · refine Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ltqD4s_row_E6 {n : ℕ} (h : 3 ∣ 2 ^ n - 1) :
    GGTablePRow 3 ⟨.D, 4, n⟩ ⟨.E6, 0, n⟩ := by
  unfold GGTablePRow
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · exact h
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltqS1_rig {labX : LargeEvenLabel} (htag : labX.tag = .E6 ∨ labX.tag = .twE6) :
    ∀ l : LargeEvenLabel, LargeEvenInLambda2 l → GGLabelIso labX l → l = labX := by
  intro l _ hiso
  obtain ⟨tx, rx, nx⟩ := labX
  obtain ⟨t, r, n⟩ := l
  rcases htag with h | h <;>
    (subst h
     unfold GGLabelIso at hiso
     rcases hiso with h | h | h | h | h | h | h | h <;> simp_all)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ggTP_hasLabel_of_mulEquiv {lab : LargeEvenLabel} {R R' : Type} [Group R]
    [Group R'] (e : R ≃* R') (h : GGHasLabel lab R) : GGHasLabel lab R' := by
  unfold GGHasLabel at h ⊢
  refine largeEvenRawDatum_mono ?_ h
  rintro R'' _ I F ⟨f⟩
  exact ⟨e.symm.trans f⟩

end CFSG.StandardType

namespace CFSG.StandardType.HalfFusE6

public theorem lieModel_of_hasLabel_E6 {X : Type} [Group X] (hX : GGHasLabel ⟨.E6, 0, 1⟩ X) :
    CFSG.Blueprint.LieModel X .E6 0 2 1 := by
  obtain ⟨K, hF, hfin, hK, ⟨e⟩⟩ := hX
  refine CFSG.Blueprint.LieModel.of_mulEquiv e.symm ?_
  exact Or.inr (Or.inl ⟨rfl, by decide, ⟨Nat.prime_two, le_rfl, rfl⟩,
    untwistedChevalleyModel_largeEven .E6 hK⟩)

end CFSG.StandardType.HalfFusE6

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
open Matrix

public theorem ggHalfKGCAssembly_twD_model {Q : Type} [Group Q]
    (h : GGHasLabel ⟨.twD, 4, 1⟩ Q) :
    CFSG.Open.StatedClassicalModel Q .POmegaMinus 4 2 1 := by
  obtain ⟨K, hF, hFin, hK, b, c, hbc, hne⟩ := h
  let : Field K := hF
  let : Finite K := hFin
  obtain ⟨e⟩ := hne
  have hadm : CFSG.Open.StatedLieAdmissible .POmegaMinus 4 2 1 :=
    ⟨Nat.prime_two, le_rfl, le_rfl⟩
  have hSM : CFSG.Open.StatedClassicalModel
      (LargeEvenProj (LargeEvenOmega (LargeEvenQMinus (4 - 1) b c))) .POmegaMinus 4 2 1 :=
    statedClassicalModel_omegaMinus 4 1 hK b c hbc hadm
  refine ⟨hadm, K, hF, hFin, hK, b, c, hbc, ?_⟩
  exact ⟨e.trans (omegaMinusProjEquiv 4 b c)⟩

end CFSG.StandardType

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly

public theorem orthTDFour_labelIso_D4 {n : ℕ} {lab : LargeEvenLabel}
    (hiso : GGLabelIso (⟨.D, 4, n⟩ : LargeEvenLabel) lab) : lab = ⟨.D, 4, n⟩ := by
  unfold GGLabelIso at hiso
  rcases hiso with h | h | h | h | h | h | h | h
  · exact h.symm
  · obtain ⟨h1, -⟩ := h
    rcases h1 with h1 | h1 <;> exact absurd h1 (by simp)
  · obtain ⟨h1, -⟩ := h
    exact absurd (congrArg LargeEvenLabel.rank h1) (by simp)
  · obtain ⟨h1, -⟩ := h
    exact absurd (congrArg LargeEvenLabel.tag h1) (by simp)
  · obtain ⟨h1, -⟩ := h
    exact absurd (congrArg LargeEvenLabel.tag h1) (by simp)
  · obtain ⟨h1, -⟩ := h
    exact absurd (congrArg LargeEvenLabel.tag h1) (by simp)
  · obtain ⟨h1, -⟩ := h
    exact absurd (congrArg LargeEvenLabel.tag h1) (by simp)
  · obtain ⟨-, h1⟩ := h
    exact absurd (congrArg LargeEvenLabel.tag h1) (by simp)

end CFSG.StandardType.TablePThreeKG

namespace CFSG.LocalAnalysis.GLTheoremA.Y10GField
open CFSG.Assembly
open CFSG.StandardType

public theorem ggHasLabel_congr {lab : LargeEvenLabel} {R R' : Type} [Group R] [Group R']
    (h : GGHasLabel lab R) (e : R ≃* R') : GGHasLabel lab R' :=
  CFSG.StandardType.largeEvenRawDatum_mono
    (fun _ _ _ _ hQ => ⟨e.symm.trans hQ.some⟩) h

end CFSG.LocalAnalysis.GLTheoremA.Y10GField

namespace CFSG.StandardType.UpD42Inn
open CFSG
open CFSG.Assembly
open scoped commutatorElement

public theorem eq_D41_of_ggLabelIso {lab : LargeEvenLabel} (h : GGLabelIso lab ⟨.D, 4, 1⟩) :
    lab = ⟨.D, 4, 1⟩ := by
  simpa [GGLabelIso] using h

end CFSG.StandardType.UpD42Inn

namespace CFSG.StandardType
open CFSG.Assembly

public theorem ncc_center_bot {lab : LargeEvenLabel}
    (hAll : LargeEvenLabelAll lab fun R _ _ _ =>
      ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R), Function.Surjective ψ →
        ψ.ker ≤ Subgroup.center L' → commutator L' = ⊤ → Subgroup.center L' = ⊥)
    {Y : Type} [Group Y] [Finite Y] (hperf : commutator Y = ⊤)
    (hlab : GGHasLabel lab (Y ⧸ Subgroup.center Y)) : Subgroup.center Y = ⊥ := by
  have hmain := hAll (fun R _ _ _ => Nonempty ((Y ⧸ Subgroup.center Y) ≃* R)) hlab
  obtain ⟨R, _, I, F, hQe, hP⟩ := largeEvenRawDatum_exists hmain
  obtain ⟨e⟩ := hQe
  let ψ : Y →* R := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center Y))
  have hsurj : Function.Surjective ψ := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : ψ.ker = Subgroup.center Y := by
    ext x
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' (Subgroup.center Y) x) = 1 ↔ _
    rw [map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hP Y ψ hsurj hker.le hperf

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ftl_eq_of_ggLabelIso_twA5 {lab : LargeEvenLabel} {f : ℕ}
    (h : GGLabelIso lab ⟨.twA, 5, f⟩) : lab = ⟨.twA, 5, f⟩ := by
  obtain ⟨t, r, n⟩ := lab
  unfold GGLabelIso at h
  rcases h with h | h | h | h | h | h | h | h <;> simp_all

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly

public theorem tbd_one_le_of_hasLabel_C {f : ℕ} {R : Type} [Group R]
    (h : GGHasLabel ⟨.C, 3, f⟩ R) : 1 ≤ f := by
  unfold GGHasLabel at h
  rw [show CFSG.StandardType.LargeEvenRawDatum ⟨.C, 3, f⟩ =
      LargeEvenRecipeSymplectic 3 (2 ^ f) false from rfl] at h
  unfold LargeEvenRecipeSymplectic at h
  obtain ⟨K, hK, hKfin, hKcard, -⟩ := h
  have := hK
  have := hKfin
  have h2 : 2 ≤ Nat.card K := by
    have h1 : 1 < Nat.card K := Finite.one_lt_card
    omega
  rw [hKcard] at h2
  by_contra hf
  have hf0 : f = 0 := by omega
  rw [hf0] at h2
  norm_num at h2

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Open

public theorem spn_statedClassicalModel_of_hasLabel_C {X : Type} [Group X] {n f : ℕ} (hn : 3 ≤ n)
    (hf : 1 ≤ f) (hX : GGHasLabel ⟨.C, n, f⟩ X) : StatedClassicalModel X .PSp n 2 f := by
  obtain ⟨K, hF, hfin, hK, ⟨e⟩⟩ := hX
  refine ⟨⟨Nat.prime_two, hf, by omega, ?_⟩, K, hF, hfin, hK, ⟨e⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  omega

end CFSG.StandardType

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly

public theorem uniLeaf_exists_label_of_marking {K : Type} [Group K] {P : LargeEvenMarkProp K}
    (h : LargeEvenMarking K P) :
    ∃ (lab : LargeEvenLabel) (R : Type) (_ : Group R) (I F : Set (MulAut R))
      (θ : K ⧸ Subgroup.center K ≃* R),
      LargeEvenInLambda2 lab ∧ P lab R I F θ ∧ GGHasLabel lab (K ⧸ Subgroup.center K) := by
  obtain ⟨-, lab, hlab, hraw⟩ := h
  obtain ⟨R, hR, I, F, hQ⟩ := CFSG.StandardType.largeEvenRawDatum_exists hraw
  obtain ⟨hs, hna, hθ⟩ := hQ
  obtain ⟨θ, hP⟩ := hθ
  refine ⟨lab, R, hR, I, F, θ, hlab, hP, ?_⟩
  exact CFSG.StandardType.largeEvenRawDatum_mono (fun R' _ _ _ hQ' => by
    obtain ⟨-, -, hθ'⟩ := hQ'
    obtain ⟨θ', -⟩ := hθ'
    exact ⟨θ'⟩) hraw

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly

public theorem orthTTwATwo_iso {k : ℕ} {lab0 : LargeEvenLabel}
    (h : GGLabelIso ⟨.twA, 2, k⟩ lab0) : lab0 = ⟨.twA, 2, k⟩ := by
  rcases lab0 with ⟨t, r, n⟩
  cases t <;> simp [GGLabelIso] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltqE6c_iso_triD4 {a : LargeEvenLabel} {n : ℕ}
    (h : GGLabelIso a ⟨.triD4, 0, n⟩) : a = ⟨.triD4, 0, n⟩ := by
  unfold GGLabelIso at h
  rcases h with h | h | h | h | h | h | h | h <;> simp_all

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltrd4a_iso_eq {o_lab labJ : LargeEvenLabel}
    (htag : labJ.tag = .D) (hrk : labJ.rank = 4) (hiso : GGLabelIso o_lab labJ) :
    o_lab = labJ := by
  obtain ⟨t, r, n⟩ := labJ
  have ht : t = .D := by simpa using htag
  have hr : r = 4 := by simpa using hrk
  subst ht
  subst hr
  unfold GGLabelIso at hiso
  rcases hiso with h | h | h | h | h | h | h | h <;> simp_all

end CFSG.StandardType

namespace CFSG.StandardType.HdRo7SU
open CFSG.Assembly

public theorem hdRo7SUAJAux_labelIso_twA_left_ne {l1 l2 : LargeEvenLabel}
    (h : GGLabelIso l1 l2) (h1 : l1.tag = .twA)
    (h2 : l2.tag = .A ∨ l2.tag = .D ∨ l2.tag = .E8 ∨ l2.tag = .triD4 ∨
      l2.tag = .G2 ∨ l2.tag = .twE6) : False := by
  obtain ⟨t1, r1, n1⟩ := l1
  obtain ⟨t2, r2, n2⟩ := l2
  simp only [GGLabelIso] at h
  simp only at h1 h2
  rw [h1] at h
  rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at h <;> simp at h

end CFSG.StandardType.HdRo7SU

namespace CFSG.StandardType.HdRo7SU
open CFSG.Assembly

public theorem hdRo7SUAJAux_labelIso_twA_twA {l1 l2 : LargeEvenLabel}
    (h : GGLabelIso l1 l2) (h1 : l1.tag = .twA) (h2 : l2.tag = .twA) : l1 = l2 := by
  obtain ⟨t1, r1, n1⟩ := l1
  obtain ⟨t2, r2, n2⟩ := l2
  simp only [GGLabelIso] at h
  simp only at h1 h2
  rw [h1, h2] at h ⊢
  simpa using h

end CFSG.StandardType.HdRo7SU

namespace CFSG.StandardType.GGK0LQ

public theorem lqRecC_hasLabel_of_model {X : Type} [Group X] {n N : ℕ}
    (h : CFSG.Open.StatedClassicalModel X .PSp n 2 N) : GGHasLabel ⟨.C, n, N⟩ X := by
  obtain ⟨-, K, hF, hfin, hcard, ⟨e⟩⟩ := h
  exact ⟨K, hF, hfin, hcard, ⟨e⟩⟩

end CFSG.StandardType.GGK0LQ

namespace CFSG.StandardType

public theorem ggK1Dn_fixSub_conj {R : Type} [Group R] (a : R) :
    ggFixSub (MulAut.conj a) = Subgroup.centralizer ({a} : Set R) := by
  ext g
  rw [mem_ggFixSub, Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply]
  constructor
  · intro h
    calc g * a = (a * g * a⁻¹) * a := by rw [h]
      _ = a * g := by group
  · intro h
    calc a * g * a⁻¹ = (g * a) * a⁻¹ := by rw [h.symm]
      _ = g := by group

end CFSG.StandardType

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggDelUExc_row_twA6_E7 :
    GGTablePRow 3 ⟨.twA, 6, 1⟩ ⟨.E7, 0, 1⟩ := by
  unfold GGTablePRow
  simp

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG
open CFSG.Assembly
open CFSG
open CFSG.Assembly
open scoped Matrix

public theorem unitFive_eq_of_labelIso {lab labH : LargeEvenLabel}
    (hiso : GGLabelIso lab labH) (htag : labH.tag = .twA) (hrank : labH.rank = 5) :
    lab = labH := by
  simp only [GGLabelIso] at hiso
  rcases hiso with heq | hbc | h | h | h | h | h | h
  · exact heq
  · rcases hbc.2.1 with hb | hc
    · rw [htag] at hb; exact nomatch hb
    · rw [htag] at hc; exact nomatch hc
  · rw [h.2] at htag; exact nomatch htag
  · rw [h.2] at htag; exact nomatch htag
  · rw [h.2] at hrank; exact nomatch hrank
  · rw [h.2] at htag; exact nomatch htag
  · rw [h.2] at htag; exact nomatch htag
  · rw [h.1] at htag; exact nomatch htag

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ggLabelIso_twA3_left {m : ℕ} {lab : LargeEvenLabel} (h : GGLabelIso ⟨.twA, 3, m⟩ lab) :
    lab = ⟨.twA, 3, m⟩ ∨ lab = ⟨.twD, 3, m⟩ := by
  obtain ⟨t, r, n⟩ := lab
  unfold GGLabelIso at h
  simp only [LargeEvenLabel.mk.injEq, reduceCtorEq, false_and, and_false, or_false,
    false_or] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltqE6h_iso_twE6 {l : LargeEvenLabel}
    (h : GGLabelIso ⟨.twE6, 0, 1⟩ l) : l = ⟨.twE6, 0, 1⟩ := by
  unfold GGLabelIso at h
  rcases h with h | h | h | h | h | h | h | h <;> simp_all

end CFSG.StandardType

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Assembly

public theorem uniLeaf_lab_of_eq_marking {K : Type} [Group K] {lab : LargeEvenLabel}
    (h : LargeEvenMarking K (fun l _ _ _ _ _ => l = lab)) :
    LargeEvenInLambda2 lab ∧ GGHasLabel lab (K ⧸ Subgroup.center K) := by
  obtain ⟨-, lab0, hlab0, hraw0⟩ := h
  obtain ⟨R, hR, I, F, hQ0⟩ := CFSG.StandardType.largeEvenRawDatum_exists hraw0
  obtain ⟨-, -, hθ0⟩ := hQ0
  obtain ⟨θ0, hEq⟩ := hθ0
  subst hEq
  refine ⟨hlab0, ?_⟩
  exact CFSG.StandardType.largeEvenRawDatum_mono (fun R' _ _ _ hQ' => by
    obtain ⟨-, -, hθ'⟩ := hQ'
    obtain ⟨θ', -⟩ := hθ'
    exact ⟨θ'⟩) hraw0

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TwE6TwA2K

public theorem ggFixSub_eq_ggFix {X : Type*} [Group X] (a : MulAut X) :
    ggFixSub a = ggFix a :=
  rfl

end CFSG.StandardType.TwE6TwA2K

namespace CFSG.StandardType
open CFSG.Assembly
open scoped Pointwise

public theorem r4m_hasLabel_subgroupOf {G : Type} [Group G] {lab : LargeEvenLabel}
    {J X : Subgroup G} (hJX : J ≤ X)
    (h : GGHasLabel lab (↥J ⧸ Subgroup.center ↥J)) :
    GGHasLabel lab (↥(J.subgroupOf X) ⧸ Subgroup.center ↥(J.subgroupOf X)) := by
  let e : ↥(J.subgroupOf X) ≃* ↥J := Subgroup.subgroupOfEquivOfLe hJX
  have hmap : Subgroup.map e (Subgroup.center ↥(J.subgroupOf X)) = Subgroup.center ↥J :=
    Subgroup.map_center_eq e
  let iso : (↥(J.subgroupOf X) ⧸ Subgroup.center ↥(J.subgroupOf X)) ≃*
      (↥J ⧸ Subgroup.center ↥J) := QuotientGroup.congr _ _ e hmap
  refine largeEvenRawDatum_mono (fun R _ _ _ hq => ?_) h
  obtain ⟨g⟩ := hq
  exact ⟨iso.trans g⟩

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem pzmd_model {R : Type} [Group R] {n : ℕ} (hn : 1 ≤ n)
    (h : GGHasLabel ⟨.D, 4, n⟩ R) : CFSG.Open.StatedClassicalModel R .POmegaPlus 4 2 n := by
  unfold GGHasLabel at h
  dsimp only [CFSG.StandardType.LargeEvenRawDatum] at h
  unfold LargeEvenRecipeOmegaPlus at h
  obtain ⟨K, hK, hKfin, hKcard, ⟨e⟩⟩ := h
  exact ⟨⟨Nat.prime_two, hn, le_rfl⟩, K, hK, hKfin, hKcard, ⟨e⟩⟩

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem q2cSp_labelIso_BA_false {b n d m : ℕ} :
    ¬ GGLabelIso (⟨.B, b, n⟩ : LargeEvenLabel) ⟨.A, d - 1, m⟩ := by
  intro h
  unfold GGLabelIso at h
  rcases h with h | h | h | h | h | h | h | h <;> simp_all [LargeEvenLabel.mk.injEq]

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.Assembly
open Matrix
open CFSG.Blueprint

public theorem lieModel_PSU4_of_hasLabel_twA3 {R : Type} [Group R]
    (hR : GGHasLabel (⟨.twA, 3, 1⟩ : LargeEvenLabel) R) :
    LieModel R .PSU 4 2 1 := by
  unfold GGHasLabel CFSG.StandardType.LargeEvenRawDatum at hR
  obtain ⟨K, hKfield, hKfinite, hKcard, ⟨e⟩⟩ := hR
  let : Field K := hKfield
  let : Finite K := hKfinite
  have hK' : Nat.card K = (2 ^ 1) ^ 2 := by simpa using hKcard
  refine LieModel.of_mulEquiv e.symm (Or.inl ⟨by decide, ?_⟩)
  exact statedClassicalModel_unitary 4 1 hK'
    ⟨Nat.prime_two, by norm_num, by norm_num, by decide⟩

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public lemma ltrn2a4_labelIso_twA {lab : LargeEvenLabel}
    (h : GGLabelIso (⟨.twA, 3, 1⟩ : LargeEvenLabel) lab) :
    lab = ⟨.twA, 3, 1⟩ ∨ lab = ⟨.twD, 3, 1⟩ := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h.symm
  · exact absurd h.1 (by decide)
  · exact absurd (congrArg LargeEvenLabel.tag h.1) (by decide)
  · exact absurd (congrArg LargeEvenLabel.tag h.1) (by decide)
  · exact absurd (congrArg LargeEvenLabel.tag h.1) (by decide)
  · exact Or.inr (by simpa using h.2)
  · exact absurd (congrArg LargeEvenLabel.tag h.1) (by decide)
  · exact absurd (congrArg LargeEvenLabel.tag h.2) (by simp)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem q2cSpS_not_iso_B_A {r n d k : ℕ} :
    ¬ GGLabelIso (⟨.B, r, n⟩ : LargeEvenLabel) ⟨.A, d, k⟩ := by
  rintro (h | h | h | h | h | h | h | h)
  · exact (by cases h)
  · rcases h.2.1 with h' | h' <;> exact (by cases h')
  · exact (by cases h.1)
  · exact (by cases h.1)
  · exact (by cases h.1)
  · exact (by cases h.1)
  · exact (by cases h.1)
  · exact (by cases h.1)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ggLabelIso_a5_right {m : ℕ} {lab : LargeEvenLabel} (h : GGLabelIso lab ⟨.A, 5, m⟩) :
    lab = ⟨.A, 5, m⟩ := by
  obtain ⟨t, r, n⟩ := lab
  unfold GGLabelIso at h
  rcases h with h | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · rcases h with h | h <;> cases h
  all_goals simp at h

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem GGTablePRow.eq_of_tag_BC {p : ℕ} {J X : LargeEvenLabel}
    (hBC : J.tag = .B ∨ J.tag = .C) (h : GGTablePRow p J X) :
    X = ⟨.C, J.rank + 1, J.n⟩ ∨ (J.rank = 3 ∧ X = ⟨.F4, 0, J.n⟩) := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
    ⟨-, -, -, hX⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
    ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  all_goals first
    | exact hX
    | (exfalso
       rcases hBC with hB | hB <;> rw [hB] at h1 <;> simp at h1)
    | (exfalso
       have ht := congrArg LargeEvenLabel.tag h1
       rcases hBC with hB | hB <;> rw [hB] at ht <;> simp at ht)

end CFSG.StandardType
