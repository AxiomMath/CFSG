module

public import CFSG.LocalAnalysis.GLTheoremA.S12.Inputs123
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDBridge
public import CFSG.GroupTheory.WeirSylow.OrthogonalTypes
public import CFSG.RankThree.PartOne.S11d.LieCentralizerPOmega
public import CFSG.RankThree.PartOne.S11d.OrthLayer

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LocalAnalysis.GLTheoremA.S172C

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.GroupTheory.WeirSylow CFSG.LieType.Universal.Spin
  CFSG.RankThree.Classical2 CFSG.RankThree.PartOne TauCeti

theorem nonempty_statedProjOmegaMinus_equiv_orthDerived {n : ℕ} (hn : 4 ≤ n) {K : Type} [Field K]
    [Finite K] [CharP K 2] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Nonempty (StatedProj (StatedOmega (StatedQuadMinus n K b c)) ≃*
      ↥(orthDerived (quadMinus n K b c))) := by
  obtain ⟨hnd, -⟩ := CFSG.ClassicalGroups.Orthogonal.regular_quadMinus (n := n) hn hirr
  have : Inhabited (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have : Nontrivial (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) := Pi.nontrivial
  exact ⟨(statedProjOrthEquiv (coe_quadMinus n K b c)).trans
    (MulEquiv.ofBijective (piOrth (quadMinus n K b c))
      ⟨piOrth_injective hnd, piOrth_surjective⟩).symm⟩

theorem exists_omegaMinus_model {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F 2) (V : Type) (_ : AddCommGroup V)
      (_ : Module F V) (_ : FiniteDimensional F V) (Q : QuadraticForm F V),
      Nat.card F = 2 ^ k ∧ (QuadraticMap.polarBilin Q).Nondegenerate ∧
        Module.finrank F V = 2 * n ∧ ¬ CFSG.GroupTheory.WeirSylow.IsPlusType Q ∧
        ∀ (X : Type) [Group X], catalogIs X (isOmMA n (2 ^ k)) →
          Nonempty (X ≃* ↥(CFSG.RankThree.Classical2.orthDerived Q)) := by
  let q₀ : PrimePower := ⟨2, k, Nat.prime_two, hk⟩
  have hv : (LieTypeIndex.twistedD n q₀).Valid := by
    simp only [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
      LieTypeIndex.isDuplicateRepresentative_iff]
    exact ⟨hn, not_false⟩
  obtain ⟨b, c, hirr, ⟨φ⟩⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.SpinD.exists_typeTwistedDGroupEquivStatedProj n q₀ hv rfl
  have hfin : Finite ↥(ValidLieTypeIndex.fixedField ⟨.twistedD n q₀, hv⟩) :=
    ValidLieTypeIndex.instFiniteSubtypeClosureMemSubfieldFixedField _
  have hcard : Nat.card ↥(ValidLieTypeIndex.fixedField ⟨.twistedD n q₀, hv⟩) = 2 ^ k := by
    rw [ValidLieTypeIndex.card_fixedField]
    simp [ValidLieTypeIndex.fieldOrder, q₀]
  have : Fintype ↥(ValidLieTypeIndex.fixedField ⟨.twistedD n q₀, hv⟩) := Fintype.ofFinite _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar : CharP ↥(ValidLieTypeIndex.fixedField ⟨.twistedD n q₀, hv⟩) 2 :=
    charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hcard])
  have hn1 : 1 ≤ n := by omega
  refine ⟨_, inferInstance, hfin, hchar, Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → _, inferInstance,
    inferInstance, inferInstance, quadMinus n _ b c, hcard,
    nondegenerate_polarBilin_quadMinus_of_finite n _ hirr, finrank_quadMinus_space hn1,
    not_isPlusType_quadMinus hn1 hirr, ?_⟩
  intro X _ ⟨i, hi, ⟨e⟩⟩
  rcases hi with hi | ⟨h3, -⟩
  · cases i with
    | lie j =>
      obtain ⟨x, hv'⟩ := j
      cases x
      case twistedD r q =>
        obtain ⟨rfl, hq⟩ := hi
        have hqq : q = q₀ := exists_omegaPlus_model_aux1 hk hq
        subst hqq
        obtain ⟨ψ⟩ := nonempty_statedProjOmegaMinus_equiv_orthDerived hn hirr
        exact ⟨(e.trans φ).trans ψ⟩
      all_goals exact hi.elim
    | _ => exact hi.elim
  · omega

end CFSG.LocalAnalysis.GLTheoremA.S172C

end
