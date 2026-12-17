module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TwoDefs
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6Narrow
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeLow2Z
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TwoCompLabCat
import CFSG.LocalAnalysis.StandardType.KGCoverLift
import CFSG.LocalAnalysis.StandardType.GGTCJDivLin

public section

namespace CFSG.StandardType.TablePThreeKG

open CFSG CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.AlgebraicGroups CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem e6TwoLeaf_chevE6 {R : Type} [Group R] {lab : LargeEvenLabel} {n : ℕ}
    (h : CFSG.Blueprint.ChevalleyExceptionalModel R (markTag lab) 2 n) (hl : lab.tag = .E6) :
    CFSG.Blueprint.ChevalleyExceptionalModel R .E6 2 n := by
  obtain ⟨t, r, m⟩ := lab
  simp only at hl
  subst hl
  simpa [markTag] using h

theorem e6TwoLeaf_chevTwE6 {R : Type} [Group R] {lab : LargeEvenLabel} {n : ℕ}
    (h : CFSG.Blueprint.ChevalleyExceptionalModel R (markTag lab) 2 n) (hl : lab.tag = .twE6) :
    CFSG.Blueprint.ChevalleyExceptionalModel R .twistedE6 2 n := by
  obtain ⟨t, r, m⟩ := lab
  simp only at hl
  subst hl
  simpa [markTag] using h

theorem e6TwoLeaf_index_E6
    {G : Type} [Group G] {p f : ℕ} (h : CFSG.Blueprint.ChevalleyExceptionalModel G .E6 p f) :
    ∃ d : TauCeti.ValidLieTypeIndex,
      d.1.characteristic = p ∧
      CFSG.LocalAnalysis.GLTheoremA.KD264Lie.fieldSize d.1 = p ^ f ∧
      (∃ q : TauCeti.PrimePower, d.1 = .E6 q) ∧
      Nonempty (G ≃* (TauCeti.CFSGIndex.lie d).Group) := by
  obtain ⟨hadm, hm⟩ := h
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  let q : TauCeti.PrimePower := ⟨p, f, hp, hf⟩
  have hq : q.card = p ^ f := TauCeti.PrimePower.card_def q
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hm
  have hv : (TauCeti.LieTypeIndex.E6 q).Valid := by simp
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv K (by rw [hK, hq])
  exact ⟨⟨TauCeti.LieTypeIndex.E6 q, hv⟩, by simp [q],
    by show q.card = p ^ f; rw [hq], ⟨q, rfl⟩, ⟨e.trans b⟩⟩

theorem e6TwoLeaf_index_twE6
    {G : Type} [Group G] {p f : ℕ} (h : CFSG.Blueprint.ChevalleyExceptionalModel G .twistedE6 p f) :
    ∃ d : TauCeti.ValidLieTypeIndex,
      d.1.characteristic = p ∧
      CFSG.LocalAnalysis.GLTheoremA.KD264Lie.fieldSize d.1 = p ^ f ∧
      (∃ q : TauCeti.PrimePower, d.1 = .twistedE6 q) ∧
      Nonempty (G ≃* (TauCeti.CFSGIndex.lie d).Group) := by
  obtain ⟨hadm, hm⟩ := h
  have hp : p.Prime := hadm.1
  have hf : 1 ≤ f := hadm.2.1
  let q : TauCeti.PrimePower := ⟨p, f, hp, hf⟩
  have hq : q.card = p ^ f := TauCeti.PrimePower.card_def q
  obtain ⟨K, _, _, hK, σ, hσ, ⟨e⟩⟩ := hm
  have hv : (TauCeti.LieTypeIndex.twistedE6 q).Valid := by simp
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv K (by rw [hK, hq])
    σ (fun x => by rw [hq]; exact hσ x)
  exact ⟨⟨TauCeti.LieTypeIndex.twistedE6 q, hv⟩, by simp [q],
    by show q.card = p ^ f; rw [hq], ⟨q, rfl⟩, ⟨e.trans b⟩⟩

section CenterAux

open scoped commutatorElement

end CenterAux

end CFSG.StandardType.TablePThreeKG

end
