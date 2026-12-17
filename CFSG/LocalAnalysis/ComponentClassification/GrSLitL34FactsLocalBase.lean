
module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsLocalCertInputs
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsBorel
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

@[expose] public section

namespace CFSG.ComponentClassification.GrSLit.L34Facts

open CFSG.PSL3Four CFSG.PSL3Four.Native CFSG.ComponentClassification.PSL3Four Subgroup
open scoped Pointwise

structure LocalParts : Prop where
  quat : quatOK = true
  syl : sylWitOK = true

noncomputable abbrev qt₁ : Equiv.Perm (Fin 42) := wordPerm (tg 35)

noncomputable abbrev qt₂ : Equiv.Perm (Fin 42) := wordPerm (tg 38)

noncomputable abbrev qc : Equiv.Perm (Fin 42) := wordPerm (tg 4)

theorem tabRep_tgT (k : ℕ) : TabRep (tgT k) (wordPerm (tg k)) := tabRep_wordTab _

theorem tabRep_invTab_of_invOK {x : Tab} {g : Equiv.Perm (Fin 42)} (h : invOK x = true)
    (hx : TabRep x g) : TabRep (invTab 42 x) g⁻¹ := by
  simp only [invOK, Bool.and_eq_true, beq_iff_eq] at h
  exact hx.inv h.1 h.2

theorem tabRep_r4Conj {k : ℕ} (hk : k < wReps.length) :
    TabRep (r4Conj (wordTab (wReps.getD k [])))
      ((wordPerm (wReps.getD k []))⁻¹ * r₄ * wordPerm (wReps.getD k [])) := by
  have hy : TabRep (wordTab (wReps.getD k [])) ((wordPerm (wReps.getD k []))⁻¹)⁻¹ := by
    rw [_root_.inv_inv]
    exact tabRep_wordTab _
  have h := (tabRep_rep_inv hk).conjTab tabRep_r₄ hy
  rw [_root_.inv_inv] at h
  exact h

end CFSG.ComponentClassification.GrSLit.L34Facts
