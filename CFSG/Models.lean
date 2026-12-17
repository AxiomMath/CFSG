module

public import CFSG.Assembly.LowTwoRankDefs

public section

namespace CFSG.Models

open Assembly.LowTwoRank

@[expose] def NamesTag : TauCeti.LieTypeIndex → StatedLieTag → ℕ → ℕ → Prop
  | .G2 q, .G2, p, f | .F4 q, .F4, p, f | .E6 q, .E6, p, f | .E7 q, .E7, p, f
  | .E8 q, .E8, p, f | .twistedE6 q, .twistedE6, p, f | .trialityD4 q, .trialityD4, p, f =>
      q.p = p ∧ q.exponent = f
  | .suzuki m, .twistedB2, p, f | .reeF4 m, .twistedF4, p, f => p = 2 ∧ f = 2 * m + 1
  | .reeG2 m, .twistedG2, p, f => p = 3 ∧ f = 2 * m + 1
  | .tits, .Tits, p, f => p = 2 ∧ f = 1
  | _, _, _, _ => False

@[expose] def LieModel (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ) : Prop :=
  StatedLieAdmissible t n p f ∧
    (StatedClassicalModel G t n p f ∨
      (n = 0 ∧ ∃ d : TauCeti.ValidLieTypeIndex, NamesTag d.1 t p f ∧ Nonempty (G ≃* d.Group)))

@[expose] def OddLieType (G : Type) [Group G] : Prop :=
  ∃ (t : StatedLieTag) (n p f : ℕ), p ≠ 2 ∧ LieModel G t n p f

@[expose] def EvenLieType (G : Type) [Group G] : Prop :=
  ∃ (t : StatedLieTag) (n f : ℕ), LieModel G t n 2 f

@[expose] def SporadicRep (G : Type) [Group G] : Prop :=
  ∃ s : TauCeti.SporadicName, Nonempty (G ≃* s.Group)

@[expose] def IsSporadic (G : Type) [Group G] (s : TauCeti.SporadicName) : Prop :=
  Nonempty (G ≃* s.Group)

end CFSG.Models

end

namespace CFSG.Quasithin.B69K.OddCovers
open CFSG.Open

public theorem lieModel_of_stated {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ}
    (h : StatedClassicalModel X t n p f) : CFSG.Models.LieModel X t n p f :=
  ⟨h.1, Or.inl h⟩

end CFSG.Quasithin.B69K.OddCovers

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.ThreeRankCls
open CFSG.Open
open TauCeti
open CFSG.Models

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.statedClassicalModel_of_lieModel_of_ne_zero {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (hn : n ≠ 0) (h : LieModel G t n p f) : StatedClassicalModel G t n p f := by
  rcases h with ⟨-, h | ⟨h0, -⟩⟩
  · exact h
  · exact absurd h0 hn

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound.ThreeRankCls

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.SymplecticAux

public theorem not_namesTag_psp (d : TauCeti.LieTypeIndex) (p f : ℕ) :
    ¬ CFSG.Models.NamesTag d .PSp p f := by
  cases d <;> exact id

end CFSG.HardMathSupport.Dickson.DefCharOuter.SymplecticAux

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem characteristic_eq_of_namesTag {d : TauCeti.LieTypeIndex}
    {t : CFSG.Assembly.LowTwoRank.StatedLieTag} {p f : ℕ} (h : CFSG.Models.NamesTag d t p f) :
    d.characteristic = p := by
  cases d <;> cases t <;> simp_all [CFSG.Models.NamesTag]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.RankThree.PartTwo.Sec4.Census
open CFSG
open CFSG.Assembly.LowTwoRank
open CFSG.Models
open Matrix
open Subgroup

public theorem lieModel_lie {t : StatedLieTag} {p f : ℕ} (h : StatedLieAdmissible t 0 p f)
    (d : TauCeti.ValidLieTypeIndex) (hd : NamesTag d.1 t p f) :
    LieModel (TauCeti.CFSGIndex.lie d).Group t 0 p f :=
  ⟨h, Or.inr ⟨rfl, d, hd, ⟨MulEquiv.refl _⟩⟩⟩

end CFSG.RankThree.PartTwo.Sec4.Census
