module

public import CFSG.CharacterTheory.Semidihedral.CyclicPairFrattini
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseBGen
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKD309LieConj
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.L6LeavesKD309LieCore
public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15ACoreMonEmb
public import CFSG.Sporadic.HNSchreier.Algebra

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD309M

open CFSG.LocalAnalysis.RankThreeUC.S15.ACore Subgroup
open CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD309L
open CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseA
open CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I292CaseB

structure Pkg (Y : Type) [Group Y] [Finite Y] (L : Subgroup Y) [L.Normal] (x : Y) : Type 1 where
  K : Type
  [instField : Field K]
  [instFinite : Finite K]
  P' : Type
  [instGroup : Group P']
  eP : (↥L ⧸ center ↥L) ≃* P'
  M : MatModel 5 K P'
  hAut : AutHyps (thetaP L eP) M
  hout : thetaP L eP x ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner P'
  a : ℕ
  ha : 1 ≤ a
  hGL : (Nat.card M.𝔾).factorization 5 = 5 * a + 1
  hker : (Nat.card M.c.ker).factorization 5 = a
  e : C5 →* Kˣ
  he : Function.Injective e
  hmon : ∀ m : M5, monEmb e 5 m ∈ M.𝔾
  F : GL (Fin 5) K
  hF : F ∈ M.𝔾
  hFconj : F * monEmb e 5 (monS sig5) * F⁻¹ = (monEmb e 5 (mT ddv))⁻¹

attribute [instance] Pkg.instField Pkg.instFinite Pkg.instGroup

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KD309M
