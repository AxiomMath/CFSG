module

public import CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter.FixPlaneSpIndex
public import CFSG.LieType.SeitzGeneration.SpF2.Main
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanP1ThreeLieOffCharOuterCube

public section

namespace CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter

open CFSG.Open CFSG.LieType.SeitzGeneration CFSG.AGLEmbedding CFSG.RankThree.PartOne.CTP

theorem fieldAutData_symplectic_index
    {d : TauCeti.ValidLieTypeIndex} (hd : IsSymplecticIndex d.1) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : FieldAutData (Cat d) p := by
  have hpair : SubfieldPairSpOdd := subfieldPairSpOdd subfieldPairSpF2_holds
  obtain ⟨d, hv⟩ := d
  have hrange := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  rcases hd with ⟨q, rfl⟩ | ⟨r, q, rfl, hr3, hq2⟩ | ⟨r, q, rfl⟩
  · have : Finite ↥(TauCeti.ValidLieTypeIndex.fixedField ⟨.B 2 q, hv⟩) :=
      TauCeti.ValidLieTypeIndex.instFiniteSubtypeClosureMemSubfieldFixedField _
    exact (fieldAutData_projectiveSp_odd hpair (le_refl 2) q.prime_p q.exponent_pos
      (CFSG.RankThree.PartOne.CTP.card_fixedField_B 2 q hv) hp hp2).of_mulEquiv
      (CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv) hp
  · have : Finite ↥(TauCeti.ValidLieTypeIndex.fixedField ⟨.B r q, hv⟩) :=
      TauCeti.ValidLieTypeIndex.instFiniteSubtypeClosureMemSubfieldFixedField _
    exact (fieldAutData_projectiveSp_odd hpair (by omega : 2 ≤ r) q.prime_p q.exponent_pos
      (CFSG.RankThree.PartOne.CTP.card_fixedField_B r q hv) hp hp2).of_mulEquiv
      (CFSG.RankThree.PartTwo.Census.Carrier.SpinB.typeBGroupEquivStatedProj r q hv hq2 hr3) hp
  · have : Finite ↥(TauCeti.ValidLieTypeIndex.fixedField ⟨.C r q, hv⟩) :=
      TauCeti.ValidLieTypeIndex.instFiniteSubtypeClosureMemSubfieldFixedField _
    exact (fieldAutData_projectiveSp_odd hpair (by omega : 2 ≤ r) q.prime_p q.exponent_pos
      (card_fixedField_C r q hv) hp hp2).of_mulEquiv
      (CFSG.QuasithinUnique.SQTK.typeCGroupEquivStatedProj r q hv) hp

theorem kFactSeitzOuterCubeRankTwoAtPrime_symplectic
    {d : TauCeti.ValidLieTypeIndex} (hd : IsSymplecticIndex d.1) {p : ℕ} [Fact p.Prime] :
    KFactSeitzOuterCubeRankTwoAtPrime d p :=
  AGLEmbedding.kFactSeitzOuterCubeRankTwoAtPrime_of_fieldAutData fun hp2 hpd hl hno =>
    ⟨fieldAutData_symplectic_index hd Fact.out hp2, fixPlaneGen_symplectic_index hd hp2 hpd hl hno⟩

end CFSG.HardMathSupport.Curtis.Coordinator.SeitzOuter
