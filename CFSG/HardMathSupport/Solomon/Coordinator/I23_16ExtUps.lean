module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55
public import CFSG.HardMathSupport.Solomon.LocalBalance.Prop42CaseThreeProof
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Vol2.Ch10SecKGA318
import CFSG.Shared.LocalAnalysis.GLTheoremB.BarXTools

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns

noncomputable def i2316e_quotOPrimeP (p : ℕ) (H : Type*) [Group H] :
    (H ⧸ oPrimeP p H) ≃*
      ((H ⧸ GLAPPrimeCore p H) ⧸ CFSG.pCore p (H ⧸ GLAPPrimeCore p H)) := by
  let φ : H →* ((H ⧸ GLAPPrimeCore p H) ⧸ CFSG.pCore p (H ⧸ GLAPPrimeCore p H)) :=
    (QuotientGroup.mk' (CFSG.pCore p (H ⧸ GLAPPrimeCore p H))).comp
      (QuotientGroup.mk' (GLAPPrimeCore p H))
  have hsurj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hker : φ.ker = oPrimeP p H := by
    ext x
    simp [φ, oPrimeP, MonoidHom.mem_ker]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)


@[expose] def UpsilonExtremal : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (m : ℕ), GLStanding G m 3 → GLCaseFour G 3 →
    ∀ B : Subgroup G, IsBOneMax 3 B → ∀ b ∈ B, b ≠ 1 → ∀ L : Subgroup G,
      IsUpsilonComponent B b L → IsThreeType (barOf 3 L) →
        IsExtremalType (barOf 3 L ⧸ Subgroup.center (barOf 3 L))

theorem upsilonExtremal_of_inputs (hU : Lemma55Ns.InputUpsilonType)
    (hON : Lemma53Ns.Input3_3_ON) : UpsilonExtremal := by
  intro G _ _ m hS hC B hB b hb hb1 L hL hT
  have hp : Nat.Prime 3 := Nat.prime_three
  have hsc : IsSCp 3 ⊤ B := lemma23_proved G m 3 hS B hB
  rcases hU G m hS hC B hB.1 hsc b hb hb1 L hL with hExt | hHat
  · have hq : CFSG.Open.IsQuasisimple (barOf 3 L) :=
      Timmesfeld.Coordinator.isQuasisimple_barOf hp hL.1
    have hbot : GLAPPrimeCore 3 (barOf 3 L) = ⊥ :=
      glaPPrimeCore_quotient_eq_bot (Z := ↥L) hp
    have hZ : Subgroup.center (barOf 3 L) = CFSG.pCore 3 (barOf 3 L) :=
      Lemma55Ns.t4_center_eq_pCore hp hq hbot
    let E1 : (barOf 3 L ⧸ Subgroup.center (barOf 3 L)) ≃* (↥L ⧸ oPrimeP 3 ↥L) :=
      (QuotientGroup.quotientMulEquivOfEq hZ).trans (i2316e_quotOPrimeP 3 ↥L).symm
    rcases hExt with ⟨F, iF, iFin, hc, ⟨f⟩⟩ | ⟨F, iF, iFin, q, hq', hq3, hq8, ⟨f⟩⟩
    · exact Or.inl ⟨F, iF, iFin, hc, ⟨E1.trans f⟩⟩
    · exact Or.inr ⟨F, iF, iFin, q, hq', hq3, hq8, ⟨E1.trans f⟩⟩
  · obtain ⟨-, -, ⟨f⟩⟩ := hHat
    rcases hT with ⟨F, iF, iFin, ⟨e⟩⟩ | ⟨F, iF, iFin, q, hq', ⟨e⟩⟩
    · exact (hON.1 F iF iFin).elim (f.symm.trans e)
    · exact (hON.2 F iF iFin q hq').elim (f.symm.trans e)

end CFSG.HardMathSupport.Solomon.Coordinator
