module

public import CFSG.RankThree.PartTwo.Sec4.LThreePiDefs
public import CFSG.RankThree.PartTwo.Sec4.Statements
import CFSG.RankThree.PartTwo.Sec13.Item13Models
import CFSG.RankThree.PartTwo.Sec4.LThreePiProj

namespace CFSG.RankThree.PartTwo.Sec13.L3Proof
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Assembly.RankThreeEven (projImage)
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Assembly.LowTwoRank
open Matrix

public theorem exists_model_of_isoLThreePi {X : Type} [Group X] {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hL : IsoLThreePi X p e) :
    ∃ (π : Bool) (K : Type) (_ : Field K), PiField π p e K ∧ ModThree π (p ^ e) ∧
      Nonempty (X ≃* projImage (slPi π 3 (p ^ e) K)) := by
  rcases hL with ⟨h3, ⟨φ⟩⟩ | ⟨h3, ⟨φ⟩⟩
  · exact ⟨true, GaloisField p e, inferInstance, Sec13.piField_galoisField p e he, h3,
      ⟨φ.trans (MulEquiv.subgroupCongr (Sec13.projSL_eq p e))⟩⟩
  · exact ⟨false, GaloisField p (2 * e), inferInstance, Sec13.piField_galoisField_two p e he, h3,
      ⟨φ.trans (MulEquiv.subgroupCongr (Sec13.projSU_eq p e))⟩⟩

end CFSG.RankThree.PartTwo.Sec13.L3Proof

namespace CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.Assembly.LowTwoRank
open CFSG.Assembly.RankThreeEven (projImage projSL projSU)
open CFSG.RankThree.PartTwo.Sec11.KS11LieProof
open Matrix
variable {Kf : Type} [Field Kf] {p : ℕ} {f : ℕ} {π : Bool}

public theorem conj_injective_projImage (hKf : PiField π p f Kf) (hq : ModThree π (p ^ f))
    (hq2 : 2 < p ^ f) :
    Function.Injective (MulAut.conj : projImage (slPi π 3 (p ^ f) Kf) →*
      MulAut (projImage (slPi π 3 (p ^ f) Kf))) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨⟨g0, hg0⟩, rfl⟩ := projOf_surjective (slPi π 3 (p ^ f) Kf) g
  have hcomm : ∀ s ∈ slPi π 3 (p ^ f) Kf,
      ProjGenLinGroup.mk g0 * ProjGenLinGroup.mk s =
        ProjGenLinGroup.mk s * ProjGenLinGroup.mk g0 := by
    intro s hs
    have h1 : MulAut.conj (projOf (slPi π 3 (p ^ f) Kf) ⟨g0, hg0⟩)
        (projOf (slPi π 3 (p ^ f) Kf) ⟨s, hs⟩) =
        projOf (slPi π 3 (p ^ f) Kf) ⟨s, hs⟩ := by
      rw [hg]
      rfl
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h1
    have h3 := congrArg (fun y : projImage (slPi π 3 (p ^ f) Kf) =>
      (y : ProjGenLinGroup (Fin 3) Kf)) h1
    simpa only [Subgroup.coe_mul, coe_projOf] using h3
  have hscal := Sec13.mem_statedScalars_of_commute_mk hKf hq hq2 hcomm
  exact MonoidHom.mem_ker.mp ((mem_ker_projOf ⟨g0, hg0⟩).mpr hscal)

end CFSG.RankThree.PartTwo.Sec11.Item1120V0Bar
