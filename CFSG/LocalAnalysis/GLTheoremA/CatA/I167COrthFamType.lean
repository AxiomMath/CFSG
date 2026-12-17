module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I167COrthTorus
import CFSG.LocalAnalysis.GLTheoremA.CatA.S172CCentDecomp
import CFSG.LocalAnalysis.GLTheoremA.CatA.S172CCentType

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LocalAnalysis.GLTheoremA.I167

open Polynomial Module QuadraticMap CFSG.RankThree.Classical2 CFSG.RankThree.PartOne.KCOrthogonal
  CFSG.RankThree.PartOne.KCPrimary CFSG.RankThree.PartOne.K159 CFSG.Open CFSG.GroupTheory.WeirSylow
  CFSG.LocalAnalysis.GLTheoremA.S172C.Cent

variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {Q : QuadraticForm F V} {p : ℕ}

theorem i167COrth_type_of_dim (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpq : p ∣ Nat.card F + 1) {m : ℕ} (hdim : Module.finrank F V = 2 * m)
    (hm : 4 ≤ m) {A : Subgroup ↥(orthDerived Q)} (hA : IsElemAbelian p A) {g : ↥(orthDerived Q)}
    (hgA : g ∈ A) (hg : orderOf g = p)
    (hW : Module.finrank F V = Module.finrank F (fixedSpace (g : V ≃ₗ[F] V)) + 2) :
    IsPlusType Q ↔ ¬ IsPlusType (Q.comp (fixedSpace (g : V ≃ₗ[F] V)).subtype) := by
  obtain ⟨P, hP2, hPreg, hPm, hPinv, hPfix⟩ :=
    i167COrth_adapted_plane hQ hp hp2 hpq hA hgA hg
  have hWperp : fixedSpace (g : V ≃ₗ[F] V) ≤ polarPerp Q P :=
    fixedSpace_le_polarPerp_aux1 hPreg (hPinv g hgA)
      (fun y hy => apply_mem_polarPerp hPinv hgA hy) hPfix
  have hfr : Module.finrank F (fixedSpace (g : V ≃ₗ[F] V)) =
      Module.finrank F (polarPerp Q P) := by
    rw [finrank_polarPerp hQ P, hP2]
    omega
  have heq : fixedSpace (g : V ≃ₗ[F] V) = polarPerp Q P :=
    Submodule.eq_of_le_of_finrank_eq hWperp hfr
  rw [heq, isPlusType_comp_polarPerp_iff hQ hdim (by omega)
    (nondegenerate_of_regOn hPreg) hP2 hPm]
  exact not_not.symm

end CFSG.LocalAnalysis.GLTheoremA.I167

end
