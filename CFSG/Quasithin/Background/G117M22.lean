module

public import CFSG.Quasithin.Background.G117Inputs
import CFSG.Sporadic.Schreier.MathieuOddCoreM22
public import CFSG.Sporadic.Schreier.M22
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin

namespace G11

namespace G117

theorem autHatM22Bound
    : AutHatM22Bound := by
  intro N _ _ hN
  obtain ⟨hq, -, ⟨e⟩⟩ := hN
  have hperf : commutator N = ⊤ := hq.1.commutator_eq_top
  have hchar : ∀ φ : MulAut N,
      (Subgroup.center N).map (φ : N ≃* N).toMonoidHom = Subgroup.center N := fun φ =>
    (Subgroup.map_equiv_eq_comap_symm φ (Subgroup.center N)).trans
      ((inferInstance : (Subgroup.center N).Characteristic).fixed φ.symm)
  let Φ : MulAut N → MulAut (N ⧸ Subgroup.center N) := fun φ =>
    QuotientGroup.congr (Subgroup.center N) (Subgroup.center N) φ (hchar φ)
  have hΦ : Function.Injective Φ := by
    intro φ ψ hφψ
    apply mulAut_eq_of_mem_center hperf
    intro x
    have h1 := congrArg (fun α : MulAut (N ⧸ Subgroup.center N) => α (x : N ⧸ Subgroup.center N))
      hφψ
    simp only [Φ] at h1
    exact QuotientGroup.eq.1 h1.symm
  have : Finite (N ⧸ Subgroup.center N) := inferInstance
  have : Finite (MulAut (N ⧸ Subgroup.center N)) :=
    Finite.of_injective (fun α : MulAut (N ⧸ Subgroup.center N) => (α : _ → _))
      DFunLike.coe_injective
  calc Nat.card (MulAut N) ≤ Nat.card (MulAut (N ⧸ Subgroup.center N)) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card (MulAut ↥CFSG.Blueprint.NativeSporadic.M22) :=
        Nat.card_congr (MulAut.congr e).toEquiv
    _ ≤ 2 * Nat.card ↥CFSG.Blueprint.NativeSporadic.M22 := CFSG.Sporadic.Schreier.m22_mulAut_card
    _ = 887040 := by rw [CFSG.Sporadic.Mathieu.card_M22]

end G117

end G11

end CFSG.Quasithin
