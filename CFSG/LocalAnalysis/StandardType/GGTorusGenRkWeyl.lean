module

public import CFSG.LocalAnalysis.StandardType.GGTorusGenRkInE
public import CFSG.LocalAnalysis.StandardType.GGTableBUnitDvdAct
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL48TBPosition
public import CFSG.LocalAnalysis.StandardType.GGSuDvdRootGenWeyl

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly TableB Matrix CFSG.ClassicalGroups.UnitaryFlag CFSG.StandardType.LineU
open CFSG.LocalAnalysis.ComponentInitial

theorem permSU_lift_mem_normalizer_rowA
    {d n p : ℕ} {K : Type} [Field K] (hd : 3 ≤ d)
    {M : Type} [Group M] [Finite M] {L' E : Subgroup M}
    {R : Type} [Group R] {I : Set (MulAut R)} {θ : L' ⧸ Subgroup.center L' ≃* R}
    {hE : E ≤ Subgroup.normalizer (L' : Set M)} (hpos : GGTableBPosition p L' E I θ hE)
    {φ : ↥(unitarySU 2 n K d) →* L'} (hφ : UnitTB.Model φ)
    (hdiag : ∀ e : E, ∃ t : Fin d → K, ActsDiagU φ (L'.normalizerMonoidHom ⟨e, hE e.2⟩) t)
    (σ : Equiv.Perm (Fin d)) :
    ((φ (permSU hφ.field σ) : L') : M) ∈ Subgroup.normalizer (E : Set M) := by
  classical
  have key : ∀ (τ : Equiv.Perm (Fin d)) (e : E),
      ((φ (permSU hφ.field τ) : L') : M) * (e : M) *
        (((φ (permSU hφ.field τ) : L') : M))⁻¹ ∈ E := by
    intro τ e
    obtain ⟨t, ht⟩ := hdiag e
    have hEp : (e : M) ^ p = 1 := hpos.2.1.2 (e : M) e.2
    have hxp : (⟨e, hE e.2⟩ : ↥(Subgroup.normalizer (L' : Set M))) ^ p = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, hEp, Subgroup.coe_one]
    have hap : (L'.normalizerMonoidHom ⟨e, hE e.2⟩) ^ p = 1 := by
      rw [← map_pow (L'.normalizerMonoidHom) ⟨e, hE e.2⟩ p, hxp, map_one]
    obtain ⟨s, ⟨v, hv⟩, hsp, hφs⟩ :=
      exists_diag_commutator_rowA hφ.field hd ht hap hφ.ker τ
    have hmem : ((φ s : L') : M) ∈ E := map_diag_pTorsion_mem_E hpos hdiag s ⟨v, hv⟩ hsp
    set n : M := ((φ (permSU hφ.field τ) : L') : M) with hn
    have hcoe : (((L'.normalizerMonoidHom ⟨e, hE e.2⟩) (φ (permSU hφ.field τ)) : L') : M) =
        (e : M) * n * (e : M)⁻¹ := by
      rw [Subgroup.normalizerMonoidHom_apply_apply_coe, ← hn]
    have hcomm : ((φ s : L') : M) = n * (e : M) * n⁻¹ * (e : M)⁻¹ := by
      rw [hφs, Subgroup.coe_mul, Subgroup.coe_inv, hcoe, ← hn]
      group
    rw [show n * (e : M) * n⁻¹ = ((φ s : L') : M) * (e : M) by rw [hcomm]; group]
    exact E.mul_mem hmem e.2
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact key σ ⟨x, hx⟩
  · intro hx
    have hnin : ((φ (permSU hφ.field σ⁻¹) : L') : M) =
        (((φ (permSU hφ.field σ) : L') : M))⁻¹ := by
      rw [← UnitAct.permSU_inv hφ.field σ, map_inv, Subgroup.coe_inv]
    have h2 := key σ⁻¹ ⟨((φ (permSU hφ.field σ) : L') : M) * x *
      (((φ (permSU hφ.field σ) : L') : M))⁻¹, hx⟩
    rw [hnin] at h2
    convert h2 using 1
    group

end CFSG.StandardType
