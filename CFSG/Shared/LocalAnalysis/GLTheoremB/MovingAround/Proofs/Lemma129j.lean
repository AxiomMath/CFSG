module

public import CFSG.CGT.Foote82.T66.Perm310
import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Lemma129j

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Open
open scoped commutatorElement

public theorem exists_altOn {Γ : Type} [Group Γ] {Hb E Rb Lb : Subgroup Γ} {M : ℕ}
    (hM : 7 ≤ M) (φ : ↥E ≃* alternatingGroup (Fin M)) (hEH : E ≤ Hb)
    (hnorm : Hb ≤ Subgroup.normalizer (E : Set Γ)) (hRb : IsPGroup 2 ↥Rb) (hRbH : Rb ≤ Hb)
    (hLb : IsComponentOf Lb (Hb ⊓ Subgroup.centralizer (Rb : Set Γ))) (hLbE : Lb ≤ E) :
    ∃ F : Set (Fin M), 5 ≤ F.ncard ∧
      (Lb.subgroupOf E).map ((alternatingGroup (Fin M)).subtype.comp φ.toMonoidHom) =
        altOn F := by
  classical
  obtain ⟨ρ, hρ⟩ := CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129j.exists_perm_implementer
    (by omega) (by omega) φ hnorm
  set φ' : ↥E →* Equiv.Perm (Fin M) :=
    (alternatingGroup (Fin M)).subtype.comp φ.toMonoidHom with hφ'
  have hφ'inj : Function.Injective φ' := Subtype.val_injective.comp φ.injective
  have hφ'apply : ∀ e : ↥E, φ' e = ((φ e : alternatingGroup (Fin M)) : Equiv.Perm (Fin M)) :=
    fun e => rfl
  set R' : Subgroup (Equiv.Perm (Fin M)) := (Rb.subgroupOf Hb).map ρ with hR'
  have hR'2 : IsPGroup 2 ↥R' :=
    (IsPGroup.of_equiv hRb (Subgroup.subgroupOfEquivOfLe hRbH).symm).map ρ
  have key : ∀ (r : ↥Hb) (e : ↥E),
      ((r : Γ) * e = e * r ↔ ρ r * φ' e = φ' e * ρ r) := by
    intro r e
    have hy : (r : Γ) * e * (r : Γ)⁻¹ ∈ E :=
      (Subgroup.mem_normalizer_iff.1 (hnorm r.2) e).1 e.2
    have h := hρ r e ⟨_, hy⟩ rfl
    rw [← hφ'apply, ← hφ'apply] at h
    constructor
    · intro hc
      have hye : (⟨_, hy⟩ : ↥E) = e := Subtype.ext (by
        show (r : Γ) * e * (r : Γ)⁻¹ = e
        rw [hc, mul_inv_cancel_right])
      rw [hye] at h
      calc ρ r * φ' e = (ρ r * φ' e * (ρ r)⁻¹) * ρ r := by group
        _ = φ' e * ρ r := by rw [← h]
    · intro hc
      have h2 : φ' ⟨_, hy⟩ = φ' e := by rw [h, hc, mul_inv_cancel_right]
      have h3 : (r : Γ) * e * (r : Γ)⁻¹ = e := congrArg Subtype.val (hφ'inj h2)
      calc (r : Γ) * e = ((r : Γ) * e * (r : Γ)⁻¹) * r := by group
        _ = e * r := by rw [h3]
  set X : Subgroup (Equiv.Perm (Fin M)) :=
    alternatingGroup (Fin M) ⊓ Subgroup.centralizer (R' : Set (Equiv.Perm (Fin M))) with hX
  have hXeq : ((E ⊓ Subgroup.centralizer (Rb : Set Γ)).subgroupOf E).map φ' = X := by
    ext σ
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨(φ e).2, Subgroup.mem_centralizer_iff.2 ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      have hr' : (r : Γ) ∈ Rb := hr
      have hc : (r : Γ) * e = e * r := Subgroup.mem_centralizer_iff.1 he.2 r hr'
      exact (key r e).1 hc
    · rintro ⟨hσA, hσC⟩
      refine ⟨φ.symm ⟨σ, hσA⟩, ⟨(φ.symm ⟨σ, hσA⟩).2, Subgroup.mem_centralizer_iff.2 ?_⟩, ?_⟩
      · intro g hg
        have h1 : φ' (φ.symm ⟨σ, hσA⟩) = σ := by rw [hφ'apply, MulEquiv.apply_symm_apply]
        have h2 : ρ ⟨g, hRbH hg⟩ * σ = σ * ρ ⟨g, hRbH hg⟩ :=
          Subgroup.mem_centralizer_iff.1 hσC _ ⟨⟨g, hRbH hg⟩, hg, rfl⟩
        rw [← h1] at h2
        exact (key ⟨g, hRbH hg⟩ _).2 h2
      · rw [hφ'apply, MulEquiv.apply_symm_apply]
  set K : Subgroup (Equiv.Perm (Fin M)) := (Lb.subgroupOf E).map φ' with hK
  have hLbs : Lb ≤ E ⊓ Subgroup.centralizer (Rb : Set Γ) :=
    le_inf hLbE (hLb.1.trans inf_le_right)
  have hsub1 : IsSubnormal Lb (E ⊓ Subgroup.centralizer (Rb : Set Γ)) := by
    have := hLb.2.1.inf_of_le (inf_le_inf_right _ hEH)
    rwa [inf_eq_left.2 hLbs] at this
  have hKX : IsComponentOf K X := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hXeq]
      exact Subgroup.map_mono (Subgroup.comap_mono hLbs)
    · rw [← hXeq]
      exact (hsub1.comap E.subtype).map φ'
    · have e1 : ↥K ≃* ↥(Lb.subgroupOf E) :=
        ((Lb.subgroupOf E).equivMapOfInjective φ' hφ'inj).symm
      exact Open.IsQuasisimple.of_mulEquiv (e1.trans (Subgroup.subgroupOfEquivOfLe hLbE))
        hLb.2.2
  obtain ⟨h5, hKeq⟩ := eq_altOn_of_isComponentOf hR'2 le_rfl inf_le_right hKX
  exact ⟨{i | ∀ r ∈ R', r i = i}, by rw [← Nat.card_coe_set_eq]; exact h5, hKeq⟩

end CFSG.CGT.Foote82.CaseIClimbAux
