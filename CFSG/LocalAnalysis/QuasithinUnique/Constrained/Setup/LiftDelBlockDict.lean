module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.LiftDelBlockTools

public section

namespace CFSG.QuasithinUnique.Setup.Lift

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique CFSG.QuasithinUnique.Setup
  CFSG.QuasithinUnique.Setup.Family CFSG.QuasithinUnique.Setup.Layer
  CFSG.QuasithinUnique.Setup.Layer.Actor CFSG.QuasithinUnique.Setup.Offender
open scoped Multiplicative MatrixGroups LinearAlgebra.Projectivization commutatorElement

section Dict

variable {G : Type} [Group G] {V : Subgroup G} {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
  (θ : ↥V ≃* Multiplicative W)

theorem elOf_sub_eq (a : MulAut V) (u : W) :
    elOf θ (binPsi θ a u - u) = a (elOf θ u) * (elOf θ u)⁻¹ := by
  have h3 := binPsi_sub_vecOf θ a (elOf θ u)
  rw [vecOf_elOf] at h3
  rw [h3, elOf_vecOf]

theorem mem_modComm_iff (A : Subgroup (MulAut V)) (u : ↥V) :
    (u : G) ∈ modComm V A ↔ vecOf θ u ∈ commGL (A.map (binPsi θ).toMonoidHom) ⊤ := by
  constructor
  · intro h
    obtain ⟨hV, hv⟩ := mem_modComm_imp θ A h
    exact hv
  · intro h
    have := Piece.elOf_mem_modComm' θ A h
    rwa [elOf_vecOf] at this

@[expose] def modCommEquiv (A : Subgroup (MulAut V)) :
    ↥(modComm V A) ≃* Multiplicative ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) where
  toFun u := Multiplicative.ofAdd
    ⟨vecOf θ ⟨u.1, modComm_le V A u.2⟩, (mem_modComm_iff θ A _).1 u.2⟩
  invFun w := ⟨((elOf θ (Multiplicative.toAdd w).1 : ↥V) : G),
    Piece.elOf_mem_modComm' θ A (Multiplicative.toAdd w).2⟩
  left_inv u := by
    apply Subtype.ext
    show ((elOf θ (vecOf θ ⟨u.1, modComm_le V A u.2⟩) : ↥V) : G) = u.1
    rw [elOf_vecOf]
  right_inv w := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show vecOf θ ⟨((elOf θ (Multiplicative.toAdd w).1 : ↥V) : G), _⟩ = (Multiplicative.toAdd w).1
    exact vecOf_elOf θ _
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show vecOf θ ⟨u.1 * v.1, _⟩ = vecOf θ ⟨u.1, _⟩ + vecOf θ ⟨v.1, _⟩
    exact vecOf_mul θ ⟨u.1, _⟩ ⟨v.1, _⟩

theorem modCommEquiv_apply (A : Subgroup (MulAut V)) (u : ↥(modComm V A)) :
    ((Multiplicative.toAdd (modCommEquiv θ A u) : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤)) : W) =
      vecOf θ ⟨u.1, modComm_le V A u.2⟩ := rfl

end Dict

section Even

@[expose] def evenCongr {Ω : Type} [Fintype Ω] (e : Ω ≃ Fin 5) :
    ↥(CFSG.QuasithinUnique.Setup.SL2Modules.evenWeight Ω) ≃+
      ↥(CFSG.QuasithinUnique.evenWeight 5) where
  toFun x := ⟨fun k => (x : Ω → ZMod 2) (e.symm k), by
    show ∑ k : Fin 5, (x : Ω → ZMod 2) (e.symm k) = 0
    rw [Equiv.sum_comp e.symm (x : Ω → ZMod 2)]
    exact x.2⟩
  invFun y := ⟨fun ω => (y : Fin 5 → ZMod 2) (e ω), by
    show ∑ ω, (y : Fin 5 → ZMod 2) (e ω) = 0
    rw [Equiv.sum_comp e (y : Fin 5 → ZMod 2)]
    exact y.2⟩
  left_inv x := by
    apply Subtype.ext
    funext ω
    simp
  right_inv y := by
    apply Subtype.ext
    funext k
    simp
  map_add' x y := Subtype.ext (funext fun k => rfl)

theorem evenCongr_apply {Ω : Type} [Fintype Ω] (e : Ω ≃ Fin 5)
    (x : ↥(CFSG.QuasithinUnique.Setup.SL2Modules.evenWeight Ω)) (k : Fin 5) :
    ((evenCongr e x : ↥(CFSG.QuasithinUnique.evenWeight 5)) : Fin 5 → ZMod 2) k =
      (x : Ω → ZMod 2) (e.symm k) := rfl

end Even

section Alt

variable {G : Type} [Group G] {V : Subgroup G} {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
  (θ : ↥V ≃* Multiplicative W)

theorem alt_data_of_model (A : Subgroup (MulAut V)) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (h5 : Fintype.card Ω = 5) (Bm : Subgroup (W ≃ₗ[ZMod 2] W))
    (hAB : A.map (binPsi θ).toMonoidHom ≤ Bm) (ψi : ↥Bm ≃* Equiv.Perm Ω)
    (βi : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) ≃ₗ[ZMod 2]
      ↥(CFSG.QuasithinUnique.Setup.SL2Modules.evenWeight Ω))
    (hcompat : ∀ (b : ↥Bm) (u u' : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤)),
      (u' : W) = (b : W ≃ₗ[ZMod 2] W) (u : W) →
        ((βi u' : ↥(CFSG.QuasithinUnique.Setup.SL2Modules.evenWeight Ω)) : Ω → ZMod 2) =
          CFSG.QuasithinUnique.Setup.SL2Modules.permAct (ψi b)
            ((βi u : ↥(CFSG.QuasithinUnique.Setup.SL2Modules.evenWeight Ω)) : Ω → ZMod 2))
    (halt : ((A.map (binPsi θ).toMonoidHom).subgroupOf Bm).map ψi.toMonoidHom =
      alternatingGroup Ω) :
    ∃ (e : ↥A ≃* alternatingGroup (Fin 5))
      (β : ↥(modComm V A) ≃* Multiplicative ↥(CFSG.QuasithinUnique.evenWeight 5)),
      ∀ (x : ↥A) (u v : ↥(modComm V A)) (hu : (u : G) ∈ V) (hv : (v : G) ∈ V),
        ((x : MulAut V) ⟨u, hu⟩ : ↥V) = ⟨v, hv⟩ → ∀ k : Fin 5,
          ((Multiplicative.toAdd (β v) : ↥(CFSG.QuasithinUnique.evenWeight 5)) :
              Fin 5 → ZMod 2) k =
            ((Multiplicative.toAdd (β u) : ↥(CFSG.QuasithinUnique.evenWeight 5)) :
              Fin 5 → ZMod 2) (((e x : ↥(alternatingGroup (Fin 5))) : Equiv.Perm (Fin 5))⁻¹ k) := by
  classical
  let e5 : Ω ≃ Fin 5 := Fintype.equivFinOfCardEq h5
  let e₁ : ↥A ≃* ↥(A.map (binPsi θ).toMonoidHom) := mapEquiv (binPsi θ) A
  let e₂ : ↥(A.map (binPsi θ).toMonoidHom) ≃*
      ↥((A.map (binPsi θ).toMonoidHom).subgroupOf Bm) :=
    (Subgroup.subgroupOfEquivOfLe hAB).symm
  let e₃ := ψi.subgroupMap ((A.map (binPsi θ).toMonoidHom).subgroupOf Bm)
  let e₄ := MulEquiv.subgroupCongr halt
  let e₅ := e5.altCongrHom
  let e : ↥A ≃* alternatingGroup (Fin 5) := e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))
  let β₂ : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) ≃+ ↥(CFSG.QuasithinUnique.evenWeight 5) :=
    βi.toAddEquiv.trans (evenCongr e5)
  let β : ↥(modComm V A) ≃* Multiplicative ↥(CFSG.QuasithinUnique.evenWeight 5) :=
    (modCommEquiv θ A).trans (AddEquiv.toMultiplicative β₂)
  have hex : ∀ x : ↥A, ((e x : ↥(alternatingGroup (Fin 5))) : Equiv.Perm (Fin 5)) =
      e5.permCongr (ψi ⟨binPsi θ x, hAB (Subgroup.mem_map_of_mem _ x.2)⟩) := fun x => rfl
  refine ⟨e, β, ?_⟩
  intro x u v hu hv hxuv k
  set b : ↥Bm := ⟨binPsi θ x, hAB (Subgroup.mem_map_of_mem _ x.2)⟩ with hb
  set wu : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) :=
    Multiplicative.toAdd (modCommEquiv θ A u) with hwu
  set wv : ↥(commGL (A.map (binPsi θ).toMonoidHom) ⊤) :=
    Multiplicative.toAdd (modCommEquiv θ A v) with hwv
  have hwuv : (wv : W) = (b : W ≃ₗ[ZMod 2] W) (wu : W) := by
    rw [hwv, hwu, modCommEquiv_apply, modCommEquiv_apply]
    have h2 := binPsi_vecOf θ (x : MulAut V) ⟨u, hu⟩
    rw [hxuv] at h2
    exact h2.symm
  have h1 := hcompat b wu wv hwuv
  show ((evenCongr e5 (βi wv) : ↥(CFSG.QuasithinUnique.evenWeight 5)) : Fin 5 → ZMod 2) k =
    ((evenCongr e5 (βi wu) : ↥(CFSG.QuasithinUnique.evenWeight 5)) : Fin 5 → ZMod 2)
      (((e x : ↥(alternatingGroup (Fin 5))) : Equiv.Perm (Fin 5))⁻¹ k)
  have hsymm : ∀ (σ : Equiv.Perm Ω) (k : Fin 5),
      e5.symm ((e5.permCongr σ).symm k) = σ.symm (e5.symm k) := by
    intro σ k
    have h := (e5.permCongr σ).apply_symm_apply k
    rw [Equiv.permCongr_apply] at h
    have h' : σ (e5.symm ((e5.permCongr σ).symm k)) = e5.symm k :=
      (Equiv.eq_symm_apply e5).2 h
    exact ((Equiv.symm_apply_eq σ).2 h'.symm).symm
  rw [evenCongr_apply, evenCongr_apply, h1, hex x]
  simp only [CFSG.QuasithinUnique.Setup.SL2Modules.permAct, Equiv.Perm.inv_def, hsymm]
  rfl

end Alt

end CFSG.QuasithinUnique.Setup.Lift
