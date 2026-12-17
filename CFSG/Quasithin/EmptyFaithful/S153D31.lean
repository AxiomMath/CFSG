module

public import CFSG.Quasithin.EmptyFaithful.S153D30

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped commutatorElement

structure Ctx15331 {G : Type} [Group G] [Finite G] (T Mc M V₁ V₂ Yp I L : Subgroup G) (t : G) :
    Prop extends Ctx15330 T Mc M V₁ V₂ Yp I L t where
  c30 : ¬ ∃ n : ℕ, 1 < n ∧ IsPSL 2 2 n ↥(Star153 T I L)

@[expose] def Input15331 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T Mc M V₁ V₂ Yp I L : Subgroup G) (t : G),
    Ctx15331 T Mc M V₁ V₂ Yp I L t → Nonempty (↥(Star153 T I I) ≃* Equiv.Perm (Fin 8))

end CFSG.Quasithin

end

namespace CFSG.Quasithin.SzC4
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {Mc : Subgroup G} {M : Subgroup G} {V₁ : Subgroup G} {V₂ : Subgroup G} {Yp : Subgroup G} {I : Subgroup G} {L : Subgroup G} {t : G}

public theorem s8_omegaOneCenter (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) :
    omegaOneCenterOf (Sgp153 T V₁) =
        VZ T M ⊓ Subgroup.centralizer ((Sgp153 T V₁ : Subgroup G) : Set G) ∧
      Nat.card ↥(omegaOneCenterOf (Sgp153 T V₁)) = 4 := by
  have c25 : Ctx15325L T Mc M V₁ V₂ Yp I L t := c.toCtx15328.toCtx15327.toCtx15325L
  have hyp : Hyp15310 G T Mc M V₁ V₂ Yp t := c25.ctx.hyp
  have h8 := hyp.hyp.lemma_15_3_8 hyp.decomp
  refine ⟨h8.1, ?_⟩
  rw [h8.1]
  exact h8.2

end CFSG.Quasithin.SzC4
