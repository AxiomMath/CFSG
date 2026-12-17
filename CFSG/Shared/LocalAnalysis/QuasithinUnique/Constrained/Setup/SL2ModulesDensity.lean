module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesDensity
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7Basic
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesBaseChange

namespace CFSG.Quasithin.B45Sz
open CFSG.QuasithinUnique.Setup.SL2Modules
open Representation
open Matrix
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W] {ρ : Representation (ZMod 2) G W} [Fact ρ.IsIrreducible]

public theorem natCard_fix_pow_gen {m : ℕ} (b : Module.Basis (Fin m) (EndRing ρ) W) {E : Type}
    [Field E] [Finite E] (ιD : EndRing ρ →+* E) {κ : Type} [Fintype κ] [DecidableEq κ]
    (R : G →* Matrix κ κ E)
    (Φ : (CFSG.QuasithinUnique.Setup.X7.matRep R).Equiv (matRepE b ιD)) (z : G) :
    Nat.card {w : W // ρ z w = w} ^ (letI := ιD.toAlgebra; Module.finrank (EndRing ρ) E) =
      Nat.card {y : κ → E // (R z).mulVec y = y} := by
  have hcoord : ∀ (g : G) (w : W),
      (CFSG.QuasithinUnique.Setup.SL2Modules.matRep b g).mulVec (b.equivFun w) =
        b.equivFun (ρ g w) := fun g w =>
    LinearMap.toMatrix_mulVec_repr b b (repD ρ g) w
  have h1 : {w : W // ρ z w = w} ≃
      {x : Fin m → EndRing ρ //
        ∀ _ : Unit, (CFSG.QuasithinUnique.Setup.SL2Modules.matRep b z - 1).mulVec x = 0} :=
    Equiv.subtypeEquiv b.equivFun.toEquiv (fun w => by
      change ρ z w = w ↔
        ∀ _ : Unit, (CFSG.QuasithinUnique.Setup.SL2Modules.matRep b z - 1).mulVec
          (b.equivFun w) = 0
      constructor
      · intro h _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcoord, h, sub_self]
      · intro h
        have := h ()
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hcoord, sub_eq_zero] at this
        exact b.equivFun.injective this)
  have h2 := natCard_common_ker_map ιD
    (fun _ : Unit => CFSG.QuasithinUnique.Setup.SL2Modules.matRep b z - 1)
  have h3 : {x : Fin m → E // ∀ _ : Unit,
      ((CFSG.QuasithinUnique.Setup.SL2Modules.matRep b z - 1).map ιD).mulVec x = 0} ≃
      {y : κ → E // (R z).mulVec y = y} :=
    Equiv.subtypeEquiv Φ.symm.toLinearEquiv.toEquiv (fun x => by
      have hsub : ((CFSG.QuasithinUnique.Setup.SL2Modules.matRep b z - 1).map ιD).mulVec x =
          matRepE b ιD z x - x := by
        rw [matRepE_apply, Matrix.map_sub _ (fun a b => ιD.map_sub a b),
          Matrix.map_one ιD (map_zero ιD) (map_one ιD), Matrix.sub_mulVec, Matrix.one_mulVec]
      have hint : Φ.symm (matRepE b ιD z x) = (R z).mulVec (Φ.symm x) :=
        equiv_apply Φ.symm z x
      change (∀ _ : Unit, _ = 0) ↔ (R z).mulVec (Φ.symm x) = Φ.symm x
      rw [← hint, hsub]
      constructor
      · intro h
        rw [sub_eq_zero.mp (h ())]
      · intro h _
        rw [sub_eq_zero]
        exact Φ.symm.toLinearEquiv.injective h)
  rw [Nat.card_congr h1]
  rw [Nat.card_congr h3] at h2
  exact h2.symm

end CFSG.Quasithin.B45Sz
