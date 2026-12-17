module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open

@[expose] def GGSecFiveWeylCase' {G : Type} [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G)
    (D J : Subgroup G) : Prop :=
  ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K → GGReflGenerated p (ggAutomizer K Bs)

@[expose] def GGScalarsOrWeyl' {G : Type} [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G)
    (D J : Subgroup G) : Prop :=
  GGScalarsPmOne Bs ∨ GGSecFiveWeylCase' p B Bs x D J

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem ggResII_isWeyl_A {m : ℕ} (hm : 1 ≤ m) : GGIsWeylMatrix (CoxeterMatrix.A m) :=
  Or.inl ⟨m, Equiv.refl _, hm, Or.inl (CoxeterMatrix.ext (Matrix.ext fun _ _ => rfl))⟩

end CFSG.StandardType
