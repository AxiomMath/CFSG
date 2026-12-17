module

public import CFSG.Blueprint.MatrixSeedIdentification
public import CFSG.Certificates.NativeSchreierCard

public section

namespace CFSG.Quasithin

open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates CFSG.Certificates.Native

theorem card_units_closure_pair {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (f g : Function.End (Fin n))
    (hf : ⇑σ = f) (hg : ⇑τ = g) :
    Nat.card (Submonoid.closure ({f, g} : Set (Function.End (Fin n))))ˣ =
      Nat.card (Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin n)))) := by
  have : Finite (Function.End (Fin n)) := inferInstanceAs (Finite (Fin n → Fin n))
  have e := CFSG.Blueprint.NativeSporadic.unitSeedEquiv (M := Function.End (Fin n))
    (Equiv.Perm.equivUnitsEnd σ) (Equiv.Perm.equivUnitsEnd τ)
  have hmap : (Subgroup.closure {σ, τ} : Subgroup (Equiv.Perm (Fin n))).map
      Equiv.Perm.equivUnitsEnd.toMonoidHom =
      Subgroup.closure {Equiv.Perm.equivUnitsEnd σ, Equiv.Perm.equivUnitsEnd τ} := by
    rw [MonoidHom.map_closure, Set.image_pair]
    rfl
  have hcard : Nat.card (Subgroup.closure
      {Equiv.Perm.equivUnitsEnd σ, Equiv.Perm.equivUnitsEnd τ} :
        Subgroup (Function.End (Fin n))ˣ) = Nat.card (Subgroup.closure {σ, τ}) := by
    rw [← hmap, Subgroup.card_map_of_injective Equiv.Perm.equivUnitsEnd.injective]
  rw [← hcard, ← Nat.card_congr e.toEquiv]
  subst hf hg
  rfl

end CFSG.Quasithin
