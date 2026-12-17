module

public import CFSG.Quasithin.Recognition.GoldschmidtFan86LocTwoLocal
public import CFSG.Assembly.Defs
public import CFSG.Quasithin.Background.F1Models
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.Fan86

open CFSG.Open CFSG.Quasithin CFSG.LieType.BorelTits

section Norm

variable {X Y : Type*} [Group X] [Group Y]

end Norm

theorem exists_mulEquiv_perm_prod {X : Type} [Group X] {n : ℕ} (hn : n = 3 ∨ n = 4)
    {C : Type} [Group C] [Finite C] (hC : IsPGroup 2 C) (e : X ≃* Equiv.Perm (Fin n) × C)
    {Q₀ : Subgroup X} (hQ0 : Q₀ ≠ ⊥) (hQ2 : IsPGroup 2 Q₀)
    (h3 : 3 ∣ Nat.card ↥(Subgroup.normalizer (Q₀ : Set X))) :
    ∃ n' : ℕ, (n' = 3 ∨ n' = 4) ∧ ∃ (C' : Type) (_ : Group C') (_ : Finite C'), IsPGroup 2 C' ∧
      Nonempty (↥(Subgroup.normalizer (Q₀ : Set X)) ≃* Equiv.Perm (Fin n') × C') := by
  have hM : IsTwoLocal
      ((Subgroup.normalizer (Q₀ : Set X)).map (e : X →* Equiv.Perm (Fin n) × C)) :=
    ⟨Q₀.map (e : X →* Equiv.Perm (Fin n) × C),
      fun h => hQ0 ((Subgroup.map_eq_bot_iff_of_injective Q₀ e.injective).1 h),
      hQ2.map _, map_normalizer_coe e Q₀⟩
  let eM := e.subgroupMap (Subgroup.normalizer (Q₀ : Set X))
  have h3' : 3 ∣ Nat.card ↥((Subgroup.normalizer (Q₀ : Set X)).map
      (e : X →* Equiv.Perm (Fin n) × C)) := by
    rw [← Nat.card_congr eM.toEquiv]
    exact h3
  obtain ⟨C₀, hC₀⟩ := isTwoLocal_perm_prod hn hC hM h3'
  rcases hC₀ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact ⟨3, Or.inl rfl, ↥C₀, inferInstance, inferInstance, hC.to_subgroup C₀, ⟨eM.trans f⟩⟩
  · exact ⟨4, Or.inr rfl, ↥C₀, inferInstance, inferInstance, hC.to_subgroup C₀, ⟨eM.trans f⟩⟩

theorem nonempty_oTwoQuot_equiv {X : Type*} [Group X] [Finite X] {α : Type*}
    (φ : X →* Equiv.Perm α) (hφ : Function.Surjective φ) (hker : IsPGroup 2 φ.ker)
    (hcore : pCore 2 X ≤ φ.ker) : Nonempty (oTwoQuot X ≃* Equiv.Perm α) := by
  have h : pCore 2 X = φ.ker := le_antisymm hcore (le_pCore 2 (MonoidHom.normal_ker φ) hker)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)⟩

end CFSG.Quasithin.Fan86
