module

public import CFSG.LocalAnalysis.StandardType.GGD5TwistFacts
public import CFSG.LocalAnalysis.StandardType.GGQTwoGammaXPosAmb
public import CFSG.LocalAnalysis.StandardType.GGQTwoFinishGen
public import CFSG.LocalAnalysis.StandardType.GGQTwoAjSetting
public import CFSG.LocalAnalysis.StandardType.GGQTwoK1OfI1

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module

@[expose] def lup10ab_tau : Fin 5 → Fin 5 := ![3, 2, 4, 1, 0]

@[expose] def lup10d_LabelData {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (Bs : Subgroup G) (x : G) (L J : Subgroup G) {y : G} {K : Subgroup G}
    (M : GGQTwoAmbModel p Bs x y L (L ⊔ K)) : Prop :=
  p ∣ Nat.card J ∧
    Nat.Coprime p (Nat.card (Subgroup.center (↥J ⧸ LargeEvenPPrimeCore p ↥J))) ∧
    ggAutomizer J Bs = Subgroup.closure (M.simple '' {k : M.ι | k ≠ M.a ∧ k ≠ M.b}) ∧
    (∀ b ∈ Bs, ∃ j ∈ J, ∀ k ∈ J, b * k * b⁻¹ = j * k * j⁻¹)

@[expose] def lup10d_SCData {G : Type} [Group G] (Bs J : Subgroup G) : Prop :=
  (Bs ⊓ J) ⊔ (Bs ⊓ Subgroup.centralizer (J : Set G)) = Bs ∧
    (Bs ⊓ J) ⊓ (Bs ⊓ Subgroup.centralizer (J : Set G)) = ⊥ ∧
    Nat.card ↥(Bs ⊓ J) = 27

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem lup10cg_gen_index {G : Type} [Group G] {Bs : Subgroup G} {x y : G}
    {L H : Subgroup G} (M : GGQTwoAmbModel 3 Bs x y L H) (e : Fin 5 ≃ M.ι)
    (he0 : M.a = e 0) {k : M.ι} (hk : k ≠ M.a) :
    ∃ i : Fin 4, k = e (lup10ab_tau i.castSucc) := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 5, e j = k := ⟨e.symm k, e.apply_symm_apply k⟩
  have hj0 : j ≠ 0 := fun h => hk (by rw [h, he0])
  fin_cases j
  · exact absurd rfl hj0
  · exact ⟨3, congrArg e (by decide)⟩
  · exact ⟨1, congrArg e (by decide)⟩
  · exact ⟨0, congrArg e (by decide)⟩
  · exact ⟨2, congrArg e (by decide)⟩

end CFSG.StandardType

namespace CFSG.StandardType

public theorem lup10aj_tau_ne_zero : ∀ j : Fin 4, lup10ab_tau j.castSucc ≠ 0 := by
  decide +kernel

end CFSG.StandardType

namespace CFSG.StandardType

public theorem lup10fa_cartan_eq (i j : Fin 5) :
    (((CartanMatrix.D 5).submatrix Fin.rev Fin.rev (lup10ab_tau i) (lup10ab_tau j) : ℤ) : ZMod 3) =
        lup10fa_C i j := by
  fin_cases i <;> fin_cases j <;> decide

end CFSG.StandardType

namespace CFSG.StandardType

public theorem lup10aj_tau_inj :
    ∀ i j : Fin 4, i ≠ j → lup10ab_tau i.castSucc ≠ lup10ab_tau j.castSucc := by
  decide +kernel

end CFSG.StandardType
