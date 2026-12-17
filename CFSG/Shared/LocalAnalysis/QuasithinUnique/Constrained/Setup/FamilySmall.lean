module

public import CFSG.Blueprint.Catalog
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilySmall

namespace CFSG.Quasithin.Vol2.Ch11.OE2
open Subgroup
open CFSG.Open
open CFSG.QuasithinUnique
open scoped IsMulCommutative

public theorem exists_sl2_of_lieModel {X : Type} [Group X] {n : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSL 2 2 n) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2 ^ n ∧
      Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin 2) F) := by
  rcases h with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · obtain ⟨-, K, hK, hKf, hcard, ⟨e⟩⟩ := hc
    have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hcard
    exact ⟨K, hK, hKf, hcard, ⟨e.trans (Setup.Family.statedProjSL_two_equiv K)⟩⟩
  all_goals exact absurd ht (by decide)

end CFSG.Quasithin.Vol2.Ch11.OE2

namespace CFSG.Quasithin.Vol2.Ch11.OE2
open Subgroup
open CFSG.Open
open CFSG.QuasithinUnique
open scoped IsMulCommutative

public theorem nonempty_sl_of_lieModel {X : Type} [Group X] {d : ℕ}
    (h : CFSG.Blueprint.LieModel X .PSL d 2 1) :
    Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) := by
  rcases h with ⟨-, hc⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · obtain ⟨-, K, hK, hKf, hcard, ⟨e⟩⟩ := hc
    exact ⟨e.trans (Setup.Family.statedProjSL_equiv_of_card_two d K (by rw [hcard]; norm_num))⟩
  all_goals exact absurd ht (by decide)

end CFSG.Quasithin.Vol2.Ch11.OE2
