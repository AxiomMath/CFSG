module

public import CFSG.LocalAnalysis.StandardType.GGKGAF4Defs
import CFSG.LocalAnalysis.StandardType.GGAutomizerMap

namespace CFSG.StandardType
open CFSG.Assembly
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Exceptional

public theorem l04fHE4a_autOrderAt_of_mulEquiv {p : ℕ} {R R' : Type} [Group R] [Group R']
    (e : R ≃* R') (h : KGA.GGF4AutOrderAt p R') : KGA.GGF4AutOrderAt p R := by
  intro E hE hr
  let E' := E.map e.toMonoidHom
  have hE' : IsElemAbelian p E' := TableB.isElemAbelian_map hE e.toMonoidHom
  have hcardE : Nat.card E' = Nat.card E := Subgroup.card_map_of_injective e.injective
  have hr' : p ^ 4 ≤ Nat.card E' := hr.trans hcardE.ge
  obtain ⟨hcard', h1152'⟩ := h E' hE' hr'
  refine ⟨hcardE.symm.trans hcard', ?_⟩
  have hmap := F4AutWeyl.ggAutomizer_map_eq e.injective ⊤ E
    (show E.map e.toMonoidHom = E' from rfl)
  rw [Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at hmap
  have hcardAut : Nat.card (ggAutomizer ⊤ E') = Nat.card (ggAutomizer ⊤ E) := by
    rw [hmap]
    exact Subgroup.card_map_of_injective (MulAut.congr _).injective
  exact hcardAut.symm.trans h1152'

end CFSG.StandardType
