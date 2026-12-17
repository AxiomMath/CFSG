module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.S2Basic
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Frattini

public section

namespace CFSG.QuasithinUnique.A5.S2

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.QuasithinUnique.DoubleA3
open scoped commutatorElement

variable {G : Type} [Group G]

theorem cj_inf (g : G) (A B : Subgroup G) : cj g (A ⊓ B) = cj g A ⊓ cj g B :=
  Literature.GL52.map_inf_equiv (MulAut.conj g) A B

theorem cj_centralizer (g : G) (K : Subgroup G) :
    cj g (Subgroup.centralizer (K : Set G)) = Subgroup.centralizer (cj g K : Set G) :=
  (H13.NQCore.L3Odd.centralizer_map_equiv (MulAut.conj g) K).symm

theorem cj_frattiniOf (g : G) (X : Subgroup G) :
    cj g (frattiniOf X) = frattiniOf (cj g X) := by
  let e : ↥X ≃* ↥(cj g X) := (MulAut.conj g).subgroupMap X
  have h1 : (frattini ↥X).map e.toMonoidHom = frattini ↥(cj g X) :=
    map_frattini_mulEquiv e
  calc cj g (frattiniOf X)
      = (frattini ↥X).map ((MulAut.conj g).toMonoidHom.comp X.subtype) := by
        show ((frattini ↥X).map X.subtype).map (MulAut.conj g).toMonoidHom = _
        rw [Subgroup.map_map]
    _ = (frattini ↥X).map ((cj g X).subtype.comp e.toMonoidHom) :=
        congrArg (fun φ => (frattini ↥X).map φ) (MonoidHom.ext fun x => rfl)
    _ = ((frattini ↥X).map e.toMonoidHom).map (cj g X).subtype := (Subgroup.map_map _ _ _).symm
    _ = frattiniOf (cj g X) := by rw [h1]; rfl

theorem mem_normalizer_centralizer {g : G} {X : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    g ∈ Subgroup.normalizer (Subgroup.centralizer (X : Set G) : Set G) := by
  rw [mem_normalizer_iff_cj, cj_centralizer, mem_normalizer_iff_cj.1 hg]

end CFSG.QuasithinUnique.A5.S2
