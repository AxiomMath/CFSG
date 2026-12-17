module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeL
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSpLift
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

theorem s16c1G_exists_noncyclic_three_of_stable (D : Data G) {V : Subgroup G}
    (hV : IsElemAbelian 2 V) (hP : PairFacts D.M ⊥ V) {U : Subgroup G} (hUV : U ≤ V)
    {E : Subgroup (MulAut (Vtil ⊥ V hV))} (hE : E ≤ Mbar D.M ⊥ V hV) (hE3 : IsPGroup 3 E)
    (hEnc : ¬ IsCyclic E) (hstab : StableUnder E (imgTil ⊥ V hV U)) :
    ∃ X : Subgroup G, X ≤ D.M ⊓ normalizer (U : Set G) ∧ IsPGroup 3 X ∧ ¬ IsCyclic X := by
  classical
  let N : Subgroup G := D.M ⊓ normalizer (U : Set G)
  have hNst : N ≤ stabTil ⊥ V :=
    le_stabTil (inf_le_left.trans hP.le_normalizer) (inf_le_left.trans hP.le_normalizer₀)
  let ψ : ↥N →* MulAut (Vtil ⊥ V hV) :=
    (actTil ⊥ V hV).comp (Subgroup.inclusion hNst)
  have hER : E ≤ ψ.range := by
    intro h hh
    obtain ⟨g, hgM, hgact⟩ := (mem_barSub ⊥ V hV D.M h).1 (hE hh)
    have hmap : ∀ w ∈ imgTil ⊥ V hV U, actTil ⊥ V hV g w ∈ imgTil ⊥ V hV U := by
      intro w hw
      rw [hgact]
      exact hstab h hh w hw
    have hgnorm : (g : G) ∈ normalizer (U : Set G) :=
      mem_normalizer_of_forall_actTil_mem_imgTil hV hUV g.2 hmap
    rw [MonoidHom.mem_range]
    refine ⟨⟨(g : G), Subgroup.mem_inf.2 ⟨hgM, hgnorm⟩⟩, ?_⟩
    have hx : (Subgroup.inclusion hNst
        (⟨(g : G), Subgroup.mem_inf.2 ⟨hgM, hgnorm⟩⟩ : ↥N) : stabTil ⊥ V) = g :=
      Subtype.ext rfl
    show actTil ⊥ V hV (Subgroup.inclusion hNst
      (⟨(g : G), Subgroup.mem_inf.2 ⟨hgM, hgnorm⟩⟩ : ↥N)) = h
    rw [hx]
    exact hgact
  obtain ⟨Q, hQ3, hQc, -⟩ := s15_Three_lift_sylow ψ hER hE3 hEnc
  refine ⟨Q.map N.subtype, ?_, hQ3.map N.subtype, ?_⟩
  · rintro - ⟨c, -, rfl⟩
    exact c.2
  · exact not_isCyclic_map N.subtype (Subgroup.subtype_injective N) hQc

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
