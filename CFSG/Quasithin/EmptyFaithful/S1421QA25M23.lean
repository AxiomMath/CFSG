module

public import CFSG.Quasithin.EmptyFaithful.S1421QA25Lat
public import CFSG.Quasithin.EmptyFaithful.S1421QA25Defs

public section

namespace CFSG.Quasithin

open CFSG.QuasithinUnique CFSG.Quasithin.A312M23 CFSG.Quasithin.H.MathieuLat

namespace QA25

theorem m23L34Diagram_holds :
    M23L34Diagram := by
  intro M _ _ hM A S hA hS hSN
  rw [← stableMax_iff]
  obtain ⟨e0⟩ := hM
  let e : M ≃* Gm := e0
  have htop : (⊤ : Subgroup M).map e.toMonoidHom = ⊤ :=
    Subgroup.map_top_of_surjective _ e.surjective
  have hS1 : IsSylowTwoOf (S.map e.toMonoidHom) ⊤ := by
    have := isSylowTwoOf_map_equiv e hS
    rwa [htop] at this
  obtain ⟨g, hg⟩ := H13.L32A.C.SkPf.exists_map_conj_eq hS1 m23_S_sylow
  let f : M ≃* Gm := e.trans (MulAut.conj g)
  have hSf : S.map f.toMonoidHom = m23Ctx.S := by
    rw [← hg, Subgroup.map_map]
    rfl
  have hAf : IsPSL 3 2 2 ↥(A.map f.toMonoidHom) :=
    CFSG.SectionRank.statedClassicalModel_of_mulEquiv
      (A.equivMapOfInjective f.toMonoidHom f.injective).symm hA
  have hSNf : m23Ctx.S ≤ Subgroup.normalizer ((A.map f.toMonoidHom : Subgroup Gm) : Set Gm) := by
    rw [← hSf]
    rintro _ ⟨s, hs, rfl⟩
    exact (mem_normalizer_map_equiv f A s).mpr (hSN hs)
  have h1 := (stableMax_lattice hAf hSNf).map f.symm
  rw [← hSf, LocalAnalysis.GLTheoremB.MovingAround.Inputs141c.map_map_symm, LocalAnalysis.GLTheoremB.MovingAround.Inputs141c.map_map_symm] at h1
  exact h1

end QA25

end CFSG.Quasithin
