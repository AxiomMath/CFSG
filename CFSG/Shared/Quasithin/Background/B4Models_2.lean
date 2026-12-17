module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.DefsModule
public import CFSG.Quasithin.Background.B4Models
public import CFSG.Quasithin.Background.F918V2F
public import CFSG.ThirdParty.QiuzhenCFSG.BenderGlauberman.Lemma19

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped Pointwise

public theorem s1611e3_realizesVia_of_iso {W : Type} [CommGroup W] {D : FFModel}
    {H : Subgroup (MulAut W)} {U U' : Subgroup W} {π : D.Gam →* ↥H}
    (hU : StableUnder H U) (hU' : StableUnder H U')
    (j : ↥U ≃* ↥U') (hj : Z391.V2fEqv ↥H j)
    (h : D.RealizesVia H U ⊥ π) : D.RealizesVia H U' ⊥ π := by
  obtain ⟨hπs, -, hks, -, hZinv, hsec, hker, β, hβs, hβk, hβe⟩ := h
  refine ⟨hπs, bot_le, hks, fun h u hu => hU' h h.2 u hu, fun h z hz => ?_,
    hsec, hker, β.comp j.symm.toMonoidHom, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_bot] at hz ⊢
    rw [hz, map_one]
  · intro y
    obtain ⟨u, hu⟩ := hβs y
    exact ⟨j u, by simpa using hu⟩
  · intro u
    show β (j.symm u) = 1 ↔ _
    rw [hβk (j.symm u), Subgroup.mem_bot, Subgroup.mem_bot]
    constructor
    · intro h
      have h1 : j.symm u = 1 := Subtype.ext h
      have h2 : u = 1 := by rw [← j.apply_symm_apply u, h1, map_one]
      exact congrArg Subtype.val h2
    · intro h
      have h1 : u = 1 := Subtype.ext h
      have h2 : j.symm u = 1 := by rw [h1, map_one]
      exact congrArg Subtype.val h2
  · intro γ u m hu hm hβu
    simp only [MonoidHom.comp_apply]
    change β (j.symm ⟨((π γ : ↥H) : MulAut W) (u : W), hu⟩) = _
    have hjinv : j.symm ⟨((π γ : ↥H) : MulAut W) (u : W), hu⟩ =
        ⟨((π γ : ↥H) : MulAut W) (j.symm u : W),
          hU (π γ) (π γ).2 (j.symm u : W) (j.symm u).2⟩ := by
      apply Subtype.ext
      have h1 := hj (π γ) (j.symm u)
        ⟨((π γ : ↥H) : MulAut W) (j.symm u : W),
          hU (π γ) (π γ).2 (j.symm u : W) (j.symm u).2⟩ rfl
      have h2 : ((π γ : ↥H) : MulAut W) (u : W) =
          (j ⟨((π γ : ↥H) : MulAut W) (j.symm u : W),
            hU (π γ) (π γ).2 (j.symm u : W) (j.symm u).2⟩ : W) := by
        simpa only [Subgroup.smul_def, MulAut.smul_def, MulEquiv.apply_symm_apply] using h1
      have h3 : (⟨((π γ : ↥H) : MulAut W) (u : W), hu⟩ : ↥U') =
          j ⟨((π γ : ↥H) : MulAut W) (j.symm u : W),
            hU (π γ) (π γ).2 (j.symm u : W) (j.symm u).2⟩ := Subtype.ext h2
      rw [h3, MulEquiv.symm_apply_apply]
    rw [hjinv]
    exact hβe γ (j.symm u) m _ hm hβu

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
