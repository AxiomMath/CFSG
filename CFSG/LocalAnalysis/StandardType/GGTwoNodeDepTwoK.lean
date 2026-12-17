module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeDepFrame
public import CFSG.LocalAnalysis.StandardType.GGTwoNodeDepK
public import CFSG.LocalAnalysis.StandardType.GGTwoNodeDepOdd
public import CFSG.LocalAnalysis.StandardType.GGResTwoNodeDefs
public import CFSG.LocalAnalysis.StandardType.GGResLeviLE3Defs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Logic.Relation

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private theorem l05nTT_root_prod {p : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {x : V} (hx : x ≠ 0)
    {f g : Module.Dual (ZMod p) V} (hf : f x = 2) (hg : g x = 2) (hfg : f ≠ g)
    (ra rb : V ≃ₗ[ZMod p] V) (hra : ∀ w, ra w = w - f w • x) (hrb : ∀ w, rb w = w - g w • x) :
    Module.finrank (ZMod p) (ggLinMove (ra * rb)) = 1 ∧
      ∀ w, (ra * rb) ((ra * rb) w - w) = (ra * rb) w - w := by
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  obtain ⟨w0, hw0⟩ : ∃ w, (f - g) w ≠ 0 := by
    by_contra h
    exact hsub_ne (LinearMap.ext fun w => not_not.mp (not_exists.mp h w))
  have hform : ∀ w, (ra * rb) w = w - (f - g) w • x := by
    intro w
    rw [mul_apply_eq_comp, hrb w, hra]
    simp only [map_sub, map_smul, hf, LinearMap.sub_apply, smul_eq_mul]
    module
  have hker : (f - g) x = 0 := by rw [LinearMap.sub_apply, hf, hg, sub_self]
  have hmove : ∀ w, (ra * rb) w - w = -((f - g) w) • x := by
    intro w
    rw [hform w]
    module
  have hrange : ggLinMove (ra * rb) = Submodule.span (ZMod p) {x} := by
    apply le_antisymm
    · intro v hv
      rw [ggLinMove, LinearMap.mem_range] at hv
      obtain ⟨w, hw⟩ := hv
      rw [← hw]
      change (ra * rb) w - w ∈ Submodule.span (ZMod p) {x}
      rw [hmove w]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      have hmem : (ra * rb) w0 - w0 ∈ ggLinMove (ra * rb) := by
        rw [ggLinMove, LinearMap.mem_range]
        exact ⟨w0, rfl⟩
      have hxw : x = (-((f - g) w0))⁻¹ • ((ra * rb) w0 - w0) := by
        rw [hmove w0, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hw0), one_smul]
      rw [hxw, smul_smul]
      exact Submodule.smul_mem _ _ hmem
  refine ⟨?_, ?_⟩
  · rw [hrange]
    exact finrank_span_singleton hx
  · intro w
    rw [hmove w, hform]
    have hzero : (f - g) (-((f - g) w) • x) = 0 := by
      rw [map_smul, hker, smul_zero]
    rw [hzero, zero_smul, sub_zero]

theorem ggTT_not_fixed (hFixK : GGTBFixNbrInput) {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs)
    (hfix : ∀ ψ ∈ ggAutomizer K Bs, ψ ⟨x, hx⟩ = ⟨x, hx⟩) : False := by
  classical
  let bb : ↥Bs := ⟨x, hx⟩
  have hfixK' : ∀ ψ ∈ ggAutomizer K Bs, ψ bb = bb := hfix
  have hbb1 : (bb : G) = 1 :=
    hFixK.1 G p B Bs x L D J hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 y K hH.2.2.2.2.1
      hH.2.2.2.2.2.1 hH.2.2.2.2.2.2 bb (Subgroup.mem_zpowers x) hfixK'
  have hx1 : x = 1 := by simpa [bb] using hbb1
  exact l6aF_x_ne_one hH hx1

private theorem l05nTKS_core
    (hFixK : GGTBFixNbrInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)))
    {ΛK : Type} [Fintype ΛK] [DecidableEq ΛK] (S : ΛK → Prop) {MK : CoxeterMatrix ΛK}
    (hWMK : GGIsWeylMatrix MK) {VK : Type} [AddCommGroup VK] [Module (ZMod p) VK]
    {ιK : Additive ↥Bs ≃+ VK} {φK : ΛK → MulAut ↥Bs} {hKc : ΛK → VK}
    {αK : ΛK → Module.Dual (ZMod p) VK}
    (hlinK : ∀ i w, ggLin (p := p) ιK (φK i) w = w - αK i w • hKc i)
    (hpairK : ∀ i, αK i (hKc i) = 2)
    (hfK : ∃ f : MK.Group ≃* ↥(ggAutomizer K Bs), ∀ i, (f (MK.simple i) : MulAut ↥Bs) = φK i)
    (hclosK : ggAutomizer K Bs = Subgroup.closure (Set.range φK))
    (hJne : ∃ j, ¬ S j) (hJφ : ∀ j, ¬ S j → φK j ∈ ggAutomizer J Bs) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer K Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  have hJL : J ≤ L := (hH.1.2.2.1.2.2.2.2.2.1.1).trans inf_le_left
  obtain ⟨fK, hfKp⟩ := hfK
  let eK : VK ≃ₗ[ZMod p] V := LinearEquiv.ofBijective
      ((ιK.symm.trans ι).toAddMonoidHom.toZModLinearMap p) (ιK.symm.trans ι).bijective
  have he : ∀ w : VK, eK w = ι (ιK.symm w) := by
    intro w
    change (ιK.symm.trans ι) w = ι (ιK.symm w)
    rfl
  have hes : ∀ w : V, eK.symm w = ιK (ι.symm w) := by
    intro w
    apply eK.injective
    rw [LinearEquiv.apply_symm_apply, he]
    simp
  let haF : ΛK → V := fun b => eK (hKc b)
  let αaF : ΛK → Module.Dual (ZMod p) V := fun b =>
    (αK b).comp (eK.symm : V ≃ₗ[ZMod p] VK).toLinearMap
  have hformF : ∀ b w, ggLin (p := p) ι (φK b) w = w - αaF b w • haF b := by
    intro b w
    have h1 : ggLin (p := p) ι (φK b) w = eK (ggLin (p := p) ιK (φK b) (eK.symm w)) := by
      rw [he, hes, ggLin_apply, ggLin_apply]
      congr 1
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rw [h1, hlinK b (eK.symm w), map_sub, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  have hhaF : ∀ b, αaF b (haF b) = 2 := by
    intro b
    show (αK b).comp (eK.symm : V ≃ₗ[ZMod p] VK).toLinearMap (eK (hKc b)) = 2
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hpairK b
  have htmF : ∀ b, φK b ∈ ggAutomizer K Bs := by
    intro b
    rw [hclosK]
    exact Subgroup.subset_closure ⟨b, rfl⟩
  have hval : ∀ b : ΛK, αaF b (ι (Additive.ofMul ⟨x, hx⟩)) =
      αK b (ιK (Additive.ofMul ⟨x, hx⟩)) := by
    intro b
    show (αK b).comp (eK.symm : V ≃ₗ[ZMod p] VK).toLinearMap
        (ι (Additive.ofMul ⟨x, hx⟩)) = _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hes]
    congr 1
    rw [AddEquiv.symm_apply_apply]
  have hx0 : ∀ i : Λ, α i (ι (Additive.ofMul ⟨x, hx⟩)) = 0 := by
    intro i
    have := F.x_ker (e.symm i)
    simpa using this
  have hALfix : ∀ ψ ∈ ggAutomizer L Bs, ψ ⟨x, hx⟩ = ⟨x, hx⟩ := by
    rw [hAL]
    refine ggFixed_of_mem_closure φ ⟨x, hx⟩ ?_
    intro i
    refine (ggLin_fix_iff (p := p) ι (φ i) ⟨x, hx⟩).mpr ?_
    rw [hφ i, hx0 i, zero_smul, sub_zero]
  have hAJle : ggAutomizer J Bs ≤ ggAutomizer L Bs := ggAutomizer_mono Bs hJL
  have hfixJ : ∀ ψ ∈ ggAutomizer J Bs, ψ ⟨x, hx⟩ = ⟨x, hx⟩ :=
    fun ψ hψ => hALfix ψ (hAJle hψ)
  have hJmove_zero : ∀ j : ΛK, ¬ S j → αaF j (ι (Additive.ofMul ⟨x, hx⟩)) = 0 := by
    intro j hj
    have hfixj : φK j ⟨x, hx⟩ = ⟨x, hx⟩ := hfixJ (φK j) (hJφ j hj)
    have hlin : ggLin (p := p) ιK (φK j) (ιK (Additive.ofMul ⟨x, hx⟩)) =
        ιK (Additive.ofMul ⟨x, hx⟩) :=
      (ggLin_fix_iff (p := p) ιK (φK j) ⟨x, hx⟩).mp hfixj
    rw [hlinK j] at hlin
    have hsm : αK j (ιK (Additive.ofMul ⟨x, hx⟩)) • hKc j = 0 := sub_eq_self.mp hlin
    have hKc_ne : hKc j ≠ 0 := by
      intro h0
      have h2 := hpairK j
      rw [h0, map_zero] at h2
      exact (two_ne_zero_of_ne_two hp2) h2.symm
    have h0 : αK j (ιK (Additive.ofMul ⟨x, hx⟩)) = 0 :=
      (smul_eq_zero.mp hsm).resolve_right hKc_ne
    rw [hval j, h0]
  have hsome_move : ∃ b : ΛK, αaF b (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 := by
    by_contra h
    push Not at h
    have hχ : ∀ i : ΛK, φK i ⟨x, hx⟩ = ⟨x, hx⟩ := by
      intro i
      by_cases hi : S i
      · refine (ggLin_fix_iff (p := p) ιK (φK i) ⟨x, hx⟩).mpr ?_
        have h0 : αK i (ιK (Additive.ofMul ⟨x, hx⟩)) = 0 := by
          rw [← hval i]; exact h i
        rw [hlinK i, h0, zero_smul, sub_zero]
      · exact hfixJ (φK i) (hJφ i hi)
    have hfixK' : ∀ ψ ∈ ggAutomizer K Bs, ψ ⟨x, hx⟩ = ⟨x, hx⟩ := by
      rw [hclosK]
      exact ggFixed_of_mem_closure φK ⟨x, hx⟩ hχ
    exact ggTT_not_fixed hFixK hH hx hfixK'
  let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
  have hr : ∀ i v, r i v = v - α (e i) v • h (e i) := fun i v => hφ (e i) v
  have key : ∀ b : ΛK, S b → αaF b (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 →
      (∀ y : ΛK, S y → αaF y (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 →
        ∀ c, αaF y (h (e c)) = 0) →
      (∀ c, αaF b (h (e c)) = 0) → False := by
    intro b hSb hbmov hnone_b hbnj
    have hntA_b := l05nTK_nt hH hx e hφ hAL (htmF b)
    obtain ⟨⟨f, hfx, hra_form⟩, hcomm_c⟩ :=
      l05nRK_root_form (p := p) hp2 F r hr (ggLin (p := p) ι (φK b)) (haF b) (αaF b)
        (hformF b) (hhaF b) hbmov hntA_b hbnj
    have hM2 : ∀ j : ΛK, ¬ S j → MK.M b j = 2 := by
      intro j hj
      have hle_cz : Subgroup.closure (Set.range r) ≤
          Subgroup.centralizer ({ggLin (p := p) ι (φK b)} : Set (V ≃ₗ[ZMod p] V)) := by
        rw [Subgroup.closure_le]
        rintro g ⟨c, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm_c c)
      have hmapAL : (ggAutomizer L Bs).map (ggLin (p := p) ι) =
          Subgroup.closure (Set.range r) := by
        rw [hAL, MonoidHom.map_closure]
        congr 1
        ext y
        constructor
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨e.symm i, by simp [r]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨φ (e i), ⟨e i, rfl⟩, rfl⟩
      have hφjJ : φK j ∈ ggAutomizer J Bs := hJφ j hj
      have hφjL : φK j ∈ ggAutomizer L Bs := (ggAutomizer_mono Bs hJL) hφjJ
      have hlinj : ggLin (p := p) ι (φK j) ∈ Subgroup.closure (Set.range r) := by
        rw [← hmapAL]
        exact Subgroup.mem_map.mpr ⟨φK j, hφjL, rfl⟩
      have hcomm_j : ggLin (p := p) ι (φK j) * ggLin (p := p) ι (φK b) =
          ggLin (p := p) ι (φK b) * ggLin (p := p) ι (φK j) :=
        Subgroup.mem_centralizer_singleton_iff.mp (hle_cz hlinj)
      have hcomm_tj : φK j * φK b = φK b * φK j := by
        have hcomm_j' : ggLin (p := p) ι (φK j * φK b) =
            ggLin (p := p) ι (φK b * φK j) := by
          rw [map_mul, map_mul]
          exact hcomm_j
        exact ggLin_injective (p := p) ι hcomm_j'
      have hjne_b : b ≠ j := fun hh => hj (hh ▸ hSb)
      exact l05nRK3_label_two hfKp hjne_b hcomm_tj.symm
    obtain ⟨b', hSb', hb'ne, hMbb'⟩ := l05nRKS_adj hWMK S hJne hM2
    have hnoncomm : φK b * φK b' ≠ φK b' * φK b := fun hcomm =>
      hMbb' (l05nRK3_label_two hfKp hb'ne.symm hcomm)
    by_cases hb'mov : αaF b' (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0
    · have hntA_b' := l05nTK_nt hH hx e hφ hAL (htmF b')
      obtain ⟨⟨g, hgx, hrb_form⟩, -⟩ :=
        l05nRK_root_form (p := p) hp2 F r hr (ggLin (p := p) ι (φK b')) (haF b') (αaF b')
          (hformF b') (hhaF b') hb'mov hntA_b' (hnone_b b' hSb' hb'mov)
      by_cases hfg : f = g
      · have hra_eq : ggLin (p := p) ι (φK b) = ggLin (p := p) ι (φK b') := by
          ext w
          rw [hra_form, hrb_form, hfg]
        have ht_eq : φK b = φK b' := ggLin_injective (p := p) ι hra_eq
        exact hnoncomm (by rw [ht_eq])
      · have htrans := l05nTT_root_prod (p := p) (x := ι (Additive.ofMul ⟨x, hx⟩)) F.x_ne
          hfx hgx hfg (ggLin (p := p) ι (φK b)) (ggLin (p := p) ι (φK b'))
          hra_form hrb_form
        have hmem : φK b * φK b' ∈ ggAutomizer L Bs ⊔ ggAutomizer K Bs :=
          Subgroup.mem_sup_right (Subgroup.mul_mem _ (htmF b) (htmF b'))
        have htrans' : Module.finrank (ZMod p)
            (ggLinMove (ggLin (p := p) ι (φK b * φK b'))) = 1 ∧
            ∀ w, ggLin (p := p) ι (φK b * φK b')
              (ggLin (p := p) ι (φK b * φK b') w - w) =
              ggLin (p := p) ι (φK b * φK b') w - w := by
          rw [map_mul]
          exact htrans
        exact ggTT_nt_sup hH ι hmem htrans'
    · push Not at hb'mov
      have hu_x : ggLin (p := p) ι (φK b') (ι (Additive.ofMul ⟨x, hx⟩)) =
          ι (Additive.ofMul ⟨x, hx⟩) := by
        rw [hformF b' (ι (Additive.ofMul ⟨x, hx⟩)), hb'mov, zero_smul, sub_zero]
      let u : V ≃ₗ[ZMod p] V := ggLin (p := p) ι (φK b')
      have hu_x' : u (ι (Additive.ofMul ⟨x, hx⟩)) = ι (Additive.ofMul ⟨x, hx⟩) := hu_x
      let g : Module.Dual (ZMod p) V := f.comp (u.symm : V ≃ₗ[ZMod p] V).toLinearMap
      have hgx : g (ι (Additive.ofMul ⟨x, hx⟩)) = 2 := by
        have hus : u.symm (ι (Additive.ofMul ⟨x, hx⟩)) = ι (Additive.ofMul ⟨x, hx⟩) := by
          apply u.injective
          rw [LinearEquiv.apply_symm_apply, hu_x']
        show f (u.symm (ι (Additive.ofMul ⟨x, hx⟩))) = 2
        rw [hus, hfx]
      have hconj_form : ∀ w, (u * ggLin (p := p) ι (φK b) * u.symm) w =
          w - g w • ι (Additive.ofMul ⟨x, hx⟩) := by
        intro w
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hra_form (u.symm w), map_sub, map_smul,
          LinearEquiv.apply_symm_apply, hu_x']
        rfl
      by_cases hfg : f = g
      · have hconj_eq : u * ggLin (p := p) ι (φK b) * u.symm =
            ggLin (p := p) ι (φK b) := by
          ext w
          rw [hconj_form w, hra_form w, hfg]
        have hcomm' : u * ggLin (p := p) ι (φK b) =
            ggLin (p := p) ι (φK b) * u := by
          ext w
          have h := congrArg (fun z : V ≃ₗ[ZMod p] V => z (u w)) hconj_eq
          simp only [mul_apply_eq_comp, LinearEquiv.symm_apply_apply] at h
          rw [mul_apply_eq_comp, mul_apply_eq_comp]
          exact h
        apply hnoncomm
        have hlin : ggLin (p := p) ι (φK b' * φK b) =
            ggLin (p := p) ι (φK b * φK b') := by
          rw [map_mul, map_mul]
          exact hcomm'
        have ht : φK b' * φK b = φK b * φK b' := ggLin_injective (p := p) ι hlin
        exact ht.symm
      · have htrans := l05nTT_root_prod (p := p) (x := ι (Additive.ofMul ⟨x, hx⟩)) F.x_ne
          hfx hgx hfg (ggLin (p := p) ι (φK b))
          (u * ggLin (p := p) ι (φK b) * u.symm) hra_form hconj_form
        have hmem : φK b * (φK b' * φK b * (φK b')⁻¹) ∈
            ggAutomizer L Bs ⊔ ggAutomizer K Bs := by
          refine Subgroup.mem_sup_right ?_
          exact Subgroup.mul_mem _ (htmF b)
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ (htmF b') (htmF b))
              (Subgroup.inv_mem _ (htmF b')))
        have heq : ggLin (p := p) ι (φK b * (φK b' * φK b * (φK b')⁻¹)) =
            ggLin (p := p) ι (φK b) * (u * ggLin (p := p) ι (φK b) * u.symm) := by
          simp only [map_mul, map_inv]
          rfl
        have htrans' : Module.finrank (ZMod p)
            (ggLinMove (ggLin (p := p) ι (φK b * (φK b' * φK b * (φK b')⁻¹)))) = 1 ∧
            ∀ w, ggLin (p := p) ι (φK b * (φK b' * φK b * (φK b')⁻¹))
              (ggLin (p := p) ι (φK b * (φK b' * φK b * (φK b')⁻¹)) w - w) =
              ggLin (p := p) ι (φK b * (φK b' * φK b * (φK b')⁻¹)) w - w := by
          rw [heq]
          exact htrans
        exact ggTT_nt_sup hH ι hmem htrans'
  have hgood : ∃ b : ΛK, αaF b (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧
      (∃ c, αaF b (h (e c)) ≠ 0) := by
    obtain ⟨b, hbmov⟩ := hsome_move
    have hSb : S b := by
      by_contra hbS
      exact hbmov (hJmove_zero b hbS)
    by_contra hbad
    have hnone : ∀ y : ΛK, S y → αaF y (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 →
        ∀ c, αaF y (h (e c)) = 0 := by
      intro y hy hymov c
      by_contra hc
      exact hbad ⟨y, hymov, ⟨c, hc⟩⟩
    exact key b hSb hbmov hnone (hnone b hSb hbmov)
  obtain ⟨b, hbmov, hbjoin⟩ := hgood
  exact ⟨φK b, haF b, αaF b, htmF b, hformF b, hhaF b, hbmov, hbjoin⟩

private theorem l05nTK2_core
    (hFixK : GGTBFixNbrInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)))
    (hK : GGResTwoNodeSideDatum p Bs K J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer K Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨ΛK, iKf, iKd, b₁, b₂, MK, CK, MJ, VK, iKac, iKm, ιK, φK, hKc, αK,
    hb, hWMK, hCK, hWMJ, hMJ, hlinK, hreflK, hpairK, hKf, hclosK, hKfJ, hclosJ, hconjK⟩ := hK
  exact l05nTKS_core hFixK hp2 hH hx e hφ hAL F (fun j => j = b₁ ∨ j = b₂) hWMK hlinK
    (fun i => by have h1 := hpairK i i; rw [hCK.1 i] at h1; simpa using h1) hKf hclosK
    (by
      obtain ⟨j₀⟩ := ZS.weylMatrix_nonempty hWMJ
      exact ⟨j₀.1, by push Not; exact j₀.2⟩)
    (fun j hj => by
      rw [hclosJ]
      refine Subgroup.subset_closure ⟨⟨j, ?_⟩, rfl⟩
      push Not at hj
      exact hj)

private theorem l05nTK3_core
    (hFixK : GGTBFixNbrInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)))
    (hK : GGResLeviSideDatumLE3 p Bs K J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer K Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨ΛK, iKf, iKd, SK, MK, CK, MJ, VK, iKac, iKm, ιK, φK, hKc, αK,
    hS2, hS3, hWMK, hCK, hWMJ, hMJ, hlinK, hreflK, hpairK, hKf, hclosK, hKfJ, hclosJ,
    hconjK⟩ := hK
  exact l05nTKS_core hFixK hp2 hH hx e hφ hAL F (fun j => j ∈ SK) hWMK hlinK
    (fun i => by have h1 := hpairK i i; rw [hCK.1 i] at h1; simpa using h1) hKf hclosK
    (by
      obtain ⟨j₀⟩ := ZS.weylMatrix_nonempty hWMJ
      exact ⟨j₀.1, j₀.2⟩)
    (fun j hj => by
      rw [hclosJ]
      refine Subgroup.subset_closure ⟨⟨j, ?_⟩, rfl⟩
      simpa using hj)

theorem ggTwoNodeTwo_kside (hFixK : GGTBFixNbrInput) (hOrb : GGResCentBoundInput) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {N : ℕ} (hN : 11 ≤ N) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)))
    (hK : GGResTwoNodeSideDatum p Bs K J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer K Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) ∧
      (∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪
          {ggLin (p := p) ι t}),
        ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w)) ∧
      Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
          ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
        p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  obtain ⟨t, ha, αa, htm, hform, hha, hxne, hjoin⟩ :=
    l05nTK2_core hFixK hp2 hH hx e hφ hAL F hK
  exact ⟨t, ha, αa, htm, hform, hha, hxne, hjoin,
    l05nTK_nt hH hx e hφ hAL htm,
    l05nOB2_card hOrb hp2 hH hx hN e hφ hAL F htm hform⟩

theorem ggTwoNodeLE3_kside (hFixK : GGTBFixNbrInput) (hOrb : GGResCentBoundInput) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) {N : ℕ} (hN : 11 ≤ N) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨x, hx⟩)))
    (hK : GGResLeviSideDatumLE3 p Bs K J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer K Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨x, hx⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) ∧
      (∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪
          {ggLin (p := p) ι t}),
        ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w)) ∧
      Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
          ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
        p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  obtain ⟨t, ha, αa, htm, hform, hha, hxne, hjoin⟩ :=
    l05nTK3_core hFixK hp2 hH hx e hφ hAL F hK
  exact ⟨t, ha, αa, htm, hform, hha, hxne, hjoin,
    l05nTK_nt hH hx e hφ hAL htm,
    l05nOB2_card hOrb hp2 hH hx hN e hφ hAL F htm hform⟩

theorem ggTwoNodeAtL_false (hKG : GGReflClassLargeInput') (hOrb : GGResCentBoundInput)
    (hFix : GGTBFixInput) (hFixK : GGTBFixNbrInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hx : x ∈ Bs) (hxL : x ∉ L) {N : ℕ}
    (hN : 11 ≤ N) (hpN : p ∣ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ML : CoxeterMatrix Λ}
    {CL : Matrix Λ Λ ℤ} (e : Fin (N - 1) ≃ Λ) (hML : ML = (CoxeterMatrix.A (N - 1)).reindex e)
    (hCL : GGIntCartan ML CL) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CL i j : ZMod p))
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range φ))
    (hK : GGResSideDatum p Bs K J ∨ GGResTwoNodeSideDatum p Bs K J ∨
      GGResLeviSideDatumLE3 p Bs K J) : False := by
  have hN5 : 5 ≤ N := by omega
  have : Fintype ↥Bs := Fintype.ofFinite ↥Bs
  have : Finite V := Finite.of_equiv (Additive ↥Bs) ι.toEquiv
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hdep : ¬ LinearIndependent (ZMod p) h :=
    ggXDatumA_dep hFix hp2 hH hx hxL hN5 hpN e hML hCL hφ hpair hAL
  let F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i))
      (ι (Additive.ofMul ⟨x, hx⟩)) :=
    ggXDatumA_frame hFix hp2 hH hx hN5 hpN e hML hCL hφ hpair hAL hdep
  obtain ⟨t, ha, αa, htK, htlin, hαaha, hαax, hjoin, hnt, hcard⟩ :=
    hK.elim
      (fun hK => ggTwoNodeOdd_kside hFixK hOrb hp2 hH hx hN e hφ hAL F hK)
      (fun hK => hK.elim
        (fun hK => ggTwoNodeTwo_kside hFixK hOrb hp2 hH hx hN e hφ hAL F hK)
        (fun hK => ggTwoNodeLE3_kside hFixK hOrb hp2 hH hx hN e hφ hAL F hK))
  let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
  let ra : V ≃ₗ[ZMod p] V := ggLin (p := p) ι t
  have hr : ∀ i v, r i v = v - α (e i) v • h (e i) := by
    intro i v
    exact hφ (e i) v
  have hra : ∀ v, ra v = v - αa v • ha := by
    intro v
    exact htlin v
  have hnt' : ∀ g ∈ Subgroup.closure (Set.range r ∪ {ra}),
      ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w) := by
    simpa only [r, ra] using hnt
  have hcard' : Nat.card ↥(Subgroup.closure (Set.range r ∪ {ra})) ≤
      p ^ N * (6 * (p - 1) * Nat.factorial N) := by
    simpa only [r, ra] using hcard
  by_cases hHa : ha ∈ Submodule.span (ZMod p) (Set.range (fun i : Fin (N - 1) => h (e i)))
  · exact ggDepAOdd_caseII_false hKG hp2 hN F r hr ra ha αa hra hαaha hαax hnt' hcard' hHa
  · refine ggDepAOdd_caseI_false hKG hp2 hN F r hr ra ha αa hra hαaha ?_ hαax hnt' hcard' hHa
    obtain ⟨c, hc⟩ := hjoin
    exact ⟨c, hc⟩

end CFSG.StandardType
