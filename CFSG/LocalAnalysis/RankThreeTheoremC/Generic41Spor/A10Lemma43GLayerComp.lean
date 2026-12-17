module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.A10Lemma43GDefs
import CFSG.HardMathSupport.Solomon.Coordinator.I18_3Bridge
public import CFSG.Foundations.Basic
public import CFSG.Open.GLADefs
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import CFSG.Shared.Foundations.Basic_5
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup

variable {G : Type} [Group G] [Finite G]

private theorem a10t1_comp_pPrimeCore {H : Type} [Group H] [Finite H] (f : H →* alternatingGroup (Fin 5))
    (hf : Function.Surjective f) (hc : ¬ 5 ∣ Nat.card f.ker) :
    CFSG.pPrimeCore 5 H = f.ker := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  apply le_antisymm
  · have hCn : (CFSG.pPrimeCore 5 H).Normal := CFSG.pPrimeCore_normal
    have hCc : ¬ 5 ∣ Nat.card (CFSG.pPrimeCore 5 H) :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).1 CFSG.pPrimeCore_coprime_card
    have hmn : ((CFSG.pPrimeCore 5 H).map f).Normal := hCn.map f hf
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((CFSG.pPrimeCore 5 H).map f) with h | h
    · rwa [Subgroup.map_eq_bot_iff] at h
    · exfalso
      have hd : Nat.card ((CFSG.pPrimeCore 5 H).map f) ∣ Nat.card (CFSG.pPrimeCore 5 H) :=
        Subgroup.card_map_dvd _ f
      rw [h, Subgroup.card_top, card_alternatingGroup_fin_five] at hd
      exact hCc (dvd_trans (by norm_num) hd)
  · exact le_sSup ⟨f.normal_ker, (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hc⟩

omit [Finite G] in
private theorem a10t1_comp_subnormal {W E₁ E₂ : Subgroup G} (hE₁ : E₁ ≤ W) (hE₂ : E₂ ≤ W)
    (hW : ∀ w ∈ W, ∀ e ∈ E₁ ⊔ E₂, w * e * w⁻¹ ∈ E₁ ⊔ E₂)
    (h₂ : ∀ e ∈ E₂, ∀ a ∈ E₁, e * a * e⁻¹ ∈ E₁) :
    (E₁.subgroupOf W).IsSubnormal := by
  have hsup : E₁ ⊔ E₂ ≤ W := sup_le hE₁ hE₂
  have hKn : ((E₁ ⊔ E₂).subgroupOf W).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hsup).2 (le_normalizer_of_conj hW)
  have hle : E₁.subgroupOf W ≤ (E₁ ⊔ E₂).subgroupOf W := fun x hx =>
    Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.1 hx))
  refine Subgroup.IsSubnormal.step _ _ hle hKn.isSubnormal ?_
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hle, ← Subgroup.subgroupOf_normalizer_eq hE₁]
  intro k hk
  have hle2 : E₁ ⊔ E₂ ≤ Subgroup.normalizer (E₁ : Set G) :=
    sup_le Subgroup.le_normalizer (le_normalizer_of_conj (T := E₂) h₂)
  exact hle2 (Subgroup.mem_subgroupOf.1 hk)

omit [Finite G] in
private theorem a10t1_comp_ker_card {E O : Subgroup G} (f : ↥E →* alternatingGroup (Fin 5))
    (hker : f.ker = O.subgroupOf E) (hOc : ¬ 5 ∣ Nat.card O) : ¬ 5 ∣ Nat.card f.ker := by
  rw [hker]
  intro h
  apply hOc
  refine dvd_trans h ?_
  let φ : ↥(O.subgroupOf E) →* ↥O :=
    { toFun := fun x => ⟨(x.1 : G), x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Subgroup.card_dvd_of_injective φ (fun x y hxy => by
    have h' : ((φ x : ↥O) : G) = ((φ y : ↥O) : G) := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h'))

private theorem a10t1_comp_residual {W E : Subgroup G} (hEW : E ≤ W)
    (hgen : Subgroup.closure {g : G | g ∈ E ∧ ∃ k : ℕ, g ^ 5 ^ k = 1} = E) :
    CFSG.ComponentClassification.CatalogueBPrimeJoin.primeResidual 5 ↥(E.subgroupOf W) = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hE : E ≤ (CFSG.ComponentClassification.CatalogueBPrimeJoin.primeResidual 5 ↥E).map E.subtype := by
    refine hgen.symm.le.trans ((Subgroup.closure_le _).2 ?_)
    rintro g ⟨hgE, k, hk⟩
    refine ⟨⟨g, hgE⟩, ?_, rfl⟩
    have hord : orderOf (⟨g, hgE⟩ : ↥E) ∣ 5 ^ k :=
      orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using hk))
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hord
    have hP : IsPGroup 5 (Subgroup.zpowers (⟨g, hgE⟩ : ↥E)) :=
      IsPGroup.iff_card.mpr ⟨j, (Nat.card_zpowers _).trans hj⟩
    exact CFSG.ComponentClassification.CatalogueBPrimeJoin.pSubgroup_le_residual 5 _ hP
      (Subgroup.mem_zpowers _)
  have hEtop : CFSG.ComponentClassification.CatalogueBPrimeJoin.primeResidual 5 ↥E = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := hE x.2
    have : y = x := Subtype.ext hyx
    rwa [this] at hy
  let e : ↥(E.subgroupOf W) ≃* ↥E := Subgroup.subgroupOfEquivOfLe hEW
  have hmap := CFSG.ComponentClassification.CatalogueBPrimeJoin.primeResidual_map_equiv 5 e
  rw [hEtop] at hmap
  have h2 := Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective
    (CFSG.ComponentClassification.CatalogueBPrimeJoin.primeResidual 5 ↥(E.subgroupOf W))
  rw [hmap, Subgroup.comap_top] at h2
  exact h2.symm

private theorem a10t1_comp_one {W O E : Subgroup G} (hEW : E ≤ W)
    (hsub : (E.subgroupOf W).IsSubnormal) (hOc : ¬ 5 ∣ Nat.card O)
    (hgen : Subgroup.closure {g : G | g ∈ E ∧ ∃ k : ℕ, g ^ 5 ^ k = 1} = E)
    (hA : ∃ f : ↥E →* alternatingGroup (Fin 5), Function.Surjective f ∧ f.ker = O.subgroupOf E) :
    GLAPComponent 5 W E ∧
      Nonempty (↥E ⧸ primeComplementCore (G := ↥E) 5 ≃* alternatingGroup (Fin 5)) := by
  obtain ⟨f, hf, hker⟩ := hA
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcore : CFSG.pPrimeCore 5 ↥E = f.ker :=
    a10t1_comp_pPrimeCore f hf (a10t1_comp_ker_card f hker hOc)
  have hiso : ↥E ⧸ CFSG.pPrimeCore 5 ↥E ≃* alternatingGroup (Fin 5) :=
    (QuotientGroup.quotientMulEquivOfEq hcore).trans (QuotientGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨?_, ⟨hiso⟩⟩
  rw [CFSG.HardMathSupport.Solomon.Coordinator.i183_glaPComponent_iff_isPComponent (by norm_num)]
  refine ⟨hEW, ?_⟩
  rw [CFSG.ComponentClassification.CatalogueBPrimeJoin.pComponent_iff_subnormal_generated_quasisimple]
  refine ⟨hsub, a10t1_comp_residual hEW hgen, ?_⟩
  let e : ↥(E.subgroupOf W) ≃* ↥E := Subgroup.subgroupOfEquivOfLe hEW
  have hmap : (CFSG.pPrimeCore 5 ↥(E.subgroupOf W)).map e.toMonoidHom = CFSG.pPrimeCore 5 ↥E :=
    CFSG.pPrimeCore_map_iso 5 e
  exact GH74.QTGen4.DSGen4.isQuasisimple_of_mulEquiv_alt5 ((QuotientGroup.congr _ _ e hmap).trans hiso)

omit [Finite G] in
private theorem a10t1_comp_ne {O E₁ E₂ : Subgroup G}
    (hcomm : ∀ a ∈ E₁, ∀ b ∈ E₂, a * b * a⁻¹ * b⁻¹ ∈ O)
    (hA : ∃ f : ↥E₁ →* alternatingGroup (Fin 5), Function.Surjective f ∧ f.ker = O.subgroupOf E₁) :
    E₁ ≠ E₂ := by
  intro heq
  subst heq
  obtain ⟨f, hf, hker⟩ := hA
  obtain ⟨a, b, hab⟩ := RankThree.PartTwo.Sec15.Y4Core.alternatingGroup_five_nonabelian
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  apply hab
  have hxy : x * y * x⁻¹ * y⁻¹ ∈ f.ker := by
    rw [hker]
    exact hcomm x x.2 y y.2
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv] at hxy
  exact (commutatorElement_eq_one_iff_mul_comm.1 hxy)

theorem a10_E_comp {W O N D E₁ E₂ : Subgroup G} (h : A10EData W O N D E₁ E₂) :
    GLAPComponent 5 W E₁ ∧ GLAPComponent 5 W E₂ ∧ E₁ ≠ E₂ ∧
      Nonempty (↥E₁ ⧸ primeComplementCore (G := ↥E₁) 5 ≃* alternatingGroup (Fin 5)) ∧
      Nonempty (↥E₂ ⧸ primeComplementCore (G := ↥E₂) 5 ≃* alternatingGroup (Fin 5)) := by
  have hb := h.base
  have hs₁ : (E₁.subgroupOf W).IsSubnormal :=
    a10t1_comp_subnormal hb.E₁_le hb.E₂_le hb.E_norm hb.E₁_norm
  have hs₂ : (E₂.subgroupOf W).IsSubnormal :=
    a10t1_comp_subnormal hb.E₂_le hb.E₁_le
      (fun w hw e he => by
        rw [sup_comm] at he ⊢
        exact hb.E_norm w hw e he) hb.E₂_norm
  obtain ⟨c₁, i₁⟩ := a10t1_comp_one hb.E₁_le hs₁ hb.O_cop hb.E₁_gen hb.E₁_A5
  obtain ⟨c₂, i₂⟩ := a10t1_comp_one hb.E₂_le hs₂ hb.O_cop hb.E₂_gen hb.E₂_A5
  exact ⟨c₁, c₂, a10t1_comp_ne hb.comm hb.E₁_A5, i₁, i₂⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
