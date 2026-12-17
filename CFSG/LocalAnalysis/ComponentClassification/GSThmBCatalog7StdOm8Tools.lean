module

public import CFSG.GH74.Orders.LieType
public import CFSG.LieType.CurtisTits.Conclusion
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedLayerSemidihedralTwoComponents
public import CFSG.LocalAnalysis.ComponentClassification.GSThmBCatalog7StdOm8Fac

public noncomputable section

namespace CFSG.ComponentClassification.GSThmB.Catalog7Std.Om8

open CFSG Subgroup
open scoped commutatorElement

theorem pPrimeCore_eq_center {L : Type*} [Group L] (hL : IsQuasisimple L)
    (hs : IsSimpleGroup (L ⧸ pPrimeCore 2 L)) (hna : ∃ a b : L ⧸ pPrimeCore 2 L, a * b ≠ b * a) :
    pPrimeCore 2 L = center L := by
  apply le_antisymm
  · rcases LocalCores.quasisimple_normal_subgroups hL
      (inferInstance : (pPrimeCore 2 L).Normal) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := hna
      apply hab
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have ha : (QuotientGroup.mk a : L ⧸ pPrimeCore 2 L) = 1 :=
        (QuotientGroup.eq_one_iff a).mpr (h ▸ mem_top a)
      have hb : (QuotientGroup.mk b : L ⧸ pPrimeCore 2 L) = 1 :=
        (QuotientGroup.eq_one_iff b).mpr (h ▸ mem_top b)
      rw [ha, hb]
    · exact h
  · intro z hz
    have hN : ((center L).map (QuotientGroup.mk' (pPrimeCore 2 L))).Normal :=
      (inferInstance : (center L).Normal).map _ (QuotientGroup.mk'_surjective _)
    rcases hN.eq_bot_or_eq_top with h | h
    · have hz' : QuotientGroup.mk' (pPrimeCore 2 L) z ∈
          (center L).map (QuotientGroup.mk' (pPrimeCore 2 L)) := ⟨z, hz, rfl⟩
      rw [h, mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hz'
      exact hz'
    · exfalso
      obtain ⟨a, b, hab⟩ := hna
      obtain ⟨x, hx, rfl⟩ : a ∈ (center L).map (QuotientGroup.mk' (pPrimeCore 2 L)) :=
        h ▸ mem_top a
      obtain ⟨y, -, rfl⟩ : b ∈ (center L).map (QuotientGroup.mk' (pPrimeCore 2 L)) :=
        h ▸ mem_top b
      apply hab
      rw [← map_mul, ← map_mul, mem_center_iff.mp hx y]

theorem lieModel_center_of_pPrimeCore {L : Type} [Group L] (hL : IsQuasisimple L) {p f : ℕ}
    (h : Blueprint.LieModel (L ⧸ pPrimeCore 2 L) .PSL 2 p f) :
    Blueprint.LieModel (L ⧸ center L) .PSL 2 p f := by
  obtain ⟨hs, hna⟩ := simple_of_lieModel_psl_two h
  exact Blueprint.LieModel.of_mulEquiv
    (QuotientGroup.quotientMulEquivOfEq (pPrimeCore_eq_center hL hs hna)) h

theorem eq_of_perfect {X : Type*} [Group X] (P : Subgroup X) (hP : ⁅P, P⁆ = P) (ψ : X →* X)
    (hc : ∀ x ∈ P, ∀ y ∈ P, Commute (x⁻¹ * ψ x) y)
    (hcc : ∀ x ∈ P, ∀ y ∈ P, Commute (x⁻¹ * ψ x) (y⁻¹ * ψ y)) : ∀ x ∈ P, ψ x = x := by
  have key : ⁅P, P⁆ ≤ MonoidHom.eqLocus ψ (MonoidHom.id X) := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change ψ ⁅x, y⁆ = ⁅x, y⁆
    set z₁ := x⁻¹ * ψ x with hz₁
    set z₂ := y⁻¹ * ψ y with hz₂
    have e1 : ψ x = x * z₁ := by rw [hz₁]; group
    have e2 : ψ y = y * z₂ := by rw [hz₂]; group
    have c1 : z₁ * y = y * z₁ := (hc x hx y hy).eq
    have c2 : z₂ * x⁻¹ = x⁻¹ * z₂ := (hc y hy x⁻¹ (inv_mem hx)).eq
    have c12 : z₁ * z₂ = z₂ * z₁ := (hcc x hx y hy).eq
    rw [map_commutatorElement, e1, e2, commutatorElement_def, commutatorElement_def]
    calc x * z₁ * (y * z₂) * (x * z₁)⁻¹ * (y * z₂)⁻¹
        = x * (z₁ * y) * z₂ * z₁⁻¹ * x⁻¹ * z₂⁻¹ * y⁻¹ := by group
      _ = x * y * (z₁ * z₂) * z₁⁻¹ * x⁻¹ * z₂⁻¹ * y⁻¹ := by rw [c1]; group
      _ = x * y * (z₂ * x⁻¹) * z₂⁻¹ * y⁻¹ := by rw [c12]; group
      _ = x * y * x⁻¹ * y⁻¹ := by rw [c2]; group
  intro x hx
  exact (hP ▸ key) hx

theorem commute_of_mem_coreActionKernel {H : Type} [Group H] {J : Subgroup H}
    (hJ : IsQuasisimple J) {p f : ℕ} (hm : Blueprint.LieModel (J ⧸ pPrimeCore 2 J) .PSL 2 p f)
    {b : H} (hb : b ∈ UnbalancedLayer.coreActionKernel J) : ∀ j ∈ J, b * j = j * b := by
  obtain ⟨hs, hna⟩ := simple_of_lieModel_psl_two hm
  have heq := pPrimeCore_eq_center hJ hs hna
  have hb' := (UnbalancedLayer.mem_coreActionKernel.mp hb).2
  rw [heq] at hb'
  have hperf : ⁅J, J⁆ = J := Subgroup.isPerfect_iff.mp hJ.1
  have hzz : ∀ x ∈ J, ∃ z ∈ center J, (z : H) = x⁻¹ * (MulAut.conj b⁻¹).toMonoidHom x := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hb' x hx
    refine ⟨z, hz, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [show (z : H) = J.subtype z from rfl, hzx]
    group
  have key := eq_of_perfect J hperf (MulAut.conj b⁻¹).toMonoidHom
    (fun x hx y hy => by
      obtain ⟨z, hz, hzx⟩ := hzz x hx
      rw [← hzx]
      exact (congrArg Subtype.val (mem_center_iff.mp hz ⟨y, hy⟩)).symm)
    (fun x hx y hy => by
      obtain ⟨z, hz, hzx⟩ := hzz x hx
      obtain ⟨w, -, hwy⟩ := hzz y hy
      rw [← hzx, ← hwy]
      exact (congrArg Subtype.val (mem_center_iff.mp hz w)).symm)
  intro j hj
  have h1 := key j hj
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h1
  calc b * j = b * (b⁻¹ * j * b) := by rw [h1]
    _ = j * b := by group

theorem isPComponent_of_prod_bot {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    {L : Subgroup X} (hL : IsPComponent 2 (L.prod (⊥ : Subgroup Y))) : IsPComponent 2 L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := inl_range_normal (X := X) (Y := Y)
  have hinj : Function.Injective (MonoidHom.inl X Y) := fun _ _ h => (Prod.ext_iff.mp h).1
  have hle : L.prod (⊥ : Subgroup Y) ≤ (MonoidHom.inl X Y).range := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    refine ⟨x, ?_⟩
    simp only [MonoidHom.inl_apply, Prod.mk.injEq, true_and]
    exact ((Subgroup.mem_bot).mp hy).symm
  have h1 := CatalogueBFixedCentralQuotient.pComponent_restrict_normal 2 _ _ hle hL
  have h2 := CatalogueBAlternating.pComponent_map_equiv 2 (MonoidHom.ofInjective hinj).symm _ h1
  convert h2 using 1
  ext x
  constructor
  · intro hx
    refine ⟨MonoidHom.ofInjective hinj x, ?_, by simp⟩
    rw [SetLike.mem_coe, mem_subgroupOf, MonoidHom.ofInjective_apply]
    exact ⟨hx, Subgroup.one_mem _⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨x, hx⟩ := n.property
    have hnx : n = MonoidHom.ofInjective hinj x := Subtype.ext (by
      rw [MonoidHom.ofInjective_apply]; exact hx.symm)
    subst hnx
    rw [SetLike.mem_coe, mem_subgroupOf, MonoidHom.ofInjective_apply] at hn
    have hsx : (MonoidHom.ofInjective hinj).symm.toMonoidHom
        (MonoidHom.ofInjective hinj x) = x := by simp
    rw [hsx]
    exact hn.1

end CFSG.ComponentClassification.GSThmB.Catalog7Std.Om8
