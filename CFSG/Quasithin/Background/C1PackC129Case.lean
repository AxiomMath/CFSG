module

public import CFSG.Quasithin.Background.C1PackC129Solv

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits

variable {G : Type} [Group G] [Finite G]

theorem c2_6_two_thompson_solv {H R M : Subgroup G} (h : HypC23 H R M)
    (hF : CharTwo (oTwoFIn H)) :
    ∃ (r : ℕ) (Lb : Fin r → Subgroup G),
      (∀ i, IsBlock2 (oTwoFIn H) (Lb i) ∧ IsAltType (Lb i) 3 ∧ ¬ Lb i ≤ M ∧
        ⁅Lb i, thompsonJ R⁆ = Lb i) ∧
      ∀ x ∈ oTwoFIn H, ∃ m ∈ M ⊓ oTwoFIn H, ∃ y : Fin r → G, (∀ i, y i ∈ Lb i) ∧
        x = m * (List.ofFn y).prod := by
  have hRH : R ≤ H := h.radical.1
  have hRp : IsPGroup 2 R := h.radical.isPGroup
  have hXH : oTwoFIn H ⊔ R ≤ H := sup_le C2Six.oTwoFIn_le hRH
  have hYX : oTwoFIn H ≤ oTwoFIn H ⊔ R := le_sup_left
  have hcgs : cgsIn (oTwoFIn H ⊔ R) R ≤ M ⊓ (oTwoFIn H ⊔ R) :=
    le_inf ((C2Nine.cgsIn_mono_left hXH R).trans h.cgs) (cgsIn_le _ R)
  obtain ⟨r, Lb, -, hLb, hprod⟩ := asc129StatementSolv G (oTwoFIn H ⊔ R) R
    (M ⊓ (oTwoFIn H ⊔ R)) (h.sqtk.mono hXH) (C2Six.charTwo_oTwoFIn_sup hRH hRp hF) (c2_6_one h) hcgs
    inf_le_right (isSolvable_oTwoFIn_sup hRH hRp)
  have hLY : ∀ i, Lb i ≤ oTwoFIn H := fun i =>
    C2Six.le_oTwoFIn_of_isShort2 hRH hRp (hLb i).1.1.1 (hLb i).1.1.2.1
  refine ⟨r, Lb, fun i => ?_, fun x hx => ?_⟩
  · obtain ⟨hchi, hBor, hJ⟩ := hLb i
    have hLX : Lb i ≤ oTwoFIn H ⊔ R := hchi.1.2.1
    have hA3 : IsAltType (Lb i) 3 := C2Six.isAltType_three_of_isChi0Block hchi (hLY i)
    refine ⟨⟨hchi.1.1, hLY i, ?_⟩, hA3, fun hLM => ?_, hJ⟩
    · have hsub : IsSubnormal (Lb i) (oTwoFIn H ⊔ R) := IsBlock2.isSubnormal hchi.1
      exact (IsSubnormal.iff_subgroupOf (hLY i)).mp (A3.subnormal_of_le_of_le hsub (hLY i) hYX)
    · apply C2Six.not_isBorelOfBlock_self hA3
      have : Lb i ⊓ (M ⊓ (oTwoFIn H ⊔ R)) = Lb i := inf_eq_left.mpr (le_inf hLM hLX)
      rwa [this] at hBor
  · obtain ⟨m, hm, y, hy, hxy⟩ := hprod x (hYX hx)
    have hprodY : (List.ofFn y).prod ∈ oTwoFIn H := by
      refine Subgroup.list_prod_mem _ fun z hz => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hLY i (hy i)
    have hmY : m ∈ oTwoFIn H := by
      have : m = x * ((List.ofFn y).prod)⁻¹ := by rw [hxy]; group
      rw [this]
      exact (oTwoFIn H).mul_mem hx ((oTwoFIn H).inv_mem hprodY)
    exact ⟨m, ⟨hm.1, hmY⟩, y, hy, hxy⟩

end CFSG.Quasithin
