module

public import CFSG.Quasithin.Background.B4Models
public import CFSG.Quasithin.Background.D2Basic

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16jp_le_commSub_sup {D : FFModel} {H : Subgroup (MulAut W)}
    {I Z : Subgroup W} {π : D.Gam →* ↥H} (h : D.RealizesVia H I Z π)
    (hG : D.sec ≤
      Subgroup.closure {x | ∃ γ : D.Gam, ∃ y ∈ D.sec, D.act γ y * y⁻¹ = x} ⊔ D.ker) :
    I ≤ commSub I H ⊔ Z := by
  obtain ⟨-, -, hks, hIinv, -, hsec, -, β, hβs, hβk, hβe⟩ := h
  have key : ∀ x ∈ Subgroup.closure
        {x | ∃ γ : D.Gam, ∃ y ∈ D.sec, D.act γ y * y⁻¹ = x} ⊔ D.ker,
      ∃ hx : x ∈ D.sec, ∃ c : ↥I, (c : W) ∈ commSub I H ∧
        β c = QuotientGroup.mk ⟨x, hx⟩ := by
    intro x hx
    rw [← Subgroup.closure_eq D.ker, ← Subgroup.closure_union] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨γ, y, hy, rfl⟩ | hx
      · obtain ⟨u, hu⟩ := hβs (QuotientGroup.mk ⟨y, hy⟩)
        have hπu : ((π γ : ↥H) : MulAut W) (u : W) ∈ I := hIinv (π γ) u u.2
        have hy' : D.act γ (y : D.Amb) ∈ D.sec := hsec γ y hy
        refine ⟨D.sec.mul_mem hy' (D.sec.inv_mem hy), ⟨_, hπu⟩ * u⁻¹,
          Subgroup.subset_closure ⟨((π γ : ↥H) : MulAut W), (π γ).2, (u : W), u.2, rfl⟩, ?_⟩
        rw [map_mul, map_inv, hβe γ u ⟨y, hy⟩ hπu hy' hu, hu]
        rfl
      · refine ⟨hks hx, 1, (commSub I H).one_mem, ?_⟩
        rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_subgroupOf.mpr hx
    | one => exact ⟨D.sec.one_mem, 1, (commSub I H).one_mem, by rw [map_one]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hx, c, hc, hcx⟩ := hx
      obtain ⟨hy, d, hd, hdy⟩ := hy
      exact ⟨D.sec.mul_mem hx hy, c * d, (commSub I H).mul_mem hc hd,
        by rw [map_mul, hcx, hdy]; rfl⟩
    | inv x _ hx =>
      obtain ⟨hx, c, hc, hcx⟩ := hx
      exact ⟨D.sec.inv_mem hx, c⁻¹, (commSub I H).inv_mem hc, by rw [map_inv, hcx]; rfl⟩
  intro w hw
  obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective (β ⟨w, hw⟩)
  obtain ⟨hmx, c, hc, hcm⟩ := key m (hG m.2)
  have h1 : β (⟨w, hw⟩ * c⁻¹) = 1 := by
    rw [map_mul, map_inv, hcm, ← hm]
    exact mul_inv_cancel _
  have h2 := (hβk _).mp h1
  have e : w = (w * (c : W)⁻¹) * c := by group
  rw [e]
  exact (commSub I H ⊔ Z).mul_mem (Subgroup.mem_sup_right h2) (Subgroup.mem_sup_left hc)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
