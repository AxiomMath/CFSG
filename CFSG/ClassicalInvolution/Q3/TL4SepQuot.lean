module

public import CFSG.ClassicalInvolution.AschTight.S1916Omega
public import CFSG.ClassicalInvolution.Q3.TL3C1
public import CFSG.ClassicalInvolution.Q3.TL3SecOdd

public section

namespace CFSG.ClassicalInvolution.Q3.TL4

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected.AschTight

variable {G : Type} [Group G] [Finite G] {N : Subgroup G} [N.Normal]

omit [Finite G] in
theorem closure_twoElements_map {K : Subgroup G}
    (hK : Subgroup.closure {x : G | x ∈ K ∧ IsPGroup 2 (Subgroup.zpowers x)} = K) :
    Subgroup.closure {x | x ∈ K.map (QuotientGroup.mk' N) ∧ IsPGroup 2 (Subgroup.zpowers x)} =
      K.map (QuotientGroup.mk' N) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun _ hx => hx.1) ?_
  conv_lhs => rw [← hK]
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨x, ⟨hxK, hx2⟩, rfl⟩
  refine Subgroup.subset_closure ⟨⟨x, hxK, rfl⟩, ?_⟩
  rw [← MonoidHom.map_zpowers]
  exact hx2.map _

theorem isPGroup_quot_map {K : Subgroup G}
    (hK : IsPGroup 2 (↥K ⧸ classicalInvolutionOddCore ↥K)) :
    IsPGroup 2 (↥(K.map (QuotientGroup.mk' N)) ⧸
      classicalInvolutionOddCore ↥(K.map (QuotientGroup.mk' N))) := by
  set f := QuotientGroup.mk' N
  set K' := K.map f
  have hle : (oddCoreImg K).map f ≤ oddCoreImg K' := by
    refine TC.le_oddCoreImg_of_normalizes (Subgroup.map_mono (oddCoreImg_le K)) ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩ _ ⟨o, ho, rfl⟩
      exact ⟨k * o * k⁻¹, conj_mem_oddCoreImg (Subgroup.le_normalizer hk) ho, by simp⟩
    · exact (odd_natCard_oddCoreImg K).of_dvd_nat (Subgroup.card_map_dvd _ _)
  intro q
  obtain ⟨⟨_, x, hx, rfl⟩, rfl⟩ := QuotientGroup.mk'_surjective (classicalInvolutionOddCore ↥K') q
  obtain ⟨k, hk⟩ := hK (QuotientGroup.mk' (classicalInvolutionOddCore ↥K) ⟨x, hx⟩)
  refine ⟨k, ?_⟩
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hk ⊢
  have h1 : x ^ 2 ^ k ∈ oddCoreImg K := ⟨_, hk, by simp⟩
  obtain ⟨y, hy, hyx⟩ := hle ⟨_, h1, rfl⟩
  have : y = ⟨f x, ⟨x, hx, rfl⟩⟩ ^ 2 ^ k := Subtype.ext (by
    rw [Subgroup.coe_pow]
    rw [map_pow] at hyx
    exact hyx)
  rw [← this]
  exact hy

theorem quat_map (hN : Odd (Nat.card ↥N)) {K : Subgroup G} {Q : Type*} [Group Q]
    (hK : ∀ P : Subgroup G, IsSylow2In P K → Nonempty (↥P ≃* Q))
    {P' : Subgroup (G ⧸ N)} (hP' : IsSylow2In P' (K.map (QuotientGroup.mk' N))) :
    Nonempty (↥P' ≃* Q) := by
  obtain ⟨P, hP, -⟩ := IsSylow2In.exists_ge (IsPGroup.of_bot : IsPGroup 2 (⊥ : Subgroup G))
    (bot_le : ⊥ ≤ K)
  have hPN : P ⊓ N = ⊥ := ComponentClassification.AS81.inf_eq_bot_of_isPGroup hP.2.1 hN
  have hPm : IsSylow2In (P.map (QuotientGroup.mk' N)) (K.map (QuotientGroup.mk' N)) :=
    Hall196.isSylow2In_map_hom _ hP
  obtain ⟨c, -, hc⟩ := S1916.IsSylow2In.exists_conj hPm hP'
  obtain ⟨e⟩ := hK P hP
  let e₁ : ↥P' ≃* ↥(P.map (QuotientGroup.mk' N)) := (MulEquiv.subgroupCongr hc).symm.trans
    ((P.map (QuotientGroup.mk' N)).equivMapOfInjective (MulAut.conj c).toMonoidHom
      (MulAut.conj c).injective).symm
  exact ⟨(e₁.trans (AscQuot.quotRestrictEquiv hPN).symm).trans e⟩

end CFSG.ClassicalInvolution.Q3.TL4
