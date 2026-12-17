module

public import CFSG.LocalAnalysis.WeakClosure81.Thirteen
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.SignalizerFunctorTheorem.Quadratic CFSG.Quasithin.G11 CFSG.Open Subgroup

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private def w172_s13_fixingSubgroup (v : V) : Subgroup (LGL 2 V) where
  carrier := {g | g v = v}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a (b v) = v
    rw [hb, ha]
  inv_mem' := by
    intro a ha
    change a⁻¹ v = v
    calc a⁻¹ v = a⁻¹ (a v) := by conv_lhs => rw [← ha]
      _ = v := LinearEquiv.symm_apply_apply a v

theorem w172_index_centralizer_le_two {A X : Subgroup (LGL 2 V)} {VA : Submodule (ZMod 2) V}
    (hAab : IsElemAbelian 2 A) (hquad : commSpace A (commSub A) = ⊥)
    (hcond : ∀ B : Subgroup (LGL 2 V), B ≤ A → mOf A B ≤ 1 → commSpace A (fixSub B) ≤ VA)
    (hTI : ∀ x ∈ X, VA ⊓ conjSub x VA ≠ ⊥ →
      x ∈ Subgroup.normalizer (A : Set (LGL 2 V)))
    (hodd : Odd (Nat.card X)) (hAX : A ≤ Subgroup.normalizer (X : Set (LGL 2 V))) :
    ((A ⊓ Subgroup.centralizer (X : Set (LGL 2 V))).subgroupOf A).index ≤ 2 := by
  classical
  by_contra hgoal
  have hindex : 4 ≤ ((A ⊓ Subgroup.centralizer (X : Set (LGL 2 V))).subgroupOf A).index := by
    by_contra hlt
    exact hgoal (index_le_two_of_lt_four hAab (not_le.mp hlt))
  obtain ⟨d⟩ := lemmaD hAab hAX hodd hindex
  have hx₂X : d.x₂ ∈ X := d.X₀_le d.x₂_mem
  have hx₁X : d.x₁ ∈ X := d.X₀_le d.x₁_mem
  have ha₁sq : d.a₁ * d.a₁ = 1 := by rw [← pow_two]; exact hAab.2 d.a₁ d.a₁_mem
  have ha₂sq : d.a₂ * d.a₂ = 1 := by rw [← pow_two]; exact hAab.2 d.a₂ d.a₂_mem
  have hx₁odd : Odd (orderOf d.x₁) :=
    Odd.of_dvd_nat hodd (Subgroup.orderOf_dvd_natCard X hx₁X)
  have hx₂odd : Odd (orderOf d.x₂) :=
    Odd.of_dvd_nat hodd (Subgroup.orderOf_dvd_natCard X hx₂X)
  have hp₂odd : Odd d.p₂ := by rw [d.x₂_order] at hx₂odd; exact hx₂odd
  have hprime₁ : (orderOf d.x₁).Prime := by rw [d.x₁_order]; exact d.p₁_prime
  obtain ⟨v₀, hv₀⟩ := exists_apply_sub_ne (_hquad := hquad) (_ha₁ := d.a₁_mem)
    (ha₁sq := ha₁sq) (hinv := d.a₁_inverts) (hprime := hprime₁) (hodd := hx₁odd)
  set u : V := d.x₁ (d.a₁ v₀ - v₀) with hu
  set w : V := d.a₁ u - u with hw
  have hwne : w ≠ 0 := by
    intro h0
    apply hv₀
    rw [hw] at h0
    exact sub_eq_zero.mp h0
  have hBA : d.D ⊔ Subgroup.zpowers d.a₂ ≤ A :=
    sup_le (by rw [d.D_eq]; exact inf_le_left) (Subgroup.zpowers_le.mpr d.a₂_mem)
  have h1mOf : mOf A (d.D ⊔ Subgroup.zpowers d.a₂) = 1 := by
    unfold mOf
    rw [d.hyperplane]
    decide
  have hu_fix : u ∈ fixSub (d.D ⊔ Subgroup.zpowers d.a₂) := by
    intro b hb
    have hD_le : d.D ≤ w172_s13_fixingSubgroup u := by
      intro g hg
      have hg' : g ∈ A ⊓ Subgroup.centralizer (d.X₀ : Set (LGL 2 V)) := by
        rwa [d.D_eq] at hg
      have hgA : g ∈ A := hg'.1
      have hgcent : g ∈ Subgroup.centralizer (d.X₀ : Set (LGL 2 V)) := hg'.2
      have hgw₀ : g (d.a₁ v₀ - v₀) = d.a₁ v₀ - v₀ :=
        quadratic_apply_sub hquad d.a₁_mem hgA v₀
      have hcent : d.x₁ * g = g * d.x₁ :=
        (Subgroup.mem_centralizer_iff.mp hgcent) d.x₁ d.x₁_mem
      calc g u = g (d.x₁ (d.a₁ v₀ - v₀)) := by rw [hu]
        _ = (g * d.x₁) (d.a₁ v₀ - v₀) := (mul_apply_eq_comp g d.x₁ _).symm
        _ = (d.x₁ * g) (d.a₁ v₀ - v₀) := by rw [hcent]
        _ = d.x₁ (g (d.a₁ v₀ - v₀)) := mul_apply_eq_comp d.x₁ g _
        _ = d.x₁ (d.a₁ v₀ - v₀) := by rw [hgw₀]
        _ = u := by rw [hu]
    have hzp_le : Subgroup.zpowers d.a₂ ≤ w172_s13_fixingSubgroup u := by
      refine Subgroup.zpowers_le.mpr ?_
      have ha₂w₀ : d.a₂ (d.a₁ v₀ - v₀) = d.a₁ v₀ - v₀ :=
        quadratic_apply_sub hquad d.a₁_mem d.a₂_mem v₀
      have ha₂x₁ : d.a₂ * d.x₁ = d.x₁ * d.a₂ :=
        mul_comm_of_conj_eq_self d.a₂_centralizes
      show d.a₂ u = u
      calc d.a₂ u = d.a₂ (d.x₁ (d.a₁ v₀ - v₀)) := by rw [hu]
        _ = (d.a₂ * d.x₁) (d.a₁ v₀ - v₀) := (mul_apply_eq_comp d.a₂ d.x₁ _).symm
        _ = (d.x₁ * d.a₂) (d.a₁ v₀ - v₀) := by rw [ha₂x₁]
        _ = d.x₁ (d.a₂ (d.a₁ v₀ - v₀)) := mul_apply_eq_comp d.x₁ d.a₂ _
        _ = d.x₁ (d.a₁ v₀ - v₀) := by rw [ha₂w₀]
        _ = u := by rw [hu]
    exact (sup_le hD_le hzp_le) hb
  have hwcomm : w ∈ commSpace A (fixSub (d.D ⊔ Subgroup.zpowers d.a₂)) := by
    have h := sub_mem_commSpace (K := A) (U := fixSub (d.D ⊔ Subgroup.zpowers d.a₂))
      d.a₁_mem hu_fix
    rwa [← hw] at h
  have hwVA : w ∈ VA := hcond (d.D ⊔ Subgroup.zpowers d.a₂) hBA h1mOf.le hwcomm
  have hx₂u : d.x₂ u = u := by
    have hx₂w₀ : d.x₂ (d.a₁ v₀ - v₀) = d.a₁ v₀ - v₀ :=
      apply_eq_of_quadratic_conj (hquad := hquad) d.a₁_mem d.a₂_mem ha₁sq ha₂sq
        (mul_comm_of_conj_eq_self d.a₁_centralizes) d.a₂_inverts hx₂odd v₀
    have hx₂x₁ : d.x₂ * d.x₁ = d.x₁ * d.x₂ := d.x_comm.symm
    calc d.x₂ u = d.x₂ (d.x₁ (d.a₁ v₀ - v₀)) := by rw [hu]
      _ = (d.x₂ * d.x₁) (d.a₁ v₀ - v₀) := (mul_apply_eq_comp d.x₂ d.x₁ _).symm
      _ = (d.x₁ * d.x₂) (d.a₁ v₀ - v₀) := by rw [hx₂x₁]
      _ = d.x₁ (d.x₂ (d.a₁ v₀ - v₀)) := mul_apply_eq_comp d.x₁ d.x₂ _
      _ = d.x₁ (d.a₁ v₀ - v₀) := by rw [hx₂w₀]
      _ = u := by rw [hu]
  have hx₂w : d.x₂ w = w := by
    have hcomm : d.x₂ * d.a₁ = d.a₁ * d.x₂ :=
      (mul_comm_of_conj_eq_self d.a₁_centralizes).symm
    calc d.x₂ w = d.x₂ (d.a₁ u - u) := by rw [hw]
      _ = d.x₂ (d.a₁ u) - d.x₂ u := map_sub d.x₂ _ _
      _ = (d.x₂ * d.a₁) u - u := by rw [mul_apply_eq_comp, hx₂u]
      _ = (d.a₁ * d.x₂) u - u := by rw [hcomm]
      _ = d.a₁ (d.x₂ u) - u := by rw [mul_apply_eq_comp]
      _ = d.a₁ u - u := by rw [hx₂u]
      _ = w := by rw [hw]
  have hwVA' : w ∈ conjSub d.x₂ VA := Submodule.mem_map.mpr ⟨w, hwVA, hx₂w⟩
  have hx₂norm : d.x₂ ∈ Subgroup.normalizer (A : Set (LGL 2 V)) := by
    refine hTI d.x₂ hx₂X fun hbot => hwne ?_
    have hmem : w ∈ VA ⊓ conjSub d.x₂ VA := ⟨hwVA, hwVA'⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hx₂2A : d.x₂ ^ 2 ∈ A := by
    have ha₂inv' : d.a₂ * d.x₂⁻¹ * d.a₂⁻¹ = d.x₂ := by
      calc d.a₂ * d.x₂⁻¹ * d.a₂⁻¹ = (d.a₂ * d.x₂ * d.a₂⁻¹)⁻¹ := by group
        _ = (d.x₂⁻¹)⁻¹ := by rw [d.a₂_inverts]
        _ = d.x₂ := by group
    have hmem : d.x₂ * d.a₂ * d.x₂⁻¹ * d.a₂⁻¹ ∈ A :=
      A.mul_mem ((Subgroup.mem_normalizer_iff.mp hx₂norm d.a₂).mp d.a₂_mem)
        (A.inv_mem d.a₂_mem)
    have heq : d.x₂ * d.a₂ * d.x₂⁻¹ * d.a₂⁻¹ = d.x₂ ^ 2 := by
      rw [show d.x₂ * d.a₂ * d.x₂⁻¹ * d.a₂⁻¹ = d.x₂ * (d.a₂ * d.x₂⁻¹ * d.a₂⁻¹) by group,
        ha₂inv']
      rw [← pow_two]
    rwa [heq] at hmem
  have hx₂2X : d.x₂ ^ 2 ∈ X := X.pow_mem hx₂X 2
  have hAXbot : A ⊓ X = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have hg2 : g ^ 2 = 1 := hAab.2 g hg.1
    have hdvd : orderOf g ∣ Nat.card X := Subgroup.orderOf_dvd_natCard X hg.2
    have hoddg : Odd (orderOf g) := Odd.of_dvd_nat hodd hdvd
    have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
    exact orderOf_eq_one_iff.mp (odd_dvd_two hoddg hdvd2)
  have hx₂2bot : d.x₂ ^ 2 = 1 := by
    have : d.x₂ ^ 2 ∈ A ⊓ X := ⟨hx₂2A, hx₂2X⟩
    rwa [hAXbot, Subgroup.mem_bot] at this
  have hdvd₂ : orderOf d.x₂ ∣ 2 := orderOf_dvd_of_pow_eq_one hx₂2bot
  have hp₂dvd : d.p₂ ∣ 2 := by rwa [d.x₂_order] at hdvd₂
  have hp₂2 : d.p₂ = 2 := (Nat.prime_dvd_prime_iff_eq d.p₂_prime Nat.prime_two).mp hp₂dvd
  rw [hp₂2] at hp₂odd
  obtain ⟨k, hk⟩ := hp₂odd
  omega

end CFSG.LocalAnalysis.WeakClosure81

end
