module

public import CFSG.LocalAnalysis.ComponentClassification.CoprimeAutomorphisms

public section

namespace CFSG.GroupTheory

open CFSG.ComponentClassification.CoprimeAutomorphisms

theorem thompson_A_times_B {p : ℕ} [hp : Fact p.Prime] {R A B : Type*} [Group R] [Group A]
    [Group B] [Finite R] [Finite A] [Finite B] (hR : IsPGroup p R) (hA : ¬ p ∣ Nat.card A)
    (hB : IsPGroup p B) (α : A →* MulAut R) (β : B →* MulAut R)
    (hcomm : ∀ a b, α a * β b = β b * α a)
    (hfix : ∀ a r, (∀ b, β b r = r) → α a r = r) : ∀ a, α a = 1 := by
  have hcomm' : ∀ a b r, α a (β b r) = β b (α a r) := fun a b r => by
    rw [← MulAut.mul_apply, hcomm, MulAut.mul_apply]
  let ext : A → MulAut (R ⋊[β] B) := fun a =>
    { toFun := fun t => ⟨α a t.left, t.right⟩
      invFun := fun t => ⟨(α a)⁻¹ t.left, t.right⟩
      left_inv := fun t => by
        apply SemidirectProduct.ext
        · exact MulAut.inv_apply_self R (α a) t.left
        · rfl
      right_inv := fun t => by
        apply SemidirectProduct.ext
        · exact MulAut.apply_inv_self R (α a) t.left
        · rfl
      map_mul' := fun t s => by
        apply SemidirectProduct.ext
        · change α a (t.left * β t.right s.left) = α a t.left * β t.right (α a s.left)
          rw [map_mul, hcomm']
        · rfl }
  have hext : ∀ (a : A) (t : R ⋊[β] B), ext a t = ⟨α a t.left, t.right⟩ := fun _ _ => rfl
  let φ : A →* MulAut (R ⋊[β] B) :=
    { toFun := ext
      map_one' := MulEquiv.ext fun t => by
        rw [hext, map_one]
        rfl
      map_mul' := fun a a' => MulEquiv.ext fun t => by
        rw [MulAut.mul_apply, hext, hext, hext, map_mul]
        rfl }
  have hφ : ∀ (a : A) (t : R ⋊[β] B), φ a t = ⟨α a t.left, t.right⟩ := fun _ _ => rfl
  have : Finite (R ⋊[β] B) :=
    Finite.of_injective (fun t : R ⋊[β] B => (t.left, t.right)) fun t s h =>
      SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hT : IsPGroup p (R ⋊[β] B) := by
    rw [IsPGroup.iff_card] at hR hB ⊢
    obtain ⟨m, hm⟩ := hR
    obtain ⟨n, hn⟩ := hB
    exact ⟨m + n, by rw [SemidirectProduct.card, hm, hn, pow_add]⟩
  let CRB : Subgroup R :=
    { carrier := {r | ∀ b, β b r = r}
      mul_mem' := fun {x y} hx hy b => by rw [map_mul, hx b, hy b]
      one_mem' := fun b => map_one _
      inv_mem' := fun {x} hx b => by rw [map_inv, hx b] }
  let U : Subgroup (R ⋊[β] B) :=
    CRB.map SemidirectProduct.inl ⊔ (⊤ : Subgroup B).map SemidirectProduct.inr
  have hself : Subgroup.centralizer (U : Set (R ⋊[β] B)) ≤ U := by
    intro t ht
    have hcentr : ∀ b : B, (SemidirectProduct.inr b : R ⋊[β] B) * t =
        t * SemidirectProduct.inr b := fun b =>
      Subgroup.mem_centralizer_iff.1 ht _
        (Subgroup.mem_sup_right ⟨b, Subgroup.mem_top b, rfl⟩)
    have hleft : t.left ∈ CRB := by
      intro b
      have h := congrArg SemidirectProduct.left (hcentr b)
      simpa [SemidirectProduct.mul_left] using h
    rw [← SemidirectProduct.inl_left_mul_inr_right t]
    exact mul_mem (Subgroup.mem_sup_left ⟨t.left, hleft, rfl⟩)
      (Subgroup.mem_sup_right ⟨t.right, Subgroup.mem_top _, rfl⟩)
  intro a
  have hfixU : ∀ t ∈ U, φ a t = t := by
    have hle : U ≤ (φ a).toMonoidHom.eqLocus (MonoidHom.id _) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        change φ a (SemidirectProduct.inl r) = SemidirectProduct.inl r
        rw [hφ]
        apply SemidirectProduct.ext
        · exact hfix a r hr
        · rfl
      · rintro _ ⟨b, -, rfl⟩
        change φ a (SemidirectProduct.inr b) = SemidirectProduct.inr b
        rw [hφ]
        apply SemidirectProduct.ext
        · change α a 1 = 1
          exact map_one _
        · rfl
    exact fun t ht => hle ht
  have hpow : φ a ^ orderOf a = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hcop : (orderOf a).Coprime (Nat.card (R ⋊[β] B)) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hT
    rw [hk]
    refine Nat.Coprime.pow_right k ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      fun h => hA (h.trans (orderOf_dvd_natCard a)))))
  have h1 := eq_one_of_self_centralizing p hT U hself (φ a) (orderOf a) hpow hcop hfixU
  refine MulEquiv.ext fun r => ?_
  have h2 := congrArg (fun ψ : MulAut (R ⋊[β] B) => (ψ (SemidirectProduct.inl r)).left) h1
  simpa [hφ] using h2

end CFSG.GroupTheory

end

namespace CFSG.CGT.A8S
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LargeExtraspecial.AS35M.commute_of_thompson_AxB {Q B : Subgroup G} {c : G} (hQ : IsPGroup 2 Q)
    (hB : IsPGroup 2 B) (hcQ : c ∈ Subgroup.normalizer (Q : Set G))
    (hBQ : B ≤ Subgroup.normalizer (Q : Set G)) (hc : Odd (orderOf c))
    (hcB : ∀ b ∈ B, c * b = b * c)
    (hfix : ∀ q ∈ Q, (∀ b ∈ B, q * b = b * q) → c * q = q * c) :
    ∀ q ∈ Q, c * q = q * c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set A := Subgroup.zpowers c with hAdef
  have hAQ : A ≤ Subgroup.normalizer (Q : Set G) := Subgroup.zpowers_le.mpr hcQ
  let α : A →* MulAut Q := Q.normalizerMonoidHom.comp (Subgroup.inclusion hAQ)
  let β : B →* MulAut Q := Q.normalizerMonoidHom.comp (Subgroup.inclusion hBQ)
  have hα : ∀ (a : A) (q : Q), ((α a q : Q) : G) = (a : G) * q * (a : G)⁻¹ := fun _ _ => rfl
  have hβ : ∀ (b : B) (q : Q), ((β b q : Q) : G) = (b : G) * q * (b : G)⁻¹ := fun _ _ => rfl
  have hA2 : ¬ 2 ∣ Nat.card A := by
    rw [hAdef, Nat.card_zpowers]
    exact Nat.odd_iff.mp hc |> fun h => by omega
  have hab : ∀ (a : A) (b : B), (a : G) * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (Commute.zpow_left (hcB b hb) k).eq
  have hcomm : ∀ a b, α a * β b = β b * α a := by
    intro a b
    ext q
    simp only [MulAut.mul_apply]
    rw [hα, hβ, hβ, hα]
    calc (a : G) * ((b : G) * q * (b : G)⁻¹) * (a : G)⁻¹
        = ((a : G) * b) * q * ((a : G) * b)⁻¹ := by group
      _ = ((b : G) * a) * q * ((b : G) * a)⁻¹ := by rw [hab a b]
      _ = (b : G) * ((a : G) * q * (a : G)⁻¹) * (b : G)⁻¹ := by group
  have hfix' : ∀ a r, (∀ b, β b r = r) → α a r = r := by
    rintro ⟨a, ha⟩ r hr
    have hrB : ∀ b ∈ B, (r : G) * b = b * r := by
      intro b hb
      have h := congrArg Subtype.val (hr ⟨b, hb⟩)
      rw [hβ] at h
      calc (r : G) * b = b * r * b⁻¹ * b := by rw [h]
        _ = b * r := by group
    have hcr := hfix r r.2 hrB
    apply Subtype.ext
    rw [hα]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have : Commute (c ^ k) (r : G) := Commute.zpow_left hcr k
    change c ^ k * r * (c ^ k)⁻¹ = r
    rw [this.eq]
    group
  have h := CFSG.GroupTheory.thompson_A_times_B hQ hA2 hB α β hcomm hfix'
  intro q hq
  have hq' := congrArg (fun φ : MulAut Q => ((φ ⟨q, hq⟩ : Q) : G))
    (h ⟨c, Subgroup.mem_zpowers c⟩)
  rw [hα] at hq'
  change c * q * c⁻¹ = ((1 : MulAut Q) ⟨q, hq⟩ : G) at hq'
  rw [MulAut.one_apply] at hq'
  calc c * q = c * q * c⁻¹ * c := by group
    _ = q * c := by rw [hq']

end CFSG.CGT.A8S
