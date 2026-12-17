module

public import CFSG.Quasithin.Background.Harris.Interfaces
public import CFSG.Quasithin.Background.Harris.OrdinaryProofs.CoprimeCentralizer

public section

namespace CFSG.Quasithin.Background.Harris.OrdinaryProofs

open CFSG.Quasithin.G11 CFSG.Quasithin.G11.Harris

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

lemma eq_one_of_mem_A_centralizes_L [Finite V] {Γ A L : Subgroup (GLV V)} {m : ℕ}
    (h : OneCompSetting Γ A L m) {a : GLV V} (ha : a ∈ A) (hc : ∀ l ∈ L, a * l = l * a) :
    a = 1 := by
  have hA2 : IsPGroup 2 ↥A := G92.isPGroup_two_of_elem h.A_elem
  have hmem : a ∈ A ⊓ (Γ ⊓ Subgroup.centralizer (L : Set (GLV V))) :=
    ⟨ha, h.A_le ha, Subgroup.mem_centralizer_iff.mpr (fun l hl => (hc l hl).symm)⟩
  rw [inf_centralizer_eq_bot_of_two_group h.L_irr Γ hA2, Subgroup.mem_bot] at hmem
  exact hmem

@[expose] def oneCompConjL {Γ A L : Subgroup (GLV V)} {m : ℕ} (h : OneCompSetting Γ A L m)
    (γ : GLV V) (hγ : γ ∈ Γ) : ↥L ≃* ↥L where
  toFun l := ⟨γ * l * γ⁻¹, h.L_normal γ hγ l l.2⟩
  invFun l := ⟨γ⁻¹ * l * γ, by
    have := h.L_normal γ⁻¹ (Subgroup.inv_mem _ hγ) l l.2
    simpa using this⟩
  left_inv l := Subtype.ext (by dsimp only; group)
  right_inv l := Subtype.ext (by dsimp only; group)
  map_mul' x y := Subtype.ext (by dsimp only [Subgroup.coe_mul]; group)

@[expose] def oneCompConjHom {Γ A L : Subgroup (GLV V)} {m : ℕ} (h : OneCompSetting Γ A L m) :
    ↥A →* MulAut ↥L where
  toFun a := oneCompConjL h a.1 (h.A_le a.2)
  map_one' := MulEquiv.ext fun l => Subtype.ext (by simp [oneCompConjL])
  map_mul' a b := MulEquiv.ext fun l => Subtype.ext (by
    simp only [oneCompConjL, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      Subgroup.coe_mul, Subgroup.coe_mk, Subgroup.coe_mul]
    group)

lemma oneCompConjHom_injective [Finite V] {Γ A L : Subgroup (GLV V)} {m : ℕ}
    (h : OneCompSetting Γ A L m) : Function.Injective (oneCompConjHom h) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  apply Subtype.ext
  show (a : GLV V) = 1
  apply eq_one_of_mem_A_centralizes_L h a.2
  intro l hl
  have h1 : oneCompConjL h a.1 (h.A_le a.2) ⟨l, hl⟩ = ⟨l, hl⟩ := by
    have := congrArg (fun f : MulAut ↥L => f ⟨l, hl⟩) ha
    simpa [oneCompConjHom] using this
  have h2 : (a : GLV V) * l * (a : GLV V)⁻¹ = l := congrArg Subtype.val h1
  exact mul_inv_eq_iff_eq_mul.mp h2

end CFSG.Quasithin.Background.Harris.OrdinaryProofs

end

namespace CFSG.Quasithin.G11.Harris.G2
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem m_le_of_autRank [Finite V] {Γ A L : Subgroup (GLV V)} {m : ℕ}
    (hs : OneCompSetting Γ A L m) {S : Type} [Group S] (e : ↥L ≃* S) {r : ℕ}
    (hr : ∀ B : Subgroup (MulAut S), (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
      (∀ x ∈ B, x * x = 1) → Nat.card B ≤ 2 ^ r) : m ≤ r := by
  let ψ' : ↥A →* MulAut S :=
    (MulAut.congr e).toMonoidHom.comp (CFSG.Quasithin.Background.Harris.OrdinaryProofs.oneCompConjHom hs)
  have hinj' : Function.Injective ψ' :=
    (MulAut.congr e).injective.comp
      (CFSG.Quasithin.Background.Harris.OrdinaryProofs.oneCompConjHom_injective hs)
  have hcard : Nat.card ψ'.range = 2 ^ m := by
    rw [← hs.A_card]
    exact (Nat.card_congr (MonoidHom.ofInjective hinj').toEquiv).symm
  have hcomm : ∀ x ∈ ψ'.range, ∀ y ∈ ψ'.range, x * y = y * x := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    exact hs.A_elem.1.is_comm.comm a b
  have hsq : ∀ x ∈ ψ'.range, x * x = 1 := by
    rintro _ ⟨a, rfl⟩
    rw [← map_mul]
    have := hs.A_elem.2 (a : GLV V) a.2
    have h3 : a * a = 1 := Subtype.ext (by simpa [sq] using this)
    rw [h3, map_one]
  have := hr _ hcomm hsq
  rw [hcard] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

end CFSG.Quasithin.G11.Harris.G2
