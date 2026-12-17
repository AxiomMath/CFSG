module

public import CFSG.ClassicalInvolution.TwoGroupCase.TightEmbedding
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.ClassicalInvolution

open CFSG.Open
open scoped Pointwise

universe u

variable {G : Type u} [Group G]

section SylowOf

variable [Finite G]

omit [Finite G] in
theorem IsSylow2Of.exists_sylow {P A : Subgroup G} (h : IsSylow2Of P A) :
    ∃ T : Sylow 2 A, (T : Subgroup A).map A.subtype = P := by
  have hP' : IsPGroup 2 (P.subgroupOf A) := h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe h.1).symm
  refine ⟨⟨P.subgroupOf A, hP', fun {Q} hQ hle => ?_⟩, Subgroup.map_subgroupOf_eq_of_le h.1⟩
  have h1 : IsPGroup 2 (Q.map A.subtype) := hQ.map A.subtype
  have h2 : P ≤ Q.map A.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le h.1]
    exact Subgroup.map_mono hle
  have h3 := h.2.2 _ (Subgroup.map_subtype_le Q) h1 h2
  rw [← Subgroup.comap_map_eq_self_of_injective A.subtype_injective Q, h3]
  rfl

theorem IsSylow2Of.card_eq {P A : Subgroup G} (h : IsSylow2Of P A) :
    Nat.card P = 2 ^ (Nat.card A).factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, rfl⟩ := h.exists_sylow
  rw [Nat.card_congr (Subgroup.equivMapOfInjective _ A.subtype A.subtype_injective).toEquiv.symm]
  exact T.card_eq_multiplicity

theorem card_le_of_isPGroup_le {P A : Subgroup G} (hP : IsPGroup 2 P) (hPA : P ≤ A) :
    Nat.card P ≤ 2 ^ (Nat.card A).factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP' : IsPGroup 2 (P.subgroupOf A) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPA).symm
  obtain ⟨T, hT⟩ := hP'.exists_le_sylow
  have h1 : Nat.card (P.subgroupOf A) ≤ Nat.card T := Subgroup.card_le_of_le hT
  rw [T.card_eq_multiplicity] at h1
  rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPA).toEquiv] at h1

theorem isSylow2Of_of_card {P A : Subgroup G} (hPA : P ≤ A) (hP : IsPGroup 2 P)
    (hc : 2 ^ (Nat.card A).factorization 2 ≤ Nat.card P) : IsSylow2Of P A :=
  ⟨hPA, hP, fun _ hP'A hP'2 hle =>
    (Subgroup.eq_of_le_of_card_ge hle ((card_le_of_isPGroup_le hP'2 hP'A).trans hc)).symm⟩

omit [Finite G] in
theorem exists_isSylow2Of_ge {P A : Subgroup G} (hP : IsPGroup 2 P) (hPA : P ≤ A) :
    ∃ P' : Subgroup G, IsSylow2Of P' A ∧ P ≤ P' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP' : IsPGroup 2 (P.subgroupOf A) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPA).symm
  obtain ⟨T, hT⟩ := hP'.exists_le_sylow
  refine ⟨(T : Subgroup A).map A.subtype, isSylow2Of_map_subtype T, ?_⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hPA]
  exact Subgroup.map_mono hT

theorem IsSylow2Of.nonempty_mulEquiv {P Q A : Subgroup G} (hP : IsSylow2Of P A)
    (hQ : IsSylow2Of Q A) : Nonempty (P ≃* Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T₁, rfl⟩ := hP.exists_sylow
  obtain ⟨T₂, rfl⟩ := hQ.exists_sylow
  exact ⟨(Subgroup.equivMapOfInjective (T₁ : Subgroup A) A.subtype A.subtype_injective).symm.trans
    ((Sylow.equiv T₁ T₂).trans
      (Subgroup.equivMapOfInjective (T₂ : Subgroup A) A.subtype A.subtype_injective))⟩

omit [Finite G] in
theorem nonempty_mulEquiv_conjSubgroup (g : G) (A : Subgroup G) :
    Nonempty (A ≃* conjSubgroup g A) :=
  ⟨MulEquiv.subgroupMap (MulAut.conj g) A⟩

end SylowOf

section Products

variable {M A B : Subgroup G}

theorem exists_mul_of_natCard_eq [Finite G] (hA : A ≤ M) (hB : B ≤ M) (hAB : A ⊓ B = ⊥)
    (hcard : Nat.card M = Nat.card A * Nat.card B) : ∀ m ∈ M, ∃ a ∈ A, ∃ b ∈ B, m = a * b := by
  let f : A × B → M := fun p => ⟨(p.1 : G) * p.2, M.mul_mem (hA p.1.2) (hB p.2.2)⟩
  have hinj : Function.Injective f := fun p p' hpp =>
    mul_injective_of_inf_eq_bot hAB (congrArg Subtype.val hpp)
  have hbij : Function.Bijective f :=
    hinj.bijective_of_nat_card_le (by rw [Nat.card_prod, hcard])
  intro m hm
  obtain ⟨p, hp⟩ := hbij.2 ⟨m, hm⟩
  exact ⟨p.1, p.1.2, p.2, p.2.2, (congrArg Subtype.val hp).symm⟩

theorem nonempty_mulEquiv_of_complements [Finite G] {C : Subgroup G} (hAM : A ≤ M) (hBM : B ≤ M)
    (hCM : C ≤ M) (hBn : M ≤ Subgroup.normalizer (B : Set G)) (hAB : A ⊓ B = ⊥)
    (hCB : C ⊓ B = ⊥) (hA : Nat.card M = Nat.card A * Nat.card B)
    (hC : Nat.card M = Nat.card C * Nat.card B) : Nonempty (A ≃* C) := by
  have : (B.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hBM).mpr hBn
  have key : ∀ {X : Subgroup G}, X ≤ M → X ⊓ B = ⊥ → Nat.card M = Nat.card X * Nat.card B →
      Nonempty (X ≃* (M ⧸ B.subgroupOf M)) := by
    intro X hXM hXB hX
    let f : X →* M ⧸ B.subgroupOf M :=
      (QuotientGroup.mk' (B.subgroupOf M)).comp (Subgroup.inclusion hXM)
    have hinj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have h1 : Subgroup.inclusion hXM x ∈ B.subgroupOf M := (QuotientGroup.eq_one_iff _).mp hx
      have h2 : (x : G) ∈ X ⊓ B := ⟨x.2, h1⟩
      rw [hXB, Subgroup.mem_bot] at h2
      exact Subgroup.mem_bot.mpr (Subtype.ext h2)
    have hcard : Nat.card (M ⧸ B.subgroupOf M) = Nat.card X := by
      have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf M)
      have h4 : Nat.card (B.subgroupOf M) = Nat.card B :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBM).toEquiv
      rw [h4, hX] at h3
      exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h3).symm
    have hbij : Function.Bijective f := hinj.bijective_of_nat_card_le hcard.le
    exact ⟨MulEquiv.ofBijective f hbij⟩
  obtain ⟨e₁⟩ := key hAM hAB hA
  obtain ⟨e₂⟩ := key hCM hCB hC
  exact ⟨e₁.trans e₂.symm⟩

theorem nonempty_mulEquiv_prod (hA : A ≤ M) (hB : B ≤ M) (hAB : A ⊓ B = ⊥)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hM : ∀ m ∈ M, ∃ a ∈ A, ∃ b ∈ B, m = a * b) :
    Nonempty (M ≃* A × B) := by
  let f : A × B →* M := (Subgroup.inclusion hA).noncommCoprod (Subgroup.inclusion hB)
    (fun a b => Subtype.ext (hcomm a a.2 b b.2))
  have hf : Function.Bijective f := by
    refine ⟨fun p p' hpp => mul_injective_of_inf_eq_bot hAB (congrArg Subtype.val hpp), ?_⟩
    rintro ⟨m, hm⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hM m hm
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact ⟨(MulEquiv.ofBijective f hf).symm⟩

theorem mul_conj_comm_of_commute {t u r : G} (h : (t⁻¹ * r * t) * u = u * (t⁻¹ * r * t)) :
    r * (t * u * t⁻¹) = (t * u * t⁻¹) * r := by
  calc r * (t * u * t⁻¹) = t * ((t⁻¹ * r * t) * u) * t⁻¹ := by group
    _ = t * (u * (t⁻¹ * r * t)) * t⁻¹ := by rw [h]
    _ = (t * u * t⁻¹) * r := by group

theorem exists_mul_self_ne_one_or_natCard_eq_two {R : Subgroup G} (hR1 : R ≠ ⊥)
    (hU : ∀ x ∈ R, ∀ y ∈ R, orderOf x = 2 → orderOf y = 2 → x = y) :
    (∃ r ∈ R, r * r ≠ 1) ∨ Nat.card R = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h : ∃ r ∈ R, r * r ≠ 1
  · exact Or.inl h
  · right
    push Not at h
    have hord : ∀ r ∈ R, r ≠ 1 → orderOf r = 2 := fun r hr hr1 =>
      orderOf_eq_prime (by rw [pow_two]; exact h r hr) hr1
    obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hR1
    rw [Nat.card_eq_two_iff' (1 : R)]
    refine ⟨x, hx1, fun y hy => ?_⟩
    have hxo : orderOf (x : G) = 2 := hord x x.2 fun h1 => hx1 (Subtype.ext h1)
    have hyo : orderOf (y : G) = 2 := hord y y.2 fun h1 => hy (Subtype.ext h1)
    exact Subtype.ext (hU y y.2 x x.2 hyo hxo)

end Products

end CFSG.ClassicalInvolution
