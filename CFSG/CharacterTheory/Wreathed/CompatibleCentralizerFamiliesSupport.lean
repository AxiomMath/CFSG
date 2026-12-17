module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public noncomputable section

namespace CFSG.Wreathed.CompatibleFamilies

universe u

variable {G : Type u} [Group G]

section Conjugation

theorem conj_mem_conj {Q : Subgroup G} {k q : G} (hq : q ∈ Q) :
    k⁻¹ * q * k ∈ Q.map (MulAut.conj k⁻¹).toMonoidHom := by
  rw [mem_conjMap]
  have hq' : k * (k⁻¹ * q * k) * k⁻¹ = q := by group
  rw [hq']
  exact hq

theorem map_conj_inv_map_conj (Q : Subgroup G) (h : G) :
    (Q.map (MulAut.conj h⁻¹).toMonoidHom).map (MulAut.conj h⁻¹⁻¹).toMonoidHom = Q := by
  rw [conjg_conjg, mul_inv_cancel, conjg_one]

theorem mem_centralizer_conj_iff {Q : Subgroup G} {k g : G} :
    g ∈ Subgroup.centralizer (Q.map (MulAut.conj k⁻¹).toMonoidHom : Set G) ↔
      k * g * k⁻¹ ∈ Subgroup.centralizer (Q : Set G) := by
  simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · intro hg q hq
    have h := hg (k⁻¹ * q * k) (conj_mem_conj hq)
    calc q * (k * g * k⁻¹) = k * ((k⁻¹ * q * k) * g) * k⁻¹ := by group
      _ = k * (g * (k⁻¹ * q * k)) * k⁻¹ := by rw [h]
      _ = k * g * k⁻¹ * q := by group
  · intro hg y hy
    have h := hg (k * y * k⁻¹) (mem_conjMap.mp hy)
    calc y * g = k⁻¹ * ((k * y * k⁻¹) * (k * g * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * g * k⁻¹) * (k * y * k⁻¹)) * k := by rw [h]
      _ = g * y := by group

theorem conj_mem_centralizer_conj {Q : Subgroup G} {k g : G}
    (hg : g ∈ Subgroup.centralizer (Q : Set G)) :
    k⁻¹ * g * k ∈ Subgroup.centralizer (Q.map (MulAut.conj k⁻¹).toMonoidHom : Set G) := by
  rw [mem_centralizer_conj_iff]
  have hg' : k * (k⁻¹ * g * k) * k⁻¹ = g := by group
  rw [hg']
  exact hg

theorem mem_center_conj_iff {Q : Subgroup G} {k y : G} :
    y ∈ Q.map (MulAut.conj k⁻¹).toMonoidHom ⊓
        Subgroup.centralizer (Q.map (MulAut.conj k⁻¹).toMonoidHom : Set G) ↔
      k * y * k⁻¹ ∈ Q ⊓ Subgroup.centralizer (Q : Set G) := by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_conjMap, mem_centralizer_conj_iff]

theorem conj_mem_center_conj {Q : Subgroup G} {k y : G}
    (hy : y ∈ Q ⊓ Subgroup.centralizer (Q : Set G)) :
    k⁻¹ * y * k ∈ Q.map (MulAut.conj k⁻¹).toMonoidHom ⊓
      Subgroup.centralizer (Q.map (MulAut.conj k⁻¹).toMonoidHom : Set G) := by
  rw [mem_center_conj_iff]
  have hy' : k * (k⁻¹ * y * k) * k⁻¹ = y := by group
  rw [hy']
  exact hy

theorem conj_isPGroup {p : ℕ} {Q : Subgroup G} (hQ : IsPGroup p Q) (k : G) :
    IsPGroup p (Q.map (MulAut.conj k⁻¹).toMonoidHom) :=
  hQ.map _

theorem conj_ne_bot {Q : Subgroup G} (hQ : Q ≠ ⊥) (k : G) :
    Q.map (MulAut.conj k⁻¹).toMonoidHom ≠ ⊥ := by
  rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj k⁻¹).injective]
  exact hQ

end Conjugation

section Center

theorem exists_center_orderOf_eq [Finite G] {p : ℕ} [Fact p.Prime] {Q : Subgroup G}
    (hQ : IsPGroup p Q) (hQ1 : Q ≠ ⊥) :
    ∃ y ∈ Q ⊓ Subgroup.centralizer (Q : Set G), orderOf y = p := by
  have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ1
  have hZ : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
  obtain ⟨k, hk⟩ := (hQ.to_subgroup (Subgroup.center Q)).exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    exact (Finite.one_lt_card_iff_nontrivial.mpr hZ).ne' hk
  have hdvd : p ∣ Nat.card (Subgroup.center Q) := by
    rw [hk]
    exact dvd_pow_self p hk0
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine ⟨((z : Q) : G), ⟨(z : Q).2, ?_⟩, ?_⟩
  · change ((z : Q) : G) ∈ Subgroup.centralizer (Q : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨q, hq⟩)
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact hz

end Center

section FourGroup

variable {J J₁ : G}

end FourGroup

section Extension

variable (N : Subgroup G) (lam : N →* ℂˣ)

open scoped Classical in
@[expose] def extend (g : G) : ℂˣ := if h : g ∈ N then lam ⟨g, h⟩ else 1

variable {N lam}

theorem extend_of_mem {g : G} (h : g ∈ N) : extend N lam g = lam ⟨g, h⟩ := dite_eq_left h

theorem extend_coe (v : N) : extend N lam v = lam v := by
  rw [extend_of_mem v.2]

theorem extend_mul {g g' : G} (hg : g ∈ N) (hg' : g' ∈ N) :
    extend N lam (g * g') = extend N lam g * extend N lam g' := by
  rw [extend_of_mem hg, extend_of_mem hg', extend_of_mem (N.mul_mem hg hg'), ← map_mul]
  rfl

theorem extend_conj {h g : G} (hh : h ∈ N) (hg : g ∈ N) :
    extend N lam (h⁻¹ * g * h) = extend N lam g := by
  rw [extend_of_mem hg,
    extend_of_mem (N.mul_mem (N.mul_mem (N.inv_mem hh) hg) hh)]
  have : (⟨h⁻¹ * g * h, N.mul_mem (N.mul_mem (N.inv_mem hh) hg) hh⟩ : N) =
      (⟨h, hh⟩ : N)⁻¹ * ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
  rw [this, map_mul, map_mul, mul_comm, ← mul_assoc, map_inv, mul_inv_cancel, one_mul]

end Extension

section Special

@[expose] def IsSpecial (J : G) (T Q : Subgroup G) : Prop :=
  (J ∈ Q ⊓ Subgroup.centralizer (Q : Set G) ∧
    ∀ y ∈ Q ⊓ Subgroup.centralizer (Q : Set G), orderOf y = 2 → y = J) ∨
  T ≤ Q ⊓ Subgroup.centralizer (Q : Set G)

variable {J : G} {T Q : Subgroup G}

theorem IsSpecial.mem (hJT : J ∈ T) (h : IsSpecial J T Q) : J ∈ Q := by
  rcases h with h | h
  · exact h.1.1
  · exact (h hJT).1

theorem IsSpecial.centralizer_le (hJT : J ∈ T) (h : IsSpecial J T Q) :
    Subgroup.centralizer (Q : Set G) ≤ Subgroup.centralizer {J} :=
  Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (h.mem hJT))

theorem le_centralizer_of_le_center (h : T ≤ Q ⊓ Subgroup.centralizer (Q : Set G)) :
    Q ≤ Subgroup.centralizer (T : Set G) :=
  Subgroup.le_centralizer_iff.mpr (h.trans inf_le_right)

theorem centralizer_le_of_le_center (h : T ≤ Q ⊓ Subgroup.centralizer (Q : Set G)) :
    Subgroup.centralizer (Q : Set G) ≤ Subgroup.centralizer (T : Set G) :=
  Subgroup.centralizer_le (fun _ ht => (h ht).1)

end Special

end CFSG.Wreathed.CompatibleFamilies
