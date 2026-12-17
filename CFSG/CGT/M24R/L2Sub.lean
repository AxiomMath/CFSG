module

public import CFSG.CGT.M24R.L2Enum
import Certificates.Kernel.M24L2.L2

public section

namespace CFSG.CGT.M24R

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.CosetTable

@[expose] def T8 : Subgroup N8 := Subgroup.closure (Set.range tGen8)

theorem tw_zero : tw 0 = [] := by decide

theorem tw_two_pow (j : Fin 4) : tw (2 ^ j.val) = [(⟨6 + j.val, by omega⟩, true)] := by
  fin_cases j <;> decide

theorem n8_tw_mem (k : ℕ) : n8 (tw k) ∈ T8 := by
  have key : ∀ l : List (Fin 4),
      n8 (l.flatMap fun j => if k.testBit j.val then [(⟨6 + j.val, by omega⟩, true)] else []) ∈
        T8 := by
    intro l
    induction l with
    | nil => simp [n8_nil]
    | cons j l ih =>
      rw [List.flatMap_cons, n8_append]
      refine T8.mul_mem ?_ ih
      by_cases hj : k.testBit j.val
      · simp only [hj, ite_true]
        exact Subgroup.subset_closure ⟨j, rfl⟩
      · simp [hj, n8_nil]
  exact key (List.finRange 4)

theorem isTab_letTab (l : Fin 10 × Bool) :
    IsTab (letTab l) (n8 [l]) := by
  unfold IsTab
  rw [π8_n8, lift_gPerm_cons]
  simpa using rep_letTab l

theorem tt_size (k : ℕ) (hk : k < 16) : ((mkCtx ()).tt[k]!).size = 16 := by
  rw [ctx_tt hk]
  exact wTab_size _

section T

variable (hcard : Nat.card N8 = 322560)
include hcard

omit hcard in
theorem isTab_tt {k : ℕ} (hk : k < 16) : IsTab (mkCtx ()).tt[k]! (n8 (tw k)) := by
  rw [ctx_tt hk]
  exact isTab_wTab _

omit hcard in
theorem tCheck_spec : (∀ k < 16, ∀ l < 16,
      compT 16 (mkCtx ()).tt[k]! (mkCtx ()).tt[l]! = (mkCtx ()).tt[k ^^^ l]!) ∧
    (∀ k < 16, ∀ l < 16, (mkCtx ()).tt[k]! = (mkCtx ()).tt[l]! → k = l) ∧
    ∀ k < 16, codeOf (mkCtx ()).tt[k]! % 16 = k := by
  have h := CertificateChecks.KernelM24L2.l2_facts.2.2.1
  simp only [tCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun k hk l hl hkl => ?_, h3⟩
  rcases h2 k hk l hl with h | h
  · rw [hkl] at h
    simp at h
  · exact h

theorem tw_mul {k l : ℕ} (hk : k < 16) (hl : l < 16) :
    n8 (tw k) * n8 (tw l) = n8 (tw (k ^^^ l)) := by
  have hkl : k ^^^ l < 16 := Nat.xor_lt_two_pow (n := 4) hk hl
  have h1 := (isTab_tt hk).mul (isTab_tt hl)
  rw [tCheck_spec.1 k hk l hl] at h1
  exact h1.eq_of_eq hcard (isTab_tt hkl)

theorem tw_inj {k l : ℕ} (hk : k < 16) (hl : l < 16) (h : n8 (tw k) = n8 (tw l)) : k = l :=
  tCheck_spec.2.1 k hk l hl
    (((isTab_tt hk).eq_iff hcard (isTab_tt hl) (tt_size k hk) (tt_size l hl)).2 h)

theorem tw_sq {k : ℕ} (hk : k < 16) : n8 (tw k) * n8 (tw k) = 1 := by
  rw [tw_mul hcard hk hk, Nat.xor_self, tw_zero, n8_nil]

theorem mem_T8_iff (x : N8) : x ∈ T8 ↔ ∃ k, k < 16 ∧ x = n8 (tw k) := by
  constructor
  · intro hx
    let S : Subgroup N8 :=
      { carrier := {x | ∃ k, k < 16 ∧ x = n8 (tw k)}
        one_mem' := ⟨0, by norm_num, by rw [tw_zero, n8_nil]⟩
        mul_mem' := by
          rintro _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
          exact ⟨k ^^^ l, Nat.xor_lt_two_pow (n := 4) hk hl, tw_mul hcard hk hl⟩
        inv_mem' := by
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨k, hk, inv_eq_of_mul_eq_one_right (tw_sq hcard hk)⟩ }
    have hle : T8 ≤ S := by
      refine (Subgroup.closure_le S).2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨2 ^ j.val, ?_, ?_⟩
      · have : 2 ^ j.val < 2 ^ 4 := Nat.pow_lt_pow_right (by norm_num) j.isLt
        simpa using this
      · rw [tw_two_pow]
        rfl
    exact hle hx
  · rintro ⟨k, -, rfl⟩
    exact n8_tw_mem k

theorem isTt_iff {X : Table} {x : N8} (hX : IsTab X x) (hXs : X.size = 16) :
    (mkCtx ()).isTt X = true ↔ x ∈ T8 := by
  rw [mem_T8_iff hcard]
  constructor
  · intro h
    have hk : codeOf X % 16 < 16 := Nat.mod_lt _ (by norm_num)
    have h' : X = (mkCtx ()).tt[codeOf X % 16]! := by
      simpa [Ctx8.isTt] using h
    refine ⟨_, hk, ?_⟩
    rw [h'] at hX
    exact hX.eq_of_eq hcard (isTab_tt hk)
  · rintro ⟨k, hk, rfl⟩
    have h1 : X = (mkCtx ()).tt[k]! := (hX.eq_iff hcard (isTab_tt hk) hXs (tt_size k hk)).2 rfl
    have h2 : codeOf X % 16 = k := by rw [h1]; exact tCheck_spec.2.2 k hk
    unfold Ctx8.isTt
    rw [h2, h1, beq_self_eq_true]

theorem T8_normal : T8.Normal := by
  have h := CertificateChecks.KernelM24L2.l2_facts.2.2.2.1
  simp only [tNormCheck, List.all_eq_true, List.mem_finRange, List.mem_range, List.any_eq_true,
    beq_iff_eq, forall_const] at h
  have hconj : ∀ (l : Fin 10 × Bool), ∀ t ∈ T8, n8 [l] * t * (n8 [l])⁻¹ ∈ T8 := by
    rintro ⟨j, b⟩ t ht
    obtain ⟨k, hk, rfl⟩ := (mem_T8_iff hcard t).1 ht
    obtain ⟨l, hl, hkl⟩ := h j b (by cases b <;> simp) k hk
    have e := ((isTab_letTab (j, b)).mul (isTab_tt hk)).eq_of_eq hcard
      (hkl ▸ (isTab_tt hl).mul (isTab_letTab (j, b)))
    rw [e, mul_inv_cancel_right]
    exact n8_tw_mem l
  have hof : ∀ j : Fin 10, n8 [(j, true)] = PresentedGroup.of j := fun j => rfl
  have hofi : ∀ j : Fin 10, n8 [(j, false)] = (PresentedGroup.of j)⁻¹ := by
    intro j
    rw [n8, show FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ from rfl, map_inv]
    rfl
  have hN : ∀ j : Fin 10,
      (PresentedGroup.of j : N8) ∈ Subgroup.normalizer (T8 : Set N8) := by
    intro j
    rw [Subgroup.mem_normalizer_iff]
    intro t
    constructor
    · intro ht
      have := hconj (j, true) t ht
      rwa [hof] at this
    · intro ht
      have := hconj (j, false) _ ht
      rw [hofi] at this
      simpa [mul_assoc] using this
  have htop : Subgroup.normalizer (T8 : Set N8) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← PresentedGroup.closure_range_of]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, rfl⟩
    exact hN j
  exact Subgroup.normalizer_eq_top_iff.1 htop

end T

end CFSG.CGT.M24R
