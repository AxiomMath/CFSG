module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Pointwise.Stabilizer`

Lemmas about notions from `Mathlib.Algebra.Pointwise.Stabilizer` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

open scoped Pointwise in
theorem coe_sup_eq_mul {G : Type*} [Group G] (H K : Subgroup G)
    (h : (H : Set G) * K = K * H) : ((H ⊔ K : Subgroup G) : Set G) = H * K := by
  let T : Subgroup G :=
    { carrier := (H : Set G) * K
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        have hbc : b * c ∈ (K : Set G) * H := ⟨b, hb, c, hc, rfl⟩
        rw [← h] at hbc
        obtain ⟨c', hc', b', hb', hcb⟩ := hbc
        have hcb : c' * b' = b * c := hcb
        refine ⟨a * c', H.mul_mem ha hc', b' * d, K.mul_mem hb' hd, ?_⟩
        calc a * c' * (b' * d) = a * (c' * b') * d := by group
          _ = a * (b * c) * d := by rw [hcb]
          _ = a * b * (c * d) := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hba : b⁻¹ * a⁻¹ ∈ (K : Set G) * H := ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩
        rw [← h] at hba
        rw [mul_inv_rev]
        exact hba }
  have hT : H ⊔ K = T := le_antisymm
    (sup_le (fun x hx => ⟨x, hx, 1, K.one_mem, mul_one x⟩)
      (fun x hx => ⟨1, H.one_mem, x, hx, one_mul x⟩))
    (fun x ⟨a, ha, b, hb, hab⟩ => hab ▸ Subgroup.mul_mem_sup ha hb)
  rw [hT]
  rfl

open scoped commutatorElement Pointwise in
open Subgroup in
theorem conj_sup_mem {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {x : G}
    (hH : x ∈ normalizer (H : Set G)) (hK : x ∈ normalizer (K : Set G)) :
    x ∈ normalizer ((H ⊔ K : Subgroup G) : Set G) := by
  refine mem_normalizer_fintype fun y hy => ?_
  have hle : H ⊔ K ≤ (H ⊔ K).comap (MulAut.conj x).toMonoidHom :=
    sup_le (fun h hh => mem_sup_left ((mem_normalizer_iff.1 hH h).1 hh))
      (fun k hk => mem_sup_right ((mem_normalizer_iff.1 hK k).1 hk))
  exact hle hy

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem mem_normalizer_sup_of {A B : Subgroup G} {g : G} (hA : g ∈ normalizer (A : Set G))
    (hB : g ∈ normalizer (B : Set G)) : g ∈ normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hA hB ⊢
  rw [Subgroup.map_sup, hA, hB]

set_option linter.unusedSectionVars false in
theorem y_mem_sup_of_commute {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {g : G} (hg : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  rw [Subgroup.sup_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, B.one_mem, (mul_one x).symm⟩
    · exact ⟨1, A.one_mem, x, hx, (one_mul x).symm⟩
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
    calc a * b * (a' * b') = a * (b * a') * b' := by group
      _ = a * (a' * b) * b' := by rw [← hc a' ha' b hb]
      _ = a * a' * (b * b') := by group
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    have := hc a ha b hb
    calc (a * b)⁻¹ = (b * a)⁻¹ := by rw [this]
      _ = a⁻¹ * b⁻¹ := by group

end

section

open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G]

theorem mem_sup_of_mul_comm {A B : Subgroup G} (h : (A : Set G) * B = B * A) {g : G}
    (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let S : Subgroup G :=
    { carrier := (A : Set G) * B
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        have hba : b * a' ∈ (B : Set G) * A := ⟨b, hb, a', ha', rfl⟩
        rw [← h] at hba
        obtain ⟨a'', ha'', b'', hb'', he⟩ := hba
        refine ⟨a * a'', A.mul_mem ha ha'', b'' * b', B.mul_mem hb'' hb', ?_⟩
        change a * a'' * (b'' * b') = a * b * (a' * b')
        rw [show a * b * (a' * b') = a * (b * a') * b' by group, ← he]
        group
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hba : b⁻¹ * a⁻¹ ∈ (B : Set G) * A := ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, rfl⟩
        rw [← h] at hba
        change (a * b)⁻¹ ∈ (A : Set G) * B
        rwa [mul_inv_rev] }
  have hle : A ⊔ B ≤ S := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩)
  obtain ⟨a, ha, b, hb, he⟩ := hle hg
  exact ⟨a, ha, b, hb, he⟩

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G]

theorem eq_sup_of_coe_eq_mul {N P Q : Subgroup G} (h : (N : Set G) = (P : Set G) * (Q : Set G)) : N = P ⊔ Q := by
  apply le_antisymm
  · intro g hg
    have : g ∈ (P : Set G) * (Q : Set G) := by rw [← h]; exact hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 this
    exact Subgroup.mul_mem_sup hx hy
  · refine sup_le ?_ ?_
    · intro x hx
      have : x * 1 ∈ (P : Set G) * (Q : Set G) := Set.mul_mem_mul hx Q.one_mem
      rw [mul_one, ← h] at this
      exact this
    · intro y hy
      have : 1 * y ∈ (P : Set G) * (Q : Set G) := Set.mul_mem_mul P.one_mem hy
      rw [one_mul, ← h] at this
      exact this

end

section

open scoped Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem coe_sup_of_mul_comm {A B : Subgroup G} (hperm : (A : Set G) * B = B * A) :
    ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := by
  rw [Subgroup.sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx => ?_) Subgroup.subset_closure
  induction hx using Subgroup.closure_induction'' with
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
  | mem _ hx => exact hx
  | inv_mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have h1 : b⁻¹ * a⁻¹ ∈ (B : Set G) * (A : Set G) :=
      Set.mul_mem_mul (B.inv_mem hb) (A.inv_mem ha)
    rw [← hperm] at h1
    simpa [mul_inv_rev] using h1
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    have h1 : b * a' ∈ (B : Set G) * (A : Set G) := Set.mul_mem_mul hb ha'
    rw [← hperm] at h1
    obtain ⟨c, hc, d, hd, hcd⟩ := h1
    have hcd' : c * d = b * a' := hcd
    refine ⟨a * c, A.mul_mem ha hc, d * b', B.mul_mem hd hb', ?_⟩
    calc a * c * (d * b') = a * (c * d) * b' := by group
      _ = a * (b * a') * b' := by rw [hcd']
      _ = a * b * (a' * b') := by group

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem coe_sup_eq_mul_of_mul_comm {H L : Subgroup G} (h : (H : Set G) * L = L * H) :
    ((H ⊔ L : Subgroup G) : Set G) = (H : Set G) * L := by
  rw [Subgroup.sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx => ?_) Subgroup.subset_closure
  induction hx using Subgroup.closure_induction'' with
  | one => exact ⟨1, H.one_mem, 1, L.one_mem, mul_one 1⟩
  | mem _ hx => exact hx
  | inv_mem x hx =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hx
    have : y⁻¹ * x⁻¹ ∈ (L : Set G) * H := Set.mul_mem_mul (L.inv_mem hy) (H.inv_mem hx)
    rw [← h] at this
    simpa using this
  | mul x' x'' _ _ hx hx' =>
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := hx
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := hx'
    have : y₁ * x₂ ∈ (L : Set G) * H := Set.mul_mem_mul hy₁ hx₂
    rw [← h] at this
    obtain ⟨a, ha, b, hb, hab⟩ := this
    have hab' : a * b = y₁ * x₂ := hab
    refine ⟨x₁ * a, H.mul_mem hx₁ ha, b * y₂, L.mul_mem hb hy₂, ?_⟩
    calc x₁ * a * (b * y₂) = x₁ * (a * b) * y₂ := by group
      _ = x₁ * (y₁ * x₂) * y₂ := by rw [hab']
      _ = x₁ * y₁ * (x₂ * y₂) := by group

theorem coe_sup_of_perm {H K : Subgroup G}
    (h : ∀ k ∈ K, ∀ x ∈ H, ∃ x' ∈ H, ∃ k' ∈ K, k * x = x' * k') :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  let M : Subgroup G :=
    { carrier := (H : Set G) * (K : Set G)
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        obtain ⟨c', hc', b', hb', hbc⟩ := h b hb c hc
        refine ⟨a * c', H.mul_mem ha hc', b' * d, K.mul_mem hb' hd, ?_⟩
        calc a * c' * (b' * d) = a * (c' * b') * d := by group
          _ = a * (b * c) * d := by rw [hbc]
          _ = a * b * (c * d) := by group
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain ⟨a', ha', b', hb', hab⟩ := h b⁻¹ (K.inv_mem hb) a⁻¹ (H.inv_mem ha)
        exact ⟨a', ha', b', hb', by rw [mul_inv_rev, hab]⟩ }
  refine le_antisymm ?_ ?_
  · have : H ⊔ K ≤ M := sup_le (fun x hx => ⟨x, hx, 1, K.one_mem, mul_one x⟩)
      (fun x hx => ⟨1, H.one_mem, x, hx, one_mul x⟩)
    exact this
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem mul_comm_sup_of_le {R V C : Subgroup G} (hRC : R ≤ C)
    (hCV : C ≤ Subgroup.normalizer (V : Set G)) :
    ((R ⊔ V : Subgroup G) : Set G) * (C : Set G) =
      (C : Set G) * ((R ⊔ V : Subgroup G) : Set G) := by
  have h1 : ((R ⊔ V : Subgroup G) : Set G) * (C : Set G) = ((C ⊔ V : Subgroup G) : Set G) := by
    apply le_antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (C ⊔ V).mul_mem (sup_le_sup_right hRC V ha) (Subgroup.mem_sup_left hb)
    · rw [sup_comm, Subgroup.coe_mul_of_right_le_normalizer_left V C hCV]
      exact Set.mul_subset_mul_right (SetLike.coe_subset_coe.mpr le_sup_right)
  have h2 : (C : Set G) * ((R ⊔ V : Subgroup G) : Set G) = ((C ⊔ V : Subgroup G) : Set G) := by
    apply le_antisymm
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (C ⊔ V).mul_mem (Subgroup.mem_sup_left ha) (sup_le_sup_right hRC V hb)
    · rw [Subgroup.coe_mul_of_left_le_normalizer_right C V hCV]
      exact Set.mul_subset_mul_left (SetLike.coe_subset_coe.mpr le_sup_right)
  rw [h1, h2]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

set_option linter.unusedSectionVars false in
theorem mem_sup_exists_mul_of_normalizes {H N : Subgroup G} (hH : H ≤ Subgroup.normalizer (N : Set G))
    {x : G} (hx : x ∈ H ⊔ N) : ∃ h ∈ H, ∃ n ∈ N, x = h * n := by
  let S : Subgroup G :=
    { carrier := {x | ∃ h ∈ H, ∃ n ∈ N, x = h * n}
      one_mem' := ⟨1, H.one_mem, 1, N.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, n₁, hn₁, rfl⟩ ⟨h₂, hh₂, n₂, hn₂, rfl⟩
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * n₁ * h₂) * n₂, ?_, by group⟩
        refine N.mul_mem ?_ hn₂
        have := (Subgroup.mem_normalizer_iff.mp (hH (H.inv_mem hh₂)) n₁).mp hn₁
        simpa using this
      inv_mem' := by
        rintro _ ⟨h, hh, n, hn, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, h * n⁻¹ * h⁻¹, ?_, by group⟩
        have := (Subgroup.mem_normalizer_iff.mp (hH hh) n⁻¹).mp (N.inv_mem hn)
        exact this }
  have hle : H ⊔ N ≤ S := sup_le (fun h hh => ⟨h, hh, 1, N.one_mem, by simp⟩)
    (fun n hn => ⟨1, H.one_mem, n, hn, by simp⟩)
  exact hle hx

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_normalizer_sup_of' [Finite G] {H₁ H₂ : Subgroup G} {g : G}
    (h₁ : ∀ x ∈ H₁, g * x * g⁻¹ ∈ H₁ ⊔ H₂) (h₂ : ∀ x ∈ H₂, g * x * g⁻¹ ∈ H₁ ⊔ H₂) :
    g ∈ Subgroup.normalizer ((H₁ ⊔ H₂ : Subgroup G) : Set G) := by
  have hle : H₁ ⊔ H₂ ≤ (H₁ ⊔ H₂).comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
  exact Subgroup.mem_normalizer_fintype fun x hx => hle hx

end

section

variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
theorem covering_quotient_restriction_surjective
    (W M : Subgroup G) [W.Normal] (hsup : W ⊔ M = ⊤) :
    Function.Surjective ((QuotientGroup.mk' W).comp M.subtype) := by
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W y
  obtain ⟨w, hw, m, hm, heq⟩ := Subgroup.mem_sup_of_normal_left.mp
    (show g ∈ W ⊔ M from hsup.symm ▸ Subgroup.mem_top g)
  refine ⟨⟨m, hm⟩, ?_⟩
  have hwq : QuotientGroup.mk' W w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  change QuotientGroup.mk' W m = QuotientGroup.mk' W g
  rw [← heq, map_mul, hwq, one_mul]

end

section

variable {G : Type} [Group G] [Finite G]

theorem mem_normalizer_sup_of_isCyclic {P D E Bo : Subgroup G} (hPB : P ≤ Bo)
    (hBP : Bo ≤ Subgroup.normalizer (P : Set G)) (hDP : D ⊔ P = Bo) (hD : IsCyclic ↥D)
    (hED : E ≤ D) {g : G} (hgB : g ∈ Subgroup.normalizer (Bo : Set G))
    (hgP : g ∈ Subgroup.normalizer (P : Set G)) :
    g ∈ Subgroup.normalizer ((P ⊔ E : Subgroup G) : Set G) := by
  have hDB : D ≤ Bo := hDP ▸ le_sup_left
  set N : Subgroup ↥Bo := P.subgroupOf Bo with hN
  have hNn : N.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPB).mpr hBP
  set π := QuotientGroup.mk' N with hπ
  have hcyc : IsCyclic (↥Bo ⧸ N) := by
    have := hD
    refine isCyclic_of_surjective (π.comp (Subgroup.inclusion hDB)) ?_
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hb : (b : G) ∈ ((D ⊔ P : Subgroup G) : Set G) := by rw [hDP]; exact b.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right D P (hDB.trans hBP)] at hb
    obtain ⟨d, hd, p, hp, hdp⟩ := hb
    refine ⟨⟨d, hd⟩, ?_⟩
    show π ⟨d, hDB hd⟩ = π b
    rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have e : (⟨d, hDB hd⟩ : ↥Bo)⁻¹ * b = ⟨p, hPB hp⟩ := Subtype.ext (by simp [← hdp])
    rw [e]
    exact hp
  set Z := P ⊔ E with hZ
  have hEB : E ≤ Bo := hED.trans hDB
  have hZB : Z ≤ Bo := sup_le hPB hEB
  set Z' := Z.map (MulAut.conj g).toMonoidHom with hZ'
  have hZ'B : Z' ≤ Bo := by
    rw [← Subgroup.mem_normalizer_iff_map_conj_eq.mp hgB]
    exact Subgroup.map_mono hZB
  have hPZ' : P ≤ Z' := by
    rw [← Subgroup.mem_normalizer_iff_map_conj_eq.mp hgP]
    exact Subgroup.map_mono le_sup_left
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  have hcomap : ∀ W : Subgroup G, P ≤ W →
      ((W.subgroupOf Bo).map π).comap π = W.subgroupOf Bo := by
    intro W hPW
    rw [Subgroup.comap_map_eq, hker, sup_eq_left]
    exact fun x hx => Subgroup.mem_subgroupOf.mpr (hPW (Subgroup.mem_subgroupOf.mp hx))
  have hidx : ∀ W : Subgroup G, P ≤ W →
      ((W.subgroupOf Bo).map π).index = (W.subgroupOf Bo).index := by
    intro W hPW
    rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), hcomap W hPW]
  have hcardZ : Nat.card (Z'.subgroupOf Bo) = Nat.card (Z.subgroupOf Bo) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ'B).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZB).toEquiv, hZ',
      Subgroup.card_map_of_injective (MulAut.conj g).injective]
  have hindex : (Z'.subgroupOf Bo).index = (Z.subgroupOf Bo).index := by
    have h1 := (Z'.subgroupOf Bo).card_mul_index
    have h2 := (Z.subgroupOf Bo).card_mul_index
    rw [hcardZ] at h1
    have hpos : 0 < Nat.card (Z.subgroupOf Bo) := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  have heq : (Z'.subgroupOf Bo).map π = (Z.subgroupOf Bo).map π :=
    (IsCyclic.subgroup_eq_iff_index_eq).mpr
      (by rw [hidx Z' hPZ', hidx Z le_sup_left, hindex])
  have h2 : Z'.subgroupOf Bo = Z.subgroupOf Bo := by
    rw [← hcomap Z' hPZ', heq, hcomap Z le_sup_left]
  rw [Subgroup.subgroupOf_inj, inf_eq_left.mpr hZ'B, inf_eq_left.mpr hZB] at h2
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr h2

end

section

variable {Q : Type*} [Group Q]

theorem le_normalizer_sup [Finite Q] {E S T : Subgroup Q}
    (hS : E ≤ Subgroup.normalizer (S : Set Q)) (hT : E ≤ Subgroup.normalizer (T : Set Q)) :
    E ≤ Subgroup.normalizer ((S ⊔ T : Subgroup Q) : Set Q) := by
  intro e he
  have hconj : ∀ U : Subgroup Q, e ∈ Subgroup.normalizer (U : Set Q) →
      U.map (MulAut.conj e).toMonoidHom ≤ U := by
    rintro U hU _ ⟨u, hu, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hU u).mp hu
  refine Subgroup.mem_normalizer_fintype fun x hx => ?_
  have h1 : (S ⊔ T).map (MulAut.conj e).toMonoidHom ≤ S ⊔ T := by
    rw [Subgroup.map_sup]
    exact sup_le_sup (hconj S (hS he)) (hconj T (hT he))
  exact h1 ⟨x, hx, rfl⟩

end

section

universe groupUniverse

theorem exists_pow_mem_sup_of_pow_mem {Γ : Type*} [Group Γ] {D J : Subgroup Γ}
    (hDJ : D ≤ Subgroup.normalizer (J : Set Γ)) (hD : ∀ d ∈ D, ∃ k : ℕ, d ^ 2 ^ k ∈ J) :
    ∀ y ∈ D ⊔ J, ∃ k : ℕ, y ^ 2 ^ k ∈ J := by
  intro y hy
  have hy' : y ∈ (↑(D ⊔ J) : Set Γ) := hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right D J hDJ] at hy'
  obtain ⟨d, hd, j, hj, rfl⟩ := hy'
  obtain ⟨k, hk⟩ := hD d hd
  refine ⟨k, ?_⟩
  have key : ∀ n : ℕ, ∃ j' ∈ J, (d * j) ^ n = d ^ n * j' := by
    intro n
    induction n with
    | zero => exact ⟨1, J.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨j', hj', hn⟩ := ih
      have hconj : d⁻¹ * j' * d ∈ J := by
        have := (Subgroup.mem_normalizer_iff.mp (hDJ (D.inv_mem hd)) j').mp hj'
        simpa using this
      refine ⟨d⁻¹ * j' * d * j, J.mul_mem hconj hj, ?_⟩
      rw [pow_succ, hn, pow_succ]
      group
  obtain ⟨j', hj', h⟩ := key (2 ^ k)
  rw [h]
  exact J.mul_mem hk hj'

open scoped Pointwise in
/-- The pointwise product of a normal subgroup with any subgroup is their join. -/
lemma mul_eq_sup_of_normal {G : Type u} [Group G] (A B : Subgroup G)
    (hA : A.Normal) : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := by
  apply le_antisymm
  · intro x hx
    change x ∈ A ⊔ B at hx
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction'' ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with hyA | hyB
      · exact Set.mem_mul.mpr ⟨y, hyA, 1, B.one_mem, mul_one y⟩
      · exact Set.mem_mul.mpr ⟨1, A.one_mem, y, hyB, one_mul y⟩
    · intro x hx
      rcases hx with hxA | hxB
      · exact Set.mem_mul.mpr ⟨x⁻¹, A.inv_mem hxA, 1, B.one_mem, mul_one x⁻¹⟩
      · exact Set.mem_mul.mpr ⟨1, A.one_mem, x⁻¹, B.inv_mem hxB, one_mul x⁻¹⟩
    · exact Set.mem_mul.mpr ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
    · intro a b hx hy ha hb
      rcases (Set.mem_mul).1 ha with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases (Set.mem_mul).1 hb with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      refine Set.mem_mul.mpr ⟨a₁ * (b₁ * a₂ * b₁⁻¹), ?_, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
      · exact A.mul_mem ha₁ (hA.conj_mem a₂ ha₂ b₁)
      · group
  · intro x hx
    rcases (Set.mem_mul).1 hx with ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

theorem sup_eq_top_of_map_eq_top {Y : Type} [Group Y] {Y₂ H : Subgroup Y}
    [Y₂.Normal] (h : Subgroup.map (QuotientGroup.mk' Y₂) H = ⊤) : H ⊔ Y₂ = ⊤ := by
  have h1 : Subgroup.comap (QuotientGroup.mk' Y₂)
      (Subgroup.map (QuotientGroup.mk' Y₂) H) = ⊤ := by
    rw [h, Subgroup.comap_top]
  rw [QuotientGroup.comap_map_mk' Y₂ H, sup_comm] at h1
  exact h1

theorem sup_normal_eq_top_of_quotient_map_eq_top
    {GroupType : Type groupUniverse} [Group GroupType]
    (normal subgroup : Subgroup GroupType) [normal.Normal]
    (mapped_top : subgroup.map (QuotientGroup.mk' normal) = ⊤) : subgroup ⊔ normal = ⊤ := by
  have equal := congrArg (Subgroup.comap (QuotientGroup.mk' normal)) mapped_top
  simpa only [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] using equal

section

open Pointwise
variable {U : Type*} [Group U]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem coe_mul_eq_univ_iff_sup_eq_top {A V : Subgroup U} [A.Normal] :
    (A : Set U) * (V : Set U) = Set.univ ↔ A ⊔ V = ⊤ := by
  rw [← Subgroup.normal_mul A V, Subgroup.coe_eq_univ]

end

section

open scoped Pointwise
variable {G : Type u} [Group G]

theorem sup_eq_of_mul_eq {H O C : Subgroup G} (hOH : O ≤ H) (hCH : C ≤ H)
    (h : (O : Set G) * (C : Set G) = H) : O ⊔ C = H := by
  apply le_antisymm (sup_le hOH hCH)
  intro g hg
  have hg' : g ∈ (O : Set G) * (C : Set G) := by
    rw [h]
    exact hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg'
  exact Subgroup.mul_mem_sup ha hb

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem sup_supp {B T : Subgroup G} (h : (T : Set G) * (B : Set G) = (B : Set G) * (T : Set G)) :
    ∀ x ∈ B ⊔ T, ∃ d ∈ B, ∃ c ∈ T, x = d * c := by
  let K : Subgroup G :=
    { carrier := (B : Set G) * (T : Set G)
      one_mem' := ⟨1, B.one_mem, 1, T.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨b, hb, t, ht, rfl⟩ ⟨b', hb', t', ht', rfl⟩
        have : t * b' ∈ (T : Set G) * (B : Set G) := ⟨t, ht, b', hb', rfl⟩
        rw [h] at this
        obtain ⟨b'', hb'', t'', ht'', he⟩ := this
        refine ⟨b * b'', B.mul_mem hb hb'', t'' * t', T.mul_mem ht'' ht', ?_⟩
        calc b * b'' * (t'' * t') = b * (b'' * t'') * t' := by simp [mul_assoc]
          _ = b * (t * b') * t' := by rw [show b'' * t'' = t * b' from he]
          _ = _ := by simp [mul_assoc]
      inv_mem' := by
        rintro _ ⟨b, hb, t, ht, rfl⟩
        have : t⁻¹ * b⁻¹ ∈ (T : Set G) * (B : Set G) := ⟨t⁻¹, T.inv_mem ht, b⁻¹, B.inv_mem hb, rfl⟩
        rw [h] at this
        obtain ⟨b'', hb'', t'', ht'', he⟩ := this
        exact ⟨b'', hb'', t'', ht'', by rw [mul_inv_rev]; exact he⟩ }
  have : B ⊔ T ≤ K := sup_le (fun b hb => ⟨b, hb, 1, T.one_mem, by simp⟩)
    (fun t ht => ⟨1, B.one_mem, t, ht, by simp⟩)
  intro x hx
  obtain ⟨b, hb, t, ht, he⟩ := this hx
  exact ⟨b, hb, t, ht, he.symm⟩

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {G : Type} [Group G]

theorem mem_sup_mul {H K : Subgroup G}
    (h : (H : Set G) * K = K * H) {g : G} (hg : g ∈ H ⊔ K) : ∃ a ∈ H, ∃ b ∈ K, g = a * b := by
  let S : Subgroup G :=
    { carrier := (H : Set G) * K
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        have hbc : b * c ∈ (K : Set G) * H := ⟨b, hb, c, hc, rfl⟩
        rw [← h] at hbc
        obtain ⟨c', hc', b', hb', hcb⟩ := hbc
        have hcb : c' * b' = b * c := hcb
        refine ⟨a * c', H.mul_mem ha hc', b' * d, K.mul_mem hb' hd, ?_⟩
        calc a * c' * (b' * d) = a * (c' * b') * d := by group
          _ = a * (b * c) * d := by rw [hcb]
          _ = a * b * (c * d) := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hba : b⁻¹ * a⁻¹ ∈ (K : Set G) * H := ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩
        rw [← h] at hba
        show (a * b)⁻¹ ∈ (H : Set G) * K
        rw [_root_.mul_inv_rev]
        exact hba }
  have hle : H ⊔ K ≤ S := sup_le (fun x hx => ⟨x, hx, 1, K.one_mem, mul_one x⟩)
    (fun x hx => ⟨1, H.one_mem, x, hx, one_mul x⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hle hg
  exact ⟨a, ha, b, hb, hab.symm⟩

end

end

end CFSG

end

namespace CFSG.GorensteinWalter
universe u
open CFSG
open scoped Pointwise

/-- The join of a normal subgroup with a subgroup has cardinality dividing the
product of the cardinalities. -/
public lemma _root_.CFSG.GorensteinWalter.card_sup_dvd_card_mul_local {G : Type u} [Group G] [Finite G]
    (A B : Subgroup G) (hA : A.Normal) :
    Nat.card (↥(A ⊔ B)) ∣ Nat.card (↥A) * Nat.card (↥B) := by
  have hset : ((A ⊔ B : Subgroup G) : Set G) = (B : Set G) * (A : Set G) := by
    have h1 : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) :=
      mul_eq_sup_of_normal A B hA
    have h2 : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G) := by
      apply le_antisymm
      · intro x hx
        rcases (Set.mem_mul).1 hx with ⟨a, ha, b, hb, rfl⟩
        refine Set.mem_mul.mpr ⟨b, hb, b⁻¹ * a * b, by simpa using hA.conj_mem a ha b⁻¹, ?_⟩
        group
      · intro x hx
        rcases (Set.mem_mul).1 hx with ⟨b, hb, a, ha, rfl⟩
        refine Set.mem_mul.mpr ⟨b * a * b⁻¹, hA.conj_mem a ha b, b, hb, ?_⟩
        group
    exact h1.trans h2
  have h1 : Nat.card ((B : Set G) * (A : Set G)) =
      Nat.card ↥A * Nat.card ((B : Set G).image (QuotientGroup.mk' A)) :=
    Subgroup.card_mul_eq_card_subgroup_mul_card_quotient (s := A) (t := (B : Set G))
  have h2 : Nat.card ((B : Set G).image (QuotientGroup.mk' A)) =
      Nat.card (B.map (QuotientGroup.mk' A)) := by
    rfl
  have h3 : Nat.card (B.map (QuotientGroup.mk' A)) ∣ Nat.card ↥B :=
    Subgroup.card_map_dvd (f := QuotientGroup.mk' A) (H := B)
  calc
    Nat.card (↥(A ⊔ B)) = Nat.card (((A ⊔ B : Subgroup G) : Set G)) := rfl
    _ = Nat.card ((B : Set G) * (A : Set G)) := by rw [hset]
    _ = Nat.card ↥A * Nat.card ((B : Set G).image (QuotientGroup.mk' A)) := h1
    _ = Nat.card ↥A * Nat.card (B.map (QuotientGroup.mk' A)) := by rw [h2]
    _ ∣ Nat.card ↥A * Nat.card ↥B := Nat.mul_dvd_mul_left (Nat.card ↥A) h3

end CFSG.GorensteinWalter
