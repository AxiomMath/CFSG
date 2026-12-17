module

public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Defs.Basic
public import Init.Core
public import Init.Data.AC
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.SimpLemmas
import CFSG.Shared.Mathlib.GroupTheory.NoncommCoprod
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Subgroup.Simple`

Lemmas about notions from `Mathlib.GroupTheory.Subgroup.Simple` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem a10t1_sub_simple_normal {Y : Type*} [Group Y] {A S : Subgroup Y} (hA : IsSimpleGroup ↥A)
    (hSA : S ≤ A) (hS : ∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S) : S = ⊥ ∨ S = A := by
  have hN : (S.subgroupOf A).Normal :=
    (Subgroup.normal_subgroupOf_iff hSA).2 (fun s a hs ha => hS a ha s hs)
  have := hN
  rcases hA.eq_bot_or_eq_top_of_normal (S.subgroupOf A) with h | h
  · left
    rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, inf_of_le_left hSA] at h
    exact h
  · right
    exact le_antisymm hSA (Subgroup.subgroupOf_eq_top.1 h)

theorem center_trivial_of_simple {K : Type} [Group K] (hs : IsSimpleGroup K)
    (hnab : ∃ a b : K, a * b ≠ b * a) : ∀ k : K, (∀ g : K, g * k = k * g) → k = 1 := by
  intro k hk
  by_contra hk1
  have := hs
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center K) with h | h
  · have hmem : k ∈ Subgroup.center K := Subgroup.mem_center_iff.2 hk
    rw [h, Subgroup.mem_bot] at hmem
    exact hk1 hmem
  · obtain ⟨a, b, hab⟩ := hnab
    have ha : a ∈ Subgroup.center K := h ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.1 ha b).symm

theorem centerless_of_simple {S : Type*} [Group S] (hs : IsSimpleGroup S)
    (hna : ∃ a b : S, a * b ≠ b * a) : ∀ s : S, (∀ t : S, s * t = t * s) → s = 1 := by
  intro s hs'
  have := hs
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) with h | h
  · have hm : s ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr fun t => (hs' t).symm
    rw [h] at hm
    exact (Subgroup.mem_bot).mp hm
  · exfalso
    obtain ⟨a, b, hab⟩ := hna
    have ha : a ∈ Subgroup.center S := h ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp ha b).symm

open Subgroup in
theorem commute_of_le_sup {G : Type*} [Group G] {A B : Subgroup G} {x : G}
    (hA : ∀ a ∈ A, x * a = a * x) (hB : ∀ b ∈ B, x * b = b * x) {y : G} (hy : y ∈ A ⊔ B) :
    x * y = y * x := by
  have h : A ⊔ B ≤ centralizer ({x} : Set G) := sup_le
    (fun a ha => mem_centralizer_singleton_iff.mpr (hA a ha).symm)
    (fun b hb => mem_centralizer_singleton_iff.mpr (hB b hb).symm)
  exact (mem_centralizer_singleton_iff.mp (h hy)).symm

theorem commute_sup_right {G : Type*} [Group G] {A B C : Subgroup G}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, Commute x y) (hAC : ∀ x ∈ A, ∀ y ∈ C, Commute x y) :
    ∀ x ∈ A, ∀ y ∈ B ⊔ C, Commute x y := by
  intro x hx y hy
  have h1 : B ≤ Subgroup.centralizer ({x} : Set G) := by
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.2 (hAB x hx y hy).symm.eq
  have h2 : C ≤ Subgroup.centralizer ({x} : Set G) := by
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.2 (hAC x hx y hy).symm.eq
  exact (Subgroup.mem_centralizer_singleton_iff.1 (sup_le h1 h2 hy)).symm

theorem conj_injective_of_isSimpleGroup {S : Type} [Group S] (hS : IsSimpleGroup S)
    (hnc : ∃ a b : S, a * b ≠ b * a) : Function.Injective (MulAut.conj : S →* MulAut S) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hc : g ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro x
    have h1 : g * x * g⁻¹ = x := by
      have := congrArg (fun φ : MulAut S => φ x) hg
      simpa [MulAut.conj_apply] using this
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center S) with h | h
  · rw [h] at hc
    exact Subgroup.mem_bot.mp hc
  · exfalso
    obtain ⟨a, b, hab⟩ := hnc
    have ha : a ∈ Subgroup.center S := by
      rw [h]
      exact Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp ha b).symm

theorem conj_injective_of_nonab {X : Type} [Group X] [IsSimpleGroup X]
    (hnab : ∃ a b : X, a * b ≠ b * a) : Function.Injective (MulAut.conj : X →* MulAut X) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MulAut.conj : X →* MulAut X).ker with h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    have hb : MulAut.conj b = 1 := (MonoidHom.mem_ker).mp (h ▸ Subgroup.mem_top b)
    have := congrArg (fun φ : MulAut X => φ a) hb
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    apply hab
    calc a * b = b * a * b⁻¹ * b := by rw [this]
      _ = b * a := by group

theorem conj_injective_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hnc : ∃ x y : G, x * y ≠ y * x) : Function.Injective (MulAut.conj : G →* MulAut G) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases Subgroup.Normal.eq_bot_or_eq_top (MulAut.conj : G →* MulAut G).ker with h | h
  · exact h
  · exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : x ∈ (MulAut.conj : G →* MulAut G).ker := h ▸ Subgroup.mem_top x
    have h1 := congrArg (fun α : MulAut G => α y) (MonoidHom.mem_ker.mp hx)
    simp only [MulAut.conj_apply, MulAut.one_apply] at h1
    apply hxy
    calc x * y = x * y * x⁻¹ * x := by group
      _ = y * x := by rw [h1]

open scoped commutatorElement in
open Subgroup in
theorem conj_mem_sup_of_normalizer {G : Type*} [Group G] {H K : Subgroup G} {g : G}
    (hH : g ∈ normalizer (H : Set G)) (hK : g ∈ normalizer (K : Set G)) {x : G} (hx : x ∈ H ⊔ K) :
    g * x * g⁻¹ ∈ H ⊔ K := by
  rw [Subgroup.sup_eq_closure] at hx ⊢
  refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ closure ((H : Set G) ∪ K))
    ?_ ?_ ?_ ?_ hx
  · rintro y (hy | hy)
    · exact Subgroup.subset_closure (Or.inl ((mem_normalizer_iff.mp hH y).mp hy))
    · exact Subgroup.subset_closure (Or.inr ((mem_normalizer_iff.mp hK y).mp hy))
  · simp
  · intro a b _ _ ha hb
    have := mul_mem ha hb
    simpa [mul_assoc] using this
  · intro a _ ha
    have := inv_mem ha
    simpa [mul_assoc] using this

theorem eq_of_normalized_of_simple {G : Type*} [Group G] {P K : Subgroup G} [IsSimpleGroup ↥P]
    (hKP : K ≤ P) (hnorm : ∀ p ∈ P, ∀ k ∈ K, p * k * p⁻¹ ∈ K) (hne : K ≠ ⊥) : K = P := by
  have hN : (K.subgroupOf P).Normal := ⟨fun k hk p => by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    exact hnorm p p.2 k hk⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (K.subgroupOf P) with h | h
  · exfalso
    apply hne
    rw [Subgroup.eq_bot_iff_forall]
    intro k hk
    have : (⟨k, hKP hk⟩ : ↥P) ∈ K.subgroupOf P := hk
    rw [h, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · exact le_antisymm hKP (Subgroup.subgroupOf_eq_top.1 h)

theorem eq_one_of_central_simple {Y : Type} [Group Y] (hs : IsSimpleGroup Y)
    (hn : ∃ a b : Y, a * b ≠ b * a) {z : Y} (hz : ∀ g : Y, g * z = z * g) : z = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with hb | ht
  · have : z ∈ Subgroup.center Y := Subgroup.mem_center_iff.2 hz
    rw [hb] at this
    exact this
  · exfalso
    obtain ⟨a, b, hab⟩ := hn
    apply hab
    have : a ∈ Subgroup.center Y := by rw [ht]; exact Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 this b).symm

theorem eq_one_of_forall_comm_of_simple {M : Type} [Group M] [IsSimpleGroup M]
    (h : ∃ a b : M, a * b ≠ b * a) {t : M} (ht : ∀ s : M, s * t = t * s) : t = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center M) with hb | htop
  · have : t ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr fun s => by rw [ht s]
    rw [hb, Subgroup.mem_bot] at this
    exact this
  · obtain ⟨a, b, hab⟩ := h
    exfalso
    apply hab
    have : b ∈ Subgroup.center M := by rw [htop]; trivial
    exact Subgroup.mem_center_iff.mp this a

theorem eq_one_of_forall_commute_of_simple {A : Type} [Group A] [IsSimpleGroup A]
    (hna : ∃ a b : A, a * b ≠ b * a) {u : A} (h : ∀ b : A, u * b = b * u) : u = 1 := by
  have hu : u ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr (fun g => (h g).symm)
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center A) with hc | hc
  · rw [hc, Subgroup.mem_bot] at hu
    exact hu
  · exfalso
    obtain ⟨p, q, hpq⟩ := hna
    have hp : p ∈ Subgroup.center A := by
      rw [hc]
      exact Subgroup.mem_top p
    exact hpq (Subgroup.mem_center_iff.mp hp q).symm

theorem exists_mul_eq_of_mem_sup_of_commute {G : Type*} [Group G] {H N : Subgroup G}
    (hc : ∀ h ∈ H, ∀ n ∈ N, Commute h n) {x : G} (hx : x ∈ H ⊔ N) :
    ∃ h ∈ H, ∃ n ∈ N, h * n = x := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y (hy | hy)
    · exact ⟨y, hy, 1, N.one_mem, mul_one y⟩
    · exact ⟨1, H.one_mem, y, hy, one_mul y⟩
  · exact ⟨1, H.one_mem, 1, N.one_mem, mul_one 1⟩
  · rintro _ _ _ _ ⟨h₁, hh₁, n₁, hn₁, rfl⟩ ⟨h₂, hh₂, n₂, hn₂, rfl⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, n₁ * n₂, N.mul_mem hn₁ hn₂, ?_⟩
    have hcomm : h₂ * n₁ = n₁ * h₂ := (hc h₂ hh₂ n₁ hn₁).eq
    calc h₁ * h₂ * (n₁ * n₂) = h₁ * (h₂ * n₁) * n₂ := by simp only [mul_assoc]
      _ = h₁ * (n₁ * h₂) * n₂ := by rw [hcomm]
      _ = h₁ * n₁ * (h₂ * n₂) := by simp only [mul_assoc]
  · rintro _ _ ⟨h, hh, n, hn, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, n⁻¹, N.inv_mem hn, ?_⟩
    rw [mul_inv_rev]
    exact (hc h hh n hn).inv_inv.eq

theorem exists_mul_of_mem_sup_normal {G : Type*} [Group G] {N H : Subgroup G} [N.Normal] {x : G}
    (hx : x ∈ N ⊔ H) : ∃ n ∈ N, ∃ h ∈ H, n * h = x := by
  have hx' : x ∈ ((N ⊔ H : Subgroup G) : Set G) := hx
  rw [Subgroup.normal_mul] at hx'
  obtain ⟨n, hn, h, hh, rfl⟩ := hx'
  exact ⟨n, hn, h, hh, rfl⟩

open Subgroup in
theorem exists_mul_of_sup {X : Type*} [Group X] {N H : Subgroup X}
    (h : H ≤ normalizer (N : Set X)) {x : X} (hx : x ∈ N ⊔ H) : ∃ n ∈ N, ∃ k ∈ H, x = n * k := by
  have h1 : x ∈ ((N ⊔ H : Subgroup X) : Set X) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left N H h] at h1
  obtain ⟨n, hn, k, hk, hnk⟩ := h1
  exact ⟨n, hn, k, hk, hnk.symm⟩

theorem exists_mul_of_sup_eq_top {V : Type*} [Group V] (hc : ∀ a b : V, a * b = b * a)
    {A B : Subgroup V} (hsup : A ⊔ B = ⊤) (v : V) : ∃ a ∈ A, ∃ b ∈ B, a * b = v := by
  let _ : CommGroup V := { ‹Group V› with mul_comm := hc }
  have hv : v ∈ A ⊔ B := by
    rw [hsup]
    exact Subgroup.mem_top v
  exact Subgroup.mem_sup.mp hv

open Subgroup in
theorem gmh_exists_mul_of_mem_sup {H : Type*} [Group H] {P N : Subgroup H}
    (hPN : P ≤ normalizer (N : Set H)) {y : H} (hy : y ∈ P ⊔ N) :
    ∃ a ∈ P, ∃ b ∈ N, a * b = y := by
  have hy' : y ∈ ((P ⊔ N : Subgroup H) : Set H) := hy
  rw [coe_mul_of_left_le_normalizer_right P N hPN] at hy'
  exact Set.mem_mul.mp hy'

theorem hj_exists_mul_of_mem_sup {Γ : Type*} [Group Γ] (K₁ K₂ : Subgroup Γ)
    (hc : ∀ a ∈ K₁, ∀ b ∈ K₂, a * b = b * a) {x : Γ} (hx : x ∈ K₁ ⊔ K₂) :
    ∃ a ∈ K₁, ∃ b ∈ K₂, a * b = x := by
  let P : Subgroup Γ :=
    { carrier := {g | ∃ a ∈ K₁, ∃ b ∈ K₂, a * b = g}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂, ?_⟩
        have := hc a₂ ha₂ b₁ hb₁
        calc a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
          _ = a₁ * (b₁ * a₂) * b₂ := by rw [this]
          _ = a₁ * b₁ * (a₂ * b₂) := by group
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, ?_⟩
        have := hc a⁻¹ (inv_mem ha) b⁻¹ (inv_mem hb)
        calc a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := this
          _ = (a * b)⁻¹ := by group }
  have h1 : K₁ ≤ P := fun a ha => ⟨a, ha, 1, one_mem _, by simp⟩
  have h2 : K₂ ≤ P := fun b hb => ⟨1, one_mem _, b, hb, by simp⟩
  exact sup_le h1 h2 hx

theorem i183_mem_normalizer_sup {Q : Type*} [Group Q] {d : Q} {X₁ X₂ : Subgroup Q}
    (h1 : d ∈ Subgroup.normalizer (X₁ : Set Q)) (h2 : d ∈ Subgroup.normalizer (X₂ : Set Q)) :
    d ∈ Subgroup.normalizer ((X₁ ⊔ X₂ : Subgroup Q) : Set Q) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at h1 h2 ⊢
  rw [Subgroup.map_sup, h1, h2]

theorem injective_of_simple {X Y : Type} [Group X] [Group Y] [IsSimpleGroup X] [Nontrivial Y]
    (f : X →* Y) (hf : Function.Surjective f) : Function.Injective f := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
  · exact (MonoidHom.ker_eq_bot_iff f).mp h
  · exfalso
    obtain ⟨y, hy⟩ := exists_ne (1 : Y)
    obtain ⟨x, rfl⟩ := hf y
    exact hy ((MonoidHom.mem_ker (f := f)).mp (by rw [h]; exact Subgroup.mem_top x))

theorem isCoatom_map_equiv {G : Type*} [Group G] (φ : G ≃* G) {K : Subgroup G}
    (hK : IsCoatom K) : IsCoatom (K.map φ.toMonoidHom) := by
  rw [Subgroup.map_equiv_eq_comap_symm', MulEquiv.toMonoidHom_eq_coe, Subgroup.isCoatom_comap]
  exact hK

theorem isCoatom_of_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {N : Subgroup G} (hN : IsCoatom (N.map e.toMonoidHom)) : IsCoatom N := by
  refine ⟨fun htop => hN.1 ?_, fun J hJ => ?_⟩
  · rw [htop, Subgroup.map_top_of_surjective _ e.surjective]
  · have hlt : N.map e.toMonoidHom < J.map e.toMonoidHom :=
      lt_of_le_of_ne (Subgroup.map_mono hJ.le) fun h =>
        hJ.ne (Subgroup.map_injective e.injective h)
    have := hN.2 _ hlt
    rw [← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at this
    exact Subgroup.map_injective e.injective this

theorem isMulCommutative_sup' {G : Type*} [Group G] {A B : Subgroup G} [IsMulCommutative A]
    [IsMulCommutative B] (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsMulCommutative (A ⊔ B : Subgroup G) := by
  rw [Subgroup.sup_eq_closure]
  refine Subgroup.isMulCommutative_closure fun x hx y hy _ => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : A) ⟨y, hy⟩)
  · exact hAB x hx y hy
  · exact (hAB y hy x hx).symm
  · exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : B) ⟨y, hy⟩)

theorem isSimpleGroup_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : IsSimpleGroup X) : IsSimpleGroup Y :=
  have := h
  e.symm.isSimpleGroup

theorem k2_comm_sup {M : Type*} [Group M] {S T : Subgroup M} {d : M}
    (hS : ∀ a ∈ S, a * d = d * a) (hT : ∀ a ∈ T, a * d = d * a) :
    ∀ a ∈ S ⊔ T, a * d = d * a := by
  have : S ⊔ T ≤ Subgroup.centralizer ({d} : Set M) :=
    sup_le (fun a ha => Subgroup.mem_centralizer_singleton_iff.2 (hS a ha))
      (fun a ha => Subgroup.mem_centralizer_singleton_iff.2 (hT a ha))
  intro a ha
  exact Subgroup.mem_centralizer_singleton_iff.1 (this ha)

theorem l28b_T1_mem_sup {Y : Type*} [Group Y] {H O : Subgroup Y}
    (hHO : ∀ h ∈ H, ∀ o ∈ O, h * o * h⁻¹ ∈ O) {x : Y} (hx : x ∈ H ⊔ O) :
    ∃ h ∈ H, ∃ o ∈ O, x = h * o := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction (p := fun x _ => ∃ h ∈ H, ∃ o ∈ O, x = h * o) ?_ ?_ ?_ ?_ hx
  · rintro x (hx | hx)
    · exact ⟨x, hx, 1, O.one_mem, (mul_one x).symm⟩
    · exact ⟨1, H.one_mem, x, hx, (one_mul x).symm⟩
  · exact ⟨1, H.one_mem, 1, O.one_mem, (mul_one 1).symm⟩
  · rintro x y _ _ ⟨h, hh, o, ho, rfl⟩ ⟨h', hh', o', ho', rfl⟩
    refine ⟨h * h', H.mul_mem hh hh', (h'⁻¹ * o * h'⁻¹⁻¹) * o', O.mul_mem ?_ ho', ?_⟩
    · exact hHO h'⁻¹ (H.inv_mem hh') o ho
    · group
  · rintro x _ ⟨h, hh, o, ho, rfl⟩
    refine ⟨h⁻¹, H.inv_mem hh, h * o⁻¹ * h⁻¹, hHO h hh o⁻¹ (O.inv_mem ho), ?_⟩
    group

theorem le_normalizer_sup_of {G : Type} [Group G] {A B C : Subgroup G}
    (hA : C ≤ Subgroup.normalizer (A : Set G)) (hB : C ≤ Subgroup.normalizer (B : Set G)) :
    C ≤ Subgroup.normalizer ((A ⊔ B : Subgroup G) : Set G) := fun c hc => by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_sup,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hA hc),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (hB hc)]

theorem linodd_eq_one_of_central {G : Type*} [Group G] {X : Subgroup G} (hXs : IsSimpleGroup X)
    (hXn : ∃ a b : X, a * b ≠ b * a) {x : G} (hx : x ∈ X)
    (hc : ∀ x' ∈ X, x' * x = x * x') : x = 1 := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center X) with h | h
  · have hmem : (⟨x, hx⟩ : X) ∈ Subgroup.center X := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subtype.ext (hc g.1 g.2)
    rw [h, Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · exfalso
    obtain ⟨a, b, hab⟩ := hXn
    apply hab
    have ha : a ∈ Subgroup.center X := by
      rw [h]
      exact Subgroup.mem_top _
    exact (Subgroup.mem_center_iff.1 ha b).symm

theorem map_sup_subgroupOf {H : Type*} [Group H] {Jh A B : Subgroup H} (hA : A ≤ Jh)
    (hB : B ≤ Jh) : (A.subgroupOf Jh ⊔ B.subgroupOf Jh).map Jh.subtype = A ⊔ B := by
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hA, Subgroup.map_subgroupOf_eq_of_le hB]

theorem mem_sup_eq_mul {G : Type*} [Group G] {A C : Subgroup G}
    (hAC : ∀ c ∈ C, ∀ a ∈ A, c * a * c⁻¹ ∈ A) {g : G} (hg : g ∈ A ⊔ C) :
    ∃ a ∈ A, ∃ c ∈ C, g = a * c := by
  let T : Subgroup G :=
    { carrier := {g | ∃ a ∈ A, ∃ c ∈ C, g = a * c}
      mul_mem' := by
        rintro _ _ ⟨a, ha, c, hc, rfl⟩ ⟨a', ha', c', hc', rfl⟩
        exact ⟨a * (c * a' * c⁻¹), A.mul_mem ha (hAC c hc a' ha'), c * c',
          C.mul_mem hc hc', by group⟩
      one_mem' := ⟨1, A.one_mem, 1, C.one_mem, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, c, hc, rfl⟩
        exact ⟨c⁻¹ * a⁻¹ * c⁻¹⁻¹, hAC c⁻¹ (C.inv_mem hc) a⁻¹ (A.inv_mem ha), c⁻¹,
          C.inv_mem hc, by group⟩ }
  have hAT : A ≤ T := fun a ha => ⟨a, ha, 1, C.one_mem, by group⟩
  have hCT : C ≤ T := fun c hc => ⟨1, A.one_mem, c, hc, by group⟩
  obtain ⟨a, ha, c, hc, h⟩ := sup_le hAT hCT hg
  exact ⟨a, ha, c, hc, h⟩

theorem mem_sup_iff_of_comm' {G : Type} [Group G] {K₁ K₂ : Subgroup G}
    (hcomm : ∀ x ∈ K₁, ∀ y ∈ K₂, x * y = y * x) (x : G) :
    x ∈ K₁ ⊔ K₂ ↔ ∃ a ∈ K₁, ∃ b ∈ K₂, x = a * b := by
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {x | ∃ a ∈ K₁, ∃ b ∈ K₂, x = a * b}
        one_mem' := ⟨1, K₁.one_mem, 1, K₂.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
          refine ⟨a * a', K₁.mul_mem ha ha', b * b', K₂.mul_mem hb hb', ?_⟩
          calc a * b * (a' * b') = a * (b * a') * b' := by group
            _ = a * (a' * b) * b' := by rw [← hcomm a' ha' b hb]
            _ = a * a' * (b * b') := by group
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, K₁.inv_mem ha, b⁻¹, K₂.inv_mem hb, ?_⟩
          have := hcomm a ha b⁻¹ (K₂.inv_mem hb)
          calc (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
            _ = a⁻¹ * b⁻¹ := by
              have h1 : a⁻¹ * b⁻¹ = (b * a)⁻¹ := (mul_inv_rev b a).symm
              rw [h1, ← hcomm a ha b hb, mul_inv_rev] }
    have hle : K₁ ⊔ K₂ ≤ S := sup_le (fun a ha => ⟨a, ha, 1, K₂.one_mem, by simp⟩)
      (fun b hb => ⟨1, K₁.one_mem, b, hb, by simp⟩)
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

theorem mono_conj_mem_sup {G : Type*} [Group G] {X Y : Subgroup G} {g : G}
    (hX : ∀ x ∈ X, g * x * g⁻¹ ∈ X ⊔ Y) (hY : ∀ y ∈ Y, g * y * g⁻¹ ∈ X ⊔ Y) :
    ∀ s ∈ X ⊔ Y, g * s * g⁻¹ ∈ X ⊔ Y := by
  have h : X ⊔ Y ≤ (X ⊔ Y).comap (MulAut.conj g).toMonoidHom := sup_le hX hY
  exact fun s hs => h hs

open scoped IsMulCommutative commutatorElement in
open Subgroup in
theorem ne_bot_of_simple {Ω : Type*} [Group Ω] {K : Subgroup Ω} (hK : IsSimpleGroup ↥K) :
    K ≠ ⊥ := by
  intro h
  obtain ⟨x, y, hxy⟩ := hK.toNontrivial.exists_pair_ne
  apply hxy
  have hx : (x : Ω) = 1 := (eq_bot_iff_forall K).mp h (x : Ω) x.2
  have hy : (y : Ω) = 1 := (eq_bot_iff_forall K).mp h (y : Ω) y.2
  exact Subtype.ext (hx.trans hy.symm)

theorem nonempty_mulEquiv_prod {G : Type*} [Group G] {C D : Subgroup G}
    (hcomm : ∀ x ∈ C, ∀ y ∈ D, x * y = y * x) (hinf : C ⊓ D = ⊥) :
    Nonempty (↥(C ⊔ D) ≃* C × D) := by
  have hc : ∀ (a : C) (b : D), Commute (C.subtype a) (D.subtype b) :=
    fun a b => hcomm a a.2 b b.2
  have hd : Disjoint C D := disjoint_iff.2 hinf
  have hinj := (MonoidHom.noncommCoprod_injective C.subtype D.subtype hc).2
    ⟨Subtype.val_injective, Subtype.val_injective, by simpa [Subgroup.range_subtype] using hd⟩
  have hrange := MonoidHom.noncommCoprod_range C.subtype D.subtype hc
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hrange
  exact ⟨((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

theorem nonempty_mulEquiv_sup_prod {G : Type*} [Group G] (S T : Subgroup G)
    (hcomm : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) (hdisj : S ⊓ T = ⊥) :
    Nonempty (↥(S ⊔ T) ≃* ↥S × ↥T) := by
  let f : ↥S × ↥T →* G := MonoidHom.noncommCoprod S.subtype T.subtype
    (fun s t => (hcomm s s.2 t t.2))
  have hfapp : ∀ s : S, ∀ t : T, f (s, t) = (s : G) * t := fun s t => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨s, t⟩ h
    have h' : (s : G) * t = 1 := by rw [← hfapp]; exact h
    have hs : (s : G) = (t : G)⁻¹ := eq_inv_of_mul_eq_one_left h'
    have hs1 : (s : G) ∈ S ⊓ T := ⟨s.2, by rw [hs]; exact T.inv_mem t.2⟩
    rw [hdisj, Subgroup.mem_bot] at hs1
    have ht1 : (t : G) = 1 := by
      rw [hs1, one_mul] at h'
      exact h'
    exact Prod.ext (Subtype.ext hs1) (Subtype.ext ht1)
  have hrange : f.range = S ⊔ T := by
    apply le_antisymm
    · rintro _ ⟨⟨s, t⟩, rfl⟩
      rw [hfapp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left s.2) (Subgroup.mem_sup_right t.2)
    · refine sup_le (fun s hs => ⟨(⟨s, hs⟩, 1), by simp [hfapp]⟩)
        (fun t ht => ⟨(1, ⟨t, ht⟩), by simp [hfapp]⟩)
  exact ⟨((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

theorem normal_bot_or_eq {Γ : Type*} [Group Γ] (B : Subgroup Γ) [IsSimpleGroup ↥B] (N : Subgroup Γ) (hN : N ≤ B)
    (hnorm : (N.subgroupOf B).Normal) : N = ⊥ ∨ N = B := by
  have : (N.subgroupOf B).Normal := hnorm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf B) with h | h
  · left
    have := congrArg (Subgroup.map B.subtype) h
    rwa [Subgroup.map_subgroupOf_eq_of_le hN, Subgroup.map_bot] at this
  · right
    have := congrArg (Subgroup.map B.subtype) h
    rwa [Subgroup.map_subgroupOf_eq_of_le hN, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this

theorem normal_of_commuting_sup {X : Type*} [Group X] {X₁ X₂ : Subgroup X}
    (hsup : X₁ ⊔ X₂ = ⊤) (hcomm : ∀ a ∈ X₁, ∀ b ∈ X₂, a * b = b * a) : X₁.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hsup]
  refine sup_le Subgroup.le_normalizer fun b hb => ?_
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    have : b * a * b⁻¹ = a := by
      rw [← hcomm a ha b hb]
      group
    rw [this]
    exact ha
  · intro ha
    have h1 := hcomm _ ha b⁻¹ (X₂.inv_mem hb)
    have : a = b * a * b⁻¹ := by
      have h2 : b⁻¹ * (b * a * b⁻¹) * b = b * a * b⁻¹ := by
        rw [← h1]
        group
      calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
        _ = b * a * b⁻¹ := h2
    rw [this]
    exact ha

open Subgroup in
theorem not_isSimpleGroup_of_equiv_prod {D A : Type*} [Group D] [Group A] [Nontrivial A]
    (ψ : D ≃* A × A) : ¬ IsSimpleGroup D := by
  intro hD
  have : IsSimpleGroup (A × A) := ψ.symm.isSimpleGroup
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  set N : Subgroup (A × A) := (⊤ : Subgroup A).prod (⊥ : Subgroup A) with hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · have hm : ((a, 1) : A × A) ∈ N := mem_prod.mpr ⟨mem_top a, one_mem _⟩
    rw [h, mem_bot] at hm
    exact ha (congrArg Prod.fst hm)
  · have hm : ((1, a) : A × A) ∈ N := by
      rw [h]
      exact mem_top _
    exact ha (mem_bot.mp (mem_prod.mp hm).2)

theorem reduce_mem_sup_of_commute {G : Type*} [Group G] {H K : Subgroup G}
    (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) {x : G} :
    x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
          refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
          have := hc h₂ hh₂ k₁ hk₁
          calc h₁ * k₁ * (h₂ * k₂) = h₁ * (k₁ * h₂) * k₂ := by group
            _ = h₁ * (h₂ * k₁) * k₂ := by rw [this]
            _ = h₁ * h₂ * (k₁ * k₂) := by group
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
          exact Commute.mul_inv (hc h hh k hk) }
    have hle : H ⊔ K ≤ S :=
      sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by simp⟩)
        (fun k hk => ⟨1, H.one_mem, k, hk, by simp⟩)
    exact hle hx
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)

theorem s16c1610_mem_sup_of_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hc : ∀ a ∈ A, ∀ b ∈ B, Commute a b) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  rw [← Subgroup.closure_eq A, ← Subgroup.closure_eq B, ← Subgroup.closure_union] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, hy, 1, B.one_mem, (mul_one y).symm⟩
    · exact ⟨1, A.one_mem, y, hy, (one_mul y).symm⟩
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨a', ha', b', hb', rfl⟩ := hz
    refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
    have hba : b * a' = a' * b := (hc a' ha' b hb).eq.symm
    calc a * b * (a' * b') = a * (b * a') * b' := by group
      _ = a * (a' * b) * b' := by rw [hba]
      _ = a * a' * (b * b') := by group
  | inv y _ hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    have hba : b * a = a * b := (hc a ha b hb).eq.symm
    calc (a * b)⁻¹ = b⁻¹ * a⁻¹ := by group
      _ = a⁻¹ * b⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hba]

theorem s716C_isMulCommutative_sup {Q : Type*} [Group Q] {A B : Subgroup Q}
    (hA : IsMulCommutative ↥A) (hB : IsMulCommutative ↥B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : IsMulCommutative ↥(A ⊔ B) := by
  have hle : (A ⊔ B : Subgroup Q) ≤ Subgroup.centralizer ((A ⊔ B : Subgroup Q) : Set Q) := by
    rw [Subgroup.sup_eq_closure, Subgroup.centralizer_closure, Subgroup.closure_le]
    intro t ht
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro u hu
    rcases ht with ht | ht <;> rcases hu with hu | hu
    · exact setLike_mul_comm hu ht
    · exact (hAB t ht u hu).symm
    · exact hAB u hu t ht
    · exact setLike_mul_comm hu ht
  exact ⟨⟨fun x y => Subtype.ext (Subgroup.mem_centralizer_iff.mp (hle x.2) y y.2).symm⟩⟩

theorem simple_nonab_of_mulEquiv {S T : Type} [Group S] [Group T] (e : T ≃* S)
    (hs : IsSimpleGroup S) (hna : ∃ a b : S, a * b ≠ b * a) :
    IsSimpleGroup T ∧ ∃ a b : T, a * b ≠ b * a := by
  have := hs
  refine ⟨e.isSimpleGroup, ?_⟩
  obtain ⟨a, b, hab⟩ := hna
  refine ⟨e.symm a, e.symm b, fun h => hab ?_⟩
  have := congrArg e h
  simpa using this

theorem simple_of_equiv {Y Q : Type} [Group Y] [Group Q] (e : Y ≃* Q) (h : IsSimpleGroup Q) :
    IsSimpleGroup Y := (MulEquiv.isSimpleGroup_congr e).2 h

theorem spx_exists_mul_of_sup_eq {G : Type*} [Group G] {T Z S : Subgroup G}
    (hcomm : ∀ z ∈ Z, ∀ t ∈ T, z * t = t * z) (hsup : T ⊔ Z = S) :
    ∀ s ∈ S, ∃ t ∈ T, ∃ z ∈ Z, s = t * z := by
  have hrange := MonoidHom.noncommCoprod_range T.subtype Z.subtype
    (fun a b => (hcomm b b.2 a a.2).symm)
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hrange
  intro s hs
  rw [← hsup, ← hrange] at hs
  obtain ⟨⟨a, b⟩, rfl⟩ := hs
  exact ⟨a, a.2, b, b.2, rfl⟩

theorem sq_mem_of_mem_sup {Ω : Type} [Group Ω] {K D : Subgroup Ω}
    (hDN : D ≤ Subgroup.normalizer (K : Set Ω)) (hD2 : ∀ d ∈ D, d ^ 2 = 1) {y : Ω}
    (hy : y ∈ K ⊔ D) : y ^ 2 ∈ K := by
  have hy' : y ∈ ((K ⊔ D : Subgroup Ω) : Set Ω) := hy
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hDN] at hy'
  obtain ⟨k, hk, d, hd, rfl⟩ := Set.mem_mul.mp hy'
  have hd2 : d * d = 1 := by rw [← pow_two]; exact hD2 d hd
  have e : (k * d) ^ 2 = k * (d * k * d⁻¹) * (d * d) := by
    rw [pow_two]
    group
  rw [e, hd2, mul_one]
  exact Subgroup.mul_mem _ hk ((Subgroup.mem_normalizer_iff.mp (hDN hd) k).mp hk)

theorem struct_center_trivial {K : Type*} [Group K] [IsSimpleGroup K]
    (hn : ∃ a b : K, a * b ≠ b * a) {z : K} (h : ∀ k : K, z * k = k * z) : z = 1 := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center K) with h0 | h0
  · have : z ∈ Subgroup.center K := Subgroup.mem_center_iff.mpr (fun k => (h k).symm)
    rw [h0] at this
    exact Subgroup.mem_bot.mp this
  · exfalso
    obtain ⟨a, b, hab⟩ := hn
    have : a ∈ Subgroup.center K := h0 ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp this b).symm

theorem sup_eq_mul_of_comm {X : Type*} [Group X] {H K : Subgroup X}
    (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) : ∀ x ∈ H ⊔ K, ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  let S : Subgroup X :=
    { carrier := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}
      mul_mem' := by
        rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
        refine ⟨h1 * h2, H.mul_mem hh1 hh2, k1 * k2, K.mul_mem hk1 hk2, ?_⟩
        calc h1 * k1 * (h2 * k2) = h1 * (k1 * h2) * k2 := by group
          _ = h1 * (h2 * k1) * k2 := by rw [hc h2 hh2 k1 hk1]
          _ = h1 * h2 * (k1 * k2) := by group
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
        rw [mul_inv_rev]
        exact (Commute.inv_inv (show Commute h k from hc h hh k hk)).eq.symm }
  intro x hx
  have hle : H ⊔ K ≤ S := by
    refine sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, (mul_one h).symm⟩)
      (fun k hk => ⟨1, H.one_mem, k, hk, (one_mul k).symm⟩)
  obtain ⟨h, hh, k, hk, hx'⟩ := hle hx
  exact ⟨h, hh, k, hk, hx'⟩

theorem sup_inf_eq_of_le' {K : Type*} [Group K] {A B C : Subgroup K} (hAC : A ≤ C)
    (hn : A ≤ Subgroup.normalizer (B : Set K)) : (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  have hn' : A ≤ Subgroup.normalizer ((B ⊓ C : Subgroup K) : Set K) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [Subgroup.mem_inf]
    constructor
    · rintro ⟨hxB, hxC⟩
      exact ⟨(Subgroup.mem_normalizer_iff.mp (hn ha) x).mp hxB,
        C.mul_mem (C.mul_mem (hAC ha) hxC) (C.inv_mem (hAC ha))⟩
    · rintro ⟨hxB, hxC⟩
      refine ⟨(Subgroup.mem_normalizer_iff.mp (hn ha) x).mpr hxB, ?_⟩
      have : x = a⁻¹ * (a * x * a⁻¹) * a := by group
      rw [this]
      exact C.mul_mem (C.mul_mem (C.inv_mem (hAC ha)) hxC) (hAC ha)
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, Subgroup.coe_mul_of_left_le_normalizer_right A B hn,
    Subgroup.coe_mul_of_left_le_normalizer_right A _ hn', Subgroup.mul_inf_assoc A B C hAC]

theorem sup_mul_comm {G : Type*} [Group G] {A B D : Subgroup G}
    (hA : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a) (hB : ∀ b ∈ B, ∀ d ∈ D, b * d = d * b) :
    ∀ x ∈ A ⊔ B, ∀ d ∈ D, x * d = d * x := by
  have hle : A ⊔ B ≤ Subgroup.centralizer (D : Set G) := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · rw [Subgroup.mem_centralizer_iff]
      intro d hd
      exact (hA a ha d hd).symm
    · rw [Subgroup.mem_centralizer_iff]
      intro d hd
      exact (hB b hb d hd).symm
  intro x hx d hd
  exact (Subgroup.mem_centralizer_iff.mp (hle hx) d hd).symm

theorem sup_subgroupOf_sup_eq_top {X : Type*} [Group X] (A B : Subgroup X) :
    A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) = ⊤ := by
  apply Subgroup.map_injective (A ⊔ B).subtype_injective
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le le_sup_left,
    Subgroup.map_subgroupOf_eq_of_le le_sup_right, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

theorem surjective_comp_subtype_of_sup {Γ Y : Type} [Group Γ] [Group Y] (φ : Γ →* Y)
    (hφ : Function.Surjective φ) {A C : Subgroup Γ} (hAC : A ⊔ C = ⊤) (hC : C ≤ φ.ker) :
    Function.Surjective (φ.comp A.subtype) := by
  have hCb : C.map φ = ⊥ := (Subgroup.map_eq_bot_iff C).mpr hC
  have htop : A.map φ = ⊤ := by
    rw [← Subgroup.map_top_of_surjective φ hφ, ← hAC, Subgroup.map_sup, hCb, sup_bot_eq]
  intro y
  have hy : y ∈ A.map φ := by rw [htop]; trivial
  obtain ⟨a, ha, rfl⟩ := hy
  exact ⟨⟨a, ha⟩, rfl⟩

open Subgroup in
theorem uc22s13d_center {Y : Type*} [Group Y] {D : Subgroup Y} (hs : IsSimpleGroup D)
    (hnc : ∃ a b : D, a * b ≠ b * a) : ∀ d ∈ D, (∀ e ∈ D, d * e = e * d) → d = 1 := by
  intro d hd hc
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center D) with h | h
  · have : (⟨d, hd⟩ : D) ∈ center D := Subgroup.mem_center_iff.2 fun g =>
      Subtype.ext (hc g g.2).symm
    rw [h, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · exfalso
    obtain ⟨a, b, hab⟩ := hnc
    have hb : b ∈ center D := h ▸ Subgroup.mem_top b
    exact hab (Subgroup.mem_center_iff.1 hb a)

section

open Equiv
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {T : Subgroup G}

omit [Finite G] in
theorem sup_le_normalizer_L (hTN : T ≤ Subgroup.normalizer (L : Set G)) :
    L ⊔ T ≤ Subgroup.normalizer (L : Set G) := sup_le Subgroup.le_normalizer hTN

end

section

open Subgroup
variable {A : Type*} [Group A]

theorem eq_of_le_normalizer_of_isSimpleGroup {K N : Subgroup A} [IsSimpleGroup K] (hNK : N ≤ K)
    (hn : K ≤ normalizer (N : Set A)) (hN : N ≠ ⊥) : N = K := by
  have hsub : (N.subgroupOf K).Normal := (normal_subgroupOf_iff_le_normalizer hNK).2 hn
  rcases hsub.eq_bot_or_eq_top with h | h
  · exact absurd (disjoint_self.1 ((subgroupOf_eq_bot.1 h).mono_right hNK)) hN
  · exact le_antisymm hNK (subgroupOf_eq_top.1 h)

end

section

open Subgroup
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
theorem comm_sup_of {S T : Subgroup A} (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x) (hST : ∀ x ∈ S, ∀ y ∈ T, x * y = y * x) :
    ∀ x ∈ S ⊔ T, ∀ y ∈ S ⊔ T, x * y = y * x := by
  have h1 : ∀ x ∈ S, S ⊔ T ≤ centralizer ({x} : Set A) := fun x hx =>
    sup_le (fun y hy => mem_centralizer_singleton_iff.2 (hS y hy x hx))
      (fun y hy => mem_centralizer_singleton_iff.2 (hST x hx y hy).symm)
  have h2 : ∀ x ∈ T, S ⊔ T ≤ centralizer ({x} : Set A) := fun x hx =>
    sup_le (fun y hy => mem_centralizer_singleton_iff.2 (hST y hy x hx))
      (fun y hy => mem_centralizer_singleton_iff.2 (hT y hy x hx))
  have h3 : S ⊔ T ≤ centralizer ((S ⊔ T : Subgroup A) : Set A) := by
    refine sup_le (fun x hx => mem_centralizer_iff.2 fun y hy => ?_)
      (fun x hx => mem_centralizer_iff.2 fun y hy => ?_)
    · exact mem_centralizer_singleton_iff.1 (h1 x hx hy)
    · exact mem_centralizer_singleton_iff.1 (h2 x hx hy)
  intro x hx y hy
  exact (mem_centralizer_iff.1 (h3 hx) y hy).symm

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem conj_mem_sup_of_forall {H₁ H₂ : Subgroup G} {g : G} (h₁ : ∀ x ∈ H₁, g * x * g⁻¹ ∈ H₁)
    (h₂ : ∀ x ∈ H₂, g * x * g⁻¹ ∈ H₂) {x : G} (hx : x ∈ H₁ ⊔ H₂) : g * x * g⁻¹ ∈ H₁ ⊔ H₂ := by
  have hle : H₁ ⊔ H₂ ≤ (H₁ ⊔ H₂).comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun y hy => mem_sup_left (h₁ y hy)) fun y hy => mem_sup_right (h₂ y hy)
  exact hle hx

theorem eq_one_of_mem_center {K : Subgroup G} (hs : IsSimpleGroup ↥K)
    (hn : ∃ a b : ↥K, a * b ≠ b * a) {a : G} (ha : a ∈ K) (hc : ∀ k ∈ K, a * k = k * a) :
    a = 1 := by
  have hcen : (⟨a, ha⟩ : ↥K) ∈ center ↥K :=
    mem_center_iff.mpr fun g => Subtype.ext (hc g g.2).symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥K) with hb | ht
  · rw [hb, mem_bot] at hcen
    exact congrArg Subtype.val hcen
  · exfalso
    obtain ⟨x, y, hxy⟩ := hn
    have hx : x ∈ center ↥K := ht ▸ mem_top x
    exact hxy ((mem_center_iff.mp hx) y).symm

theorem linodd_mem_sup_decomp {N H : Subgroup G} (hHN : H ≤ normalizer (N : Set G)) {g : G}
    (hg : g ∈ N ⊔ H) : ∃ n ∈ N, ∃ h ∈ H, n * h = g := by
  have hg' : g ∈ ((N ⊔ H : Subgroup G) : Set G) := hg
  rw [coe_mul_of_right_le_normalizer_left N H hHN] at hg'
  obtain ⟨n, hn, h, hh, rfl⟩ := hg'
  exact ⟨n, hn, h, hh, rfl⟩

theorem mem_sup_of_normalizer {A B : Subgroup G} (hAB : A ≤ normalizer (B : Set G)) {x : G}
    (hx : x ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have hx' : x ∈ ((A ⊔ B : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B hAB] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  exact ⟨a, ha, b, hb, rfl⟩

theorem sup_subgroupOf {H K L : Subgroup G} (hK : K ≤ H) (hL : L ≤ H) :
    (K ⊔ L).subgroupOf H = K.subgroupOf H ⊔ L.subgroupOf H := by
  apply map_injective H.subtype_injective
  rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hK, map_subgroupOf_eq_of_le hL,
    map_subgroupOf_eq_of_le (sup_le hK hL)]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem closure_conjClass_eq_top [IsSimpleGroup G] {z : G} (hz : z ≠ 1) :
    closure {g | IsConj z g} = ⊤ := by
  have h : {g | IsConj z g} = Group.conjugatesOfSet {z} := by
    ext g
    simp [Group.conjugatesOfSet, conjugatesOf]
  rw [h]
  change normalClosure {z} = ⊤
  rcases Subgroup.Normal.eq_bot_or_eq_top (normalClosure ({z} : Set G)) with h0 | h0
  · exact absurd ((Subgroup.mem_bot).mp (h0 ▸ subset_normalClosure (Set.mem_singleton z))) hz
  · exact h0

theorem szh1a_mem_sup_mul {A N : Subgroup G} (h : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) :
    ∀ x ∈ A ⊔ N, ∃ a ∈ A, ∃ n ∈ N, x = a * n := by
  let U : Subgroup G :=
    { carrier := {x | ∃ a ∈ A, ∃ n ∈ N, x = a * n}
      mul_mem' := by
        rintro _ _ ⟨a, ha, n, hn, rfl⟩ ⟨a', ha', n', hn', rfl⟩
        refine ⟨a * a', A.mul_mem ha ha', (a'⁻¹ * n * a'⁻¹⁻¹) * n', ?_, ?_⟩
        · exact N.mul_mem (h a'⁻¹ (A.inv_mem ha') n hn) hn'
        · group
      one_mem' := ⟨1, A.one_mem, 1, N.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, ha, n, hn, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, a * n⁻¹ * a⁻¹, h a ha n⁻¹ (N.inv_mem hn), ?_⟩
        group }
  have hle : A ⊔ N ≤ U :=
    sup_le (fun x hx => ⟨x, hx, 1, N.one_mem, by simp⟩) (fun x hx => ⟨1, A.one_mem, x, hx, by simp⟩)
  intro x hx
  exact hle hx

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_mul_of_mem_sup_of_comm {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    {s : G} (hs : s ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, s = a * b := by
  have hr := MonoidHom.noncommCoprod_range A.subtype B.subtype (fun a b => h a a.2 b b.2)
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hr
  rw [← hr] at hs
  obtain ⟨⟨a, b⟩, rfl⟩ := hs
  exact ⟨a, a.2, b, b.2, rfl⟩

omit [Finite G] in
theorem sup_subgroupOf_eq {A B H : Subgroup G} (hA : A ≤ H) (hB : B ≤ H) :
    (A ⊔ B).subgroupOf H = A.subgroupOf H ⊔ B.subgroupOf H := by
  apply map_injective H.subtype_injective
  rw [Subgroup.map_sup, map_subgroupOf_eq_of_le (sup_le hA hB), map_subgroupOf_eq_of_le hA,
    map_subgroupOf_eq_of_le hB]

end

section

open Subgroup
variable {X : Type*} [Group X]

theorem mem_normalizer_sup' {A B : Subgroup X} {g : X} (hA : g ∈ normalizer (A : Set X))
    (hB : g ∈ normalizer (B : Set X)) : g ∈ normalizer ((A ⊔ B : Subgroup X) : Set X) := by
  rw [mem_normalizer_iff_map_conj_eq] at hA hB ⊢
  rw [Subgroup.map_sup, hA, hB]

end

section

open Subgroup
variable {X : Type} [Group X]

theorem isCoatom_map_mulAut (α : MulAut X) {Q : Subgroup X} (h : IsCoatom Q) :
    IsCoatom (Q.map α.toMonoidHom) :=
  (OrderIso.isCoatom_iff (MulEquiv.mapSubgroup α) Q).2 h

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem normalizer_inf_le_sup {A B : Subgroup X} :
    Subgroup.normalizer (A : Set X) ⊓ Subgroup.normalizer (B : Set X) ≤
      Subgroup.normalizer ((A ⊔ B : Subgroup X) : Set X) := by
  intro g hg
  rw [Subgroup.mem_inf] at hg
  have hA : A.map (MulAut.conj g).toMonoidHom = A :=
    (Subgroup.mem_normalizer_iff_map_conj_eq).1 hg.1
  have hB : B.map (MulAut.conj g).toMonoidHom = B :=
    (Subgroup.mem_normalizer_iff_map_conj_eq).1 hg.2
  have hmap : (A ⊔ B).map (MulAut.conj g).toMonoidHom = A ⊔ B := by
    rw [Subgroup.map_sup, hA, hB]
  exact (Subgroup.mem_normalizer_iff_map_conj_eq).2 hmap

end

section

open Subgroup
variable {Γ : Type*} [Group Γ]

theorem eq_bot_or_eq_of_isSimpleGroup {A B : Subgroup Γ} (hAB : A ≤ B) (hB : IsSimpleGroup B)
    (hn : ∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A) : A = ⊥ ∨ A = B := by
  have hQ : (A.subgroupOf B).Normal := ⟨fun x hx g => mem_subgroupOf.mpr (by
    simpa using hn g g.2 x (mem_subgroupOf.mp hx))⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (A.subgroupOf B) with h | h
  · left
    rw [subgroupOf_eq_bot] at h
    exact eq_bot_iff.mpr fun a ha => mem_bot.mpr (Subgroup.disjoint_def.mp h ha (hAB ha))
  · right
    exact le_antisymm hAB (subgroupOf_eq_top.mp h)

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mem_sup {D₁ D₂ N : Subgroup G} {t : G}
    (hN : D₁ ⊔ D₂ ≤ Subgroup.normalizer (N : Set G))
    (h₁ : ∀ d ∈ D₁, t * d * t⁻¹ * d⁻¹ ∈ N) (h₂ : ∀ d ∈ D₂, t * d * t⁻¹ * d⁻¹ ∈ N) :
    ∀ d ∈ D₁ ⊔ D₂, t * d * t⁻¹ * d⁻¹ ∈ N := by
  let D' : Subgroup G :=
    { carrier := {d | d ∈ Subgroup.normalizer (N : Set G) ∧ t * d * t⁻¹ * d⁻¹ ∈ N}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨Subgroup.mul_mem _ ha hb, ?_⟩
        have e : t * (a * b) * t⁻¹ * (a * b)⁻¹ =
            (t * a * t⁻¹ * a⁻¹) * (a * (t * b * t⁻¹ * b⁻¹) * a⁻¹) := by group
        rw [e]
        exact N.mul_mem ha' ((Subgroup.mem_normalizer_iff.mp ha _).mp hb')
      one_mem' := ⟨Subgroup.one_mem _, by simp⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨Subgroup.inv_mem _ ha, ?_⟩
        have e : t * a⁻¹ * t⁻¹ * a⁻¹⁻¹ = a⁻¹ * (t * a * t⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
        rw [e]
        exact (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ ha) _).mp (N.inv_mem ha') }
  have hle : D₁ ⊔ D₂ ≤ D' := sup_le (fun d hd => ⟨hN (Subgroup.mem_sup_left hd), h₁ d hd⟩)
    (fun d hd => ⟨hN (Subgroup.mem_sup_right hd), h₂ d hd⟩)
  exact fun d hd => (hle hd).2

end

section

open scoped Pointwise
open Subgroup
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem normal_subgroupOf_sup {S V : Subgroup X} (hV : V ≤ normalizer (S : Set X)) :
    (S.subgroupOf (S ⊔ V)).Normal :=
  (normal_subgroupOf_iff_le_normalizer le_sup_left).2 (sup_le le_normalizer hV)

end

section

open scoped Pointwise
variable {A : Type} [Group A]

theorem burnsideAut_mem_sup_iff {Y X : Subgroup A} (hXY : X ≤ Subgroup.normalizer (Y : Set A))
    {x : A} : x ∈ Y ⊔ X ↔ ∃ y ∈ Y, ∃ z ∈ X, x = y * z := by
  constructor
  · intro hx
    have : x ∈ ((Y ⊔ X : Subgroup A) : Set A) := hx
    rw [Subgroup.coe_mul_of_right_le_normalizer_left Y X hXY] at this
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.1 this
    exact ⟨y, hy, z, hz, rfl⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact Subgroup.mul_mem_sup hy hz

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

set_option maxRecDepth 100000 in
theorem eq_or_eq_of_isCoatom {A B H : Subgroup G} (hB : IsCoatom (B.subgroupOf A))
    (hBH : B ≤ H) (hHA : H ≤ A) : H = B ∨ H = A := by
  have hle : B.subgroupOf A ≤ H.subgroupOf A := Subgroup.subgroupOf_mono A hBH
  rcases hle.lt_or_eq with hlt | heq
  · right
    have htop := hB.2 _ hlt
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact le_antisymm hHA htop
  · left
    have hBA : B ≤ A := hBH.trans hHA
    rw [Subgroup.subgroupOf_inj, inf_of_le_left hBA, inf_of_le_left hHA] at heq
    exact heq.symm

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem exists_mul_of_mem_sup_of_normalizes {K O : Subgroup G} (hKO : ∀ k ∈ K, ∀ o ∈ O, k * o * k⁻¹ ∈ O)
    {g : G} (hg : g ∈ K ⊔ O) : ∃ k ∈ K, ∃ o ∈ O, g = k * o := by
  let S : Subgroup G :=
    { carrier := {x | ∃ k ∈ K, ∃ o ∈ O, x = k * o}
      mul_mem' := by
        rintro _ _ ⟨k, hk, o, ho, rfl⟩ ⟨k', hk', o', ho', rfl⟩
        refine ⟨k * k', K.mul_mem hk hk', k'⁻¹ * o * k' * o', O.mul_mem ?_ ho', by group⟩
        simpa using hKO k'⁻¹ (K.inv_mem hk') o ho
      one_mem' := ⟨1, K.one_mem, 1, O.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨k, hk, o, ho, rfl⟩
        exact ⟨k⁻¹, K.inv_mem hk, k * o⁻¹ * k⁻¹, hKO k hk _ (O.inv_mem ho), by group⟩ }
  have hle : K ⊔ O ≤ S := sup_le (fun k hk => ⟨k, hk, 1, O.one_mem, by simp⟩)
    (fun o ho => ⟨1, K.one_mem, o, ho, by simp⟩)
  exact hle hg

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

end

section

open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

theorem mem_sup_iff_of_comm {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {x : G} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  have hle : A ≤ Subgroup.normalizer (B : Set G) := by
    refine fun a ha => Subgroup.centralizer_le_normalizer _ ?_
    rw [Subgroup.mem_centralizer_iff]
    exact fun b hb => (h a ha b hb).symm
  have := Subgroup.coe_mul_of_left_le_normalizer_right A B hle
  have hx : x ∈ A ⊔ B ↔ x ∈ ((A : Set G) * (B : Set G)) := by
    rw [← this]; rfl
  rw [hx, Set.mem_mul]
  simp

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

theorem normal_subgroupOf_sup_of_le_normalizer_left {B T : Subgroup G} (hN : T ≤ Subgroup.normalizer (B : Set G)) :
    (B.subgroupOf (B ⊔ T)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (sup_le Subgroup.le_normalizer hN)

end

section

open scoped Pointwise commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem conj_mem_sup_of {A B : Subgroup X} {x : X} (hA : ∀ a ∈ A, x * a * x⁻¹ ∈ A ⊔ B)
    (hB : ∀ b ∈ B, x * b * x⁻¹ ∈ A ⊔ B) : ∀ y ∈ A ⊔ B, x * y * x⁻¹ ∈ A ⊔ B := by
  have hle : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj x).toMonoidHom :=
    sup_le (fun a ha => hA a ha) (fun b hb => hB b hb)
  exact fun y hy => hle hy

end

section

open scoped commutatorElement
open Subgroup
variable {A : Type} [Group A]

theorem exists_mul_of_mem_sup_of_comm_rl {V U : Subgroup A} (h : ∀ u ∈ U, ∀ v ∈ V, u * v = v * u)
    {g : A} (hg : g ∈ V ⊔ U) : ∃ v ∈ V, ∃ u ∈ U, g = v * u := by
  let P : Subgroup A :=
    { carrier := {x | ∃ v ∈ V, ∃ u ∈ U, x = v * u}
      mul_mem' := by
        rintro _ _ ⟨v, hv, u, hu, rfl⟩ ⟨v', hv', u', hu', rfl⟩
        refine ⟨v * v', V.mul_mem hv hv', u * u', U.mul_mem hu hu', ?_⟩
        calc v * u * (v' * u') = v * (u * v') * u' := by group
          _ = v * (v' * u) * u' := by rw [h u hu v' hv']
          _ = v * v' * (u * u') := by group
      one_mem' := ⟨1, V.one_mem, 1, U.one_mem, (one_mul 1).symm⟩
      inv_mem' := by
        rintro _ ⟨v, hv, u, hu, rfl⟩
        refine ⟨v⁻¹, V.inv_mem hv, u⁻¹, U.inv_mem hu, ?_⟩
        have hc : Commute v u := (h u hu v hv).symm
        rw [mul_inv_rev]
        exact hc.inv_inv.eq.symm }
  have hVP : V ≤ P := fun v hv => ⟨v, hv, 1, U.one_mem, (mul_one v).symm⟩
  have hUP : U ≤ P := fun u hu => ⟨1, V.one_mem, u, hu, (one_mul u).symm⟩
  exact (sup_le hVP hUP) hg

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H]

theorem mem_sup_iff_mul_of_commute {A B : Subgroup H} (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {y : H} :
    y ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, y = a * b := by
  have hle : A ≤ normalizer (B : Set H) := fun a ha =>
    Subgroup.centralizer_le_normalizer (B : Set H)
      (mem_centralizer_iff.mpr fun b hb => (hc a ha b hb).symm)
  have hset := Subgroup.coe_mul_of_left_le_normalizer_right A B hle
  constructor
  · intro hy
    have hy' : y ∈ ((A ⊔ B : Subgroup H) : Set H) := hy
    rw [hset] at hy'
    obtain ⟨a, ha, b, hb, rfl⟩ := hy'
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Subgroup.mul_mem_sup ha hb

end

section

open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H] [Finite H]

end

section

open scoped commutatorElement
open Subgroup
variable {K : Type} [Group K] [Finite K]

end

section

open scoped commutatorElement
open Subgroup
variable {X : Type*} [Group X] [Finite X] {A : Subgroup X} {B : Subgroup X}

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem sup_commute_sup {A B C D : Subgroup G} (hAC : ∀ a ∈ A, ∀ c ∈ C, a * c = c * a)
    (hAD : ∀ a ∈ A, ∀ d ∈ D, a * d = d * a) (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c = c * b)
    (hBD : ∀ b ∈ B, ∀ d ∈ D, b * d = d * b) : ∀ g ∈ A ⊔ B, ∀ h ∈ C ⊔ D, g * h = h * g := by
  have hle : ∀ {E : Subgroup G}, (∀ e ∈ E, ∀ c ∈ C, e * c = c * e) →
      (∀ e ∈ E, ∀ d ∈ D, e * d = d * e) →
        E ≤ Subgroup.centralizer ((C ⊔ D : Subgroup G) : Set G) := by
    intro E hEC hED
    rw [Subgroup.le_centralizer_iff]
    exact sup_le (fun c hc => Subgroup.mem_centralizer_iff.2 fun e he => hEC e he c hc)
      (fun d hd => Subgroup.mem_centralizer_iff.2 fun e he => hED e he d hd)
  intro g hg h hh
  have := sup_le (hle hAC hAD) (hle hBC hBD) hg
  exact (Subgroup.mem_centralizer_iff.1 this h hh).symm

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem conj_mem_sup_of_mem_normalizer {A B : Subgroup G} {g : G} (hA : g ∈ Subgroup.normalizer (A : Set G))
    (hB : g ∈ Subgroup.normalizer (B : Set G)) {t : G} (ht : t ∈ A ⊔ B) : g * t * g⁻¹ ∈ A ⊔ B := by
  have hle : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun a ha => Subgroup.mem_sup_left ((Subgroup.mem_normalizer_iff.mp hA a).mp ha))
      (fun b hb => Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp hB b).mp hb))
  exact hle ht

theorem mem_sup_iff_mul_of_le_normalizer {A B : Subgroup G} (h : A ≤ Subgroup.normalizer (B : Set G)) {x : G} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right A B h]
  exact Set.mem_mul

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mem_sup_prod {A B : Subgroup G}
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right A B hAB] at hx
  exact hx

end

section

open scoped commutatorElement Pointwise
variable {E : Type*} [Group E]

theorem mem_sup_iff_of_normalizes {Q A : Subgroup E} (hAQ : ∀ a ∈ A, ∀ q ∈ Q, a * q * a⁻¹ ∈ Q)
    {g : E} : g ∈ Q ⊔ A ↔ ∃ q ∈ Q, ∃ a ∈ A, g = q * a := by
  have hnorm : A ≤ Subgroup.normalizer (Q : Set E) := by
    intro a ha
    rw [Subgroup.mem_normalizer_iff]
    intro q
    refine ⟨fun hq => hAQ a ha q hq, fun hq => ?_⟩
    have := hAQ a⁻¹ (A.inv_mem ha) _ hq
    rwa [inv_inv, show a⁻¹ * (a * q * a⁻¹) * a = q by group] at this
  have h := Subgroup.coe_mul_of_right_le_normalizer_left Q A hnorm
  have : g ∈ ((Q ⊔ A : Subgroup E) : Set E) ↔ g ∈ (Q : Set E) * (A : Set E) := by rw [h]
  constructor
  · intro hg
    obtain ⟨q, hq, a, ha, rfl⟩ := this.1 hg
    exact ⟨q, hq, a, ha, rfl⟩
  · rintro ⟨q, hq, a, ha, rfl⟩
    exact this.2 ⟨q, hq, a, ha, rfl⟩

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem conj_mem_of_sup {S T V : Subgroup G} {g : G} (hS : ∀ s ∈ S, g * s * g⁻¹ ∈ V)
    (hT : ∀ t ∈ T, g * t * g⁻¹ ∈ V) {v : G} (hv : v ∈ S ⊔ T) : g * v * g⁻¹ ∈ V := by
  have h : S ⊔ T ≤ V.comap (MulAut.conj g).toMonoidHom := sup_le hS hT
  exact h hv

end

section

variable {A : Type} [Group A]

theorem mem_sup_prod_of_conj {L S : Subgroup A} (hn : ∀ s ∈ S, ∀ l ∈ L, s * l * s⁻¹ ∈ L) :
    ∀ x ∈ L ⊔ S, ∃ l ∈ L, ∃ s ∈ S, x = l * s := by
  let LS : Subgroup A :=
    { carrier := {x | ∃ l ∈ L, ∃ s ∈ S, x = l * s}
      one_mem' := ⟨1, L.one_mem, 1, S.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨l, hl, s, hs, rfl⟩ ⟨l', hl', s', hs', rfl⟩
        refine ⟨l * (s * l' * s⁻¹), L.mul_mem hl (hn s hs l' hl'), s * s', S.mul_mem hs hs', ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨l, hl, s, hs, rfl⟩
        refine ⟨s⁻¹ * l⁻¹ * s⁻¹⁻¹, ?_, s⁻¹, S.inv_mem hs, ?_⟩
        · exact hn s⁻¹ (S.inv_mem hs) l⁻¹ (L.inv_mem hl)
        · group }
  have hle : L ⊔ S ≤ LS :=
    sup_le (fun l hl => ⟨l, hl, 1, S.one_mem, by simp⟩) (fun s hs => ⟨1, L.one_mem, s, hs, by simp⟩)
  intro x hx
  exact hle hx

end

section

variable {G : Type*} [Group G]

theorem comm_sup_of_comm {H K : Subgroup G} (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) (hHK : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) :
    ∀ x ∈ H ⊔ K, ∀ y ∈ H ⊔ K, x * y = y * x := by
  have h1 : H ⊔ K ≤ Subgroup.centralizer (H : Set G) :=
    sup_le (fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => hH y hy x hx)
      (fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => hHK y hy x hx)
  have h2 : H ⊔ K ≤ Subgroup.centralizer (K : Set G) :=
    sup_le (fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => (hHK x hx y hy).symm)
      (fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => hK y hy x hx)
  have h3 : H ⊔ K ≤ Subgroup.centralizer ((H ⊔ K : Subgroup G) : Set G) :=
    sup_le (Subgroup.le_centralizer_iff.mp h1) (Subgroup.le_centralizer_iff.mp h2)
  intro x hx y hy
  exact Subgroup.mem_centralizer_iff.mp (h3 hy) x hx

theorem le_normalizer_sup' {A H K : Subgroup G} (hH : A ≤ Subgroup.normalizer (H : Set G))
    (hK : A ≤ Subgroup.normalizer (K : Set G)) :
    A ≤ Subgroup.normalizer ((H ⊔ K : Subgroup G) : Set G) :=
  (le_inf hH hK).trans (Subgroup.inf_normalizer_le_normalizer_sup H K)

end

section

variable {G : Type} [Group G]

theorem exists_mul_of_mem_sup' {H K : Subgroup G} (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    {x : G} (hx : x ∈ H ⊔ K) : ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  have comm : ∀ (m : H) (n : K), Commute (H.subtype m) (K.subtype n) := fun m n =>
    hcomm m m.2 n n.2
  rw [← H.range_subtype, ← K.range_subtype, ← MonoidHom.noncommCoprod_range _ _ comm] at hx
  obtain ⟨⟨h, k⟩, rfl⟩ := hx
  exact ⟨h, h.2, k, k.2, rfl⟩

theorem loc5_mem_sup {S T : Subgroup G} (h : ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ S) {x : G} :
    x ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s * t = x := by
  let Q : Subgroup G :=
    { carrier := {x | ∃ s ∈ S, ∃ t ∈ T, s * t = x}
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, rfl⟩
        exact ⟨s₁ * (t₁ * s₂ * t₁⁻¹), S.mul_mem hs₁ (h t₁ ht₁ s₂ hs₂), t₁ * t₂,
          T.mul_mem ht₁ ht₂, by group⟩
      one_mem' := ⟨1, S.one_mem, 1, T.one_mem, one_mul 1⟩
      inv_mem' := by
        rintro _ ⟨s, hs, t, ht, rfl⟩
        exact ⟨t⁻¹ * s⁻¹ * t⁻¹⁻¹, h t⁻¹ (T.inv_mem ht) s⁻¹ (S.inv_mem hs), t⁻¹,
          T.inv_mem ht, by group⟩ }
  have hle : S ⊔ T ≤ Q := sup_le (fun s hs => ⟨s, hs, 1, T.one_mem, mul_one s⟩)
    (fun t ht => ⟨1, S.one_mem, t, ht, one_mul t⟩)
  constructor
  · intro hx
    exact hle hx
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right ht)

set_option linter.unusedSectionVars false in
theorem normalizer_eq_of_isCoatom [IsSimpleGroup G] {P : Subgroup G} (hc : IsCoatom P)
    (hne : P ≠ ⊥) : Subgroup.normalizer (P : Set G) = P := by
  rcases hc.le_iff.1 (Subgroup.le_normalizer (H := P)) with h | h
  · exfalso
    have hn : P.Normal := Subgroup.normalizer_eq_top_iff.1 h
    rcases hn.eq_bot_or_eq_top with h0 | h1
    · exact hne h0
    · exact hc.1 h1
  · exact h

end

section

variable {G : Type} [Group G] [Finite G] {P : Subgroup G}

end

section

variable {H : Type*} [Group H] {S : Subgroup H} {D : Subgroup H} {Q0 : Subgroup H}

theorem sup_subgroupOf_eq_top_of_sup_eq (hDS : D ≤ S) (hQS : Q0 ≤ S) (h : D ⊔ Q0 = S) :
    D.subgroupOf S ⊔ Q0.subgroupOf S = ⊤ := by
  rw [← Subgroup.subgroupOf_sup hDS hQS, h, Subgroup.subgroupOf_self]

end

section

variable {X : Type} [Group X] [Finite X] {T : Subgroup X}

omit [Finite X] in
theorem subgroupOf_sup_eq_top (L T : Subgroup X) :
    L.subgroupOf (L ⊔ T) ⊔ T.subgroupOf (L ⊔ T) = ⊤ := by
  rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]

end

section

variable {Γ : Type*} [Group Γ]

theorem eq_bot_or_eq_of_le_normalizer {J P : Subgroup Γ} (hs : IsSimpleGroup ↥J) (hPJ : P ≤ J)
    (hN : J ≤ Subgroup.normalizer (P : Set Γ)) : P = ⊥ ∨ P = J := by
  have hnorm : (P.subgroupOf J).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hPJ).2 hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P.subgroupOf J) with h | h
  · left
    rw [← Subgroup.map_subgroupOf_eq_of_le hPJ, h, Subgroup.map_bot]
  · right
    refine le_antisymm hPJ fun x hx => ?_
    have : (⟨x, hx⟩ : ↥J) ∈ P.subgroupOf J := by rw [h]; trivial
    exact this

theorem eq_one_of_commute_of_simple {S : Subgroup Γ} (hS : IsSimpleGroup S)
    (hn : ∃ x ∈ S, ∃ y ∈ S, x * y ≠ y * x) {a : Γ} (ha : a ∈ S)
    (hc : ∀ y ∈ S, y * a = a * y) : a = 1 := by
  have hz : (⟨a, ha⟩ : S) ∈ Subgroup.center S :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (hc g g.2)
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center S) with h | h
  · rw [h, Subgroup.mem_bot] at hz
    exact congrArg Subtype.val hz
  · obtain ⟨x, hx, y, hy, hxy⟩ := hn
    refine absurd ?_ hxy
    have := Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top (⟨y, hy⟩ : S)) ⟨x, hx⟩
    exact congrArg Subtype.val this

end

section

universe u w

theorem a10t1_sub_center_triv {Y : Type*} [Group Y] {A : Subgroup Y} (hA : IsSimpleGroup ↥A)
    (hAn : ¬ IsMulCommutative ↥A) {a : Y} (ha : a ∈ A) (hc : ∀ a' ∈ A, a' * a = a * a') :
    a = 1 := by
  have hZ : Subgroup.center ↥A = ⊥ := by
    rcases hA.eq_bot_or_eq_top_of_normal (Subgroup.center ↥A) with h | h
    · exact h
    · exact absurd (Subgroup.center_eq_top_iff.1 h) hAn
  have hmem : (⟨a, ha⟩ : ↥A) ∈ Subgroup.center ↥A := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hc g.1 g.2)
  rw [hZ, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem bijective_of_surjective_hom_of_simple {Γ Q : Type*} [Group Γ] [Group Q]
    [IsSimpleGroup Γ] [Nontrivial Q] (π : Γ →* Q) (hπ : Function.Surjective π) :
    Function.Bijective π := by
  refine ⟨(MonoidHom.ker_eq_bot_iff π).mp ?_, hπ⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal π.ker with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    obtain ⟨g, rfl⟩ := hπ x
    exact hx (MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top g))

theorem case2ab_core_exists_mul_of_mem_sup {Y : Type} [Group Y] (A C : Subgroup Y)
    (hcomm : ∀ a ∈ A, ∀ c ∈ C, a * c = c * a) :
    ∀ v ∈ A ⊔ C, ∃ a ∈ A, ∃ c ∈ C, v = a * c := by
  intro v hv
  rw [Subgroup.sup_eq_closure] at hv
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, C.one_mem, by simp⟩
    · exact ⟨1, A.one_mem, x, hx, by simp⟩
  | one => exact ⟨1, A.one_mem, 1, C.one_mem, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, c, hc, rfl⟩ := hx
    obtain ⟨a', ha', c', hc', rfl⟩ := hy
    refine ⟨a * a', A.mul_mem ha ha', c * c', C.mul_mem hc hc', ?_⟩
    have h1 := hcomm a' ha' c hc
    calc a * c * (a' * c') = a * (c * a') * c' := by group
      _ = a * (a' * c) * c' := by rw [← h1]
      _ = a * a' * (c * c') := by group
  | inv x _ hx =>
    obtain ⟨a, ha, c, hc, rfl⟩ := hx
    refine ⟨a⁻¹, A.inv_mem ha, c⁻¹, C.inv_mem hc, ?_⟩
    have h1 := hcomm a ha c hc
    calc (a * c)⁻¹ = (c * a)⁻¹ := by rw [h1]
      _ = a⁻¹ * c⁻¹ := by group

open scoped commutatorElement in
open Subgroup in
theorem comm_sup_sup {Z : Type} [Group Z] {B B' L L' : Subgroup Z}
    (h₁ : ∀ b ∈ B, ∀ l ∈ L, b * l = l * b) (h₂ : ∀ b ∈ B, ∀ l ∈ L', b * l = l * b)
    (h₃ : ∀ b ∈ B', ∀ l ∈ L, b * l = l * b) (h₄ : ∀ b ∈ B', ∀ l ∈ L', b * l = l * b) :
    ∀ y ∈ B ⊔ B', ∀ z ∈ L ⊔ L', y * z = z * y := by
  intro y hy z hz
  have hLy : ∀ l ∈ L, l ∈ centralizer ({y} : Set Z) := by
    intro l hl
    have : B ⊔ B' ≤ centralizer ({l} : Set Z) :=
      sup_le (fun b hb => mem_centralizer_singleton_iff.2 (h₁ b hb l hl))
        (fun b hb => mem_centralizer_singleton_iff.2 (h₃ b hb l hl))
    exact mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 (this hy)).symm
  have hL'y : ∀ l ∈ L', l ∈ centralizer ({y} : Set Z) := by
    intro l hl
    have : B ⊔ B' ≤ centralizer ({l} : Set Z) :=
      sup_le (fun b hb => mem_centralizer_singleton_iff.2 (h₂ b hb l hl))
        (fun b hb => mem_centralizer_singleton_iff.2 (h₄ b hb l hl))
    exact mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 (this hy)).symm
  have : L ⊔ L' ≤ centralizer ({y} : Set Z) := sup_le hLy hL'y
  exact (mem_centralizer_singleton_iff.1 (this hz)).symm

theorem commutes_sup {H : Type*} [Group H] {A B : Subgroup H} {x : H}
    (hA : ∀ a ∈ A, x * a = a * x) (hB : ∀ b ∈ B, x * b = b * x) :
    ∀ y ∈ A ⊔ B, x * y = y * x := by
  have hle : A ⊔ B ≤ Subgroup.centralizer ({x} : Set H) :=
    sup_le (fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (hA a ha).symm)
      (fun b hb => Subgroup.mem_centralizer_singleton_iff.mpr (hB b hb).symm)
  exact fun y hy => (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).symm

theorem conjugate_mem_sup_of_mem_normalizers
    {G : Type*} [Group G] {A B : Subgroup G} {x y : G}
    (hA : x ∈ Subgroup.normalizer (A : Set G))
    (hB : x ∈ Subgroup.normalizer (B : Set G))
    (hy : y ∈ A ⊔ B) :
    x * y * x⁻¹ ∈ A ⊔ B := by
  rw [Subgroup.sup_eq_closure] at hy ⊢
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
  · intro z hz
    rcases hz with hzA | hzB
    · exact Subgroup.subset_closure
        (Or.inl ((Subgroup.mem_normalizer_iff.mp hA z).1 hzA))
    · exact Subgroup.subset_closure
        (Or.inr ((Subgroup.mem_normalizer_iff.mp hB z).1 hzB))
  · simp
  · intro a b _ha _hb hca hcb
    simpa [mul_assoc] using
      (Subgroup.closure ((A : Set G) ∪ (B : Set G))).mul_mem hca hcb
  · intro a _ha hca
    simpa [mul_assoc] using
      (Subgroup.closure ((A : Set G) ∪ (B : Set G))).inv_mem hca

theorem eq_of_agree_on_sup {X : Type} [Group X] {Y O : Subgroup X} [O.Normal]
    (hsup : Y ⊔ O = ⊤) {f g : MulAut X}
    (hY : ∀ y ∈ Y, f y = g y) (hO : ∀ z ∈ O, f z = g z) : f = g := by
  ext x
  have hx : x ∈ (↑(Y ⊔ O) : Set X) := by rw [hsup, Subgroup.coe_top]; trivial
  rw [Subgroup.mul_normal] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [map_mul, map_mul, hY y hy, hO z hz]

theorem fu_eq_bot_or_eq {G : Type*} [Group G] {P M : Subgroup G}
    [IsSimpleGroup P] (hMP : M ≤ P) (hM : ∀ p ∈ P, ∀ x ∈ M, p * x * p⁻¹ ∈ M) :
    M = ⊥ ∨ M = P := by
  have : (M.subgroupOf P).Normal := ⟨fun x hx p => hM p p.2 x hx⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (M.subgroupOf P) with h | h
  · left
    rw [Subgroup.subgroupOf_eq_bot] at h
    exact disjoint_iff.mp (h.mono_right le_rfl) |>.symm ▸ (inf_eq_left.mpr hMP).symm
  · exact Or.inr (le_antisymm hMP (Subgroup.subgroupOf_eq_top.mp h))

theorem fzl_mem_sup_iff_of_commute {G : Type} [Group G] {H K : Subgroup G}
    (h : ∀ x ∈ H, ∀ y ∈ K, Commute x y) {z : G} :
    z ∈ H ⊔ K ↔ ∃ x ∈ H, ∃ y ∈ K, x * y = z := by
  constructor
  · intro hz
    let P : Subgroup G :=
      { carrier := {z | ∃ x ∈ H, ∃ y ∈ K, x * y = z}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
          refine ⟨x₁ * x₂, H.mul_mem hx₁ hx₂, y₁ * y₂, K.mul_mem hy₁ hy₂, ?_⟩
          have hc : x₂ * y₁ = y₁ * x₂ := (h x₂ hx₂ y₁ hy₁).eq
          calc x₁ * x₂ * (y₁ * y₂) = x₁ * (x₂ * y₁) * y₂ := by group
            _ = x₁ * (y₁ * x₂) * y₂ := by rw [hc]
            _ = x₁ * y₁ * (x₂ * y₂) := by group
        inv_mem' := by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          refine ⟨x⁻¹, H.inv_mem hx, y⁻¹, K.inv_mem hy, ?_⟩
          have hc : x * y = y * x := (h x hx y hy).eq
          calc x⁻¹ * y⁻¹ = (y * x)⁻¹ := by group
            _ = (x * y)⁻¹ := by rw [hc] }
    have hle : H ⊔ K ≤ P := sup_le (fun x hx => ⟨x, hx, 1, K.one_mem, mul_one x⟩)
      (fun y hy => ⟨1, H.one_mem, y, hy, one_mul y⟩)
    exact hle hz
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)

theorem ggStdPosLevi_pow_mem {K : Type*} [Group K] {T L : Subgroup K}
    (hTL : T ≤ Subgroup.normalizer (L : Set K)) {N : ℕ} (hT : ∀ t ∈ T, t ^ N = 1) {κ : K}
    (hκ : κ ∈ T ⊔ L) : κ ^ N ∈ L := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right T L hTL, Set.mem_mul] at hκ
  obtain ⟨t, ht, l, hl, rfl⟩ := hκ
  have key : ∀ j : ℕ, ∃ l' ∈ L, (t * l) ^ j = t ^ j * l' := by
    intro j
    induction j with
    | zero => exact ⟨1, L.one_mem, by simp⟩
    | succ j ih =>
      obtain ⟨l', hl', e⟩ := ih
      refine ⟨t⁻¹ * l' * t * l, L.mul_mem ?_ hl, ?_⟩
      · have h1 := (Subgroup.mem_normalizer_iff.mp (hTL (T.inv_mem ht)) l').mp hl'
        rwa [inv_inv] at h1
      · rw [pow_succ, e, pow_succ]
        group
  obtain ⟨l', hl', e⟩ := key N
  rwa [e, hT t ht, one_mul]

theorem gkB_simple_pullback {K K' : Type} [Group K] [Group K'] (e : K ≃* K')
    {L' : Subgroup K'} (hL' : IsSimpleGroup ↥L') :
    IsSimpleGroup ↥(L'.map e.symm.toMonoidHom) :=
  (L'.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).symm.isSimpleGroup

theorem inf_sup_le_of_normal_right {X : Type*} [Group X] {K B D : Subgroup X}
    (hK : K.Normal) (hDB : D ≤ B) : B ⊓ (K ⊔ D) ≤ (B ⊓ K) ⊔ D := by
  let := hK
  intro x hx
  have hxK : x ∈ K ⊔ D := hx.2
  change x ∈ (↑(K ⊔ D) : Set X) at hxK
  rw [Subgroup.normal_mul K D] at hxK
  obtain ⟨k, hk, d, hd, rfl⟩ := hxK
  have hdB : d ∈ B := hDB hd
  have hkB : k ∈ B := by
    have h1 : (k * d) * d⁻¹ ∈ B := B.mul_mem hx.1 (B.inv_mem hdB)
    simpa [mul_assoc] using h1
  exact Subgroup.mul_subset (SetLike.coe_subset_coe.mpr le_sup_left)
    (SetLike.coe_subset_coe.mpr le_sup_right) ⟨k, ⟨hkB, hk⟩, d, hd, rfl⟩

theorem isCoatom_map_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {M : Subgroup G} (hM : f.ker ≤ M) (hmax : IsCoatom M) :
    IsCoatom (M.map f) := by
  refine ⟨fun h => hmax.1 ?_, fun K hK => ?_⟩
  · have := congrArg (Subgroup.comap f) h
    rwa [Subgroup.comap_map_eq_self hM, Subgroup.comap_top] at this
  · have hle : M ≤ K.comap f := Subgroup.map_le_iff_le_comap.1 hK.le
    have hne : M ≠ K.comap f := by
      intro h
      rw [h, Subgroup.map_comap_eq_self_of_surjective hf] at hK
      exact lt_irrefl _ hK
    have htop : K.comap f = ⊤ := hmax.2 _ (lt_of_le_of_ne hle hne)
    rw [← Subgroup.map_comap_eq_self_of_surjective hf K, htop,
      Subgroup.map_top_of_surjective f hf]

theorem isSimpleGroup_subgroupOf {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    (hs : IsSimpleGroup H) : IsSimpleGroup (H.subgroupOf K) :=
  (Subgroup.subgroupOfEquivOfLe h).isSimpleGroup_congr.2 hs

open scoped IsMulCommutative commutatorElement in
theorem le_normalizer_sup_of_le_normalizer_sec9
    {G : Type u} [Group G] (A B N : Subgroup G)
    (hNA : N ≤ Subgroup.normalizer (A : Set G))
    (hNB : N ≤ Subgroup.normalizer (B : Set G)) :
    N ≤ Subgroup.normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hsup_closure :
        A ⊔ B = Subgroup.closure ((A : Set G) ∪ (B : Set G)) := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    have hxcl : x ∈ Subgroup.closure ((A : Set G) ∪ (B : Set G)) := by
      simpa [hsup_closure] using hx
    refine Subgroup.closure_induction (k := ((A : Set G) ∪ (B : Set G)))
      (p := fun y _hy => n * y * n⁻¹ ∈ (A ⊔ B : Subgroup G)) ?_ ?_ ?_ ?_
      hxcl
    · intro y hy
      rcases hy with hyA | hyB
      · exact (le_sup_left : A ≤ A ⊔ B)
          ((Subgroup.mem_normalizer_iff.mp (hNA hn) y).mp hyA)
      · exact (le_sup_right : B ≤ A ⊔ B)
          ((Subgroup.mem_normalizer_iff.mp (hNB hn) y).mp hyB)
    · simp
    · intro y z _hy _hz hyP hzP
      simpa [mul_assoc] using (A ⊔ B).mul_mem hyP hzP
    · intro y _hy hyP
      simpa [mul_assoc] using (A ⊔ B).inv_mem hyP
  · intro hx
    have hninv : n⁻¹ ∈ N := N.inv_mem hn
    have hforward_inv :
        ∀ y : G, y ∈ A ⊔ B → n⁻¹ * y * (n⁻¹)⁻¹ ∈ (A ⊔ B : Subgroup G) := by
      intro y hy
      have hsup_closure :
          A ⊔ B = Subgroup.closure ((A : Set G) ∪ (B : Set G)) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
      have hycl : y ∈ Subgroup.closure ((A : Set G) ∪ (B : Set G)) := by
        simpa [hsup_closure] using hy
      refine Subgroup.closure_induction (k := ((A : Set G) ∪ (B : Set G)))
        (p := fun z _hz => n⁻¹ * z * (n⁻¹)⁻¹ ∈ (A ⊔ B : Subgroup G))
        ?_ ?_ ?_ ?_ hycl
      · intro z hz
        rcases hz with hzA | hzB
        · exact (le_sup_left : A ≤ A ⊔ B)
            ((Subgroup.mem_normalizer_iff.mp (hNA hninv) z).mp hzA)
        · exact (le_sup_right : B ≤ A ⊔ B)
            ((Subgroup.mem_normalizer_iff.mp (hNB hninv) z).mp hzB)
      · simp
      · intro z w _hz _hw hzP hwP
        simpa [mul_assoc] using (A ⊔ B).mul_mem hzP hwP
      · intro z _hz hzP
        simpa [mul_assoc] using (A ⊔ B).inv_mem hzP
    have := hforward_inv (n * x * n⁻¹) hx
    simpa [mul_assoc] using this

theorem le_of_isSimpleGroup_of_le_normalizer {Γ : Type} [Group Γ] {D K : Subgroup Γ}
    {e : Γ} (hD : IsSimpleGroup ↥D) (hDN : D ≤ Subgroup.normalizer (K : Set Γ)) (heD : e ∈ D)
    (heK : e ∈ K) (he1 : e ≠ 1) : D ≤ K := by
  have hnorm : ((K ⊓ D).subgroupOf D).Normal := by
    rw [Subgroup.normal_subgroupOf_iff inf_le_right]
    intro h k hh hk
    obtain ⟨hhK, hhD⟩ := Subgroup.mem_inf.mp hh
    refine Subgroup.mem_inf.mpr ⟨?_, D.mul_mem (D.mul_mem hk hhD) (D.inv_mem hk)⟩
    exact (Subgroup.mem_normalizer_iff.mp (hDN hk) h).mp hhK
  have := hnorm
  rcases hD.eq_bot_or_eq_top_of_normal ((K ⊓ D).subgroupOf D) with h | h
  · exfalso
    have hmem : (⟨e, heD⟩ : ↥D) ∈ (K ⊓ D).subgroupOf D :=
      Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mpr ⟨heK, heD⟩)
    rw [h, Subgroup.mem_bot] at hmem
    exact he1 (congrArg Subtype.val hmem)
  · intro x hx
    exact (Subgroup.mem_inf.mp (Subgroup.subgroupOf_eq_top.mp h hx)).1

theorem mem_sup_closure_singleton {Γ : Type} [Group Γ] {H : Subgroup Γ} {g : Γ}
    (hg2 : g ^ 2 = 1) (hgH : g ∈ Subgroup.normalizer (H : Set Γ)) (x : Γ) :
    x ∈ H ⊔ Subgroup.closure {g} ↔ x ∈ H ∨ ∃ y ∈ H, x = y * g := by
  have hgg : g * g = 1 := by simpa [pow_two] using hg2
  let T : Subgroup Γ :=
    { carrier := {x : Γ | x ∈ H ∨ ∃ y ∈ H, x = y * g}
      one_mem' := Or.inl (one_mem H)
      mul_mem' := by
        rintro x z (hx | ⟨y, hy, rfl⟩) (hz | ⟨w, hw, rfl⟩)
        · exact Or.inl (mul_mem hx hz)
        · exact Or.inr ⟨x * w, mul_mem hx hw, (mul_assoc x w g).symm⟩
        · refine Or.inr ⟨y * (g * z * g⁻¹), mul_mem hy ?_, ?_⟩
          · exact (Subgroup.mem_set_normalizer_iff.mp hgH z).mp hz
          · rw [show y * (g * z * g⁻¹) * g = (y * g) * z by group]
        · refine Or.inl ?_
          rw [show (y * g) * (w * g) = y * (g * w * g⁻¹) * (g * g) by group,
            hgg, mul_one]
          exact mul_mem hy ((Subgroup.mem_set_normalizer_iff.mp hgH w).mp hw)
      inv_mem' := by
        rintro x (hx | ⟨y, hy, rfl⟩)
        · exact Or.inl (inv_mem hx)
        · refine Or.inr ⟨g * y⁻¹ * g⁻¹, ?_, ?_⟩
          · exact (Subgroup.mem_set_normalizer_iff.mp hgH y⁻¹).mp (inv_mem hy)
          · show (y * g)⁻¹ = (g * y⁻¹ * g⁻¹) * g
            rw [mul_inv_rev,
              show g⁻¹ * y⁻¹ = g * y⁻¹ by rw [inv_eq_of_mul_eq_one_right hgg]]
            group }
  have hle : H ⊔ Subgroup.closure {g} ≤ T := by
    refine sup_le (fun x hx => Or.inl hx) ?_
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    exact Or.inr ⟨1, one_mem H, (one_mul g).symm⟩
  have hge : T ≤ H ⊔ Subgroup.closure {g} := by
    intro x hx
    rcases hx with hxH | ⟨y, hy, hxy⟩
    · exact Subgroup.mem_sup_left hxH
    · rw [hxy]
      exact mul_mem (Subgroup.mem_sup_left hy)
        (Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)))
  have hEq : H ⊔ Subgroup.closure {g} = T := le_antisymm hle hge
  rw [hEq]
  exact Iff.rfl

theorem mem_sup_eq_mul_of_comm {X : Type*} [Group X] (A B : Subgroup X)
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∀ x ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  let P : Subgroup X :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      mul_mem' := by
        rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
        refine ⟨a1 * a2, A.mul_mem ha1 ha2, b1 * b2, B.mul_mem hb1 hb2, ?_⟩
        calc a1 * b1 * (a2 * b2) = a1 * (b1 * a2) * b2 := by simp only [mul_assoc]
          _ = a1 * (a2 * b1) * b2 := by rw [hcomm a2 ha2 b1 hb1]
          _ = a1 * a2 * (b1 * b2) := by simp only [mul_assoc]
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev]
        exact (Commute.inv_inv (show Commute a b from hcomm a ha b hb)).eq.symm }
  have memP : ∀ x, x ∈ P ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := fun x => Iff.rfl
  have hle : A ⊔ B ≤ P :=
    sup_le (fun a ha => (memP a).mpr ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
      (fun b hb => (memP b).mpr ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
  intro x hx
  exact (memP x).mp (hle hx)

theorem mem_sup_of_normalizing {G : Type*} [Group G]
    (normal other : Subgroup G) (normalizes : other ≤ Subgroup.normalizer (normal : Set G))
    (element : G) :
    element ∈ normal ⊔ other ↔
      ∃ first ∈ normal, ∃ second ∈ other, first * second = element := by
  constructor
  · intro member
    let combined := normal ⊔ other
    have combined_normalizes : combined ≤ Subgroup.normalizer (normal : Set G) :=
      sup_le Subgroup.le_normalizer normalizes
    let _normal : (normal.subgroupOf combined).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr combined_normalizes
    have internal_whole : normal.subgroupOf combined ⊔ other.subgroupOf combined = ⊤ := by
      rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right]
      exact Subgroup.subgroupOf_self _
    have internal_member : (⟨element, member⟩ : combined) ∈
        normal.subgroupOf combined ⊔ other.subgroupOf combined := by
      rw [internal_whole]; trivial
    obtain ⟨first, first_member, second, second_member, product⟩ :=
      Subgroup.mem_sup_of_normal_left.mp internal_member
    exact ⟨first.val, first_member, second.val, second_member,
      congrArg (fun internal : combined => (internal : G)) product⟩
  · rintro ⟨first, first_member, second, second_member, rfl⟩
    exact (normal ⊔ other).mul_mem (Subgroup.mem_sup_left first_member)
      (Subgroup.mem_sup_right second_member)

theorem normal_left_of_commuting_centralProduct
    {P : Type*} [Group P] {A B : Subgroup P}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hsup : A ⊔ B = ⊤) : A.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hsup]
  apply sup_le
  · exact A.le_normalizer
  · rw [Subgroup.le_normalizer_iff]
    intro b hb a ha
    have h : b * a * b⁻¹ = a := by
      rw [← hcomm a ha b hb]
      group
    rwa [h]

theorem normalizer_ne_top_of_ne_bot_ne_top {X : Type} [Group X]
    (hsimple : IsSimpleGroup X) {K : Subgroup X} (hbot : K ≠ ⊥) (htop : K ≠ ⊤) :
    Subgroup.normalizer (K : Set X) ≠ ⊤ := by
  intro hN
  have := hsimple
  have hnormal : K.Normal := Subgroup.normalizer_eq_top_iff.mp hN
  have := hnormal
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
  · exact hbot h
  · exact htop h

open Subgroup in
theorem not_isSimpleGroup_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Nontrivial G₁]
    [Nontrivial G₂] : ¬ IsSimpleGroup (G₁ × G₂) := by
  intro hs
  obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G₁)
  obtain ⟨g₂, hg₂⟩ := exists_ne (1 : G₂)
  rcases (MonoidHom.normal_ker (MonoidHom.snd G₁ G₂)).eq_bot_or_eq_top with h1 | h1
  · have : ((g₁, 1) : G₁ × G₂) ∈ (MonoidHom.snd G₁ G₂).ker := MonoidHom.mem_ker.2 rfl
    rw [h1, mem_bot] at this
    exact hg₁ (congrArg Prod.fst this)
  · have : ((1, g₂) : G₁ × G₂) ∈ (MonoidHom.snd G₁ G₂).ker := by rw [h1]; exact mem_top _
    exact hg₂ (MonoidHom.mem_ker.1 this)

theorem pow_mem_sup_of_pow_eq_one {G : Type*} [Group G] {N T' : Subgroup G}
    (hT : T' ≤ Subgroup.normalizer (N : Set G)) {M : ℕ} (hTM : ∀ t ∈ T', t ^ M = 1) {a : G}
    (ha : a ∈ N ⊔ T') : a ^ M ∈ N := by
  have hNT : N ⊔ T' ≤ Subgroup.normalizer (N : Set G) := sup_le Subgroup.le_normalizer hT
  have : (N.subgroupOf (N ⊔ T')).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).2 hNT
  obtain ⟨x, hx, t, ht, rfl⟩ : ∃ x ∈ N, ∃ t ∈ T', a = x * t := by
    have h := ha
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ hT, Set.mem_mul] at h
    obtain ⟨x, hx, t, ht, e⟩ := h
    exact ⟨x, hx, t, ht, e.symm⟩
  set q := QuotientGroup.mk' (N.subgroupOf (N ⊔ T')) with hq
  have htm : t ∈ N ⊔ T' := Subgroup.mem_sup_right ht
  have hxm : x ∈ N ⊔ T' := Subgroup.mem_sup_left hx
  have hqa : q ⟨x * t, ha⟩ = q ⟨t, htm⟩ := by
    have : (⟨x * t, ha⟩ : ↥(N ⊔ T')) = ⟨x, hxm⟩ * ⟨t, htm⟩ := rfl
    rw [this, map_mul]
    have hx1 : q ⟨x, hxm⟩ = 1 := by
      rw [hq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact (Subgroup.mem_subgroupOf).2 hx
    rw [hx1, one_mul]
  have h1 : q (⟨x * t, ha⟩ ^ M) = 1 := by
    rw [map_pow, hqa, ← map_pow]
    have : (⟨t, htm⟩ : ↥(N ⊔ T')) ^ M = 1 := Subtype.ext (hTM t ht)
    rw [this, map_one]
  rw [hq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  exact (Subgroup.mem_subgroupOf).1 h1

lemma s16h_e3_comm_sup_of {W : Type} [CommGroup W]
    {L L' : Subgroup (MulAut W)} {k : MulAut W}
    (hL : ∀ x ∈ L, k * x = x * k) (hL' : ∀ x ∈ L', k * x = x * k) :
    ∀ h : MulAut W, h ∈ (L ⊔ L' : Subgroup (MulAut W)) → k * h = h * k := by
  have hLC : L ≤ Subgroup.centralizer ({k} : Set (MulAut W)) := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hL x hx).symm
  have hL'C : L' ≤ Subgroup.centralizer ({k} : Set (MulAut W)) := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hL' x hx).symm
  have hC : (L ⊔ L' : Subgroup (MulAut W)) ≤ Subgroup.centralizer ({k} : Set (MulAut W)) :=
    sup_le hLC hL'C
  intro h hh
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hC hh)).symm

theorem subnormal_le_fst {A B : Type*} [Group A] [Group B] [IsSimpleGroup A]
    (N : Subgroup (A × B)) [N.Normal] {c : A} (hc : c ≠ 1)
    (hmem : ((c, (1 : B)) : A × B) ∈ N) :
    (⊤ : Subgroup A).prod (⊥ : Subgroup B) ≤ N := by
  have hK : N.comap (MonoidHom.inl A B) = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap (MonoidHom.inl A B)) with h | h
    · exfalso
      have hcK : c ∈ N.comap (MonoidHom.inl A B) := hmem
      rw [h, Subgroup.mem_bot] at hcK
      exact hc hcK
    · exact h
  intro p hp
  rw [Subgroup.mem_prod] at hp
  obtain ⟨_, hp2⟩ := hp
  have hp2' : p.2 = 1 := Subgroup.mem_bot.mp hp2
  have hpK : p.1 ∈ N.comap (MonoidHom.inl A B) := by
    rw [hK]
    exact Subgroup.mem_top _
  have hp' : ((p.1, (1 : B)) : A × B) ∈ N := hpK
  have hpe : p = (p.1, (1 : B)) := Prod.ext rfl hp2'
  rw [hpe]
  exact hp'

theorem subnormal_le_snd {A B : Type*} [Group A] [Group B] [IsSimpleGroup B]
    (N : Subgroup (A × B)) [N.Normal] {c : B} (hc : c ≠ 1)
    (hmem : (((1 : A), c) : A × B) ∈ N) :
    (⊥ : Subgroup A).prod (⊤ : Subgroup B) ≤ N := by
  have hK : N.comap (MonoidHom.inr A B) = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.comap (MonoidHom.inr A B)) with h | h
    · exfalso
      have hcK : c ∈ N.comap (MonoidHom.inr A B) := hmem
      rw [h, Subgroup.mem_bot] at hcK
      exact hc hcK
    · exact h
  intro p hp
  rw [Subgroup.mem_prod] at hp
  obtain ⟨hp1, _⟩ := hp
  have hp1' : p.1 = 1 := Subgroup.mem_bot.mp hp1
  have hpK : p.2 ∈ N.comap (MonoidHom.inr A B) := by
    rw [hK]
    exact Subgroup.mem_top _
  have hp' : (((1 : A), p.2) : A × B) ∈ N := hpK
  have hpe : p = ((1 : A), p.2) := Prod.ext hp1' rfl
  rw [hpe]
  exact hp'

theorem sup_comm_of {M : Type*} [Group M] {H K : Subgroup M}
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x)
    (hHK : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) {x y : M} (hx : x ∈ H ⊔ K) (hy : y ∈ H ⊔ K) :
    x * y = y * x := by
  have hC : H ⊔ K ≤ Subgroup.centralizer ((H : Set M) ∪ (K : Set M)) := by
    refine sup_le (fun h hh => ?_) (fun k hk => ?_)
    · rw [Subgroup.mem_centralizer_iff]
      rintro s (hs | hs)
      · exact (hH h hh s hs).symm
      · exact (hHK h hh s hs).symm
    · rw [Subgroup.mem_centralizer_iff]
      rintro s (hs | hs)
      · exact hHK s hs k hk
      · exact hK s hs k hk
  have hC' : H ⊔ K ≤ Subgroup.centralizer ((H ⊔ K : Subgroup M) : Set M) := by
    refine sup_le (fun h hh => ?_) (fun k hk => ?_)
    · rw [Subgroup.mem_centralizer_iff]
      intro z hz
      exact (Subgroup.mem_centralizer_iff.mp (hC hz) h (Or.inl hh)).symm
    · rw [Subgroup.mem_centralizer_iff]
      intro z hz
      exact (Subgroup.mem_centralizer_iff.mp (hC hz) k (Or.inr hk)).symm
  exact (Subgroup.mem_centralizer_iff.mp (hC' hx) y hy).symm

theorem w183fu_inf_eq_bot_of_commute {Y : Type} [Group Y] {A₁ A₂ : Subgroup Y}
    [IsSimpleGroup ↥A₁] (hnab : ∃ a b : ↥A₁, a * b ≠ b * a)
    (hcomm : ∀ a ∈ A₁, ∀ b ∈ A₂, a * b = b * a) : A₁ ⊓ A₂ = ⊥ := by
  let N : Subgroup ↥A₁ := (A₁ ⊓ A₂).subgroupOf A₁
  have hNnormal : N.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hn ⊢
    refine ⟨?_, ?_⟩
    · exact A₁.mul_mem (A₁.mul_mem g.2 hn.1) (A₁.inv_mem g.2)
    · have hgn : (g : Y) * (n : Y) = (n : Y) * (g : Y) := hcomm g g.2 n hn.2
      have he : ((g * n * g⁻¹ : ↥A₁) : Y) = (n : Y) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hgn]; group
      rw [he]; exact hn.2⟩
  have := hNnormal
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have hxN : (⟨x, hx.1⟩ : ↥A₁) ∈ N := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]; exact hx
    rw [hbot, Subgroup.mem_bot] at hxN
    exact Subgroup.mem_bot.mpr (by simpa using congrArg Subtype.val hxN)
  · exfalso
    obtain ⟨a, b, hab⟩ := hnab
    have haN : a ∈ N := by rw [htop]; trivial
    have hbN : b ∈ N := by rw [htop]; trivial
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf] at haN hbN
    exact hab (Subtype.ext (hcomm (a : Y) a.2 (b : Y) hbN.2))

theorem wr_mem_sup {Q : Type} [Group Q] {A B : Subgroup Q} (hn : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B)
    {g : Q} (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let P : Subgroup Q :=
    { carrier := {g | ∃ a ∈ A, ∃ b ∈ B, a * b = g}
      mul_mem' := by
        rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
        refine ⟨a1 * a2, A.mul_mem ha1 ha2, a2⁻¹ * b1 * a2 * b2, ?_, ?_⟩
        · refine B.mul_mem ?_ hb2
          have := hn a2⁻¹ (A.inv_mem ha2) b1 hb1
          simpa [mul_assoc] using this
        · group
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, a * b⁻¹ * a⁻¹, hn a ha b⁻¹ (B.inv_mem hb), ?_⟩
        group }
  have hle : A ⊔ B ≤ P := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩)
  exact hle hg

section

open Matrix
variable {V : Type} [CommGroup V]

theorem s16h_e3_l3_sup_inv {L : Subgroup (MulAut V)} {X Y : Subgroup V} (hLX : ∀ g ∈ L, ∀ w ∈ X, g w ∈ X)
    (hLY : ∀ g ∈ L, ∀ w ∈ Y, g w ∈ Y) : ∀ g ∈ L, ∀ w ∈ X ⊔ Y, g w ∈ X ⊔ Y := by
  intro g hg w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup.1 hw
  rw [map_mul]
  exact Subgroup.mul_mem_sup (hLX g hg x hx) (hLY g hg y hy)

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem ineq_commute_sup {H K : Subgroup G} {g : G} (hH : ∀ x ∈ H, x * g = g * x)
    (hK : ∀ x ∈ K, x * g = g * x) {y : G} (hy : y ∈ H ⊔ K) : y * g = g * y := by
  have hle : H ⊔ K ≤ centralizer ({g} : Set G) :=
    sup_le (fun x hx => mem_centralizer_singleton_iff.2 (hH x hx))
      (fun x hx => mem_centralizer_singleton_iff.2 (hK x hx))
  exact mem_centralizer_singleton_iff.1 (hle hy)

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem b15_le_normalizer_sup {K I C : Subgroup G}
    (hKI : K ≤ Subgroup.normalizer (I : Set G))
    (hKC : ∀ k ∈ K, ∀ x ∈ C, k * x * k⁻¹ ∈ I ⊔ C) :
    K ≤ Subgroup.normalizer ((I ⊔ C : Subgroup G) : Set G) := by
  have hmap_le : ∀ k ∈ K, (I ⊔ C).map (MulAut.conj k) ≤ I ⊔ C := by
    intro k hk
    rw [Subgroup.map_sup, Subgroup.mem_normalizer_iff_map_conj_eq.mp (hKI hk)]
    refine sup_le le_sup_left ?_
    rintro x ⟨y, hy, rfl⟩
    change k * y * k⁻¹ ∈ I ⊔ C
    exact hKC k hk y hy
  have hconj_mem : ∀ k ∈ K, ∀ x ∈ I ⊔ C, (MulAut.conj k) x ∈ I ⊔ C :=
    fun k hk x hx => hmap_le k hk ⟨x, hx, rfl⟩
  intro k hk
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine le_antisymm (hmap_le k hk) ?_
  intro x hx
  refine Subgroup.mem_map.mpr ⟨(MulAut.conj k⁻¹) x, hconj_mem k⁻¹ (K.inv_mem hk) x hx, ?_⟩
  change k * (k⁻¹ * x * k⁻¹⁻¹) * k⁻¹ = x
  group

omit [Finite G] in
theorem fz_mem_sup_of_commute {H K : Subgroup G}
    (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  rw [← Subgroup.closure_eq H, ← Subgroup.closure_eq K, ← Subgroup.closure_union] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨y, hy, 1, K.one_mem, (mul_one y).symm⟩
      · exact ⟨1, H.one_mem, y, hy, (one_mul y).symm⟩
  | one => exact ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
  | mul y z _ _ hy hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨a', ha', b', hb', rfl⟩ := hz
      refine ⟨a * a', H.mul_mem ha ha', b * b', K.mul_mem hb hb', ?_⟩
      have hba : b * a' = a' * b := (hcomm a' ha' b hb).eq.symm
      calc a * b * (a' * b') = a * (b * a') * b' := by group
        _ = a * (a' * b) * b' := by rw [hba]
        _ = a * a' * (b * b') := by group
  | inv y _ hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, (hcomm a ha b hb).mul_inv⟩

omit [Finite G] in
theorem fzl_prod_sup_equiv {H₁ H₂ : Subgroup G}
    (hcomm : ∀ x ∈ H₁, ∀ y ∈ H₂, Commute x y) (hdisj : H₁ ⊓ H₂ = ⊥) :
    Nonempty ((H₁ × H₂) ≃* (H₁ ⊔ H₂ : Subgroup G)) := by
  have hc : ∀ (x : H₁) (y : H₂), Commute (H₁.subtype x) (H₂.subtype y) :=
    fun x y => hcomm x x.2 y y.2
  have hf : Function.Injective (MonoidHom.noncommCoprod H₁.subtype H₂.subtype hc) := by
    rw [MonoidHom.noncommCoprod_injective]
    refine ⟨H₁.subtype_injective, H₂.subtype_injective, ?_⟩
    rw [Subgroup.range_subtype, Subgroup.range_subtype, disjoint_iff]
    exact hdisj
  have hrange : (MonoidHom.noncommCoprod H₁.subtype H₂.subtype hc).range = H₁ ⊔ H₂ := by
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hrange)⟩

omit [Finite G] in
theorem p65r2_normalizer_ne_top [IsSimpleGroup G] {F Fs : Subgroup G} (hF1 : F ≠ ⊥)
    (hFFs : F < Fs) : normalizer (F : Set G) ≠ ⊤ := by
  intro htop
  have : F.Normal := normalizer_eq_top_iff.1 htop
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal F with hb | ht
  · exact hF1 hb
  · rw [ht] at hFFs
    exact not_top_lt hFFs

end

section

open Subgroup
variable {X : Type} [Group X] {S₁ : Subgroup X} {S₂ : Subgroup X}

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem inf_sup_of_le {S L K : Subgroup G} (hKS : K ≤ S)
    (hKL : K ≤ Subgroup.normalizer (L : Set G)) : S ⊓ (L ⊔ K) = (S ⊓ L) ⊔ K := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxS, hxLK⟩ := Subgroup.mem_inf.1 hx
    have hx' : x ∈ ((L ⊔ K : Subgroup G) : Set G) := hxLK
    rw [Subgroup.coe_mul_of_right_le_normalizer_left L K hKL] at hx'
    obtain ⟨l, hl, k, hk, rfl⟩ := hx'
    have hlS : l ∈ S := by
      have := mul_mem hxS (inv_mem (hKS hk))
      simpa using this
    exact Subgroup.mul_mem_sup (Subgroup.mem_inf.2 ⟨hlS, hl⟩) hk
  · exact sup_le (inf_le_inf_left S le_sup_left) (le_inf hKS le_sup_right)

end

section

open scoped Pointwise commutatorElement
variable {G : Type u} [Group G]

theorem exists_mem_inf_mul_of_le_sup {L O K : Subgroup G} (hOL : O ≤ L)
    (hKO : K ≤ Subgroup.normalizer (O : Set G)) (h : L ≤ K ⊔ O) {l : G} (hl : l ∈ L) :
    ∃ k ∈ K ⊓ L, ∃ a ∈ O, l = k * a := by
  have hl' : l ∈ ((K ⊔ O : Subgroup G) : Set G) := h hl
  rw [Subgroup.coe_mul_of_left_le_normalizer_right K O hKO] at hl'
  obtain ⟨k, hk, a, ha, rfl⟩ := hl'
  refine ⟨k, ⟨hk, ?_⟩, a, ha, rfl⟩
  have : k = k * a * a⁻¹ := by group
  rw [this]
  exact L.mul_mem hl (L.inv_mem (hOL ha))

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

end

section

open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem t6_comm_sup {W' W'' : Subgroup G} {t : G}
    (h' : ∀ w ∈ W', t * w = w * t) (h'' : ∀ w ∈ W'', t * w = w * t) :
    ∀ w ∈ W' ⊔ W'', t * w = w * t := by
  have hle : W' ⊔ W'' ≤ Subgroup.centralizer ({t} : Set G) := by
    refine sup_le ?_ ?_
    · intro w hw
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h' w hw
    · intro w hw
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact h'' w hw
  intro w hw
  exact Subgroup.mem_centralizer_iff.mp (hle hw) t (by simp)

end

section

open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem f4g_mem_sup {K K' : Subgroup (MulAut W)}
    (hKK' : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) {x : MulAut W}
    (hx : x ∈ K ⊔ K') : ∃ a ∈ K, ∃ b ∈ K', a * b = x := by
  let hom : ↥K × ↥K' →* MulAut W :=
    MonoidHom.noncommCoprod K.subtype K'.subtype
      (fun a b => show Commute (K.subtype a) (K'.subtype b) from hKK' a a.2 b b.2)
  have hrange : hom.range = K ⊔ K' := by
    show (MonoidHom.noncommCoprod K.subtype K'.subtype _).range = K ⊔ K'
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  have hx' : x ∈ hom.range := by rwa [hrange]
  obtain ⟨p, hp⟩ := MonoidHom.mem_range.mp hx'
  exact ⟨p.1, p.1.2, p.2, p.2.2, hp⟩

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_sup_inf_of_le_sup {A C N : Subgroup G} (hAC : A ≤ C) (hCAN : C ≤ A ⊔ N)
    (hAN : A ≤ Subgroup.normalizer (N : Set G)) : C ≤ A ⊔ (C ⊓ N) := by
  intro c hc
  have hc' : c ∈ (A ⊔ N : Subgroup G) := hCAN hc
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right A N hAN] at hc'
  obtain ⟨x, hx, n, hn, rfl⟩ := Set.mem_mul.mp hc'
  have hnC : n ∈ C := by
    have : x⁻¹ * (x * n) ∈ C := C.mul_mem (C.inv_mem (hAC hx)) hc
    simpa using this
  exact Subgroup.mul_mem_sup hx ⟨hnC, hn⟩

omit [Finite G] in
theorem mul_decomp_of_sup {Y E : Subgroup G} (hYE : E ≤ Subgroup.normalizer (Y : Set G)) :
    ∀ g ∈ Y ⊔ E, ∃ y ∈ Y, ∃ e ∈ E, g = y * e := by
  let S : Subgroup G :=
    { carrier := {g | ∃ y ∈ Y, ∃ e ∈ E, g = y * e}
      mul_mem' := by
        rintro _ _ ⟨y1, hy1, e1, he1, rfl⟩ ⟨y2, hy2, e2, he2, rfl⟩
        have h2 : e1 * y2 * e1⁻¹ ∈ Y := (Subgroup.mem_normalizer_iff.1 (hYE he1) y2).1 hy2
        exact ⟨y1 * (e1 * y2 * e1⁻¹), Y.mul_mem hy1 h2, e1 * e2, E.mul_mem he1 he2, by group⟩
      one_mem' := ⟨1, Y.one_mem, 1, E.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨y, hy, e, he, rfl⟩
        have h2 : e⁻¹ * y⁻¹ * e⁻¹⁻¹ ∈ Y :=
          (Subgroup.mem_normalizer_iff.1 (hYE (E.inv_mem he)) y⁻¹).1 (Y.inv_mem hy)
        exact ⟨e⁻¹ * y⁻¹ * e⁻¹⁻¹, h2, e⁻¹, E.inv_mem he, by group⟩ }
  have hle : Y ⊔ E ≤ S :=
    sup_le (fun y hy => ⟨y, hy, 1, E.one_mem, by simp⟩) (fun e he => ⟨1, Y.one_mem, e, he, by simp⟩)
  intro g hg
  exact hle hg

end

section

open scoped commutatorElement
variable {K : Type} [Group K]

theorem hmbSP_commutes_sup_right {A B B' : Subgroup K}
    (h : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x)
    (h' : ∀ x ∈ A, ∀ y ∈ B', x * y = y * x) :
    ∀ x ∈ A, ∀ y ∈ B ⊔ B', x * y = y * x := by
  intro x hx
  have hB : B ≤ Subgroup.centralizer ({x} : Set K) := fun y hy => by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    exact h x hx y hy
  have hB' : B' ≤ Subgroup.centralizer ({x} : Set K) := fun y hy => by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    exact h' x hx y hy
  intro y hy
  exact Subgroup.mem_centralizer_iff.1 ((sup_le hB hB') hy) x (Set.mem_singleton x)

end

section

open scoped commutatorElement
variable {K' : Type*} [Group K']

end

section

open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem sup_three_subgroupOf_eq_top
    {I L0 L1 L2 : Subgroup G} (h0 : L0 ≤ I) (h1 : L1 ≤ I) (h2 : L2 ≤ I)
    (h : L0 ⊔ L1 ⊔ L2 = I) :
    L0.subgroupOf I ⊔ L1.subgroupOf I ⊔ L2.subgroupOf I = ⊤ := by
  rw [← Subgroup.subgroupOf_sup h0 h1, ← Subgroup.subgroupOf_sup (sup_le h0 h1) h2,
    h, Subgroup.subgroupOf_self]

end

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_mul_of_mem_sup_of_isMulCommutative {H K L : Subgroup G}
    [IsMulCommutative L] (hH : H ≤ L) (hK : K ≤ L) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ y ∈ H, ∃ z ∈ K, y * z = x := by
  have hxL : x ∈ L := (sup_le hH hK) hx
  have hx' : (⟨x, hxL⟩ : ↥L) ∈ H.subgroupOf L ⊔ K.subgroupOf L := by
    rw [← Subgroup.subgroupOf_sup hH hK]
    exact Subgroup.mem_subgroupOf.2 hx
  rw [Subgroup.mem_sup_of_normal_right] at hx'
  obtain ⟨y, hy, z, hz, hyz⟩ := hx'
  exact ⟨(y : G), Subgroup.mem_subgroupOf.1 hy, (z : G), Subgroup.mem_subgroupOf.1 hz,
    by simpa using congrArg Subtype.val hyz⟩

end

section

open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
theorem w1369_mul_inv_mem_sup {g : MulAut W} {A B C : Subgroup W}
    (hA : ∀ a ∈ A, g a * a⁻¹ ∈ C) (hB : ∀ b ∈ B, g b * b⁻¹ ∈ C) :
    ∀ w ∈ A ⊔ B, g w * w⁻¹ ∈ C := by
  let S : Subgroup W :=
    { carrier := {w | g w * w⁻¹ ∈ C}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change g (x * y) * (x * y)⁻¹ ∈ C
        have h : g (x * y) * (x * y)⁻¹ = (g x * x⁻¹) * (g y * y⁻¹) := by
          rw [map_mul, mul_inv]
          ac_rfl
        rw [h]
        exact C.mul_mem hx hy
      inv_mem' := by
        intro x hx
        change g x⁻¹ * (x⁻¹)⁻¹ ∈ C
        have h : g x⁻¹ * (x⁻¹)⁻¹ = (g x * x⁻¹)⁻¹ := by
          rw [map_inv, mul_inv]
        rw [h]
        exact C.inv_mem hx }
  have hle : A ⊔ B ≤ S := sup_le (fun x hx => hA x hx) (fun y hy => hB y hy)
  exact hle

end

section

variable {G : Type*} [Group G]

theorem inf_sup_eq_sup_inf_of_le {S T U : Subgroup G} (hSU : S ≤ U)
    (hS : S ≤ Subgroup.normalizer (T : Set G)) : U ⊓ (S ⊔ T) = S ⊔ (U ⊓ T) := by
  have hS' : S ≤ Subgroup.normalizer (((U ⊓ T : Subgroup G) : Set G)) :=
    (le_inf (hSU.trans Subgroup.le_normalizer) hS).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, Subgroup.coe_mul_of_left_le_normalizer_right S T hS,
    Subgroup.coe_mul_of_left_le_normalizer_right S (U ⊓ T) hS', inf_comm U T,
    Subgroup.mul_inf_assoc S T U hSU, Set.inter_comm]

end

section

variable {G : Type*} [Group G] [Finite G] {J : Subgroup G} {E : Subgroup G}

omit [Finite G] in
lemma exists_mul_mem_sup (hE_N : E ≤ Subgroup.normalizer (J : Set G)) {m : G}
    (hm : m ∈ E ⊔ J) : ∃ e ∈ E, ∃ j ∈ J, e * j = m := by
  have hmS : m ∈ (↑(E ⊔ J) : Set G) := hm
  rw [Subgroup.coe_mul_of_left_le_normalizer_right E J hE_N] at hmS
  exact Set.mem_mul.mp hmS

end

section

variable {G : Type} [Group G]

theorem s16t3_exists_mul_of_mem_sup {Γ L T₀ : Subgroup G}
    (hn : (L.subgroupOf Γ).Normal) (hLΓ : L ≤ Γ) (hT₀Γ : T₀ ≤ Γ) {x : G} (hx : x ∈ L ⊔ T₀) :
    ∃ l ∈ L, ∃ t ∈ T₀, l * t = x := by
  have hxΓ : x ∈ Γ := sup_le hLΓ hT₀Γ hx
  have hsup : (L ⊔ T₀).subgroupOf Γ = L.subgroupOf Γ ⊔ T₀.subgroupOf Γ :=
    Subgroup.subgroupOf_sup hLΓ hT₀Γ
  have hx' : (⟨x, hxΓ⟩ : ↥Γ) ∈ L.subgroupOf Γ ⊔ T₀.subgroupOf Γ := by
    rw [← hsup]
    exact hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.1 hx'
  exact ⟨(y : G), hy, (z : G), hz, congrArg Subtype.val hyz⟩

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_inv_mul_mem_of_mem_sup {J O : Subgroup G}
    (hJ : J ≤ Subgroup.normalizer (O : Set G)) {g : G} (hg : g ∈ J ⊔ O) :
    ∃ j ∈ J, j⁻¹ * g ∈ O := by
  have hg' : g ∈ ((J ⊔ O : Subgroup G) : Set G) := hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right J O hJ] at hg'
  obtain ⟨j, hj, o, ho, rfl⟩ := hg'
  exact ⟨j, hj, by simpa using ho⟩

omit [Finite G] in
theorem fus_exists_mul_of_sup_eq {T Z S : Subgroup G}
    (hcomm : ∀ z ∈ Z, ∀ t ∈ T, z * t = t * z) (hsup : T ⊔ Z = S) :
    ∀ s ∈ S, ∃ t ∈ T, ∃ z ∈ Z, s = t * z := by
  have hrange := MonoidHom.noncommCoprod_range T.subtype Z.subtype
    (fun a b => (hcomm b b.2 a a.2).symm)
  rw [Subgroup.range_subtype, Subgroup.range_subtype] at hrange
  intro s hs
  rw [← hsup, ← hrange] at hs
  obtain ⟨⟨a, b⟩, rfl⟩ := hs
  exact ⟨a, a.2, b, b.2, rfl⟩

end

section

variable {M : Type*} [CommGroup M] {U₂ : Subgroup M} {U₃ : Subgroup M} {U₄ : Subgroup M}

theorem mem_N2 {U₂ U₃ U₄ : Subgroup M} {b c d : M} (hb : b ∈ U₂) (hc : c ∈ U₃)
    (hd : d ∈ U₄) :
    b * c * d ∈ U₂ ⊔ U₃ ⊔ U₄ :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_sup_left hb))
    (Subgroup.mem_sup_left (Subgroup.mem_sup_right hc))) (Subgroup.mem_sup_right hd)

end

section

variable {V : Type} [CommGroup V]

theorem sup_le_normalizer_GA1 {G₁ G₂ : Subgroup (MulAut V)}
    (hc : ∀ a ∈ G₁, ∀ b ∈ G₂, a * b = b * a) :
    G₁ ⊔ G₂ ≤ Subgroup.normalizer (G₁ : Set (MulAut V)) := by
  refine sup_le Subgroup.le_normalizer fun b hb => ?_
  rw [Subgroup.mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    rw [← hc a ha b hb, mul_inv_cancel_right]
    exact ha
  · intro ha
    have h1 : b * a * b⁻¹ * b = b * (b * a * b⁻¹) := hc _ ha b hb
    rw [inv_mul_cancel_right] at h1
    rw [mul_left_cancel h1]
    exact ha

end

section

variable {Y : Type} [CommGroup Y] [Finite Y]

omit [Finite Y] in
theorem mulAut_eq_of_eqOn_sup {U U' : Subgroup Y} (hsup : U ⊔ U' = ⊤) {g h : MulAut Y}
    (h1 : ∀ u ∈ U, g u = h u) (h2 : ∀ u ∈ U', g u = h u) : g = h := by
  ext y
  obtain ⟨u, hu, u', hu', rfl⟩ := Subgroup.mem_sup.mp (hsup ▸ Subgroup.mem_top y)
  rw [map_mul, map_mul, h1 u hu, h2 u' hu']

end

section

variable {Γ : Type*} [Group Γ]

theorem eq_bot_or_eq_of_conj_mem {J N : Subgroup Γ} (hJ : IsSimpleGroup J) (hNJ : N ≤ J)
    (hN : ∀ u ∈ N, ∀ j ∈ J, j * u * j⁻¹ ∈ N) : N = ⊥ ∨ N = J := by
  have hnorm : (N.subgroupOf J).Normal :=
    (Subgroup.normal_subgroupOf_iff hNJ).mpr fun p j hp hj => hN p hp j hj
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf J) with h | h
  · left
    refine eq_bot_iff.mpr fun x hx => ?_
    have hx' : (⟨x, hNJ hx⟩ : J) ∈ N.subgroupOf J := hx
    rw [h, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')
  · right
    refine le_antisymm hNJ fun x hx => ?_
    have hmem : (⟨x, hx⟩ : J) ∈ N.subgroupOf J := by rw [h]; trivial
    exact hmem

end

end

end CFSG

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.EvenBN.G2.ProductDecompAux.commutator_sup_central {Y Z : Subgroup G}
    (hZ : Z ≤ Subgroup.centralizer ((Y ⊔ Z : Subgroup G) : Set G)) :
    ⁅Y ⊔ Z, Y ⊔ Z⁆ = ⁅Y, Y⁆ := by
  have hYZ : ∀ a ∈ Y, ∀ b ∈ Z, a * b = b * a := fun a ha b hb =>
    Subgroup.mem_centralizer_iff.mp (hZ hb) a (Subgroup.mem_sup_left (T := Z) ha)
  refine le_antisymm ?_ (Subgroup.commutator_mono le_sup_left le_sup_left)
  rw [Subgroup.commutator_le]
  intro a ha b hb
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ :=
    mem_sup_of_comm hYZ ha
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ :=
    mem_sup_of_comm hYZ hb
  have hca2 : ∀ t ∈ Y ⊔ Z, a2 * t = t * a2 := fun t ht =>
    (Subgroup.mem_centralizer_iff.mp (hZ ha2) t ht).symm
  have hcb2 : ∀ t ∈ Y ⊔ Z, b2 * t = t * b2 := fun t ht =>
    (Subgroup.mem_centralizer_iff.mp (hZ hb2) t ht).symm
  have h1 : ⁅a2, b1⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hca2 b1 (Subgroup.mem_sup_left hb1))
  have h2 : ⁅a2, b2⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hca2 b2 (Subgroup.mem_sup_right hb2))
  have h3 : ⁅a1, b2⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (hcb2 a1 (Subgroup.mem_sup_left (T := Z) ha1)).symm
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_mul_right_eq_mul_conj, h1, h2, h3]
  simpa using Subgroup.commutator_mem_commutator ha1 hb1

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49

namespace CFSG.Quasithin.LRed5
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.StandardType.QTwo.plh_conj_mem_of_mem_sup_of_commute {L₁ L₂ : Subgroup G} (hc : ∀ a ∈ L₁, ∀ b ∈ L₂, a * b = b * a) {x : G}
    (hx : x ∈ L₁ ⊔ L₂) {l : G} (hl : l ∈ L₁) : x * l * x⁻¹ ∈ L₁ :=
  (Subgroup.mem_normalizer_iff.mp (sup_le_normalizer_of_commute hc hx) l).mp hl

end CFSG.Quasithin.LRed5

namespace CFSG.LocalAnalysis.WeakClosure81

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.ComponentClassification.GrSLit.HeDG
open CFSG
open Subgroup
variable {Q : Type} [Group Q] {A : Subgroup Q} {B : Subgroup Q}

public theorem commute_of_mem_inf (hAB : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) {i : Q} (hi : i ∈ A ⊓ B)
    {g : Q} (hg : g ∈ A ⊔ B) : i * g = g * i :=
  commute_of_le_sup (fun x hx => (hAB x hx i (mem_inf.mp hi).2).symm)
    (fun y hy => hAB i (mem_inf.mp hi).1 y hy) hg

end CFSG.ComponentClassification.GrSLit.HeDG
