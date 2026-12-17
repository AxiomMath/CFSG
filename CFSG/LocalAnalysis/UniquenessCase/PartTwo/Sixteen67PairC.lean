module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Sixteen67PairB
public import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] [Finite G]

namespace Cfg1667

variable {M V W₁ W₂ : Subgroup G} {g : G}

omit [Finite G] in
private theorem mem_centralizer_of_conj {A B : Subgroup G} {b s : G} (hsb : s * b = b * s)
    (hswap : conjSubgroup A s = B) (hcent : b ∈ Subgroup.centralizer (A : Set G)) :
    b ∈ Subgroup.centralizer (B : Set G) := by
  have hsbs : s * b * s⁻¹ = b := by rw [hsb]; group
  have hmem : b ∈ conjSubgroup (Subgroup.centralizer (A : Set G)) s := by
    rw [mem_conjSubgroup_iff, hsbs]
    exact hcent
  rwa [E3.conjSubgroup_centralizer, hswap] at hmem

omit [Finite G] in
private theorem commutator_mul_of_mem_B (h : Cfg1667 M V W₁ W₂) {b : G}
    (hb : b ∈ conjSubgroup V g ⊓ M) {x y : G} (hx : x ∈ V) (hy : y ∈ V) :
    x * y * b * (x * y)⁻¹ * b⁻¹ =
      (x * b * x⁻¹ * b⁻¹) * (y * b * y⁻¹ * b⁻¹) := by
  have hbnorm : b ∈ normalizer (V : Set G) := by rw [h.normalizer_eq]; exact hb.2
  have hzV : b * x⁻¹ * b⁻¹ ∈ V :=
    (Subgroup.mem_normalizer_iff.1 hbnorm x⁻¹).1 (V.inv_mem hx)
  have hzy : (b * x⁻¹ * b⁻¹) * y = y * (b * x⁻¹ * b⁻¹) :=
    IsElemAbelian.comm h.elemAbelian hzV hy
  have hxy : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ :=
    IsElemAbelian.comm h.elemAbelian (V.inv_mem hx) (V.inv_mem hy)
  calc x * y * b * (x * y)⁻¹ * b⁻¹
      = x * y * b * (y⁻¹ * x⁻¹) * b⁻¹ := by rw [mul_inv_rev]
    _ = x * y * b * (x⁻¹ * y⁻¹) * b⁻¹ := by rw [← hxy]
    _ = (x * b * x⁻¹ * b⁻¹) * (y * b * y⁻¹ * b⁻¹) := by
          rw [show (x * b * x⁻¹ * b⁻¹) * (y * b * y⁻¹ * b⁻¹)
                = x * ((b * x⁻¹ * b⁻¹) * y) * b * y⁻¹ * b⁻¹ by group,
              hzy]
          group

private theorem mem_commutator_of_relIndex_two (h : Cfg1667 M V W₁ W₂)
    (hg : InCalO 1 M ⊥ V g) {v b : G} (hv : v ∈ V) (hvU : v ∉ V ⊓ conjSubgroup M g)
    (hb : b ∈ conjSubgroup V g ⊓ M)
    (hcv : v * b * v⁻¹ * b⁻¹ ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M)) :
    ∀ w ∈ V, w * b * w⁻¹ * b⁻¹ ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M) := by
  intro w hw
  have hindex : ((V ⊓ conjSubgroup M g).subgroupOf V).index = 2 := relIndex_U h hg
  by_cases hwU : w ∈ V ⊓ conjSubgroup M g
  · have hmem := (Subgroup.commutator_le.mp (commutator_U_B_le h hg)) w hwU b hb
    rwa [commutatorElement_def] at hmem
  · have hvu : v⁻¹ * w ∈ V ⊓ conjSubgroup M g := by
      by_contra hnot
      have hvU' : (⟨v, hv⟩ : V) ∉ (V ⊓ conjSubgroup M g).subgroupOf V :=
        fun hh => hvU (Subgroup.mem_subgroupOf.mp hh)
      have hb' : (⟨v⁻¹ * w, V.mul_mem (V.inv_mem hv) hw⟩ : V) ∉
          (V ⊓ conjSubgroup M g).subgroupOf V :=
        fun hh => hnot (Subgroup.mem_subgroupOf.mp hh)
      have hmem := (Subgroup.mul_mem_iff_of_index_two
        (H := (V ⊓ conjSubgroup M g).subgroupOf V) hindex
        (a := (⟨v, hv⟩ : V)) (b := (⟨v⁻¹ * w, V.mul_mem (V.inv_mem hv) hw⟩ : V))).mpr
        (iff_of_false hvU' hb')
      have hwmem : (⟨w, hw⟩ : V) ∈ (V ⊓ conjSubgroup M g).subgroupOf V := by
        have hEq : (⟨v, hv⟩ : V) * (⟨v⁻¹ * w, V.mul_mem (V.inv_mem hv) hw⟩ : V) =
            (⟨w, hw⟩ : V) := by
          apply Subtype.ext
          simp
        rwa [hEq] at hmem
      exact (fun hh => hwU (Subgroup.mem_subgroupOf.mp hh)) hwmem
    have hvu' : v⁻¹ * w ∈ V := hvu.1
    have hsplit : w * b * w⁻¹ * b⁻¹ =
        (v * b * v⁻¹ * b⁻¹) * ((v⁻¹ * w) * b * (v⁻¹ * w)⁻¹ * b⁻¹) := by
      conv_lhs => rw [show w = v * (v⁻¹ * w) by group]
      exact commutator_mul_of_mem_B h hb hv hvu'
    rw [hsplit]
    refine mul_mem hcv ?_
    have hmem := (Subgroup.commutator_le.mp (commutator_U_B_le h hg)) (v⁻¹ * w) hvu b hb
    rwa [commutatorElement_def] at hmem

theorem card_centralizer_of_mem_B (h : Cfg1667 M V W₁ W₂) (hg : InCalO 1 M ⊥ V g) {b : G}
    (hb : b ∈ conjSubgroup V g ⊓ M) (hbV : b ∉ centralizer (V : Set G)) :
    Nat.card (V ⊓ centralizer ({b} : Set G) : Subgroup G) = 4 := by
  have hB : IsElemAbelian 2 (conjSubgroup V g ⊓ M) :=
    (E3.isElemAbelian_conjSubgroup h.elemAbelian g).mono inf_le_left
  have hb2 : b * b = 1 := IsElemAbelian.mul_self_eq_one hB hb
  have hb2pow : b ^ 2 = 1 := by rw [pow_two]; exact hb2
  rcases h.perm b hb.2 with ⟨hb1, hb2'⟩ | ⟨hb1, hb2'⟩
  · have hbN₁ : b ∈ normalizer (W₁ : Set G) := conjSubgroup_eq_iff_mem_normalizer.mp hb1
    have hbN₂ : b ∈ normalizer (W₂ : Set G) := conjSubgroup_eq_iff_mem_normalizer.mp hb2'
    obtain ⟨s, hsB, hs₁, hs₂⟩ := exists_swap h hg
    have hsb : s * b = b * s := IsElemAbelian.comm hB hsB hb
    have hbC₁ : b ∉ centralizer (W₁ : Set G) := by
      intro hbc
      exact hbV (mem_centralizer_sup h.sup_eq hbc (mem_centralizer_of_conj hsb hs₁ hbc))
    have hbC₂ : b ∉ centralizer (W₂ : Set G) := by
      intro hbc
      exact hbV (mem_centralizer_sup h.sup_eq (mem_centralizer_of_conj hsb hs₂ hbc) hbc)
    have hcard₁ := card_inf_centralizer_zpowers_eq_two (W := W₁) h.card₁ hb2pow hbN₁ hbC₁
    have hcard₂ := card_inf_centralizer_zpowers_eq_two (W := W₂) h.card₂ hb2pow hbN₂ hbC₂
    rw [GLTheoremA.S3.centralizer_zpowers b] at hcard₁ hcard₂
    have hW₁V : W₁ ≤ V := by rw [← h.sup_eq]; exact le_sup_left
    have hW₂V : W₂ ≤ V := by rw [← h.sup_eq]; exact le_sup_right
    have hsup : (W₁ ⊓ centralizer ({b} : Set G)) ⊔ (W₂ ⊓ centralizer ({b} : Set G)) =
        V ⊓ centralizer ({b} : Set G) := by
      refine le_antisymm ?_ ?_
      · exact sup_le (le_inf (inf_le_left.trans hW₁V) inf_le_right)
          (le_inf (inf_le_left.trans hW₂V) inf_le_right)
      · intro x hx
        obtain ⟨hxV, hxC⟩ := Subgroup.mem_inf.mp hx
        obtain ⟨w₁, hw₁, w₂, hw₂, hw₁w₂⟩ := exists_mul_of_mem_sup' (H := W₁) (K := W₂) (x := x)
          (fun a ha c hc => IsElemAbelian.comm h.elemAbelian (hW₁V ha) (hW₂V hc))
          (by rw [h.sup_eq]; exact hxV)
        have hxfix : b * x * b⁻¹ = x := by
          rw [mul_inv_eq_iff_eq_mul]
          exact (Subgroup.mem_centralizer_singleton_iff.mp hxC).symm
        have hbw₁ : b * w₁ * b⁻¹ ∈ W₁ := (Subgroup.mem_normalizer_iff.1 hbN₁ w₁).1 hw₁
        have hbw₂ : b * w₂ * b⁻¹ ∈ W₂ := (Subgroup.mem_normalizer_iff.1 hbN₂ w₂).1 hw₂
        have hprod : (b * w₁ * b⁻¹) * (b * w₂ * b⁻¹) = w₁ * w₂ := by
          calc (b * w₁ * b⁻¹) * (b * w₂ * b⁻¹) = b * (w₁ * w₂) * b⁻¹ := by group
            _ = b * x * b⁻¹ := by rw [hw₁w₂]
            _ = x := hxfix
            _ = w₁ * w₂ := hw₁w₂.symm
        obtain ⟨hbw₁eq, hbw₂eq⟩ := (mul_eq_mul_iff h.inf_eq hbw₁ hbw₂ hw₁ hw₂).mp hprod
        have hw₁C : w₁ ∈ W₁ ⊓ centralizer ({b} : Set G) :=
          ⟨hw₁, Subgroup.mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp hbw₁eq).symm⟩
        have hw₂C : w₂ ∈ W₂ ⊓ centralizer ({b} : Set G) :=
          ⟨hw₂, Subgroup.mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp hbw₂eq).symm⟩
        rw [← hw₁w₂]
        exact mul_mem (Subgroup.mem_sup_left hw₁C) (Subgroup.mem_sup_right hw₂C)
    have hinf : (W₁ ⊓ centralizer ({b} : Set G)) ⊓ (W₂ ⊓ centralizer ({b} : Set G)) = ⊥ := by
      have hle : (W₁ ⊓ centralizer ({b} : Set G)) ⊓ (W₂ ⊓ centralizer ({b} : Set G)) ≤
          W₁ ⊓ W₂ :=
        le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
      rw [h.inf_eq] at hle
      exact le_antisymm hle bot_le
    have hcard := card_sup_of_commute_of_inf_eq_bot _ _
      (fun x hx y hy => IsElemAbelian.comm h.elemAbelian
        ((inf_le_left.trans hW₁V) hx) ((inf_le_left.trans hW₂V) hy)) hinf
    rw [← hsup, hcard, hcard₁, hcard₂]
  · exact card_centralizer_swap h hb2 hb1 hb2'

theorem mem_of_commutator_mem (h : Cfg1667 M V W₁ W₂) (hg : InCalO 1 M ⊥ V g) {v b : G}
    (hv : v ∈ V) (hvU : v ∉ V ⊓ conjSubgroup M g) (hb : b ∈ conjSubgroup V g ⊓ M)
    (hc : v * b * v⁻¹ * b⁻¹ ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M)) :
    b ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M) := by
  by_contra hbnot
  have hbV : b ∉ centralizer (V : Set G) := by
    intro hbc
    exact hbnot (by rw [← B_inf_centralizer_eq h hg]; exact ⟨hb, hbc⟩)
  have hcardC : Nat.card (V ⊓ centralizer ({b} : Set G) : Subgroup G) = 4 :=
    card_centralizer_of_mem_B h hg hb hbV
  let f : V →* V :=
    MonoidHom.mk' (fun w : V => ⟨(w : G) * b * (w : G)⁻¹ * b⁻¹, by
      have hbnorm : b ∈ normalizer (V : Set G) := by rw [h.normalizer_eq]; exact hb.2
      have hbw : b * (w : G)⁻¹ * b⁻¹ ∈ V :=
        (Subgroup.mem_normalizer_iff.1 hbnorm (w : G)⁻¹).1 (V.inv_mem w.2)
      simpa only [mul_assoc] using V.mul_mem w.2 hbw⟩)
      (by
        intro x y
        apply Subtype.ext
        exact commutator_mul_of_mem_B h hb x.2 y.2)
  have hker : f.ker = (V ⊓ centralizer ({b} : Set G)).subgroupOf V := by
    ext w
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hw
      have hw' : ⁅(w : G), b⁆ = 1 := by
        rw [commutatorElement_def]
        exact Subtype.ext_iff.mp hw
      exact ⟨w.2, commutatorElement_eq_one_iff_mul_comm.mp hw'⟩
    · rintro ⟨_, hcent⟩
      apply Subtype.ext
      have hw' : ⁅(w : G), b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr hcent
      rwa [commutatorElement_def] at hw'
  have hcardker : Nat.card f.ker = 4 := by
    rw [hker, s16c4v1_shp_card_subgroupOf inf_le_left]
    exact hcardC
  have hrange_le : f.range ≤
      (V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M)).subgroupOf V := by
    rintro _ ⟨w, rfl⟩
    rw [Subgroup.mem_subgroupOf]
    exact mem_commutator_of_relIndex_two h hg hv hvU hb hc w w.2
  have hcardrange : Nat.card f.range = 4 := by
    have hcm := Subgroup.card_ker_mul_card_range f
    rw [hcardker, h.card_V] at hcm
    omega
  have hle := Subgroup.card_le_of_le hrange_le
  rw [hcardrange] at hle
  have hUle : V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M) ≤ V :=
    inf_le_left.trans inf_le_left
  have hUcard : Nat.card ((V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M)).subgroupOf V) = 2 := by
    rw [s16c4v1_shp_card_subgroupOf hUle, card_U_inf_B h hg]
  rw [hUcard] at hle
  exact absurd hle (by norm_num)

theorem mem_of_commutator_mem' (h : Cfg1667 M V W₁ W₂) (hg : InCalO 1 M ⊥ V g) {i a : G}
    (hi : i ∈ conjSubgroup V g) (hiB : i ∉ conjSubgroup V g ⊓ M) (ha : a ∈ V ⊓ conjSubgroup M g)
    (hc : i * a * i⁻¹ * a⁻¹ ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M)) :
    a ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M) := by
  have hmain := mem_of_commutator_mem (h.conj g) (inCalO_bot_swap hg)
    (v := i) (b := a)
    (by simpa only [conjSubgroup_conjSubgroup_inv] using hi)
    (by simpa only [conjSubgroup_conjSubgroup_inv] using hiB)
    (by simpa only [conjSubgroup_conjSubgroup_inv] using ha)
    (by
      have h1 : i * a * i⁻¹ * a⁻¹ ∈ V ⊓ conjSubgroup M g ⊓ (conjSubgroup V g ⊓ M) := hc
      rw [inf_comm (V ⊓ conjSubgroup M g) (conjSubgroup V g ⊓ M)] at h1
      simpa only [conjSubgroup_conjSubgroup_inv] using h1)
  simpa only [conjSubgroup_conjSubgroup_inv,
    inf_comm (conjSubgroup V g ⊓ M) (V ⊓ conjSubgroup M g)] using hmain

end Cfg1667

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
