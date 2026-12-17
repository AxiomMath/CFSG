module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5BModel
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Fusion
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

structure Sec5B59Hyp : Prop where
  h36 : Asc82Lemma36
  h37 : Asc82Lemma37
  h52b : Asc82Lemma52b
  h53 : Asc82Lemma53
  tab : Asc82Tab5
  h54 : Asc82Lemma54
  l58b : Asc82Lemma58b

variable [Finite G] {t : G} {L S : Subgroup G} {z r : G} {B A : Subgroup G}
  {φ : (Fin 6 → ZMod 2) → G}

omit [Finite G] in
private theorem conjClassIn_normalizer_inv {N : Subgroup G} {z m : G} (hm : m ∈ N)
    {y : G} (hy : y ∈ conjClassIn N z) : m * y * m⁻¹ ∈ conjClassIn N z := by
  obtain ⟨n, hn, rfl⟩ := hy
  exact ⟨m * n, N.mul_mem hm hn, by group⟩

theorem sec5b_zG_inter_A (hy : Sec5B59Hyp) (hR : Sec5RCtx G t L S z r B A)
    (hm : Sec5Model58 t L z r A φ) {x : G} (hxA : x ∈ A) (hx : ∃ g : G, g⁻¹ * z * g = x) :
    x ∈ wclass φ 3 ∪ wclass φ 4 := by
  obtain ⟨g, hgx⟩ := hx
  obtain ⟨k, hk6, hxk⟩ := hm.perm.exists_wclass hxA
  have hz2 : orderOf z = 2 := hR.pocket.1
  have hxcomm : x ∈ centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    obtain ⟨v, rfl⟩ := (hm.perm.mem_iff x).mp hxA
    rw [← hm.map_one]
    exact perm6_mul_comm hm v (fun _ => 1)
  interval_cases k
  ·
    have hx1 : x = 1 := by
      have h := hm.perm.wclass_zero
      rw [h] at hxk
      simpa using hxk
    have hz1 : z = 1 := by
      calc z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        _ = g * x * g⁻¹ := by rw [hgx]
        _ = 1 := by rw [hx1]; group
    rw [hz1, orderOf_one] at hz2
    exact absurd hz2 (by norm_num)
  ·
    have hK2 : Kind5 L x 2 := by
      obtain ⟨v, hv, hxv⟩ := hxk
      have htype := hm.type_one v (Or.inl hv)
      rw [hxv] at htype
      exact htype
    have h54 := hy.h54 G t L S z hR.toSec5Ctx g (by rw [hgx]; exact hxcomm)
    rw [hgx] at h54
    rcases h54 with hzL | hK3
    · obtain ⟨h, hhL, hxh⟩ := hzL
      have hxL : x ∈ L := by
        rw [hxh]
        exact L.mul_mem (L.mul_mem hhL (IsI4PlusIn.mem hR.pocket)) (L.inv_mem hhL)
      exact absurd ((hm.mem_L_iff hxk).mp hxL) (by norm_num : ¬ Even 1)
    · have hx2 : orderOf x = 2 := by rw [← hgx, GF2Type.CenterFour.orderOf_conj_eq', hz2]
      have hxN : x ∈ normalizer (L : Set G) := by
        obtain ⟨α, hα⟩ := hK2
        exact inducesTypeSome_mem_normalizer hα
      exact absurd hK3 (hy.tab.excl G L hR.toSec5Ctx.toSec5Setting.isOm6Z2 x hx2 hxN
        2 3 (by norm_num) (by norm_num) (by norm_num) hK2)
  ·
    obtain ⟨a, haH, hax⟩ := hm.perm.exists_conj hxk hm.tz_mem_wclass
    have hconj : (g * a⁻¹)⁻¹ * z * (g * a⁻¹) = t * z := by
      calc (g * a⁻¹)⁻¹ * z * (g * a⁻¹) = a * (g⁻¹ * z * g) * a⁻¹ := by group
        _ = a * x * a⁻¹ := by rw [hgx]
        _ = t * z := hax
    exact absurd hconj
      (sec5_tz_not_conj_z hy.h36 hy.h37 hy.h52b hy.h53 hy.tab hR.toSec5Ctx (g * a⁻¹))
  · exact Or.inl hxk
  · exact Or.inr hxk
  ·
    have hK2 : Kind5 L x 2 := by
      obtain ⟨v, hv, hxv⟩ := hxk
      have htype := hm.type_one v (Or.inr hv)
      rw [hxv] at htype
      exact htype
    have h54 := hy.h54 G t L S z hR.toSec5Ctx g (by rw [hgx]; exact hxcomm)
    rw [hgx] at h54
    rcases h54 with hzL | hK3
    · obtain ⟨h, hhL, hxh⟩ := hzL
      have hxL : x ∈ L := by
        rw [hxh]
        exact L.mul_mem (L.mul_mem hhL (IsI4PlusIn.mem hR.pocket)) (L.inv_mem hhL)
      exact absurd ((hm.mem_L_iff hxk).mp hxL) (by norm_num : ¬ Even 5)
    · have hx2 : orderOf x = 2 := by rw [← hgx, GF2Type.CenterFour.orderOf_conj_eq', hz2]
      have hxN : x ∈ normalizer (L : Set G) := by
        obtain ⟨α, hα⟩ := hK2
        exact inducesTypeSome_mem_normalizer hα
      exact absurd hK3 (hy.tab.excl G L hR.toSec5Ctx.toSec5Setting.isOm6Z2 x hx2 hxN
        2 3 (by norm_num) (by norm_num) (by norm_num) hK2)
  ·
    have hxt : x = t := by
      have h := hm.perm.wclass_six
      rw [h] at hxk
      have hx1 : x = φ (fun _ => 1) := hxk
      rw [hx1, hm.map_one]
    exact absurd (hgx.trans hxt) (sec5_t_not_conj_z hy.h37 hR.toSec5Ctx g)

theorem sec5b_zM_eq (hy : Sec5B59Hyp) (hR : Sec5RCtx G t L S z r B A)
    (hm : Sec5Model58 t L z r A φ) :
    conjClassIn (normalizer (A : Set G)) z = wclass φ 3 ∪ wclass φ 4 := by
  apply Set.Subset.antisymm
  · rintro x ⟨m, hmN, rfl⟩
    exact sec5b_zG_inter_A hy hR hm (normalizer_conj_mem hmN hm.mem_A.2.2) ⟨m⁻¹, by group⟩
  · have hTz : z ∈ conjClassIn (normalizer (A : Set G)) z := ⟨1, one_mem _, by group⟩
    have hz2 : orderOf z = 2 := hR.pocket.1
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hz2
      exact absurd hz2 (by norm_num)
    have hTA : conjClassIn (normalizer (A : Set G)) z ⊆ (A : Set G) := by
      rintro y ⟨m, hmN, rfl⟩
      exact normalizer_conj_mem hmN hm.mem_A.2.2
    have hTinv : ∀ m ∈ normalizer (A : Set G),
        ∀ y ∈ conjClassIn (normalizer (A : Set G)) z,
          m * y * m⁻¹ ∈ conjClassIn (normalizer (A : Set G)) z :=
      fun m hmN _ hy => conjClassIn_normalizer_inv hmN hy
    have hnotL : ¬ conjClassIn (normalizer (A : Set G)) z ⊆ (L : Set G) :=
      hm.not_subset_L (hirr := hy.l58b G t L S z r B A hR) hTA hTinv ⟨z, hTz, hz1⟩
    obtain ⟨y, hyT, hyL⟩ := Set.not_subset.mp hnotL
    have hy34 : y ∈ wclass φ 3 ∪ wclass φ 4 := by
      rcases hyT with ⟨m, hmN, rfl⟩
      exact sec5b_zG_inter_A hy hR hm (normalizer_conj_mem hmN hm.mem_A.2.2) ⟨m⁻¹, by group⟩
    have hyW4 : y ∉ wclass φ 4 := fun hy4 =>
      hyL ((hm.mem_L_iff hy4).mpr (by norm_num : Even 4))
    have hy3 : y ∈ wclass φ 3 := by
      rcases hy34 with h | h
      · exact h
      · exact absurd h hyW4
    have hW4 : wclass φ 4 ⊆ conjClassIn (normalizer (A : Set G)) z :=
      hm.perm.wclass_subset_of_inter
        (fun _ ha _ hy => conjClassIn_normalizer_inv ha.2 hy)
        ⟨z, hTz, hm.z_mem_wclass⟩
    have hW3 : wclass φ 3 ⊆ conjClassIn (normalizer (A : Set G)) z :=
      hm.perm.wclass_subset_of_inter
        (fun _ ha _ hy => conjClassIn_normalizer_inv ha.2 hy)
        ⟨y, hyT, hy3⟩
    rintro x (hx3 | hx4)
    · exact hW3 hx3
    · exact hW4 hx4

theorem sec5b_zM_ncard (hy : Sec5B59Hyp) (hR : Sec5RCtx G t L S z r B A)
    (hm : Sec5Model58 t L z r A φ) :
    (conjClassIn (normalizer (A : Set G)) z).ncard = 35 := by
  rw [sec5b_zM_eq hy hR hm]
  rw [Set.ncard_union_eq (hm.perm.disjoint_wclass (by norm_num : (3 : ℕ) ≠ 4))]
  rw [IsPerm6.ncard_wclass hm.perm 3, IsPerm6.ncard_wclass hm.perm 4]
  norm_num [Nat.choose]

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {L : Subgroup G} {S : Subgroup G} {z : G} {r : G} {B : Subgroup G} {A : Subgroup G} {φ : (Fin 6 → ZMod 2) → G}

public theorem sec5b_tM_subset (hy : Sec5B59Hyp) (hR : Sec5RCtx G t L S z r B A)
    (hm : Sec5Model58 t L z r A φ) :
    conjClassIn (normalizer (A : Set G)) t ⊆
      wclass φ 1 ∪ wclass φ 2 ∪ wclass φ 5 ∪ wclass φ 6 := by
  intro x hx
  rcases hx with ⟨m, hmM, rfl⟩
  have hxA : m * t * m⁻¹ ∈ (A : Set G) :=
    (Subgroup.mem_normalizer_iff.mp hmM t).mp hm.mem_A.1
  have hx1 : m * t * m⁻¹ ≠ 1 := by
    intro h
    refine sec5b_t_ne_one hR ?_
    have h2 : m * t = m * 1 := by
      rw [mul_one]
      exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h)
    exact mul_left_cancel h2
  have hzM : conjClassIn (normalizer (A : Set G)) z = wclass φ 3 ∪ wclass φ 4 :=
    sec5b_zM_eq hy hR hm
  have hxnotzM : m * t * m⁻¹ ∉ conjClassIn (normalizer (A : Set G)) z := by
    rintro ⟨m', hm'M, hxeq⟩
    have hz' : z = m'⁻¹ * (m * t * m⁻¹) * m' := by rw [hxeq]; group
    have hconj : (m'⁻¹ * m)⁻¹ * z * (m'⁻¹ * m) = t := by rw [hz']; group
    exact (sec5_t_not_conj_z hy.h37 hR.toSec5Ctx (m'⁻¹ * m)) hconj
  have hxnot3 : m * t * m⁻¹ ∉ wclass φ 3 := fun hw => hxnotzM (by rw [hzM]; exact Or.inl hw)
  have hxnot4 : m * t * m⁻¹ ∉ wclass φ 4 := fun hw => hxnotzM (by rw [hzM]; exact Or.inr hw)
  obtain ⟨k, hk1, hk6, hxWk⟩ := hm.perm.exists_wclass_pos hxA hx1
  have hk3 : k ≠ 3 := by rintro rfl; exact hxnot3 hxWk
  have hk4 : k ≠ 4 := by rintro rfl; exact hxnot4 hxWk
  have hk : k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> (simp only [Set.mem_union]; tauto)

end CFSG.OddStandard.SmallF3.Omega
