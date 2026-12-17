module

public import CFSG.RankThree.PartTwo.Sec21.FF79Sec4Str
public import CFSG.RankThree.PartTwo.Sec21.FF79KFacts
public import CFSG.RankThree.PartTwo.Sec21.FF79Sec4Defs
import CFSG.Mathlib.Algebra.Star.SelfAdjoint
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.RankThree.PartTwo.Sec21.FF79Vocab_5

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF79

open CFSG CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise

variable {G : Type} [Group G]

private lemma op2_pow {H : Subgroup G} {y : G} (hy : y ∈ Op 2 H) : ∃ n : ℕ, y ^ (2 ^ n) = 1 := by
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hy
  obtain ⟨n, hn⟩ := pCore_isPGroup (p := 2) (G := H) ⟨w, hw⟩
  have h1 : w ^ 2 ^ n = 1 := congrArg Subtype.val hn
  exact ⟨n, by rw [← map_pow, h1, map_one]⟩

private lemma op2_le {H : Subgroup G} {y : G} (hy : y ∈ Op 2 H) : y ∈ H := by
  obtain ⟨w, _, rfl⟩ := Subgroup.mem_map.mp hy
  exact w.2

private theorem main_aux (hT : FF79KTransvL5) {b x z t : G} (hc : FF79CentL5 x b z)
    (hxo : x ^ 3 = 1) (hb : orderOf b = 3) (hz : orderOf z = 3)
    (hzb : z ∉ Subgroup.zpowers b) (hbz : b * z = z * b) (ht2 : orderOf t = 2)
    (htx : t * x = x * t) (htz : t * z = z * t) (htb : t * b * t⁻¹ = b⁻¹) :
    ∀ y ∈ Op 2 (Cen t) ⊓ Cen x, ∀ y' ∈ Op 2 (Cen t) ⊓ Cen x,
      y * y' * y⁻¹ * y'⁻¹ ∈ Subgroup.zpowers t := by
  obtain ⟨X, J', hXc, hJc, hXodd, ⟨e⟩, hXJ, hdec, hbJ, hzJ, h7⟩ := hc.exists_decomp
  have hxt : t ∈ Cen x := Subgroup.mem_centralizer_singleton_iff.mpr htx
  have htJ : t ∈ J' := by
    refine mem_J_of_two_power hxo hXc hJc hXodd hXJ (hdec t hxt) (n := 1) ?_
    simpa [ht2] using pow_orderOf_eq_one t
  have h2J : ∀ y ∈ Op 2 (Cen t) ⊓ Cen x, y ∈ J' := fun y hy => by
    obtain ⟨n, hn⟩ := op2_pow hy.1
    exact mem_J_of_two_power hxo hXc hJc hXodd hXJ (hdec y hy.2) hn
  set t' : J' := ⟨t, htJ⟩ with ht'
  set b' : J' := ⟨b, hbJ⟩ with hb'
  set z' : J' := ⟨z, hzJ⟩ with hz'
  let R : Subgroup G := Op 2 (Cen t) ⊓ Cen x
  let R' : Subgroup (GL (Fin 5) (ZMod 2)) := (R.subgroupOf J').map e.toMonoidHom
  have hR'mem : ∀ a : J', e a ∈ R' ↔ (a : G) ∈ R := by
    intro a
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_subgroupOf]
  have hord : ∀ a : J', orderOf (e a) = orderOf (a : G) := fun a => by
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_coe]
  have hcomm : ∀ a c : J', (a : G) * c = c * a → e a * e c = e c * e a := fun a c h => by
    rw [← map_mul, ← map_mul]; exact congrArg e (Subtype.ext h)
  have hcomm' : ∀ a c : J', e a * e c = e c * e a → (a : G) * c = c * a := fun a c h => by
    rw [← map_mul, ← map_mul] at h
    exact congrArg Subtype.val (e.injective h)
  have hsy : e t' * e b' * (e t')⁻¹ = (e b')⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
    exact congrArg e (Subtype.ext htb)
  have hzy : e z' ∉ Subgroup.zpowers (e b') := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← map_zpow] at hk
    have := congrArg Subtype.val (e.injective hk)
    exact hzb (Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using this⟩)
  have hR'p : IsPGroup 2 R' := by
    rintro ⟨r, hr⟩
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hr
    obtain ⟨n, hn⟩ := op2_pow (Subgroup.mem_subgroupOf.mp ha).1
    refine ⟨n, Subtype.ext ?_⟩
    have : a ^ 2 ^ n = 1 := Subtype.ext hn
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← map_pow, this, map_one]
  have hR'le : R' ≤ Subgroup.centralizer ({e t'} : Set (GL (Fin 5) (ZMod 2))) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hr
    have haR : (a : G) ∈ R := Subgroup.mem_subgroupOf.mp ha
    have : (a : G) ∈ Cen t := op2_le haR.1
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hcomm t' a (Subgroup.mem_centralizer_singleton_iff.mp this).symm).symm
  have hR'norm : ∀ g ∈ Subgroup.centralizer ({e t'} : Set (GL (Fin 5) (ZMod 2))), ∀ r ∈ R',
      g * r * g⁻¹ ∈ R' := by
    intro g hg r hr
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hr
    obtain ⟨g0, rfl⟩ := e.surjective g
    have haR : (a : G) ∈ R := Subgroup.mem_subgroupOf.mp ha
    have hg0 : (g0 : G) ∈ Cen t := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (hcomm' g0 t' (Subgroup.mem_centralizer_singleton_iff.mp hg))
    have h1 : (g0 : G) * a * (g0 : G)⁻¹ ∈ R :=
      ⟨op2_conj hg0 haR.1, by
        have hg0x : (g0 : G) ∈ Cen x := hJc g0.2
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg0x haR.2) (Subgroup.inv_mem _ hg0x)⟩
    have := (hR'mem (g0 * a * g0⁻¹)).mpr h1
    simpa using this
  have hcent : 7 ∣ Nat.card ↥(Subgroup.centralizer ({e b'} : Set (GL (Fin 5) (ZMod 2)))) := by
    rw [card_cent_transport e b hbJ]; exact h7
  intro y hy y' hy'
  have key := hT (e t') (e b') (e z') (by rw [hord]; exact ht2) (by rw [hord]; exact hb) hcent
    hsy (by rw [hord]; exact hz)
    (hcomm z' b' hbz.symm) hzy
    (hcomm t' z' htz) R' hR'p hR'le hR'norm
    (e ⟨y, h2J y hy⟩) ((hR'mem _).mpr hy) (e ⟨y', h2J y' hy'⟩) ((hR'mem _).mpr hy')
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp key
  rw [← map_zpow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at hk
  have := congrArg Subtype.val (e.injective hk)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using this⟩

theorem ff79_4_4Bi_of (hstr : FF79_4_3Str) (hT : FF79KTransvL5) : FF79_4_4Bi := by
  intro G _ _ b J B b₁ b₂ h4 t ht x hx
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hb3, hb₁3, hb₂3, hbb₁, hbb₂, hb₁b₂, hn₁, hn₂⟩ := z_sec4_facts h4
  have hS := hstr G b J B b₁ b₂ h4
  have hbo : orderOf b = 3 := h4.hyp.ord
  have hone : ∀ w : G, w ∉ Subgroup.zpowers b → w ≠ 1 := fun w hw h1 =>
    hw (h1 ▸ Subgroup.one_mem _)
  have hcb : t * b * t⁻¹ = b⁻¹ := ht.inv
  rcases hx with rfl | rfl
  · exact main_aux hT hS.cent₁ hb₁3 hbo (orderOf_eq_prime hb₂3 (hone _ hn₂)) hn₂ hbb₂ ht.ord
      ht.comm₁ ht.comm₂ hcb
  · exact main_aux hT hS.cent₂ hb₂3 hbo (orderOf_eq_prime hb₁3 (hone _ hn₁)) hn₁ hbb₁ ht.ord
      ht.comm₂ ht.comm₁ hcb

end CFSG.RankThree.PartTwo.Sec21.FF79
