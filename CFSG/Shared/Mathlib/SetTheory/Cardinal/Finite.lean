module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.GroupTheory.GroupAction.Quotient

namespace CFSG.Monster.B.TwoA.Fischer

public theorem natCard_subgroupOf {G : Type*} [Group G] (H K : Subgroup G) :
    Nat.card (H.subgroupOf K) = Nat.card ↥(H ⊓ K) := by
  rw [← Subgroup.inf_subgroupOf_right]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv

end CFSG.Monster.B.TwoA.Fischer

namespace CFSG.Monster.B.Pinned.CommData

public theorem card_mult (p n : ℕ) [NeZero p] : Nat.card (Multiplicative (Fin n → ZMod p)) = p ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CFSG.Monster.B.Pinned.CommData

namespace CFSG.Quasithin.H13.NQCore.U3O
open MulAction

public theorem card_dvd_of_free {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ g : G, ∀ x : X, g • x = x → g = 1) : Nat.card G ∣ Nat.card X := by
  have hst : ∀ b : X, stabilizer G b = ⊥ := fun b => by
    ext g
    rw [mem_stabilizer_iff, Subgroup.mem_bot]
    exact ⟨h g b, fun hg => by rw [hg, one_smul]⟩
  rw [Nat.card_congr (selfEquivOrbitsQuotientProd hst), Nat.card_prod]
  exact Dvd.intro_left _ rfl

end CFSG.Quasithin.H13.NQCore.U3O

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
open scoped commutatorElement
variable {K : Type*} [Field K]

public theorem exists_ne_zero_ne_one (h3 : 3 ≤ Nat.card K) : ∃ l : K, l ≠ 0 ∧ l ≠ 1 := by
  by_contra hcon
  have hcon' : ∀ l : K, l ≠ 0 → l = 1 := fun l hl => by
    by_contra h
    exact hcon ⟨l, hl, h⟩
  have hsurj : Function.Surjective (fun x : Fin 2 => if x = 0 then (0 : K) else 1) := by
    intro l
    by_cases hl : l = 0
    · exact ⟨0, by simp [hl]⟩
    · exact ⟨1, by simp [hcon' l hl]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_fin] at hle
  omega

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym

public theorem card_centralizer_map {G : Type*} [Group G] (φ : G ≃* G) (g : G) :
    Nat.card (Subgroup.centralizer {φ g}) = Nat.card (Subgroup.centralizer {g}) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨φ.symm x.1, ?_⟩
      invFun := fun y => ⟨φ y.1, ?_⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  · have := Subgroup.mem_centralizer_singleton_iff.mp x.2
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    simpa using this.map φ.symm
  · exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((Subgroup.mem_centralizer_singleton_iff.mp y.2).map φ)

end CFSG.HardMathSupport.RichardWeiss.ExceptionalClosure.AutSym

namespace CFSG

public theorem natCard_centralizer_eq_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj c).toEquiv fun g => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  constructor
  · intro hg
    exact hg.conj c
  · intro hg
    exact (Commute.conj_iff c).mp hg

end CFSG

namespace CFSG.RankThree.PartTwo.Census.Carrier.G2Three
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem card_le_two_of_forall {t : H} {Q : Subgroup H} (hQ : ∀ q ∈ Q, q = 1 ∨ q = t) :
    Nat.card Q ≤ 2 := by
  classical
  have hinj : Function.Injective fun q : Q => decide ((q : H) = 1) := by
    intro a b hab
    simp only at hab
    apply Subtype.ext
    rcases hQ a a.2 with ha | ha <;> rcases hQ b b.2 with hb | hb
    · rw [ha, hb]
    · rw [ha, hb] at hab ⊢
      simp at hab
      exact hab.symm
    · rw [ha, hb] at hab ⊢
      simp at hab
      exact hab
    · rw [ha, hb]
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h

end CFSG.RankThree.PartTwo.Census.Carrier.G2Three

namespace CFSG

public theorem card_center_congr {A B : Type*} [Group A] [Group B] (ψ : A ≃* B) :
    Nat.card (Subgroup.center A) = Nat.card (Subgroup.center B) :=
  Nat.card_congr (Subgroup.centerCongr ψ).toEquiv

end CFSG

namespace CFSG

public theorem card_mul_card_le_of_inf_eq_bot {G : Type*} [Group G] {A D D' : Subgroup G}
    [Finite A] (hD : D ≤ A) (hD' : D' ≤ A) (hDD' : D ⊓ D' = ⊥) :
    Nat.card D * Nat.card D' ≤ Nat.card A := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective
    (fun p : D × D' => (⟨p.1 * p.2, A.mul_mem (hD p.1.2) (hD' p.2.2)⟩ : A))
    fun p q h =>
      Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hDD') (congrArg Subtype.val h)

end CFSG

namespace CFSG
variable {G : Type} [Group G]

public theorem eq_of_card_two {Z : Subgroup G} (hZ : Nat.card Z = 2) {a b : G} (ha : a ∈ Z) (hb : b ∈ Z)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : ↥Z)).mp hZ
  have h1 := hy ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
  have h2 := hy ⟨b, hb⟩ (fun h => hb1 (congrArg Subtype.val h))
  exact congrArg Subtype.val (h1.trans h2.symm)

end CFSG

namespace CFSG.OddStandard.SmallF3.Omega

public theorem sec12J_card_subtype_le {α : Type*} [Finite α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    Nat.card {a // P a} ≤ Nat.card {a // Q a} :=
  Nat.card_le_card_of_injective (fun a => ⟨a.1, h a.1 a.2⟩)
    (fun _ _ hab => Subtype.ext (congrArg (fun z : {a // Q a} => z.1) hab))

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Quasithin.AppendixH.H12.Model

public theorem card_subtype_mem {α : Type*} (l : List α) (h : l.Nodup) :
    Nat.card {x // x ∈ l} = l.length := by
  have hbij : Function.Bijective
      (fun i : Fin l.length => (⟨l.get i, List.get_mem l i⟩ : {x // x ∈ l})) := by
    constructor
    · intro i j hij
      exact (List.nodup_iff_injective_get.mp h) (Subtype.ext_iff.mp hij)
    · intro x
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.2
      exact ⟨i, Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end CFSG.Quasithin.AppendixH.H12.Model

namespace CFSG.OddStandard.HigherRank.YamadaG23

public theorem card_mem_list {l : List ℕ} (hnd : l.Nodup) :
    Nat.card {a : ℕ // a ∈ l} = l.length := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun a => (List.mem_toFinset (l := l)).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnd]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG

public theorem card_vec (n : ℕ) : Nat.card (Multiplicative (Fin n → ZMod 2)) = 2 ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end CFSG

namespace CFSG
universe w

public theorem eq_or_eq_or_eq_or_eq_of_card_four {V : Type*} [Finite V]
    (hV : Nat.card V = 4) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (w : V) :
    w = a ∨ w = b ∨ w = c ∨ w = d := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hsub : ({a, b, c, d} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_eq_four]
    exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  have huniv : (Finset.univ : Finset V).card = 4 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV]
  have heq : ({a, b, c, d} : Finset V) = Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [huniv, hcard])
  have hw : w ∈ ({a, b, c, d} : Finset V) := by rw [heq]; exact Finset.mem_univ w
  simpa using hw

end CFSG

namespace CFSG.Semidihedral.GL2IndexThree
universe u
variable {Y : Type u} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem normal_card_two_le_center (N : Subgroup Y) [N.Normal]
    (hN : Nat.card N = 2) : N ≤ Subgroup.center Y := by
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : N)).mp hN
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro g
  by_cases hxone : x = 1
  · simp [hxone]
  have hxne : (⟨x, hx⟩ : N) ≠ 1 := by
    intro h
    exact hxone (congrArg Subtype.val h)
  let y : N := ⟨g * x * g⁻¹, (inferInstance : N.Normal).conj_mem x hx g⟩
  have hyne : y ≠ 1 := by
    intro h
    have hconj : g * x * g⁻¹ = 1 := congrArg Subtype.val h
    have hmul : g * x = g := by
      simpa using (mul_inv_eq_iff_eq_mul.mp hconj)
    exact hxone (mul_left_cancel (hmul.trans (mul_one g).symm))
  have hyx : y = (⟨x, hx⟩ : N) := (huniq y hyne).trans (huniq _ hxne).symm
  have hconj : g * x * g⁻¹ = x := congrArg Subtype.val hyx
  exact mul_inv_eq_iff_eq_mul.mp hconj

end CFSG.Semidihedral.GL2IndexThree

namespace CFSG

public theorem card_eq_mul_of_factor {H : Type*} [Group H] {R N X : Subgroup H}
    (hNR : N ≤ R) (hXR : X ≤ R) (hNX : N ⊓ X = ⊥)
    (h : ∀ r ∈ R, ∃ n ∈ N, ∃ x ∈ X, r = n * x) :
    Nat.card R = Nat.card N * Nat.card X := by
  have hbij : Function.Bijective (fun p : N × X =>
      (⟨(p.1 : H) * (p.2 : H), R.mul_mem (hNR p.1.2) (hXR p.2.2)⟩ : R)) := by
    constructor
    · intro p q hpq
      have h1 : (p.1 : H) * (p.2 : H) = (q.1 : H) * (q.2 : H) := congrArg Subtype.val hpq
      have h2 : (q.1 : H)⁻¹ * (p.1 : H) = (q.2 : H) * (p.2 : H)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
        exact h1.symm ▸ rfl
      have h3 : (q.1 : H)⁻¹ * (p.1 : H) ∈ N ⊓ X :=
        ⟨N.mul_mem (N.inv_mem q.1.2) p.1.2, h2 ▸ X.mul_mem q.2.2 (X.inv_mem p.2.2)⟩
      rw [hNX, Subgroup.mem_bot, inv_mul_eq_one] at h3
      have h4 : p.1 = q.1 := Subtype.ext h3.symm
      have h5 : (p.2 : H) = q.2 := by
        have : (p.1 : H) * (p.2 : H) = (p.1 : H) * (q.2 : H) := by rw [h1, h3]
        exact mul_left_cancel this
      exact Prod.ext h4 (Subtype.ext h5)
    · rintro ⟨r, hr⟩
      obtain ⟨n, hn, x, hx, rfl⟩ := h r hr
      exact ⟨(⟨n, hn⟩, ⟨x, hx⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

end CFSG

namespace CFSG.StandardType.FrameBs

public theorem card_zmodFrame (p r : ℕ) :
    Nat.card (Fin r → Multiplicative (ZMod p)) = p ^ r := by
  rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end CFSG.StandardType.FrameBs
