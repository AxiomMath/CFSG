module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

namespace CFSG
end CFSG
open CFSG

/-!
# The derived subgroup of `S₄`

Every 3-cycle is a commutator of two transpositions.  Since 3-cycles generate
the alternating group, this identifies `[S₄,S₄]` with `A₄`.
-/

noncomputable section

namespace CFSG.GorensteinWalter

open Equiv
open Equiv.Perm
open scoped commutatorElement

private theorem threeCycle_mem_commutator_perm_four
    (g : Equiv.Perm (Fin 4)) (hg : g.IsThreeCycle) :
    g ∈ commutator (Equiv.Perm (Fin 4)) := by
  have hsupport : g.supportFinset.Nonempty := Finset.card_pos.mp (by
    rw [hg.card_supportFinset]
    norm_num)
  obtain ⟨a, ha⟩ := hsupport
  let s : Equiv.Perm (Fin 4) := Equiv.swap a (g a)
  let t : Equiv.Perm (Fin 4) := Equiv.swap (g a) (g (g a))
  have hrep : g = s * t := by
    exact (hg.eq_swap_mul_swap_iff_mem_supportFinset).2 ha
  have hs : s⁻¹ = s := by simp [s]
  have ht : t⁻¹ = t := by simp [t]
  have hts : t * s = g⁻¹ := by
    rw [hrep, mul_inv_rev, hs, ht]
  have hg3 : g ^ 3 = 1 := by
    rw [← hg.orderOf]
    exact pow_orderOf_eq_one g
  have hpow : (g⁻¹) ^ 2 = g := by
    have hginv : g⁻¹ = g ^ 2 := by
      apply (inv_eq_iff_mul_eq_one).2
      simpa [pow_succ, mul_assoc] using hg3
    rw [hginv, ← pow_mul]
    norm_num
    calc
      g ^ 4 = g ^ (3 + 1) := by norm_num
      _ = g ^ 3 * g ^ 1 := by rw [pow_add]
      _ = g := by rw [hg3]; simp
  have hcomm : ⁅t, s⁆ = g := by
    rw [commutatorElement_def, ht, hs]
    change (t * s) ^ 2 = g
    rw [hts, hpow]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator
    (show t ∈ (⊤ : Subgroup (Equiv.Perm (Fin 4))) by trivial)
    (show s ∈ (⊤ : Subgroup (Equiv.Perm (Fin 4))) by trivial)

/-- The commutator subgroup of `S₄` is `A₄`. -/
public theorem commutator_perm_fin_four_eq_alternatingGroup :
    commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) := by
  apply le_antisymm alternatingGroup.commutator_perm_le
  intro g hg
  let ga : alternatingGroup (Fin 4) := ⟨g, hg⟩
  have hga : ga ∈ Subgroup.closure
      {z : alternatingGroup (Fin 4) |
        (z : Equiv.Perm (Fin 4)).IsThreeCycle} := by
    rw [alternatingGroup.closure_isThreeCycles_eq_top]
    trivial
  change (ga : Equiv.Perm (Fin 4)) ∈ commutator (Equiv.Perm (Fin 4))
  refine Subgroup.closure_induction
    (k := {z : alternatingGroup (Fin 4) |
      (z : Equiv.Perm (Fin 4)).IsThreeCycle})
    (p := fun (z : alternatingGroup (Fin 4)) _ =>
      (z : Equiv.Perm (Fin 4)) ∈ commutator (Equiv.Perm (Fin 4)))
    (x := ga) ?_ ?_ ?_ ?_ hga
  · intro z hz
    exact threeCycle_mem_commutator_perm_four z hz
  · exact (commutator (Equiv.Perm (Fin 4))).one_mem
  · intro x y hx hy hx' hy'
    exact (commutator (Equiv.Perm (Fin 4))).mul_mem hx' hy'
  · intro x hx hx'
    exact (commutator (Equiv.Perm (Fin 4))).inv_mem hx'

end CFSG.GorensteinWalter

end

namespace CFSG.RankThree.PartTwo.Sec11.KS11Lie5Proof
set_option linter.unusedSectionVars false
variable {L : Type} [Field L] {ζ : Lˣ}

public theorem _root_.CFSG.StandardType.QTwo.qtwoDU5_pow_val_inj (hζ : orderOf ζ = 3) {a b : ZMod 3} (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  have h1 := pow_inj_mod.1 h
  rw [hζ, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at h1
  exact ZMod.val_injective 3 h1

end CFSG.RankThree.PartTwo.Sec11.KS11Lie5Proof

namespace CFSG.ComponentClassification.Sol76.Sig
open CFSG
open Subgroup
variable {X : Type} [Group X]

public theorem map_conj_le_centralizer_aux {B C : Subgroup X}
    (h : B ≤ centralizer (C : Set X)) (g : X) :
    B.map (MulAut.conj g).toMonoidHom ≤
      centralizer ((C.map (MulAut.conj g).toMonoidHom : Subgroup X) : Set X) := by
  rintro _ ⟨b, hb, rfl⟩
  rw [mem_centralizer_iff]
  rintro _ ⟨c, hc, rfl⟩
  have hcb : c * b = b * c := mem_centralizer_iff.mp (h hb) c hc
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  calc g * c * g⁻¹ * (g * b * g⁻¹) = g * (c * b) * g⁻¹ := by group
    _ = g * (b * c) * g⁻¹ := by rw [hcb]
    _ = g * b * g⁻¹ * (g * c * g⁻¹) := by group

end CFSG.ComponentClassification.Sol76.Sig

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem late_orderOf_four {k z : G} (hkk : k * k = z) (hz1 : z ≠ 1) (hzz : z * z = 1) :
    orderOf k = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow (x := k) (p := 2) (n := 1) ?_ ?_
  · simpa using h
  · rw [pow_one, pow_two, hkk]
    exact hz1
  · have h2 : k ^ 2 = z := by rw [pow_two, hkk]
    rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 from rfl, pow_mul, h2, pow_two, hzz]

end CFSG

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk93M12
open Subgroup

public theorem elemAb_card_le_two {G : Type*} [Group G] [Finite G] {S : Subgroup G} {σ : G}
    (hσ : σ * σ = 1) (h : ∀ x ∈ S, x = 1 ∨ x = σ) : Nat.card ↥S ≤ 2 := by
  have hle : S ≤ zpowers σ := by
    intro x hx
    rcases h x hx with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  have h2 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hσ)
  calc Nat.card ↥S ≤ Nat.card ↥(zpowers σ) := Subgroup.card_le_of_le hle
    _ = orderOf σ := Nat.card_zpowers σ
    _ ≤ 2 := Nat.le_of_dvd two_pos h2

end CFSG.GH74.GLS.IVK.Proofs2.Ivk93M12

namespace CFSG.ComponentClassification.CatFC.PSLSmallGraph3
variable {K : Type} [Field K]

public theorem exists_cube_root [Finite K] (hK : Nat.card K = 9) (u : Kˣ) : ∃ c : Kˣ, c ^ 3 = u := by
  have hc : (Nat.card Kˣ).Coprime 3 := by rw [Nat.card_units, hK]; norm_num
  exact ⟨(powCoprime hc).symm u, by simpa using (powCoprime hc).apply_symm_apply u⟩

end CFSG.ComponentClassification.CatFC.PSLSmallGraph3

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02.L4U4
open Subgroup
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem card_sup_mul_card_inf_of_comm (L R : Subgroup K)
    (hc : ∀ x ∈ L, ∀ y ∈ R, x * y = y * x) :
    Nat.card (L ⊔ R : Subgroup K) * Nat.card (L ⊓ R : Subgroup K) = Nat.card L * Nat.card R := by
  let μ : L × R →* K := MonoidHom.noncommCoprod L.subtype R.subtype fun x y => hc x x.2 y y.2
  have hμ : ∀ x : L × R, μ x = (x.1 : K) * x.2 := fun _ => rfl
  have hrange : μ.range = L ⊔ R := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hμ]
      exact mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)
    · refine sup_le (fun l hl => ⟨(⟨l, hl⟩, 1), by rw [hμ]; simp⟩)
        (fun r hr => ⟨(1, ⟨r, hr⟩), by rw [hμ]; simp⟩)
  have hker : Nat.card μ.ker = Nat.card (L ⊓ R : Subgroup K) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1.1 : K), x.1.1.2, ?_⟩
        invFun := fun z => ⟨(⟨z, z.2.1⟩, ⟨(z : K)⁻¹, inv_mem z.2.2⟩), ?_⟩
        left_inv := fun x => ?_
        right_inv := fun z => rfl }
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_eq_inv] at h
      rw [h]
      exact R.inv_mem x.1.2.2
    · rw [MonoidHom.mem_ker, hμ]
      exact mul_inv_cancel _
    · apply Subtype.ext
      have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_inv_eq] at h
      exact Prod.ext rfl (Subtype.ext h)
  have := Subgroup.card_ker_mul_card_range μ
  rw [hrange, hker, Nat.card_prod] at this
  rw [mul_comm]; exact this

end CFSG.ComponentClassification.Sol76.Sig.GSYard02.L4U4

namespace CFSG.Wreathed.ReducedInvolution

public theorem eq_one_of_pow_two_pow {G : Type*} [Monoid G] {g : G} {s : ℕ} (hg : g ^ 2 ^ s = 1)
    (hodd : Odd (orderOf g)) : g = 1 := by
  have hcop : (orderOf g).Coprime (2 ^ s) :=
    Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr hodd)
  exact orderOf_eq_one_iff.mp (hcop.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hg))

end CFSG.Wreathed.ReducedInvolution

namespace CFSG.RankThree.PartTwo.Sec14.Ronan1411L37
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {K : Type} [Field K]

public theorem eq_one_of_sq_cube {κ : Kˣ} (h2 : κ ^ 2 = 1) (h3 : κ ^ 3 = 1) : κ = 1 := by
  calc κ = κ ^ 3 * (κ ^ 2)⁻¹ := by group
    _ = 1 := by rw [h2, h3, inv_one, mul_one]

end CFSG.RankThree.PartTwo.Sec14.Ronan1411L37

namespace CFSG.ClassicalInvolution.Q3.Sec13.L94
open CFSG
open CFSG.ClassicalInvolution
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem comm_of_conj_eq {x y : G} (h : y * x * y⁻¹ = x) : x * y = y * x := by
  calc x * y = y * x * y⁻¹ * y := by rw [h]
    _ = y * x := by group

end CFSG.ClassicalInvolution.Q3.Sec13.L94

namespace CFSG.ComponentClassification.FooteLit.AltCore
open Equiv
open Equiv.Perm

public theorem sign_eq_one_of_odd {α : Type*} [DecidableEq α] [Fintype α] {σ : Perm α}
    (h : Odd (orderOf σ)) : Perm.sign σ = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : Perm.sign σ ^ (2 * k + 1) = 1 := by
    rw [← map_pow, ← hk, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (Perm.sign σ) with h2 | h2
  · exact h2
  · rw [h2, pow_succ, pow_mul] at h1
    simp at h1

end CFSG.ComponentClassification.FooteLit.AltCore

namespace CFSG.AGLEmbeddingD2.McLaughlin.OddIndex

public theorem eq_zpowers_of_card_three {G : Type*} [Group G] [Finite G] {B : Subgroup G} (hB : Nat.card B = 3)
    {a : G} (haB : a ∈ B) (ha1 : a ≠ 1) : B = Subgroup.zpowers a := by
  have hdvd : orderOf a ∣ 3 := by
    rw [← hB]
    exact Subgroup.orderOf_dvd_natCard B haB
  have ho : orderOf a = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) ha1
    · exact h
  have hle : Subgroup.zpowers a ≤ B := (Subgroup.zpowers_le).mpr haB
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Nat.card_zpowers, ho, hB]

end CFSG.AGLEmbeddingD2.McLaughlin.OddIndex
