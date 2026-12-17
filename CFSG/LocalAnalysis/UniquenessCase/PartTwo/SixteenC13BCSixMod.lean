module

public import CFSG.Quasithin.Background.F918V2F
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Pointwise
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Basic_4

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin Subgroup

open scoped Pointwise

section Helpers

variable {W : Type} [CommGroup W]

private lemma s16c13bc_map_mul (a b : MulAut W) (I : Subgroup W) :
    I.map (b * a).toMonoidHom = (I.map a.toMonoidHom).map b.toMonoidHom :=
  (s1611e3_map_mul_map a b I).symm

private lemma s16c13bc_map_pow_add (z : MulAut W) (I : Subgroup W) (a b : ℕ) :
    (I.map (z ^ a).toMonoidHom).map (z ^ b).toMonoidHom = I.map (z ^ (b + a)).toMonoidHom := by
  rw [s1611e3_map_mul_map, ← pow_add]

private lemma s16c13bc_closure {L : Subgroup (MulAut W)} {J₀ J₁ : Subgroup W} {x : MulAut W}
    (hxL : x ∈ Subgroup.normalizer (L : Set (MulAut W)))
    (hxW : (J₀ ⊔ J₁).map x.toMonoidHom = J₀ ⊔ J₁)
    {I : Subgroup W} (hI : XMod.IsIrr ↥L I) (hIle : I ≤ J₀ ⊔ J₁) :
    XMod.IsIrr ↥L (I.map x.toMonoidHom) ∧ I.map x.toMonoidHom ≤ J₀ ⊔ J₁ :=
  ⟨s16c13bc_isIrr_map hxL hI, (Subgroup.map_mono hIle).trans (le_of_eq hxW)⟩

private lemma s16c13bc_fix_of_fixes {L : Subgroup (MulAut W)} {J : Subgroup W}
    (hJ : XMod.IsIrr ↥L J) (hE : Z391.EndUnitsTrivial L J)
    {c : MulAut W} (hc : ∀ l ∈ L, c * l = l * c) (hcJ : J.map c.toMonoidHom = J) :
    ∀ x ∈ J, c x = x := by
  have hcJ' : c • J = J := by rw [s1611e3_smul_eq_map]; exact hcJ
  have hpt := Z391.v2f_smul_eq_self (Λ := L) (c := c) hc (P := J) (R := J)
    hE hJ.1 (XMod.Iso.refl J) hcJ'
  intro x hx
  simpa [MulAut.smul_def] using hpt x hx

private lemma s16c13bc_two_mul_two_pow_mod_three (b : ℕ) : 2 * 2 ^ b % 3 ≠ 0 := by
  rw [← pow_succ']
  intro h
  have hdvd : 3 ∣ 2 ^ (b + 1) := Nat.dvd_of_mod_eq_zero h
  rw [pow_succ] at hdvd
  rcases (by norm_num : Nat.Prime 3).dvd_mul.1 hdvd with h3 | h3
  · exact two_pow_mod_three_ne_zero b (Nat.mod_eq_zero_of_dvd h3)
  · norm_num at h3

private lemma s16c13bc_eq_of_pow_eq {z : MulAut W} (hz3 : z ^ 3 = 1) {J : Subgroup W} {c : ℕ}
    (hc : c % 3 ≠ 0) (h : J.map (z ^ c).toMonoidHom = J) :
    J.map z.toMonoidHom = J := by
  have hmod : c % 3 = 1 ∨ c % 3 = 2 := by
    have hlt : c % 3 < 3 := Nat.mod_lt c (by norm_num)
    omega
  have hc' : z ^ c = z ^ (c % 3) := pow_eq_pow_mod c hz3
  rw [hc'] at h
  rcases hmod with hmod | hmod
  · rw [hmod, pow_one] at h
    exact h
  · rw [hmod] at h
    have h2 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
    rw [s16c13bc_map_zcube, hz3, Quasithin.n5_map_one] at h2
    exact h2.symm

private lemma s16c13bc_conj_fix {z w : MulAut W} (hz3 : z ^ 3 = 1) {J : Subgroup W}
    {i j : ℕ} (hij : j + i = 3) (hw : J.map w.toMonoidHom = J.map (z ^ i).toMonoidHom) :
    J.map (z ^ j * w).toMonoidHom = J := by
  rw [s16c13bc_map_mul, hw, s16c13bc_map_pow_add]
  rw [hij, hz3, Quasithin.n5_map_one]

private lemma s16c13bc_fix_of_conj {z w : MulAut W} (hz3 : z ^ 3 = 1)
    (hwz : w * z = z * w) {b : ℕ} (hwb : w ^ 2 ^ b = 1) {J : Subgroup W}
    {j : ℕ} (hj : j = 1 ∨ j = 2) (hfix : J.map (z ^ j * w).toMonoidHom = J) :
    J.map z.toMonoidHom = J := by
  have hiter : ∀ k : ℕ, J.map ((z ^ j * w) ^ k).toMonoidHom = J := by
    intro k
    induction k with
    | zero => rw [pow_zero, Quasithin.n5_map_one]
    | succ k ih => rw [pow_succ', s16c13bc_map_mul, ih, hfix]
  have hpow := hiter (2 ^ b)
  have hcomm : (z ^ j * w) ^ (2 ^ b) = z ^ (j * 2 ^ b) := by
    have h1 : Commute (z ^ j) w := (show Commute w z from hwz).symm.pow_left j
    rw [Commute.mul_pow h1, ← pow_mul z j (2 ^ b), hwb, mul_one]
  rw [hcomm] at hpow
  have hc : (j * 2 ^ b) % 3 ≠ 0 := by
    rcases hj with h | h
    · rw [h]
      simpa using two_pow_mod_three_ne_zero b
    · rw [h]
      simpa using s16c13bc_two_mul_two_pow_mod_three b
  exact s16c13bc_eq_of_pow_eq hz3 hc hpow

end Helpers

theorem s16c13bc_stab_of_cyclic {W : Type} [CommGroup W] {L : Subgroup (MulAut W)}
    {J₀ J₁ : Subgroup W} (hJ₀ : XMod.IsIrr ↥L J₀) (hJ₁ : XMod.IsIrr ↥L J₁) (hinf : J₀ ⊓ J₁ = ⊥)
    (hE₀ : Z391.EndUnitsTrivial L J₀) (hE₁ : Z391.EndUnitsTrivial L J₁)
    {z w : MulAut W} (hz3 : z ^ 3 = 1) (hzL : ∀ l ∈ L, z * l = l * z)
    (hzW : (J₀ ⊔ J₁).map z.toMonoidHom = J₀ ⊔ J₁) (hzne : ∃ u ∈ J₀ ⊔ J₁, z u ≠ u)
    (hwL : w ∈ Subgroup.normalizer (L : Set (MulAut W)))
    (hwW : (J₀ ⊔ J₁).map w.toMonoidHom = J₀ ⊔ J₁) (hwz : w * z = z * w)
    {b : ℕ} (hwb : w ^ 2 ^ b = 1) :
    J₀.map w.toMonoidHom = J₀ := by
  classical
  have hJ0ne : J₀ ≠ ⊥ := hJ₀.2.1.ne'
  have hJ01 : J₀ ≠ J₁ := by
    intro h
    have h' : J₀ ⊓ J₁ = J₀ := by rw [h, inf_idem]
    rw [hinf] at h'
    exact hJ0ne h'.symm
  have hzN : z ∈ Subgroup.normalizer (L : Set (MulAut W)) :=
    Subgroup.centralizer_le_normalizer (L : Set (MulAut W))
      (Subgroup.mem_centralizer_iff.2 fun l hl => (hzL l hl).symm)
  have hz2N : z ^ 2 ∈ Subgroup.normalizer (L : Set (MulAut W)) := pow_mem hzN 2
  have hz2W : (J₀ ⊔ J₁).map (z ^ 2).toMonoidHom = J₀ ⊔ J₁ := by
    rw [← s16c13bc_map_zsq, hzW, hzW]
  have hP0irr : XMod.IsIrr ↥L (J₀.map z.toMonoidHom) ∧
      J₀.map z.toMonoidHom ≤ J₀ ⊔ J₁ := s16c13bc_closure hzN hzW hJ₀ le_sup_left
  have hP1irr : XMod.IsIrr ↥L (J₀.map (z ^ 2).toMonoidHom) ∧
      J₀.map (z ^ 2).toMonoidHom ≤ J₀ ⊔ J₁ := s16c13bc_closure hz2N hz2W hJ₀ le_sup_left
  by_cases hz0 : J₀.map z.toMonoidHom = J₀
  · exfalso
    have hfix0 := s16c13bc_fix_of_fixes hJ₀ hE₀ hzL hz0
    have hz1 : J₁.map z.toMonoidHom = J₁ := by
      by_contra hz1ne
      have hR := s16c13bc_closure hzN hzW hJ₁ le_sup_right
      have hR' := s16c13bc_closure hz2N hz2W hJ₁ le_sup_right
      have hRne0 : J₁.map z.toMonoidHom ≠ J₀ := by
        intro h
        have h2 : J₁.map (z ^ 2).toMonoidHom = J₀ := by
          have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
          rw [s16c13bc_map_zsq, hz0] at h1
          exact h1
        have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h2
        rw [s16c13bc_map_zcube, hz3, Quasithin.n5_map_one, hz0] at h1
        exact hJ01 h1.symm
      have hR'ne0 : J₁.map (z ^ 2).toMonoidHom ≠ J₀ := by
        intro h
        have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
        rw [s16c13bc_map_zcube, hz3, Quasithin.n5_map_one, hz0] at h1
        exact hJ01 h1.symm
      have hR'ne1 : J₁.map (z ^ 2).toMonoidHom ≠ J₁ := by
        intro h
        have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
        rw [s16c13bc_map_zcube, hz3, Quasithin.n5_map_one] at h1
        exact hz1ne h1.symm
      have heq := Z391.v2f_eq_of_le_sup (A := ↥L) (P := J₀) (P' := J₁)
        (R := J₁.map z.toMonoidHom) (R' := J₁.map (z ^ 2).toMonoidHom)
        hJ₀ hJ₁ hE₀ hR.1 hR'.1 hR.2 hR'.2 hRne0 hz1ne hR'ne0 hR'ne1
      have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) heq
      rw [s16c13bc_map_zsq, s16c13bc_map_zcube, hz3, Quasithin.n5_map_one] at h1
      exact hR'ne1 h1
    have hfix1 := s16c13bc_fix_of_fixes hJ₁ hE₁ hzL hz1
    obtain ⟨u, hu, hzu⟩ := hzne
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hu
    exact hzu (by rw [map_mul, hfix0 a ha, hfix1 b hb])
  · have hP0ne : J₀.map z.toMonoidHom ≠ J₀ := hz0
    have hP1ne : J₀.map (z ^ 2).toMonoidHom ≠ J₀ := by
      intro h
      have h3 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
      rw [s16c13bc_map_zcube, hz3, Quasithin.n5_map_one] at h3
      exact hz0 h3.symm
    have hP0P1 : J₀.map z.toMonoidHom ≠ J₀.map (z ^ 2).toMonoidHom := by
      intro h
      have h1 := congrArg (fun I : Subgroup W => I.map z.toMonoidHom) h
      rw [s16c13bc_map_zsq, s16c13bc_map_zcube, hz3, Quasithin.n5_map_one] at h1
      exact hP1ne h1
    have hJ1mem : J₁ = J₀.map z.toMonoidHom ∨ J₁ = J₀.map (z ^ 2).toMonoidHom := by
      by_cases h0 : J₁ = J₀.map z.toMonoidHom
      · exact Or.inl h0
      · refine Or.inr ?_
        by_contra h1
        have h := Z391.v2f_eq_of_le_sup (A := ↥L) (P := J₀) (P' := J₁)
          (R := J₀.map z.toMonoidHom) (R' := J₀.map (z ^ 2).toMonoidHom)
          hJ₀ hJ₁ hE₀ hP0irr.1 hP1irr.1 hP0irr.2 hP1irr.2 hP0ne
          (fun h => h0 h.symm) hP1ne (fun h => h1 h.symm)
        exact hP0P1 h
    have htri : ∀ I : Subgroup W, XMod.IsIrr ↥L I → I ≤ J₀ ⊔ J₁ →
        I = J₀ ∨ I = J₀.map z.toMonoidHom ∨ I = J₀.map (z ^ 2).toMonoidHom := by
      intro I hI hIle
      by_cases hI0 : I = J₀
      · exact Or.inl hI0
      by_cases hI1 : I = J₁
      · rcases hJ1mem with h | h
        · exact Or.inr (Or.inl (hI1.trans h))
        · exact Or.inr (Or.inr (hI1.trans h))
      · by_cases hP0J1 : J₀.map z.toMonoidHom = J₁
        · have hP1ne1 : J₀.map (z ^ 2).toMonoidHom ≠ J₁ :=
            fun h => hP0P1 (hP0J1.trans h.symm)
          have h := Z391.v2f_eq_of_le_sup (A := ↥L) (P := J₀) (P' := J₁)
            (R := I) (R' := J₀.map (z ^ 2).toMonoidHom)
            hJ₀ hJ₁ hE₀ hI hP1irr.1 hIle hP1irr.2 hI0 hI1 hP1ne hP1ne1
          exact Or.inr (Or.inr h)
        · have h := Z391.v2f_eq_of_le_sup (A := ↥L) (P := J₀) (P' := J₁)
            (R := I) (R' := J₀.map z.toMonoidHom)
            hJ₀ hJ₁ hE₀ hI hP0irr.1 hIle hP0irr.2 hI0 hI1 hP0ne hP0J1
          exact Or.inr (Or.inl h)
    have hwIrr := s16c13bc_closure hwL hwW hJ₀ le_sup_left
    rcases htri _ hwIrr.1 hwIrr.2 with hw0 | hw1 | hw1
    · exact hw0
    · exfalso
      have hfix : J₀.map (z ^ 2 * w).toMonoidHom = J₀ :=
        s16c13bc_conj_fix hz3 (show (2 : ℕ) + 1 = 3 from rfl) (by simpa using hw1)
      exact hz0 (s16c13bc_fix_of_conj hz3 hwz hwb (Or.inr rfl) hfix)
    · exfalso
      have hfix : J₀.map (z ^ 1 * w).toMonoidHom = J₀ :=
        s16c13bc_conj_fix hz3 (show (1 : ℕ) + 2 = 3 from rfl) (by simpa using hw1)
      exact hz0 (s16c13bc_fix_of_conj hz3 hwz hwb (Or.inl rfl) hfix)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
