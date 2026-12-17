module

public import CFSG.HardMathSupport.Dickson.DefCharOuter.Export.Shapes

public section

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.Export

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.ComponentBalance CFSG.LocalAnalysis.GLTheoremA
  CFSG.Yardstones.Md0ec50421ce4

section Transport

variable {p : ℕ} {S : Type} [Group S]

theorem commute_pow_of_mul_eq {β w : MulAut S} (h : w * β = β * w) (r : ℕ) :
    w * β ^ r = β ^ r * w :=
  (Commute.pow_right (show Commute w β from h) r).eq

end Transport

section Stabilizer

variable {p : ℕ} {T : Type} [Group T] [Finite T]

omit [Finite T] in
theorem cent_of_stabilizer (_hp : p.Prime) {α : MulAut T} (hα : orderOf α = p) {M : Subgroup T}
    (hle : M ≤ fixSubgroup α)
    (hstab : ∀ w : MulAut T, w * α = α * w → (∀ x ∈ M, w x = x) → w ∈ Subgroup.zpowers α) :
    ∀ w : MulAut T, Nat.Coprime p (orderOf w) → w * α = α * w →
      (∀ x ∈ fixSubgroup α, w x = x) → w ∈ innerAut T := by
  intro w hw hwα hfixw
  have hmem := hstab w hwα fun x hx => hfixw x (hle hx)
  have hdvd : orderOf w ∣ p := hα ▸ orderOf_dvd_of_mem_zpowers hmem
  have hone : orderOf w = 1 := (Nat.Coprime.symm hw).eq_one_of_dvd hdvd
  rw [orderOf_eq_one_iff] at hone
  rw [hone]
  exact (innerAut T).one_mem

theorem OuterCentData.ofStabilizer (hp : p.Prime) {α : MulAut T} (hα : orderOf α = p)
    (hout : α ∉ innerAut T) (hZ : Subgroup.center T = ⊥) {M : Subgroup T}
    (hle : M ≤ fixSubgroup α) (hn : (M.subgroupOf (fixSubgroup α)).Normal)
    (hs : IsSimpleGroup ↥M) (hnab : ∃ a b : ↥M, a * b ≠ b * a)
    (hsol : Group.IsSolvable (↥(fixSubgroup α) ⧸ M.subgroupOf (fixSubgroup α)))
    (hstab : ∀ w : MulAut T, w * α = α * w → (∀ x ∈ M, w x = x) → w ∈ Subgroup.zpowers α)
    (hchev : IsChevSimple p ↥M) (hdvd : p ∣ Nat.card ↥M)
    (hL27 : p = 3 → ¬ IsLTwoTwentySeven ↥M) : OuterCentData p α := by
  have hcent : ∀ x ∈ fixSubgroup α, (∀ m ∈ M, x * m = m * x) → x = 1 := by
    intro x hxfix hx
    refine eq_one_of_conj_mem_zpowers hp hα hout hZ (hstab _ ?_ fun m hm => ?_)
    · ext y
      have hx' : α x = x := hxfix
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hx']
    · rw [MulAut.conj_apply, hx m hm]
      group
  exact OuterCentData.ofSimpleNormal hp
    ⟨hle, hn, hs, hnab, hsol, hcent, hchev, hdvd⟩
    (fun _ => cent_of_stabilizer hp hα hle hstab)
    (fun h3 hL => absurd hL (hL27 h3))

end Stabilizer

end CFSG.HardMathSupport.Dickson.DefCharOuter.Export
