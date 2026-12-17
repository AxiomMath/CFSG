module

public import CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc.Weights
public import CFSG.HardMathSupport.Cooperstein.Coordinator.F4Exc.Family

set_option linter.unusedSectionVars false

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.F4Exc

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CoxeterSystem
  CFSG.HardMathSupport.Cooperstein.Coordinator.CurtisExc

section Lin

variable {τ : Tag}

end Lin

theorem mExp_f4Omega : ∀ i s : Fin Tag.F4.rank, mExp .F4 i (f4Omega s) = if i = s then 1 else 0 := by
  decide +kernel

theorem dvd_of_dvd_mExpF (m : ℤ) (δ : Fin Tag.F4.rank → ℤ) (h : ∀ c, m ∣ mExp .F4 c δ) :
    ∀ l, m ∣ δ l := by
  intro l
  have h1 : δ l = ∑ c, f4Omega c l * mExp .F4 c δ := by
    unfold mExp
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ c, f4Omega c l * (Tag.F4.cartan c j * δ j) = (if l = j then 1 else 0) * δ j := by
      intro j
      rw [← f4Omega_mul_cartan l j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [this]
    simp
  rw [h1]
  exact Finset.dvd_sum fun c _ => dvd_mul_of_dvd_right (h c) _

@[expose] def lamF (a : Fin Tag.F4.rank → ℕ) : Fin Tag.F4.rank → ℤ :=
  fun l => ∑ c, (a c : ℤ) * f4Omega c l

theorem mExp_lamF (a : Fin Tag.F4.rank → ℕ) (i : Fin Tag.F4.rank) : mExp .F4 i (lamF a) = a i := by
  unfold mExp lamF
  have : ∀ j, Tag.F4.cartan i j * ∑ c, (a c : ℤ) * f4Omega c j =
      ∑ c, (a c : ℤ) * (Tag.F4.cartan i j * f4Omega c j) := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  have h2 : ∀ c, ∑ j, (a c : ℤ) * (Tag.F4.cartan i j * f4Omega c j) = (a c : ℤ) * (if i = c then 1 else 0) := by
    intro c
    rw [← Finset.mul_sum]
    congr 1
    have := mExp_f4Omega i c
    unfold mExp at this
    exact this
  simp only [h2]
  simp

theorem lamF_dvd (a : Fin Tag.F4.rank → ℕ) (d : ℕ) (hd : ∀ c, d ∣ a c) :
    ∀ l, (d : ℤ) ∣ lamF a l := by
  intro l
  unfold lamF
  exact Finset.dvd_sum fun c _ => dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (hd c)) _

end CFSG.HardMathSupport.Cooperstein.Coordinator.F4Exc
