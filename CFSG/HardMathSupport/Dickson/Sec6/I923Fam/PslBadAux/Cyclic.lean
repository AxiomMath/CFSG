module

public import CFSG.Open.GriessAllModelsStatement
public import CFSG.RankThree.PerfectCover.HopfFormula
import CFSG.Mathlib.Algebra.Group.Equiv.TypeTags

public section

namespace CFSG.HardMathSupport.Dickson.Sec6.I923

open CFSG CFSG.Open CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.RankThree.PerfectCover

theorem exceptionalOrders_psl_eq {n p f : ℕ} (hn : 3 ≤ n) (h322 : ¬(n = 3 ∧ p = 2 ∧ f = 2))
    (hdvd : ¬ Nat.Coprime 3 (Nat.gcd n (p ^ f - 1))) :
    Multiplier.exceptionalOrders .PSL n p f = (1, 1) := by
  unfold Multiplier.exceptionalOrders
  split <;> simp_all

theorem isCyclic_hopfMultiplier_psl (hGA : GriessAllModelsStatement) {X : Type} [Group X]
    {n p f : ℕ} (hm : StatedClassicalModel X .PSL n p f) (hn : 3 ≤ n)
    (h322 : ¬(n = 3 ∧ p = 2 ∧ f = 2)) (hdvd : ¬ Nat.Coprime 3 (Nat.gcd n (p ^ f - 1))) :
    IsCyclic (hopfMultiplier X) := by
  obtain ⟨-, ⟨e⟩⟩ := hGA X .PSL n p f ⟨hm.1, Or.inl hm⟩
  have hex := exceptionalOrders_psl_eq hn h322 hdvd
  have hgb : (Multiplier.genericOrders .PSL n p f).2 = 1 := rfl
  have hE1 : (Multiplier.exceptionalOrders .PSL n p f).1 = 1 := by rw [hex]
  have hE2 : (Multiplier.exceptionalOrders .PSL n p f).2 = 1 := by rw [hex]
  have : Subsingleton (Multiplicative (ZMod (Multiplier.genericOrders .PSL n p f).2)) := by
    rw [hgb]; infer_instance
  have : Subsingleton (Multiplicative (ZMod (Multiplier.exceptionalOrders .PSL n p f).1)) := by
    rw [hE1]; infer_instance
  have : Subsingleton (Multiplicative (ZMod (Multiplier.exceptionalOrders .PSL n p f).2)) := by
    rw [hE2]; infer_instance
  have : IsCyclic (Multiplier.generic .PSL n p f × Multiplier.exceptional .PSL n p f) := by
    have : IsCyclic (Multiplier.generic .PSL n p f) := isCyclic_prod_of_subsingleton
    exact isCyclic_prod_of_subsingleton
  let e' : hopfMultiplier X ≃* Multiplier.generic .PSL n p f × Multiplier.exceptional .PSL n p f :=
    (hopfMultiplierEquivGriess X).symm.trans e
  exact isCyclic_of_surjective e'.symm.toMonoidHom e'.symm.surjective

end CFSG.HardMathSupport.Dickson.Sec6.I923
