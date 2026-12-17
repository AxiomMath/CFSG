module

public import CFSG.LocalAnalysis.SectionRank.Sporadic.LocalWitness
public import CFSG.RankThree.PartOne.CTP.StrongPLinear
import CFSG.Mathlib.Algebra.Group.Defs
import CFSG.Mathlib.Data.Nat.Choose.Cast

public section

namespace CFSG.AGLEmbedding.Norton.MON11_13

open CFSG.SectionRank.LocalWitness CFSG.RankThree.PartOne.StrongP
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem isPGroup_closure_of_central_commutator {p : ℕ} (hp : p.Prime) {x y : G} (hx : x ^ p = 1)
    (hy : y ^ p = 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) :
    IsPGroup p (Subgroup.closure ({x, y} : Set G)) := by
  set z := ⁅x, y⁆ with hzdef
  have hz : z ^ p = 1 := by
    rw [hzdef, commutator_pow_eq hzx, hx, commutatorElement_one_left]
  intro g
  refine ⟨2, Subtype.ext ?_⟩
  obtain ⟨i, j, k, -, -, -, hg⟩ := mem_closure_normalForm hp.pos hx hy hzx hzy g.2
  have h1 : y * x ^ i = x ^ i * y * z ^ ((p - 1) * i) := y_mul_x_pow hp.pos hzx hzy hz i
  have h2 : y ^ j * x ^ i = x ^ i * y ^ j * (z ^ ((p - 1) * i)) ^ j :=
    pow_mul_of_comm h1 (hzy.pow_left _) j
  set c : G := (z ^ ((p - 1) * i)) ^ j with hc
  have hcx : Commute c (x ^ i) := ((hzx.pow_left _).pow_left _).pow_right _
  have hcy : Commute c (y ^ j) := ((hzy.pow_left _).pow_left _).pow_right _
  have hu : (x ^ i * y ^ j) ^ p = c ^ p.choose 2 := by
    rw [mul_pow_class_two h2 hcx hcy p, ← pow_mul, mul_comm i p, pow_mul, hx, one_pow,
      ← pow_mul, mul_comm j p, pow_mul, hy, one_pow, one_mul, one_mul]
  have hcp : c ^ p = 1 := by
    have : c ^ p = (z ^ p) ^ ((p - 1) * i * j) := by
      rw [hc, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [this, hz, one_pow]
  have hzk : Commute (x ^ i * y ^ j) (z ^ k) :=
    ((hzx.symm.pow_left i).pow_right k).mul_left ((hzy.symm.pow_left j).pow_right k)
  rw [← hzdef] at hg
  have hgp : (g : G) ^ p = c ^ p.choose 2 := by
    have hzkp : (z ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    rw [hg, hzk.mul_pow, hu, hzkp, mul_one]
  show (g : G) ^ p ^ 2 = 1
  rw [sq, pow_mul, hgp, ← pow_mul, mul_comm, pow_mul, hcp, one_pow]

theorem hasNoncommPair_of_central_commutator {p : ℕ} (hp : p.Prime) {x y : G} (hx : x ^ p = 1)
    (hy : y ^ p = 1) (hz : ⁅x, y⁆ ≠ 1) (hzx : Commute ⁅x, y⁆ x) (hzy : Commute ⁅x, y⁆ y) :
    HasNoncommPair p G :=
  ⟨x, y, hx, hy, fun h => hz (commutatorElement_eq_one_iff_mul_comm.2 h),
    isPGroup_closure_of_central_commutator hp hx hy hzx hzy⟩

end CFSG.AGLEmbedding.Norton.MON11_13
