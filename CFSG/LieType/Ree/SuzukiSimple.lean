module

public import CFSG.LieType.Ree.SuzukiOvoidAction
public import CFSG.LieType.Ree.SuzukiPerfect
public import CFSG.LieType.Simplicity.Primitive

public section

namespace CFSG.LieType.Ree

open CFSG.Blueprint CFSG.LieType.Simplicity

variable {a : ℕ} {K : Type} [Field K]

theorem suzukiWElt_ne_one : suzukiWElt a K ≠ 1 := by
  intro h
  have h' := congrArg (fun g : suzukiGroup a K =>
    ((g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 0) h
  simp [coe_suzukiWElt, suzukiW] at h'

theorem suzuki_simple
    (ha : 1 ≤ a) [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Finite (suzukiGroup a K) ∧ Nontrivial (suzukiGroup a K) ∧
      IsSimpleGroup (suzukiGroup a K) := by
  have hnt : Nontrivial (suzukiGroup a K) := ⟨⟨_, _, suzukiWElt_ne_one (a := a) (K := K)⟩⟩
  have : FaithfulSMul (suzukiGroup a K) (suzukiOmegaSub hK) := (suzuki_ovoid_faithful ha hK).2
  have : MulAction.IsPreprimitive (suzukiGroup a K) (suzukiOmegaSub hK) :=
    (suzuki_ovoid_double_transitivity hK).2.2.2.2
  have hstab := (suzuki_ovoid_stabilizer hK).2
  have hsolv : Group.IsSolvable (MulAction.stabilizer (suzukiGroup a K)
      (⟨suzukiInfty K, suzukiInfty_mem_suzukiOmega a K⟩ : suzukiOmegaSub hK)) := by
    rw [hstab]
    exact (suzuki_borel_solvable hK).1
  exact ⟨inferInstance, hnt, isSimpleGroup_of_isPreprimitive_of_isSolvable_stabilizer
    (suzuki_perfect ha hK).2 _ hsolv⟩

end CFSG.LieType.Ree

end

namespace CFSG.Quasithin.Vol2.Ch10.SecD.C10P06
open Matrix
open CFSG.Blueprint
open CFSG.LieType.Ree
variable {a : ℕ} {K : Type} [Field K]

public theorem center_suzuki_eq_bot [Finite K] (ha : 1 ≤ a)
    (hK : Nat.card K = 2 ^ (2 * a + 1)) : Subgroup.center (suzukiGroup a K) = ⊥ := by
  obtain ⟨-, -, hsimple⟩ := suzuki_simple ha hK
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (suzukiGroup a K)) with h | h
  · exact h
  · have h1 := (suzuki_perfect ha hK).1
    rw [(commutator_eq_bot_iff_center_eq_top _).2 h] at h1
    exact absurd h1 bot_ne_top

end CFSG.Quasithin.Vol2.Ch10.SecD.C10P06

namespace CFSG.RankThree.S4Free.Stell34
open Subgroup
open CFSG.Blueprint
open scoped commutatorElement Pointwise
variable {a : ℕ} {K : Type} [Field K] [Finite K]

public theorem not_isPGroup_suzuki (ha : 1 ≤ a) (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    ¬ IsPGroup 2 (suzukiGroup a K) := by
  intro h
  obtain ⟨hfin, -, hs⟩ := CFSG.LieType.Ree.suzuki_simple ha hK
  have := hfin
  have := hs
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := h.isNilpotent
  obtain ⟨x, y, hxy⟩ := Quasithin.Vol2.Ch11.SecE3.suzuki_nonabelian ha hK
  exact hxy ((IsSimpleGroup.comm_iff_isSolvable).2 inferInstance x y)

end CFSG.RankThree.S4Free.Stell34
