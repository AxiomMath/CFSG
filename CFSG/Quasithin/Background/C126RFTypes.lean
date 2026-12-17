module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.Assembly.GL83LieDefs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup_5

public section

namespace CFSG.Quasithin.C126

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin
open scoped commutatorElement

theorem ker_eq_center_of_surjective {Y W : Type*} [Group Y] [Group W]
    (hY : CFSG.Open.IsQuasisimple Y) (f : Y →* W) (hf : Function.Surjective f) [Nontrivial W]
    (hW : Subgroup.center W = ⊥) : f.ker = Subgroup.center Y := by
  apply le_antisymm
  · refine ComponentClassification.Quasisimple.normal_le_center_of_ne_top hY f.ker ?_
    intro htop
    obtain ⟨a, b, hab⟩ := exists_pair_ne W
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    apply hab
    have hx : x ∈ f.ker := htop ▸ Subgroup.mem_top x
    have hy : y ∈ f.ker := htop ▸ Subgroup.mem_top y
    rw [MonoidHom.mem_ker] at hx hy
    rw [hx, hy]
  · intro z hz
    have h1 : f z ∈ Subgroup.center W := map_center_le_center_of_surjective f hf (Subgroup.mem_map_of_mem f hz)
    rw [hW, Subgroup.mem_bot] at h1
    exact h1

theorem nonempty_sl2_mulEquiv_statedProj {F : Type} [Field F] [CharP F 2] :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃*
      CFSG.Assembly.LowTwoRank.StatedProj (CFSG.Assembly.LowTwoRank.StatedSL 2 F)) :=
  ⟨((QuotientGroup.quotientMulEquivOfEq center_SL2_eq_bot').trans
    QuotientGroup.quotientBot).symm.trans
    (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 2 F)⟩

theorem center_eq_bot_of_sl2 {L F : Type} [Group L] [Field F] [CharP F 2]
    (e : L ≃* Matrix.SpecialLinearGroup (Fin 2) F) : Subgroup.center L = ⊥ :=
  GorensteinWalter.center_eq_bot_of_mulEquiv e center_SL2_eq_bot'

theorem isPSL_two_two_quot_center {Y L : Type} [Group Y] [Group L]
    (hY : CFSG.Open.IsQuasisimple Y) (f : Y →* L) (hf : Function.Surjective f) {n : ℕ}
    (hn : 2 ≤ n) {F : Type} [Field F] [Finite F] (hF : Nat.card F = 2 ^ n)
    (e : L ≃* Matrix.SpecialLinearGroup (Fin 2) F) :
    CFSG.Quasithin.IsPSL 2 2 n (Y ⧸ Subgroup.center Y) := by
  have : CharP F 2 := ASVolI.burnsideB49_charP_two (by omega) hF
  have : Nontrivial (Matrix.SpecialLinearGroup (Fin 2) F) := H13.NQCore.L3Odd.nontrivial_sl2
  have : Nontrivial L := e.toEquiv.nontrivial
  have hker : f.ker = Subgroup.center Y :=
    ker_eq_center_of_surjective hY f hf (center_eq_bot_of_sl2 e)
  obtain ⟨e2⟩ := nonempty_sl2_mulEquiv_statedProj (F := F)
  have e1 : (Y ⧸ Subgroup.center Y) ≃* L :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨⟨Nat.prime_two, by omega, le_rfl, ?_, ?_⟩, F, inferInstance, inferInstance, hF,
    ⟨(e1.trans e).trans e2⟩⟩
  · intro h
    have h2 : (2 : ℕ) ^ n = 2 := congrArg Prod.snd h
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · intro h
    have h2 : (2 : ℕ) ^ n = 3 := congrArg Prod.snd h
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega

end CFSG.Quasithin.C126
