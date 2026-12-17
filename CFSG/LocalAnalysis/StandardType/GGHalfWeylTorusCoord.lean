module

public import CFSG.LocalAnalysis.StandardType.GGHalfWeylDefs
public import CFSG.LocalAnalysis.StandardType.GGHalfBlockPerm
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.SpecialLinear Matrix GGHalf

namespace GGHalf

theorem two_mul_lt_of_lt_half {n j : ℕ} (hj : j < (n + 1) / 2) : 2 * j < n := by omega

private noncomputable def tPow {G : Type*} [Group G] (g : G) (hg : g ^ 3 = 1) :
    Multiplicative (ZMod 3) →* G where
  toFun a := g ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val +
      (Multiplicative.toAdd b).val) 3, pow_add, pow_mul, hg, one_pow, mul_one]

private noncomputable def tIdx (n : ℕ) (j : Fin ((n + 1) / 2)) : Fin n :=
  ⟨2 * j.val, two_mul_lt_of_lt_half j.isLt⟩

private theorem tIdx_even (n : ℕ) (j : Fin ((n + 1) / 2)) : (tIdx n j).val % 2 = 0 := by
  show (2 * j.val) % 2 = 0
  omega

private noncomputable def tG (n : ℕ) (j : Fin ((n + 1) / 2)) :
    SpecialLinearGroup (Fin (n + 1)) F2 := omegaBlock n (tIdx n j)

private theorem tG_mem (n : ℕ) (j : Fin ((n + 1) / 2)) : tG n j ∈ halfTorus n :=
  Subgroup.subset_closure ⟨tIdx n j, tIdx_even n j, rfl⟩

private theorem tG_pow_mem (n : ℕ) (j : Fin ((n + 1) / 2)) (k : ℕ) :
    (tG n j) ^ k ∈ halfTorus n := Subgroup.pow_mem _ (tG_mem n j) k

private noncomputable def tCoord (n : ℕ) (j : Fin ((n + 1) / 2)) :
    Multiplicative (ZMod 3) →* SpecialLinearGroup (Fin (n + 1)) F2 :=
  tPow (tG n j) (omegaBlock_pow_three n (tIdx n j))

private theorem tCoord_apply (n : ℕ) (j : Fin ((n + 1) / 2))
    (a : Multiplicative (ZMod 3)) :
    tCoord n j a = (tG n j) ^ (Multiplicative.toAdd a).val := rfl

private theorem tCoord_commute (n : ℕ) :
    Pairwise fun i j : Fin ((n + 1) / 2) =>
      ∀ x y : Multiplicative (ZMod 3), Commute (tCoord n i x) (tCoord n j y) := by
  intro i j _ x y
  rw [tCoord_apply, tCoord_apply]
  exact (commute_iff_eq _ _).mpr
    (halfTorus_comm (tG_pow_mem n i (Multiplicative.toAdd x).val)
      (tG_pow_mem n j (Multiplicative.toAdd y).val))

private noncomputable def tPhi (n : ℕ) :
    (Fin ((n + 1) / 2) → Multiplicative (ZMod 3)) →*
      SpecialLinearGroup (Fin (n + 1)) F2 :=
  MonoidHom.noncommPiCoprod (tCoord n) (tCoord_commute n)

theorem exists_torusCoord (n : ℕ) :
    ∃ Φ : (Fin ((n + 1) / 2) → Multiplicative (ZMod 3)) ≃* ↥(halfTorus n),
      ∀ j : Fin ((n + 1) / 2),
        ((Φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) : ↥(halfTorus n)) :
          SpecialLinearGroup (Fin (n + 1)) F2) =
          omegaBlock n ⟨2 * j.val, two_mul_lt_of_lt_half j.isLt⟩ := by
  have hle : (tPhi n).range ≤ halfTorus n := by
    rw [tPhi, MonoidHom.noncommPiCoprod_range]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    rw [tCoord_apply]
    exact tG_pow_mem n i (Multiplicative.toAdd a).val
  have hge : halfTorus n ≤ (tPhi n).range := by
    rw [halfTorus, Subgroup.closure_le]
    rintro t ⟨k, hk, rfl⟩
    rw [tPhi, MonoidHom.noncommPiCoprod_range]
    let i : Fin ((n + 1) / 2) := ⟨k.val / 2, by omega⟩
    have hik : tIdx n i = k := by
      apply Fin.ext
      show 2 * (k.val / 2) = k.val
      omega
    refine Subgroup.mem_iSup_of_mem i ?_
    refine ⟨Multiplicative.ofAdd (1 : ZMod 3), ?_⟩
    have : Fact (1 < 3) := ⟨by norm_num⟩
    rw [tCoord_apply, show omegaBlock n k = tG n i by rw [tG, hik], toAdd_ofAdd]
    change tG n i ^ (1 : ZMod 3).val = tG n i
    rw [ZMod.val_one 3, pow_one]
  let tPhiC : (Fin ((n + 1) / 2) → Multiplicative (ZMod 3)) →* ↥(halfTorus n) :=
    (tPhi n).codRestrict (halfTorus n) fun x => hle (MonoidHom.mem_range.mpr ⟨x, rfl⟩)
  have hsurj : Function.Surjective tPhiC := by
    intro y
    obtain ⟨d, hd⟩ := hge y.2
    exact ⟨d, Subtype.ext hd⟩
  have hcardD : Nat.card (Fin ((n + 1) / 2) → Multiplicative (ZMod 3)) =
      3 ^ ((n + 1) / 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card,
      Fintype.card_fin]
  have hcard : Nat.card (Fin ((n + 1) / 2) → Multiplicative (ZMod 3)) =
      Nat.card ↥(halfTorus n) := by
    rw [hcardD, card_halfTorus]
  have hbij : Function.Bijective tPhiC :=
    (Nat.bijective_iff_surjective_and_card tPhiC).mpr ⟨hsurj, hcard⟩
  refine ⟨MulEquiv.ofBijective tPhiC hbij, ?_⟩
  intro j
  rw [MulEquiv.ofBijective_apply]
  change tPhi n (Pi.mulSingle j (Multiplicative.ofAdd 1)) =
    omegaBlock n ⟨2 * j.val, two_mul_lt_of_lt_half j.isLt⟩
  rw [tPhi, MonoidHom.noncommPiCoprod_mulSingle, tCoord_apply]
  have : Fact (1 < 3) := ⟨by norm_num⟩
  rw [toAdd_ofAdd, ZMod.val_one 3, pow_one]
  rfl

end GGHalf

theorem GGHalfTorusFrame.mem_normalizer {G : Type} [Group G] [Finite G] {Bs X : Subgroup G}
    {N : ℕ} {T : Subgroup (SpecialLinearGroup (Fin (N + 1)) F2)}
    {ψ : SpecialLinearGroup (Fin (N + 1)) F2 →* G} (hψ : GGHalfTorusFrame Bs X T ψ)
    {a : SpecialLinearGroup (Fin (N + 1)) F2}
    (ha : a ∈ Subgroup.normalizer (T : Set (SpecialLinearGroup (Fin (N + 1)) F2))) :
    ψ a ∈ Subgroup.normalizer (Bs : Set G) :=
  GGHalfCtx.mem_normalizer_of_act hψ.torus_le hψ.range hψ.act
    fun t ht => (Subgroup.mem_normalizer_iff.mp ha t).mp ht

end CFSG.StandardType

end
