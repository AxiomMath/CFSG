module

public import CFSG.Quasithin.Background.E2Three
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellBasic
public import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellAlt3
import CFSG.Mathlib.Data.Nat.Factorial.NatCast
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique B2F

namespace R3c21

open E2
open CFSG.QuasithinUnique.Setup.Campbell (NoPQuotient)
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem isSimpleGroup_sl2_of_card_two_pow {F : Type} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card F = 2 ^ n) : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have hchar : CharP F 2 := charP_two_of_card_line (by omega) hcard
  have h4 : ∃ s : Finset F, s.card = 4 := by
    have h2 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := 4)
      (by rw [Finset.card_univ, hcard]; exact h2)
    exact ⟨s, hs⟩
  obtain ⟨-, hsimple, -⟩ :=
    CFSG.LinearGroups.linear_projective_simple (K := F) (n := 2) le_rfl (Or.inr h4)
  have hZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
    rw [Fintype.card_fin] at hr
    have h2 := sub_pow_char (p := 2) r 1
    rw [hr, one_pow, sub_self] at h2
    have hr1 : r = 1 := sub_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h2)
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    rw [← hrA, hr1, map_one]
    rfl
  have hinj : Function.Injective
      (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hZ]
  let e := MulEquiv.ofBijective
    (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)))
    ⟨hinj, QuotientGroup.mk'_surjective _⟩
  exact e.isSimpleGroup

theorem eq_bot_or_eq_top_of_isL2Natural {W : Type*} [CommGroup W] {L : Subgroup (MulAut W)}
    {C : Subgroup W} {n : ℕ} (h : E2.IsL2Natural L C n) (hn : 2 ≤ n) (B : Subgroup ↥L)
    [B.Normal] : B = ⊥ ∨ B = ⊤ := by
  obtain ⟨-, F, hF, hFin, hcard, e, -⟩ := h
  have hs := isSimpleGroup_sl2_of_card_two_pow hn hcard
  have : IsSimpleGroup ↥L := @MulEquiv.isSimpleGroup _ _ _ _ hs e
  exact Subgroup.Normal.eq_bot_or_eq_top B

end R3c21

end CFSG.Quasithin
