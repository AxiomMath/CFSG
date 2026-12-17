module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Tits.GN516.QuasisimpleImage
public import CFSG.Quasithin.Background.B6Defs
import CFSG.Mathlib.GroupTheory.Solvable

public section

namespace CFSG.AGLEmbeddingD2.Tits.GN516

open CFSG.Quasithin CFSG.Quasithin.B6



theorem false_of_quasisimple_mod_image {Y A : Type*} [Group Y] [Finite Y] [Group A] [Finite A]
    (C : Subgroup Y) (N : Subgroup ↥(twoResidual C)) [N.Normal] (hN : IsPGroup 2 N)
    (hperf : commutator (↥(twoResidual C) ⧸ N) = ⊤)
    (hsimple : IsSimpleGroup ((↥(twoResidual C) ⧸ N) ⧸ Subgroup.center (↥(twoResidual C) ⧸ N)))
    (hodd : ∀ z ∈ Subgroup.center (↥(twoResidual C) ⧸ N), Odd (orderOf z))
    (P : Subgroup (↥(twoResidual C) ⧸ N)) (hP : IsPGroup 2 P)
    (hnon : ∃ a ∈ P, ∃ b ∈ P, a * b ≠ b * a) (ρ : ↥C →* A) (S : Subgroup A)
    (hS : ∀ e : ↥C, (e : Y) ∈ twoResidual C → ρ e ∈ S)
    (hS2 : ∀ Q : Subgroup A, Q ≤ S → IsPGroup 2 Q → ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x)
    {Lf : Subgroup A} (hLf : ⁅Lf, Lf⁆ = Lf) (hne : Lf ≠ ⊥) (hLQ : Lf ≤ ρ.range) : False := by
  have hEC : twoResidual C ≤ C := twoResidual_le C
  let ψ : ↥(twoResidual C) →* A := ρ.comp (Subgroup.inclusion hEC)
  have hψS : ∀ e : ↥(twoResidual C), ψ e ∈ S := fun e => hS (Subgroup.inclusion hEC e) e.2
  have hrS : ψ.range ≤ S := by
    rintro _ ⟨e, rfl⟩
    exact hψS e
  have hab : ∀ Q : Subgroup ↥ψ.range, IsPGroup 2 Q → ∀ x ∈ Q, ∀ y ∈ Q, x * y = y * x := by
    intro Q hQ x hx y hy
    have hQ' : IsPGroup 2 (Q.map ψ.range.subtype) := hQ.map _
    have hle : Q.map ψ.range.subtype ≤ S := by
      rintro _ ⟨q, -, rfl⟩
      exact hrS q.2
    exact Subtype.ext (hS2 _ hle hQ' _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩)
  have hD2 : IsPGroup 2 ↥ψ.range :=
    isPGroup_range_of_quasisimple_quotient N hN hperf hsimple hodd P hP hnon
      ψ.rangeRestrict (MonoidHom.rangeRestrict_surjective ψ) hab
  have hnorm : ρ.range ≤ Subgroup.normalizer (ψ.range : Set A) := by
    rintro _ ⟨c, rfl⟩
    refine Subgroup.mem_normalizer_fintype fun a ha => ?_
    obtain ⟨e, rfl⟩ := ha
    have hcE : (c : Y) * (e : Y) * (c : Y)⁻¹ ∈ twoResidual C :=
      (Subgroup.mem_normalizer_iff.1 (le_normalizer_twoResidual C c.2) (e : Y)).1 e.2
    refine ⟨⟨_, hcE⟩, ?_⟩
    simp only [ψ, MonoidHom.comp_apply]
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have hLD : Lf ≤ ψ.range := by
    refine le_of_perfect_of_two_quotient hLf (fun x hx => hnorm (hLQ hx)) ?_
    intro x hx
    obtain ⟨c, rfl⟩ := hLQ hx
    obtain ⟨k, hk⟩ := twoResidual_isTwoQuotient C (c : Y) c.2
    refine ⟨k, ⟨⟨(c : Y) ^ 2 ^ k, hk⟩, ?_⟩⟩
    simp only [ψ, MonoidHom.comp_apply]
    rw [← map_pow]
    rfl
  have hLp : IsPGroup 2 ↥Lf := hD2.to_le hLD
  have : Group.IsPerfect ↥Lf := Subgroup.isPerfect_iff.2 hLf
  have : Nontrivial ↥Lf := (Subgroup.nontrivial_iff_ne_bot Lf).2 hne
  exact Group.IsPerfect.not_isNilpotent ↥Lf hLp.isNilpotent

end CFSG.AGLEmbeddingD2.Tits.GN516
