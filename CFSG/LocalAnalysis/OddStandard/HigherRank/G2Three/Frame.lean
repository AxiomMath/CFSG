module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
public import CFSG.GH74.Defs
public import CFSG.Open.Defs

public section

namespace CFSG.OddStandard.HigherRank.G2Three.Sec1

open Subgroup CFSG.Open
open scoped commutatorElement

structure SFrame (Γ : Type) [Group Γ] where
  u₁ : Γ
  b₁ : Γ
  u₂ : Γ
  b₂ : Γ
  h₀ : Γ

structure Frame (Γ : Type) [Group Γ] extends SFrame Γ where
  σ : Γ

namespace SFrame

variable {Γ : Type} [Group Γ] (fr : SFrame Γ)

@[expose] def a₁ : Γ := fr.u₁ * fr.b₁ ^ 3 * fr.u₁⁻¹

@[expose] def a₂ : Γ := fr.u₂ * fr.b₂ ^ 3 * fr.u₂⁻¹

@[expose] def z : Γ := fr.b₁ ^ 2

@[expose] def Z : Subgroup Γ := zpowers fr.z

@[expose] def S : Subgroup Γ := closure {fr.a₁, fr.b₁, fr.a₂, fr.b₂, fr.h₀}

@[expose] def A : Subgroup Γ := closure {fr.a₁, fr.b₁, fr.a₂, fr.b₂}

@[expose] def B : Subgroup Γ := centIn fr.S (closure {fr.b₁ * fr.b₂})

@[expose] def E : Subgroup Γ := closure {fr.b₁ * fr.b₂, fr.a₁ * fr.b₁ * fr.a₂, fr.z}

@[expose] def F : Subgroup Γ := closure {fr.a₁ * fr.a₂, fr.b₁ * fr.b₂, fr.z}

@[expose] def K₁ : Subgroup Γ := closure {fr.u₁, fr.b₁}

@[expose] def K₂ : Subgroup Γ := closure {fr.u₂, fr.b₂}

@[expose] def X₁ : Subgroup Γ := zpowers fr.u₁

@[expose] def X₂ : Subgroup Γ := zpowers fr.u₂

end SFrame

namespace Frame

variable {Γ : Type} [Group Γ] (fr : Frame Γ)

@[expose] def Sσ : Subgroup Γ := closure {fr.a₁, fr.b₁, fr.a₂, fr.b₂, fr.h₀, fr.σ}

end Frame

@[expose] def innerAut (Q : Type) [Group Q] : Subgroup (MulAut Q) :=
  (MulAut.conj : Q →* MulAut Q).range

end CFSG.OddStandard.HigherRank.G2Three.Sec1

end

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

public theorem y4_Sσ_eq_sup {Γ : Type} [Group Γ] (fr : Frame Γ) :
    fr.Sσ = fr.S ⊔ Subgroup.closure {fr.σ} := by
  have hset : ({fr.a₁, fr.b₁, fr.a₂, fr.b₂, fr.h₀, fr.σ} : Set Γ) =
      ({fr.a₁, fr.b₁, fr.a₂, fr.b₂, fr.h₀} : Set Γ) ∪ {fr.σ} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  change Subgroup.closure ({fr.a₁, fr.b₁, fr.a₂, fr.b₂, fr.h₀, fr.σ} : Set Γ) =
    fr.S ⊔ Subgroup.closure {fr.σ}
  rw [hset, Subgroup.closure_union]
  rfl

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1

public lemma innerAut_normal (Q : Type) [Group Q] : (innerAut Q).Normal := by
  change ((MulAut.conj : Q →* MulAut Q).range).Normal
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨q, rfl⟩ := MonoidHom.mem_range.mp hn
  exact ⟨g q, by ext x; simp [mul_assoc]⟩

end CFSG.OddStandard.HigherRank.YamadaG23
