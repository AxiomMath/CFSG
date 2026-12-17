module

public import CFSG.GH74.Generic.BProg.Stage2Defs
import CFSG.GH74.GLS.TwoThin.Basic

namespace CFSG.GH74.Generic.BProg.B2
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.BProg
open CFSG.ABGLocalTools
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {x : G} {K : Subgroup G} {A : Subgroup G} {M : Subgroup G} {P : Subgroup G} {Q : Subgroup G}

public theorem x_mem_Q (hs : Stage2Setup G x K A M P Q) : x ∈ Q := by
  have hx2 : orderOf x = 2 := hs.pair.1.1.1.1
  have hKC : K ≤ centralizer ({x} : Set G) := hs.pair.1.1.1.2.2.1
  have hxC : x ∈ centralizer ({x} : Set G) := Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hxP : x ∈ P := by
    obtain ⟨S, hS⟩ := hs.sylowP
    have hcent : (⟨x, hxC⟩ : ↥(centralizer ({x} : Set G))) ∈
        Subgroup.center ↥(centralizer ({x} : Set G)) := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : (g : G) ∈ centralizer ({x} : Set G) := g.2
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 hg)
    have hN : (zpowers (⟨x, hxC⟩ : ↥(centralizer ({x} : Set G)))).Normal :=
      normal_of_le_center (zpowers_le.2 hcent)
    have hx'2 : orderOf (⟨x, hxC⟩ : ↥(centralizer ({x} : Set G))) = 2 := by
      rw [← orderOf_injective (centralizer ({x} : Set G)).subtype
        (centralizer ({x} : Set G)).subtype_injective ⟨x, hxC⟩]
      exact hx2
    have hp : IsPGroup 2 (zpowers (⟨x, hxC⟩ : ↥(centralizer ({x} : Set G)))) := by
      refine IsPGroup.of_card (n := 1) ?_
      rw [Nat.card_zpowers, hx'2, pow_one]
    have hle := IsPGroup.le_sylow_of_normal hp S
    rw [← hS]
    exact ⟨⟨x, hxC⟩, hle (mem_zpowers _), rfl⟩
  rw [hs.Q_eq]
  exact ⟨hxP, mem_CxK_self hKC⟩

end CFSG.GH74.Generic.BProg.B2
