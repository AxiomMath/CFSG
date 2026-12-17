module

public import CFSG.ClassicalInvolution.Generic.StepMember
public import CFSG.ClassicalInvolution.Reduction
public import CFSG.ClassicalInvolution.RouteD.GenerationA
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge

public section

namespace CFSG.ClassicalInvolution.Generic.CoreAssembly

open CFSG.Open

variable {p f : ℕ} [Fact p.Prime] {G : Type} [Group G]

abbrev conjClass (K : Subgroup G) : Set (Subgroup G) :=
  Set.range fun g : G => conjSub g K

theorem mem_conjClass_self (K : Subgroup G) : K ∈ conjClass K :=
  ⟨1, conjSub_one K⟩

theorem conjugateSet_eq_range (K : Subgroup G) :
    CFSG.ClassicalInvolution.conjugateSet K = conjClass K := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, by simp [conjSub]⟩

theorem single_class (K : Subgroup G) : ∀ L ∈ conjClass K, ∃ g : G, L = conjSub g K :=
  fun _ ⟨g, hg⟩ => ⟨g, hg.symm⟩

theorem exists_single_class (K : Subgroup G) :
    ∃ K' ∈ conjClass K, ∀ L ∈ conjClass K, ∃ g : G, L = conjSub g K' :=
  ⟨K, mem_conjClass_self K, single_class K⟩

theorem deltaConnected_iff (K : Subgroup G) :
    CFSG.ClassicalInvolution.DeltaConnected K ↔
      CFSG.ClassicalInvolution.RouteD.DeltaConnected (conjClass K) := by
  classical
  rw [CFSG.ClassicalInvolution.DeltaConnected, CFSG.ClassicalInvolution.RouteD.DeltaConnected]
  constructor
  · intro h
    have : Nonempty (conjClass K) := ⟨⟨K, mem_conjClass_self K⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : (u : Subgroup G) ∈ CFSG.ClassicalInvolution.conjugateSet K := by
      rw [conjugateSet_eq_range]; exact u.2
    have hv : (v : Subgroup G) ∈ CFSG.ClassicalInvolution.conjugateSet K := by
      rw [conjugateSet_eq_range]; exact v.2
    have key : ∀ B : Subgroup G, Relation.ReflTransGen
        (CFSG.ClassicalInvolution.commutingAdj K) (u : Subgroup G) B →
        ∀ hB : B ∈ conjClass K, (SimpleGraph.Reachable
          (CFSG.ClassicalInvolution.Models.commGraph (conjClass K)) u ⟨B, hB⟩) := by
      intro B hB
      induction hB with
      | refl => intro hB'; exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        intro hc
        obtain ⟨hb, -, hne, hcomm⟩ := hbc
        have hb' : b ∈ conjClass K := by rw [← conjugateSet_eq_range]; exact hb
        refine (ih hb').trans (SimpleGraph.Adj.reachable ?_)
        rw [CFSG.ClassicalInvolution.Models.commGraph_adj]
        exact ⟨fun e => hne (congrArg Subtype.val e), hcomm⟩
    exact key v (h u hu v hv) v.2
  · intro h A hA B hB
    rw [conjugateSet_eq_range] at hA hB
    have hreach := h.preconnected ⟨A, hA⟩ ⟨B, hB⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have key : ∀ v : conjClass K, Relation.ReflTransGen
        (CFSG.ClassicalInvolution.Models.commGraph (conjClass K)).Adj ⟨A, hA⟩ v →
        Relation.ReflTransGen (CFSG.ClassicalInvolution.commutingAdj K) A (v : Subgroup G) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine ih.tail ?_
        obtain ⟨hne, hcomm⟩ := (CFSG.ClassicalInvolution.Models.commGraph_adj).mp hbc
        refine ⟨?_, ?_, fun e => hne (Subtype.ext e), hcomm⟩
        · rw [conjugateSet_eq_range]; exact b.2
        · rw [conjugateSet_eq_range]; exact c.2
    exact key ⟨B, hB⟩ hreach

section Member

variable {K : Subgroup G} {z : G}

omit [Fact p.Prime] in
theorem pos_of_five_le (hq : 5 ≤ p ^ f) : 0 < f := by
  rcases Nat.eq_zero_or_pos f with rfl | h
  · simp at hq
  · exact h

theorem witness_of_isClassicalMember (hp2 : p ≠ 2) (hq : 5 ≤ p ^ f)
    (h : IsClassicalMember p f K z) : classicalInvolutionWitness K :=
  Or.inl ⟨p, f, inferInstance, hp2, pos_of_five_le hq, h.nonempty_equiv⟩

theorem not_isSolvable_of_isClassicalMember (h : IsClassicalMember p f K z) :
    ¬ Group.IsSolvable K := by
  have : Group.IsPerfect K := h.perfect
  have : Nontrivial K := ⟨⟨⟨z, h.mem⟩, 1, fun e => h.ne_one (congrArg Subtype.val e)⟩⟩
  exact Group.IsPerfect.not_isSolvable K

end Member

section Simple

variable [IsSimpleGroup G]

end Simple

end CFSG.ClassicalInvolution.Generic.CoreAssembly

end

namespace CFSG.ClassicalInvolution.Q3
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {Y : Type} [Group Y] {K : Subgroup Y}

public theorem iSup_conjClass_eq (K : Subgroup Y) :
    (⨆ J ∈ CoreAssembly.conjClass K, J) = ⨆ g : Y, conjSub g K := by
  apply le_antisymm
  · refine iSup₂_le fun J hJ => ?_
    obtain ⟨g, rfl⟩ := hJ
    exact le_iSup (fun g : Y => conjSub g K) g
  · exact iSup_le fun g =>
      le_biSup (fun J => J) (show conjSub g K ∈ CoreAssembly.conjClass K from ⟨g, rfl⟩)

end CFSG.ClassicalInvolution.Q3

namespace CFSG.ClassicalInvolution.Asc77.AscFusion
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {K₀ : Subgroup G}

omit [Finite G] in
public theorem conjSub_mem_conjClass {X : Subgroup G} (hX : X ∈ CoreAssembly.conjClass K₀) (c : G) :
    conjSub c X ∈ CoreAssembly.conjClass K₀ := by
  obtain ⟨g, rfl⟩ := CoreAssembly.single_class K₀ X hX
  exact ⟨c * g, conjSub_mul c g K₀⟩

end CFSG.ClassicalInvolution.Asc77.AscFusion

namespace CFSG.ClassicalInvolution.Q3.TL4.Vtx
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] {K₀ : Subgroup G}

public theorem isPGroup_of_mem_conjClass (h2 : IsPGroup 2 ↥K₀) {J : Subgroup G}
    (hJ : J ∈ CoreAssembly.conjClass K₀) : IsPGroup 2 ↥J := by
  obtain ⟨g, rfl⟩ := hJ
  exact h2.map (MulAut.conj g).toMonoidHom

end CFSG.ClassicalInvolution.Q3.TL4.Vtx
