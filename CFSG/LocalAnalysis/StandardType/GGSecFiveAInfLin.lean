module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveZSInputs
import CFSG.LocalAnalysis.StandardType.GGSecFiveBarBridge
import CFSG.LocalAnalysis.StandardType.GGSecFiveReflMaxBasic
public import CFSG.LocalAnalysis.StandardType.GGSecFiveJoinPrimed
import CFSG.Mathlib.GroupTheory.Coxeter.Basic
import CFSG.Shared.LocalAnalysis.StandardType.GGSecFiveReflMaxBasic

public section

namespace CFSG.StandardType

variable {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
  {𝒦 : Finset (Subgroup G)}

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem GGSecFiveRouteCfg.reflGen_map_ggAInf [Fact p.Prime] [Finite V]
    (hR : GGSecFiveRouteCfg p B Bs x L D J 𝒦) (hp2 : p ≠ 2) {ι : Type} {M : CoxeterMatrix ι}
    {e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)}
    (hP : GGCoxeterPres p (ggAutomizerJoin L Bs 𝒦) M e) (ιV : Additive ↥Bs ≃+ V) :
    ZS.ReflGen p ((ggAInf p B Bs x L D J).map (ggLin (p := p) ιV)) := by
  unfold ZS.ReflGen
  have h := GGSecFiveRouteCfg.reflGenerated_ggAInf hR hP
  unfold GGReflGenerated at h
  have hset : (ggLin (p := p) ιV ''
      {φ | φ ∈ ggAInf p B Bs x L D J ∧ GGIsReflection p φ}) =
      {t | t ∈ (ggAInf p B Bs x L D J).map (ggLin (p := p) ιV) ∧ ZS.IsRefl p t} := by
    ext t
    constructor
    · rintro ⟨φ, ⟨hφ, hφrefl⟩, rfl⟩
      exact ⟨Subgroup.mem_map_of_mem _ hφ,
        (ggIsReflection_iff_ggLinRefl hp2 ιV φ).mp hφrefl⟩
    · rintro ⟨ht, htrefl⟩
      obtain ⟨φ, hφ, rfl⟩ := Subgroup.mem_map.mp ht
      exact ⟨φ, ⟨hφ, (ggIsReflection_iff_ggLinRefl hp2 ιV φ).mpr htrefl⟩, rfl⟩
  have h1 : (ggAInf p B Bs x L D J).map (ggLin (p := p) ιV) =
      Subgroup.closure (ggLin (p := p) ιV ''
        {φ | φ ∈ ggAInf p B Bs x L D J ∧ GGIsReflection p φ}) := by
    conv_lhs => rw [h]
    rw [MonoidHom.map_closure]
  have h2 : Subgroup.closure {t | t ∈ (ggAInf p B Bs x L D J).map (ggLin (p := p) ιV) ∧
        ZS.IsRefl p t} =
      Subgroup.closure (ggLin (p := p) ιV ''
        {φ | φ ∈ ggAInf p B Bs x L D J ∧ GGIsReflection p φ}) := by
    conv_rhs => rw [hset]
  conv_lhs => rw [h1]
  exact h2.symm

theorem GGSecFiveRouteCfg.noTransvection_map_ggAInf [Fact p.Prime] [Finite V]
    (hR : GGSecFiveRouteCfg p B Bs x L D J 𝒦) (ιV : Additive ↥Bs ≃+ V) :
    ∀ τ ∈ (ggAInf p B Bs x L D J).map (ggLin (p := p) ιV),
      Module.finrank (ZMod p) (LinearMap.range ((τ : V →ₗ[ZMod p] V) - LinearMap.id)) = 1 →
        ∃ v, τ (τ v - v) ≠ τ v - v := by
  intro τ hτ hrank
  obtain ⟨φ, hφ, rfl⟩ := Subgroup.mem_map.mp hτ
  by_contra h
  push Not at h
  refine hR.1.2.2.2.1 φ (ggRM_ainf_le_induced (G := G) hφ) ?_
  refine (ggIsTransvection_iff_ggLin ιV φ).mpr ⟨hrank, ?_⟩
  rintro w ⟨v, hv⟩ a ha
  rw [Set.mem_singleton_iff] at ha
  rw [ha]
  rw [← hv]
  exact h v

omit [Finite G] in
theorem card_map_ggLin [Fact p.Prime] (ιV : Additive ↥Bs ≃+ V) (A : Subgroup (MulAut ↥Bs)) :
    Nat.card (A.map (ggLin (p := p) ιV)) = Nat.card A :=
  Subgroup.card_map_of_injective (ggLin_injective ιV)

end CFSG.StandardType

end
