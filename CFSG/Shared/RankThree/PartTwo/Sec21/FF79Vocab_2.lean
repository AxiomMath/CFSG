module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.GroupTheory.LocalCores.Components

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G]

public theorem lay_conj_mem {H : Subgroup G} {g z : G} (hg : g ∈ H) (hz : z ∈ Lay H) :
    g * z * g⁻¹ ∈ Lay H := by
  obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
  refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩ * z' * ⟨g, hg⟩⁻¹, ?_, by simp⟩
  have := CFSG.LocalCores.layer_characteristic (G := ↥H)
  exact Subgroup.Normal.conj_mem (self := (layer ↥H).normal_of_characteristic) z' hz' ⟨g, hg⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem br_Jnorm {b : G} {J : Subgroup G} (hstd : FFStandardJ b J) {b₁ : G}
    (hb₁J : b₁ ∈ J) (hb₁o : orderOf b₁ = 3) :
    ∀ c ∈ Cen b, ∀ j ∈ J, c * j * c⁻¹ ∈ J := by
  intro c hc j hj
  let φ : ↥(Cen b) ≃* ↥(Cen b) := MulAut.conj (⟨c, hc⟩ : ↥(Cen b))
  have hcomp : CFSG.IsComponent (J.subgroupOf (Cen b)) := hstd.2.1
  have hcomp' := CFSG.LocalCores.isComponent_map_mulEquiv φ hcomp
  have hb₁C : b₁ ∈ Cen b := hstd.1 hb₁J
  have hmem : (⟨b₁, hb₁C⟩ : ↥(Cen b)) ∈ J.subgroupOf (Cen b) := hb₁J
  have hdvd : 3 ∣ Nat.card (J.subgroupOf (Cen b)) := by
    have := Subgroup.orderOf_dvd_natCard (J.subgroupOf (Cen b)) hmem
    rwa [Subgroup.orderOf_mk, hb₁o] at this
  have hdvd' : 3 ∣ Nat.card ((J.subgroupOf (Cen b)).map φ.toMonoidHom) := by
    rwa [Subgroup.card_map_of_injective φ.injective]
  have heq := hstd.2.2 _ hcomp' hdvd'
  have hjC : j ∈ Cen b := hstd.1 hj
  have hjK : (⟨j, hjC⟩ : ↥(Cen b)) ∈ J.subgroupOf (Cen b) := hj
  have : φ ⟨j, hjC⟩ ∈ (J.subgroupOf (Cen b)).map φ.toMonoidHom :=
    Subgroup.mem_map.mpr ⟨_, hjK, rfl⟩
  rw [heq] at this
  exact this

end CFSG.RankThree.PartTwo.Sec21.FF79
