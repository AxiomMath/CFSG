module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.DoubleA3.Defs
import CFSG.LocalAnalysis.SectionRank.Ccomm.PGroupBasics

namespace CFSG.QuasithinUnique.A5.S2
open CFSG.QuasithinUnique
open CFSG.QuasithinUnique.DoubleA3
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem frat_le_of_forall [Finite G] {P N : Subgroup G}
    (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ N) (hsq : ∀ x ∈ P, x ^ 2 ∈ N) :
    frattiniOf P ≤ N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnorm : (N.subgroupOf P).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have h1 : (g : G) * (n : G) * (g : G)⁻¹ * (n : G)⁻¹ ∈ N := hcomm g g.2 n n.2
    have e : ((g * n * g⁻¹ : P) : G) = ((g : G) * (n : G) * (g : G)⁻¹ * (n : G)⁻¹) * (n : G) := by
      simp [mul_assoc]
    rw [e]
    exact N.mul_mem h1 hn⟩
  have h1 : frattini ↥P ≤ N.subgroupOf P :=
    CFSG.SectionRank.Ccomm.frattini_le_of_commutator_pow_mem (p := 2) (N.subgroupOf P)
      (fun a b => by
        rw [Subgroup.mem_subgroupOf]
        have e : ((⁅a, b⁆ : P) : G) = ⁅(a : G), (b : G)⁆ := map_commutatorElement P.subtype a b
        rw [e]
        exact hcomm a a.2 b b.2)
      (fun a => by
        rw [Subgroup.mem_subgroupOf]
        have e : ((a ^ 2 : P) : G) = (a : G) ^ 2 := by simp
        rw [e]
        exact hsq a a.2)
  rintro _ ⟨f, hf, rfl⟩
  exact Subgroup.mem_subgroupOf.mp (h1 hf)

end CFSG.QuasithinUnique.A5.S2
