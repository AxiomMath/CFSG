module

public import CFSG.Assembly.LowTwoRankDefs

public section

namespace CFSG.ClassicalInvolution.Solomon73

open CFSG.Open

variable {G : Type} [Group G]

@[expose] def IsE64 (A : Subgroup G) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a * a = 1) ∧ Nat.card A = 64

@[expose] def AutL32 (A : Subgroup G) : Prop :=
  ∃ ρ : ↥(Subgroup.normalizer (A : Set G)) →* GL (Fin 3) (ZMod 2), Function.Surjective ρ ∧
    ρ.ker = (Subgroup.centralizer (A : Set G)).subgroupOf (Subgroup.normalizer (A : Set G))

end CFSG.ClassicalInvolution.Solomon73

end

namespace CFSG.ClassicalInvolution.Sp62Rec.I1
open CFSG.ClassicalInvolution.Solomon73
open scoped Pointwise

public theorem isE64_map {K L : Type} [Group K] [Group L] {f : K →* L}
    (hf : Function.Injective f) {A : Subgroup K} (hA : IsE64 A) : IsE64 (A.map f) := by
  obtain ⟨hcomm, hsq, hcard⟩ := hA
  refine ⟨?_, ?_, by rw [Subgroup.card_map_of_injective hf, hcard]⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hcomm a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, hsq a ha, map_one]

end CFSG.ClassicalInvolution.Sp62Rec.I1

namespace CFSG.ClassicalInvolution.Sp62Rec
open CFSG.ClassicalInvolution.Solomon73

public theorem isE64_map_inj {H K : Type} [Group H] [Group K] {B : Subgroup H} (hB : IsE64 B)
    (f : H →* K) (hf : Function.Injective f) : IsE64 (B.map f) := by
  obtain ⟨hc, hs, hcard⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Subgroup.mem_map.mp hb
    rw [← map_mul, ← map_mul, hc a' ha' b' hb']
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := Subgroup.mem_map.mp ha
    rw [← map_mul, hs a' ha', map_one]
  · rw [Subgroup.card_map_of_injective hf, hcard]

end CFSG.ClassicalInvolution.Sp62Rec
