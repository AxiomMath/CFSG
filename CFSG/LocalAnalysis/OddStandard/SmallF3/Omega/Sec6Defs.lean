module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2Vocab
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Defs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

@[expose] def IsOmega5 (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSp 2 3 1

@[expose] def IsOmega6Plus (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSL 4 3 1

@[expose] def IsOmega6Minus (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSU 4 3 1

@[expose] def IsL29 (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSL 2 3 2

@[expose] def IsL281 (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSL 2 3 4

@[expose] def IsU33 (X : Subgroup G) : Prop :=
  LieModel (X ⧸ oddCore X) .PSU 3 3 1

@[expose] def layerCent (L : Subgroup G) (s : G) : Subgroup G :=
  CFSG.inSubgroup CFSG.layer (L ⊓ centralizer ({s} : Set G))

@[expose] def oddCoreIn (H : Subgroup G) : Subgroup G :=
  CFSG.inSubgroup CFSG.oddCore H

@[expose] def omega1 (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ H ∧ x ^ 2 = 1}

@[expose] def cosetSet (t : G) (B : Subgroup G) : Set G :=
  {x | ∃ b ∈ B, x = t * b}

@[expose] def IsElemAb2 (E : Subgroup G) (k : ℕ) : Prop :=
  CFSG.Open.IsElemAbelian 2 E ∧ Nat.card E = 2 ^ k

@[expose] def IsNormalE16In (P B : Subgroup G) : Prop :=
  B ≤ P ∧ IsElemAb2 B 4 ∧ (B.subgroupOf P).Normal

@[expose] def QuotEquivTo (H K : Subgroup G) (F : Type) [Group F] : Prop :=
  ∃ φ : ↥H →* F, Function.Surjective φ ∧ φ.ker = K.subgroupOf H

@[expose] def autIn (H Y : Subgroup G) : Subgroup (MulAut ↥Y) :=
  (H.subgroupOf (normalizer (Y : Set G))).map Y.normalizerMonoidHom

@[expose] def ConjTwoTransOn (N : Subgroup G) (T : Set G) : Prop :=
  (∀ n ∈ N, ∀ a ∈ T, n * a * n⁻¹ ∈ T) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → c ≠ d →
      ∃ n ∈ N, n * a * n⁻¹ = c ∧ n * b * n⁻¹ = d

@[expose] def Hyp62At (X : Subgroup G) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (hQ : Q.Nondegenerate)
    (e : ↥X ⧸ oddCore ↥X ≃* omegaProj hQ),
    Module.finrank (ZMod 3) V = 6 → quadSign Q = 1 →
      ∀ (s : G) (x : ProjSim Q), InducesViaP X (oddCore ↥X) hQ e s x → SimInGStar x →
        SimInOmegaStar hQ x

@[expose] def Asc82Hyp62 (G : Type) [Group G] : Prop :=
  ∀ X : Subgroup G, InC X → IsOmega6Plus X → Hyp62At X

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma sec8t84g3a_af_le_normalizer_oddCoreIn (X : Subgroup G) :
    X ≤ normalizer (oddCoreIn X : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  intro x hx y hy
  change y ∈ (CFSG.oddCore ↥X).map X.subtype at hy
  change x * y * x⁻¹ ∈ (CFSG.oddCore ↥X).map X.subtype
  rw [Subgroup.mem_map] at hy ⊢
  obtain ⟨n, hn, rfl⟩ := hy
  refine ⟨⟨x, hx⟩ * n * ⟨x, hx⟩⁻¹, ?_, rfl⟩
  exact (inferInstance : (CFSG.oddCore ↥X).Normal).conj_mem n hn ⟨x, hx⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem layerCent_le (L : Subgroup G) (s : G) : layerCent L s ≤ L :=
  (Subgroup.map_subtype_le (CFSG.layer ↥(L ⊓ centralizer ({s} : Set G)))).trans inf_le_left

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem isElemAb2_map_mulEquiv {H : Type} [Group H] (f : H ≃* H) {U : Subgroup H} {k : ℕ}
    (h : IsElemAb2 U k) : IsElemAb2 (U.map f.toMonoidHom) k := by
  have : IsMulCommutative U := h.1.1
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, h.1.2 u hu, map_one]
  · rw [Nat.card_congr (U.equivMapOfInjective f.toMonoidHom f.injective).toEquiv.symm, h.2]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem autIn_mono_left {H K Y : Subgroup G} (h : H ≤ K) : autIn H Y ≤ autIn K Y :=
  Subgroup.map_mono (Subgroup.subgroupOf_mono (normalizer (Y : Set G)) h)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem oddCoreIn_le_X (X : Subgroup G) : oddCoreIn X ≤ X :=
  Subgroup.map_subtype_le (CFSG.oddCore X)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem t5_layerCent_le_inf (L : Subgroup G) (s : G) :
    layerCent L s ≤ L ⊓ centralizer ({s} : Set G) := by
  unfold layerCent CFSG.inSubgroup
  exact Subgroup.map_subtype_le _

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public theorem ffE8Stab_isElemAb2_map {H K : Type} [Group H] [Group K] (f : H →* K)
    (hf : Function.Injective f) {U : Subgroup H} {k : ℕ} (h : IsElemAb2 U k) :
    IsElemAb2 (U.map f) k := by
  have : IsMulCommutative U := h.1.1
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, h.1.2 u hu, map_one]
  · rw [Nat.card_congr (U.equivMapOfInjective f hf).toEquiv.symm, h.2]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem s888GT3_odd_card_oddCoreIn [Finite G] (H : Subgroup G) :
    Odd (Nat.card (oddCoreIn H)) := by
  unfold oddCoreIn CFSG.inSubgroup
  rw [Subgroup.card_map_of_injective H.subtype_injective]
  exact GH74.GLS.SP.Local.zstar_odd_card_oddCore

end CFSG.OddStandard.SmallF3.Omega
