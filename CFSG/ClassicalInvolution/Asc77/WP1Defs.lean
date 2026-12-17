module

public import CFSG.ClassicalInvolution.Asc77.HypOmegaDefs

public section

namespace CFSG.ClassicalInvolution.Asc77

open CFSG.Open CFSG.ClassicalInvolution.Generic

variable {G : Type} [Group G]

@[expose] def centerIn (R : Subgroup G) : Subgroup G :=
  (Subgroup.center ↥R).map R.subtype

@[expose] def OCW (W : Subgroup G) : Subgroup G :=
  oddCoreOf (Subgroup.centralizer (W : Set G))

@[expose] def DSet (Ω : Set (Subgroup G)) (W : Subgroup G) : Set (Subgroup G) :=
  {R | R ∈ RSet Ω ∧ R ≤ Subgroup.normalizer (W : Set G)}

@[expose] def MGrp (Ω : Set (Subgroup G)) (W : Subgroup G) : Subgroup G :=
  ⨆ R ∈ DSet Ω W, R

@[expose] def NQuot (K : Subgroup G) : Type :=
  ↥(Subgroup.normalizer (K : Set G)) ⧸ K.subgroupOf (Subgroup.normalizer (K : Set G))

noncomputable instance (K : Subgroup G) : Group (NQuot K) := by
  unfold NQuot
  exact inferInstance

@[expose] noncomputable def muImage (M W : Subgroup G) : Subgroup (NQuot (W ⊔ OCW W)) :=
  ((M ⊔ OCW W).subgroupOf (Subgroup.normalizer ((W ⊔ OCW W : Subgroup G) : Set G))).map
    (QuotientGroup.mk' _)

@[expose] noncomputable def muGroup (Ω : Set (Subgroup G)) (W : Subgroup G) :
    Subgroup (NQuot (W ⊔ OCW W)) :=
  muImage (MGrp Ω W) W

@[expose] def DComm (W R T : Subgroup G) : Prop :=
  ¬ (T ≤ R ⊔ W ⊔ OCW W) ∧ ∀ r ∈ R, ∀ t ∈ T, (r * t * r⁻¹ * t⁻¹) ∈ W ⊔ OCW W

@[expose] def DOrder3 (W R S : Subgroup G) : Prop :=
  ∃ r ∈ R, ∃ s ∈ S, r ∉ W ⊔ OCW W ∧ s ∉ W ⊔ OCW W ∧ (r * s) ^ 3 ∈ W ⊔ OCW W ∧
    r * s ∉ W ⊔ OCW W

@[expose] def IsSylow2In (V P : Subgroup G) : Prop :=
  V ≤ P ∧ IsPGroup 2 V ∧ ∀ V' : Subgroup G, V' ≤ P → IsPGroup 2 V' → V ≤ V' → V' = V

@[expose] def IsSemidihedral (P : Subgroup G) : Prop :=
  ∃ a b : G, 8 ≤ orderOf a ∧ Nat.card P = 2 * orderOf a ∧ b * b = 1 ∧
    b ∉ Subgroup.zpowers a ∧ b * a * b⁻¹ = a ^ (orderOf a / 2 - 1) ∧
    Subgroup.closure {a, b} = P

@[expose] def IsWreathed (P : Subgroup G) : Prop :=
  ∃ a c b : G, 4 ≤ orderOf a ∧ orderOf c = orderOf a ∧ a * c = c * a ∧
    Nat.card P = 2 * orderOf a ^ 2 ∧ b * b = 1 ∧ b * a * b⁻¹ = c ∧ b * c * b⁻¹ = a ∧
    Subgroup.closure {a, c, b} = P

@[expose] def IsQuaternionSub (P : Subgroup G) : Prop :=
  ∃ a b : G, 4 ≤ orderOf a ∧ Nat.card P = 2 * orderOf a ∧ b * b = a ^ (orderOf a / 2) ∧
    b * a * b⁻¹ = a⁻¹ ∧ Subgroup.closure {a, b} = P

@[expose] def FixesUniqueCoset (a : G) (H : Subgroup G) : Prop :=
  ∃! c : G ⧸ H, a • c = c

end CFSG.ClassicalInvolution.Asc77

end

namespace CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem isSylow2In_map_subtype [Finite G] (K : Subgroup G) (P : Sylow 2 ↥K) :
    IsSylow2In ((P : Subgroup ↥K).map K.subtype) K := by
  refine ⟨Subgroup.map_subtype_le _, P.isPGroup.map _, fun V' hV'K hV'2 hle => ?_⟩
  have hQV : (P : Subgroup ↥K) ≤ V'.subgroupOf K := fun x hx => hle ⟨x, hx, rfl⟩
  have hcomap : V'.subgroupOf K = (P : Subgroup ↥K) :=
    (P.maximal_isPGroup.right hV'2.comap_subtype hQV).antisymm hQV
  rw [← Subgroup.map_subgroupOf_eq_of_le hV'K, hcomap]

end CFSG.ClassicalInvolution.Asc77

namespace CFSG.ClassicalInvolution.Q3.Sec13.Q8Omega
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.e15b_isSylow2In_self {J : Subgroup G} (h2 : IsPGroup 2 J) : IsSylow2In J J :=
  ⟨le_rfl, h2, fun _ hV _ hle => le_antisymm hV hle⟩

end CFSG.ClassicalInvolution.Q3.Sec13.Q8Omega

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem endU_isSylow2_self (h2 : ∀ J ∈ Ω, IsPGroup 2 ↥J) {K : Subgroup G}
    (hK : K ∈ Ω) : IsSylow2In K K :=
  ⟨le_rfl, h2 K hK, fun _ hVK _ hKV => le_antisymm hVK hKV⟩

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.TL4.S3Dich
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped MatrixGroups
variable {S : Type} {T : Type} [Group S] [Group T]

public theorem _root_.CFSG.ClassicalInvolution.Q8P.Asc77.P25R.EndL.isSylow2In_map_equiv (e : S ≃* T) {V P : Subgroup S} (h : IsSylow2In V P) :
    IsSylow2In (V.map e.toMonoidHom) (P.map e.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, h.2.1.map _, fun V' hV'P hV'2 hle => ?_⟩
  have h1 : V'.comap e.toMonoidHom ≤ P := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hV'P hx
    rwa [← e.injective hxy]
  have h3 : V ≤ V'.comap e.toMonoidHom := fun x hx => hle ⟨x, hx, rfl⟩
  rw [← h.2.2 _ h1 (hV'2.comap_of_injective _ e.injective) h3,
    Subgroup.map_comap_eq_self_of_surjective e.surjective]

end CFSG.ClassicalInvolution.Q3.TL4.S3Dich

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S1916
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Asc77.T8.isSylow2In_of_le_of_le {P M H : Subgroup G} (h : IsSylow2In P H) (hPM : P ≤ M) (hMH : M ≤ H) :
    IsSylow2In P M :=
  ⟨hPM, h.2.1, fun V' hV'M hV'2 hle => h.2.2 V' (hV'M.trans hMH) hV'2 hle⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.S1916
