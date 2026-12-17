module

public import CFSG.Quasithin.Background.B6Defs
public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
public import CFSG.Quasithin.Background.Basic

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique

variable {G : Type*} [Group G]

@[expose] def IsNatL2Section (K C W₁ W₀ : Subgroup G) (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ n ∧
    ∃ α : K →* Matrix.SpecialLinearGroup (Fin 2) F,
      α.ker = C.subgroupOf K ∧
      α.range = commutator (Matrix.SpecialLinearGroup (Fin 2) F) ∧
      ∃ β : W₁ →* Multiplicative (Fin 2 → F),
        Function.Surjective β ∧ β.ker = W₀.subgroupOf W₁ ∧
        ∀ (k : K) (u v : W₁), (v : G) = k * u * k⁻¹ →
          Multiplicative.toAdd (β v) =
            (α k : Matrix (Fin 2) (Fin 2) F).mulVec (Multiplicative.toAdd (β u))

@[expose] noncomputable def fstarAut (H V : Subgroup G) : Subgroup (MulAut ↥V) :=
  (CFSG.generalizedFitting ↥(autOn H V)).map (autOn H V).subtype

@[expose] noncomputable def fstarPre (H V : Subgroup G) : Subgroup G :=
  H ⊓ ((fstarAut H V).comap (conjAct V)).map (Subgroup.normalizer (V : Set G)).subtype

@[expose] def HasNaturalFstar (H V : Subgroup G) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧
    IsNatL2Section (fstarPre H V) (Subgroup.centralizer (V : Set G)) ⁅V, fstarPre H V⁆
      (⁅V, fstarPre H V⁆ ⊓ Subgroup.centralizer (fstarPre H V : Set G)) n

structure InClassG (H S : Subgroup G) : Prop where
  isSylow : IsSylowTwoOf S H
  charTwo : CharTwo H
  minParabolic : IsMinParabolicOf H H
  natural : HasNaturalFstar H (VZ S H)

@[expose] def IsL2OrA3Block (X L : Subgroup G) : Prop :=
  IsBlock2 X L ∧ ((∃ n : ℕ, 1 < n ∧ IsLin2Type L n) ∨ IsAltType L 3)

@[expose] def IsC118Pair (S C₁ C₂ : Subgroup G) : Prop :=
  C₁ ≠ ⊥ ∧ C₁ ≤ omegaOneCenterOf S ∧ (C₁.subgroupOf S).Characteristic ∧
    C₂ ≠ ⊥ ∧ C₂ ≤ baum S ∧ (C₂.subgroupOf (baum S)).Characteristic ∧
    ∀ (Ω : Type) [Group Ω] [Finite Ω] (H : Subgroup Ω) (ι : ↥(baum S) →* Ω),
      Function.Injective ι → InClassG H ι.range →
        (C₁.subgroupOf (baum S)).map ι ≤ centerOf H ∨
        H ≤ Subgroup.normalizer (((C₂.subgroupOf (baum S)).map ι : Subgroup Ω) : Set Ω) ∨
        IsL2OrA3Block H (twoResidual H)

@[expose] def TheoremC118 : Prop :=
  ∀ (Ω : Type) [Group Ω] [Finite Ω] (S : Subgroup Ω), IsPGroup 2 S → S ≠ ⊥ →
    ∃ C₁ C₂ : Subgroup Ω, IsC118Pair S C₁ C₂

end CFSG.Quasithin

end

namespace CFSG.Quasithin.C126
open CFSG.QuasithinUnique
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem le_twoResidual_of_short {X B : Subgroup G} (hBX : B ≤ X) (hB : IsShort2 B) :
    B ≤ twoResidual X := by
  set K := twoResidual X with hK
  have hXN : X ≤ Subgroup.normalizer (K : Set G) := le_normalizer_twoResidual X
  set N : Subgroup ↥B := K.subgroupOf B with hN
  have hNn : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    show ((g : G) * n * (g : G)⁻¹) ∈ K
    exact (Subgroup.mem_normalizer_iff.mp (hXN (hBX g.2)) n).mp hn
  have hp : IsPGroup 2 (↥B ⧸ N) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨k, hk⟩ := twoResidual_isTwoQuotient X b (hBX b.2)
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hk
  have htop := hB.1 N hp
  intro b hb
  have : (⟨b, hb⟩ : ↥B) ∈ N := htop ▸ Subgroup.mem_top _
  exact this

end CFSG.Quasithin.C126

namespace CFSG.CGT.PushingUpLit.Glue
open CFSG
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem charTwo_top_of_isCharacteristicP (h : CFSG.IsCharacteristicP 2 G) :
    CharTwo (⊤ : Subgroup G) := by
  intro x hx
  rw [ASVolI.burnsideB2d_pCoreOf_top] at hx ⊢
  exact h hx.2

end CFSG.CGT.PushingUpLit.Glue
