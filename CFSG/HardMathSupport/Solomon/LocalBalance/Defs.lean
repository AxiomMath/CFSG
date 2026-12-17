module

public import CFSG.HardMathSupport.Solomon.Coordinator.Defs

public section

namespace CFSG.HardMathSupport.Solomon.LocalBalance

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator

@[expose] def oPrimeP (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  (CFSG.pCore p (H ⧸ GLAPPrimeCore p H)).comap (QuotientGroup.mk' (GLAPPrimeCore p H))

instance oPrimeP.normal (p : ℕ) (H : Type*) [Group H] : (oPrimeP p H).Normal := by
  unfold oPrimeP
  have : (CFSG.pCore p (H ⧸ GLAPPrimeCore p H)).Normal := CFSG.pCore_normal
  exact Subgroup.normal_comap _

variable {G : Type*} [Group G]

@[expose] def oPrimePOf (p : ℕ) (X : Subgroup G) : Subgroup G :=
  (oPrimeP p ↥X).map X.subtype

@[expose] def centralizerQuot (L U : Subgroup G) : Subgroup G where
  carrier := {g | g ∈ Subgroup.normalizer (L : Set G) ∧ g ∈ Subgroup.normalizer (U : Set G) ∧
    ∀ x ∈ L, x * g * x⁻¹ * g⁻¹ ∈ U}
  one_mem' := ⟨one_mem _, one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨hgL, hgU, hg⟩ ⟨hhL, hhU, hh⟩
    refine ⟨mul_mem hgL hhL, mul_mem hgU hhU, fun x hx => ?_⟩
    have h1 : x * (g * h) * x⁻¹ * (g * h)⁻¹ =
        (x * g * x⁻¹ * g⁻¹) * (g * (x * h * x⁻¹ * h⁻¹) * g⁻¹) := by group
    rw [h1]
    refine U.mul_mem (hg x hx) ?_
    have := (Subgroup.mem_normalizer_iff.1 hgU _).1 (hh x hx)
    simpa using this
  inv_mem' := by
    rintro g ⟨hgL, hgU, hg⟩
    refine ⟨inv_mem hgL, inv_mem hgU, fun x hx => ?_⟩
    have h1 : x * g⁻¹ * x⁻¹ * (g⁻¹)⁻¹ = g⁻¹ * (x * g * x⁻¹ * g⁻¹)⁻¹ * g := by group
    rw [h1]
    have h2 : (x * g * x⁻¹ * g⁻¹)⁻¹ ∈ U := U.inv_mem (hg x hx)
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hgU) _).1 h2
    simpa using this

@[expose] def IsHatON (X : Type*) [Group X] : Prop :=
  commutator X = ⊤ ∧ Nat.card (Subgroup.center X) = 3 ∧
    Nonempty ((X ⧸ Subgroup.center X) ≃*
      (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.ONan).Group)

@[expose] def IsFiTwentyTwo (X : Type*) [Group X] : Prop :=
  Nonempty (X ≃* (TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.Fi22).Group)

section Lemma31

variable [Finite G]

@[expose] def Lemma31iii (p : ℕ) (B L : Subgroup G) : Prop :=
  p = 3 ∧ GLATwoLocalRank 3 G = 4 ∧ IsLThreeFour (↥L ⧸ oPrimeP 3 ↥L) ∧
    (centralizerQuot L (oPrimePOf 3 L)).relIndex (B ⊓ Subgroup.normalizer (L : Set G)) = 9 ∧
    ∀ b ∈ B ⊓ Subgroup.normalizer (L : Set G), ∃ l ∈ L, l⁻¹ * b ∈ centralizerQuot L (oPrimePOf 3 L)

@[expose] def Lemma31iv (p : ℕ) (B L : Subgroup G) : Prop :=
  p = 3 ∧ GLATwoLocalRank 3 G = 4 ∧ IsHatON (↥L ⧸ GLAPPrimeCore 3 ↥L) ∧
    (centralizerQuot L (GLAPPrimeCoreOf 3 L)).relIndex (B ⊓ Subgroup.normalizer (L : Set G)) = 27

@[expose] def Lemma31v (p : ℕ) (L : Subgroup G) : Prop :=
  p = 5 ∧ GLATwoLocalRank 5 G = 4 ∧ IsFiTwentyTwo (↥L ⧸ GLAPPrimeCore 5 ↥L)

@[expose] noncomputable def lambdaLOf (p : ℕ) (B : Subgroup G) (b : G) : Subgroup G :=
  sSup {L | GLAPComponent p (Subgroup.centralizer ({b} : Set G)) L ∧
    ¬ IsStronglyLocallyOneBalanced p B b L ∧ Lemma31iii p B L}

@[expose] noncomputable def lambdaONOf (p : ℕ) (B : Subgroup G) (b : G) : Subgroup G :=
  sSup {L | GLAPComponent p (Subgroup.centralizer ({b} : Set G)) L ∧
    ¬ IsStronglyLocallyOneBalanced p B b L ∧ Lemma31iv p B L}

@[expose] noncomputable def lambdaMOf (p : ℕ) (B : Subgroup G) (b : G) : Subgroup G :=
  sSup {L | GLAPComponent p (Subgroup.centralizer ({b} : Set G)) L ∧
    ¬ IsStronglyLocallyOneBalanced p B b L ∧ Lemma31v p L}

@[expose] noncomputable def lambdaMGroup (p : ℕ) (B : Subgroup G) : Subgroup G :=
  ⨆ (b : G) (_ : b ∈ B) (_ : b ≠ 1), lambdaMOf p B b

end Lemma31

end CFSG.HardMathSupport.Solomon.LocalBalance

end

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns

public theorem oPrimePOf_le {G : Type*} [Group G] (p : ℕ) (M : Subgroup G) : oPrimePOf p M ≤ M :=
  Subgroup.map_subtype_le _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma512Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem g2_oPrimePOf_le (X : Subgroup G) : oPrimePOf 3 X ≤ X := Subgroup.map_subtype_le _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510iiNs
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem GLAPPrimeCoreOf_le_oPrimePOf (L : Subgroup G) : GLAPPrimeCoreOf 3 L ≤ oPrimePOf 3 L := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  show QuotientGroup.mk' (GLAPPrimeCore 3 ↥L) y ∈ CFSG.pCore 3 _
  have h1 : QuotientGroup.mk' (GLAPPrimeCore 3 ↥L) y = 1 := (QuotientGroup.eq_one_iff y).2 hy
  rw [h1]
  exact one_mem _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510iiNs

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isHatON_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : IsHatON X) : IsHatON Y := by
  obtain ⟨hc, hcard, ⟨f⟩⟩ := h
  have hcen : (Subgroup.center X).map e.toMonoidHom = Subgroup.center Y :=
    Subgroup.map_center_eq e
  refine ⟨?_, ?_, ⟨(QuotientGroup.congr _ _ e hcen).symm.trans f⟩⟩
  · have h1 := congrArg (Subgroup.map e.toMonoidHom) hc
    rw [commutator, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at h1
    rw [commutator]
    exact h1
  · rw [← hcen, Subgroup.card_map_of_injective e.injective, hcard]

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns
open CFSG.Open
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {G : Type*} [Group G]

public theorem conj_pow_mem_of_mem_oPrimePOf [Finite G] {p : ℕ} (hp : p.Prime) {X : Subgroup G} {s : G}
    (hs : s ∈ oPrimePOf p X) : ∃ n : ℕ, s ^ (p ^ n) ∈ GLAPPrimeCoreOf p X := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht, rfl⟩ := hs
  have hpg : IsPGroup p (CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X)) := CFSG.pCore_isPGroup
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hpg ⟨_, ht⟩
  refine ⟨k, t ^ (p ^ k), ?_, rfl⟩
  have h1 : orderOf (QuotientGroup.mk' (GLAPPrimeCore p ↥X) t) = p ^ k := by
    have := Subgroup.orderOf_coe (⟨_, ht⟩ : CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X))
    rw [hk] at this
    exact this
  have h2 : QuotientGroup.mk' (GLAPPrimeCore p ↥X) t ^ (p ^ k) = 1 := by
    rw [← h1]; exact pow_orderOf_eq_one _
  rw [← map_pow] at h2
  exact (QuotientGroup.eq_one_iff _).1 h2

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns
open CFSG.Open
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {G : Type*} [Group G]

public theorem conj_le_oPrimePOf_of_pow_mem [Finite G] {p : ℕ} (hp : p.Prime) {H S N₀ : Subgroup G}
    (hSH : S ≤ H) (hS : (S.subgroupOf H).Normal) (hNH : N₀ ≤ H) (hN : (N₀.subgroupOf H).Normal)
    (hcop : Nat.Coprime p (Nat.card N₀)) (hpow : ∀ s ∈ S, ∃ n : ℕ, s ^ (p ^ n) ∈ N₀) :
    S ≤ oPrimePOf p H := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop' : Nat.Coprime p (Nat.card (N₀.subgroupOf H)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv]
    exact hcop
  have hN0 : N₀.subgroupOf H ≤ GLAPPrimeCore p ↥H := le_sSup ⟨hN, hcop'⟩
  set π := QuotientGroup.mk' (GLAPPrimeCore p ↥H) with hπ
  set Sb : Subgroup (↥H ⧸ GLAPPrimeCore p ↥H) := (S.subgroupOf H).map π with hSb
  have hSbn : Sb.Normal := hS.map π (QuotientGroup.mk'_surjective _)
  have hSbp : IsPGroup p Sb := by
    rw [IsPGroup.iff_orderOf]
    rintro ⟨_, ⟨s, hs, rfl⟩⟩
    obtain ⟨n, hn⟩ := hpow (s : G) (Subgroup.mem_subgroupOf.1 hs)
    have h1 : π s ^ (p ^ n) = 1 := by
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).2
      apply hN0
      exact Subgroup.mem_subgroupOf.2 (by simpa using hn)
    have h2 : orderOf (⟨π s, ⟨s, hs, rfl⟩⟩ : Sb) ∣ p ^ n := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_dvd_of_pow_eq_one h1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 h2
    exact ⟨k, hk⟩
  have hle : Sb ≤ CFSG.pCore p (↥H ⧸ GLAPPrimeCore p ↥H) :=
    le_sSup ⟨hSbn, hSbp⟩
  intro s hs
  refine ⟨⟨s, hSH hs⟩, ?_, rfl⟩
  exact hle ⟨⟨s, hSH hs⟩, Subgroup.mem_subgroupOf.2 hs, rfl⟩

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55Ns
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem t3_oPrimePOf_normal (p : ℕ) (X : Subgroup G) :
    ((oPrimePOf p X).subgroupOf X).Normal := by
  have h : (oPrimePOf p X).subgroupOf X = oPrimeP p ↥X :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
  rw [h]
  infer_instance

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma55Ns
