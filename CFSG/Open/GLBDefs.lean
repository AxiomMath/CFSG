module

public import CFSG.Open.Defs
public import CFSG.Open.GeneratedCore

public section

namespace CFSG.Open
open scoped MatrixGroups

variable {G : Type*} [Group G]

@[expose] noncomputable def GLBTwoLocalRank (p : ℕ) (G : Type*) [Group G] [Finite G] : ℕ :=
  twoLocalPrimeRank p G

@[expose] def GLBBetaFour (G : Type*) [Group G] [Finite G] : Set ℕ :=
  {p | p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card G ∧ 4 ≤ GLBTwoLocalRank p G}

@[expose] def GLBIsMaxTwoLocal (M : Subgroup G) : Prop :=
  IsMaxTwoLocalSubgroup M

@[expose] def GLBConj (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g⁻¹).toMonoidHom

@[expose] noncomputable def GLBWeakCore [Finite G] (p : ℕ) (P : Subgroup G) : Subgroup G :=
  rankThreeAschCore 2 p P

@[expose] def GLBWeakCoreLocal (G : Type*) [Group G] [Finite G] (p : ℕ) : Prop :=
  3 ≤ pRank p (⊤ : Subgroup G) ∧
    ∀ P : Sylow p G, ∃ H : Subgroup G, IsTwoLocal H ∧ GLBWeakCore p (P : Subgroup G) ≤ H

@[expose] def GLBPreuniqueness (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ q ∈ GLBBetaFour G, GLBWeakCoreLocal G q

@[expose] def GLBStronglyEmbedded (p : ℕ) (M : Subgroup G) : Prop :=
  M ≠ ⊤ ∧ p ∣ Nat.card M ∧ ∀ g : G, g ∉ M → ¬ p ∣ Nat.card (M ⊓ GLBConj g M : Subgroup G)

@[expose] def GLBDeltaOne (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ q ∈ GLBBetaFour G, ∀ P : Sylow q G,
    ∃ H : Subgroup G, IsTwoLocal H ∧ GLBCore q 2 (P : Subgroup G) ≤ H

@[expose] def GLBDeltaTwo (G : Type*) [Group G] [Finite G] : Prop :=
  3 ∈ GLBBetaFour G → ∀ P : Sylow 3 G, ∀ M : Subgroup G, GLBIsMaxTwoLocal M →
    (P : Subgroup G) ≤ M →
      GLBStronglyEmbedded 3 M ∨
        (Group.IsSolvable M ∧
          ∀ x ∈ M, orderOf x = 3 →
            3 ≤ pRank 3 (M ⊓ Subgroup.centralizer ({x} : Set G)) →
            Subgroup.centralizer ({x} : Set G) ≤ M)

@[expose] def GLBIsBmax [Finite G] (p : ℕ) (B : Subgroup G) : Prop :=
  IsElemAbelian p B ∧ Nat.card B = p ^ GLBTwoLocalRank p G ∧
    ∃ U : Subgroup G, U ≠ ⊥ ∧ IsPGroup 2 U ∧ B ≤ Subgroup.normalizer (U : Set G)

@[expose] def GLBSigma [Finite G] (M : Subgroup G) : Set ℕ :=
  {p | p ∈ GLBBetaFour G ∧ ∃ B : Subgroup G, GLBIsBmax p B ∧ B ≤ M}

@[expose] def GLBPrimeCore (p : ℕ) (H : Subgroup G) : Subgroup G :=
  relPPrimeCore p H

@[expose] def GLBLayer (H : Subgroup G) : Subgroup G :=
  sSup {L | IsComponentOf L H}

@[expose] def GLBIsFrobenius (R K V : Subgroup G) : Prop :=
  K ≠ ⊥ ∧ V ≠ ⊥ ∧ K ≤ R ∧ (K.subgroupOf R).Normal ∧ V ≤ R ∧ R = K ⊔ V ∧ K ⊓ V = ⊥ ∧
    ∀ v ∈ V, v ≠ 1 → ∀ k ∈ K, k * v = v * k → k = 1

@[expose] def GLBClauseTwo [Finite G] (M P P₀ : Subgroup G) (p : ℕ) : Prop :=
  P₀ ≤ P ∧ Nat.card P₀ = p ∧
    (∀ g : G, GLBConj g P₀ ≤ P → GLBConj g P₀ = P₀) ∧
    (∃ (_ : Fact p.Prime) (n : ℕ), 2 ≤ n ∧
      Nonempty (GLBLayer (Subgroup.centralizer (P₀ : Set G)) ≃*
        PSL(2, GaloisField p n))) ∧
    ¬ GLBLayer (Subgroup.centralizer (P₀ : Set G)) ≤ M ∧
    (∀ S : Subgroup G, S ≤ Subgroup.centralizer (P₀ : Set G) ⊓
        Subgroup.centralizer (GLBLayer (Subgroup.centralizer (P₀ : Set G)) : Set G) →
      IsPGroup p S → IsCyclic S) ∧
    GLBIsFrobenius (GLBPrimeCore p M ⊔ P₀) (pCoreOf 2 M)
      (GLBPrimeCore p (Subgroup.centralizer (P₀ : Set G)) ⊔ P₀) ∧
    ∀ P₁ : Subgroup G, P₁ ≤ P → Nat.card P₁ = p → P₁ ≠ P₀ →
      Subgroup.normalizer (P₁ : Set G) ≤ M

@[expose] def GLBAlmostStrong [Finite G] (M : Subgroup G) (p : ℕ) : Prop :=
  p ∈ GLBBetaFour G ∧ M ≠ ⊤ ∧ IsTwoLocal M ∧
    ∃ P : Sylow p G, (P : Subgroup G) ≤ M ∧ GLBCore p 2 (P : Subgroup G) ≤ M ∧
      ((p ∣ Nat.card M ∧
          ∀ g : G, g ∉ M → ¬ p ∣ Nat.card (M ⊓ GLBConj g M : Subgroup G)) ∨
        (5 ≤ p ∧ Group.IsSolvable M ∧ IsMulCommutative (P : Subgroup G) ∧
          ∃ P₀ : Subgroup G, GLBClauseTwo M P P₀ p))

@[expose] def GLBUniqueFour (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ M : Subgroup G, GLBIsMaxTwoLocal M → (GLBSigma M).Nonempty →
    (∀ p ∈ GLBSigma M, GLBAlmostStrong M p) ∧
      ∀ H : Subgroup G, IsTwoLocal H → (∃ p ∈ GLBSigma M, 2 ≤ pRank p (H ⊓ M)) →
        H ≤ M

end CFSG.Open

end

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G]

public theorem mem_gLBConj {g y : G} {H : Subgroup G} : y ∈ GLBConj g H ↔ g * y * g⁻¹ ∈ H := by
  unfold GLBConj
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hh
  · intro h
    exact ⟨g * y * g⁻¹, h, by simp [mul_assoc]⟩

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b
open CFSG.Open
variable {G : Type} [Group G]

public theorem glbConj_zpowers (g x : G) :
    GLBConj g (Subgroup.zpowers x) = Subgroup.zpowers (g⁻¹ * x * g) := by
  unfold GLBConj
  rw [MonoidHom.map_zpowers]
  simp

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns
open CFSG.Open
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {G : Type*} [Group G]

public theorem conj_gLBConj_commutator (g : G) (A B : Subgroup G) :
    GLBConj g ⁅A, B⁆ = ⁅GLBConj g A, GLBConj g B⁆ := by
  unfold GLBConj
  exact Subgroup.map_commutator _ _ _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma25Ns

namespace CFSG.LocalAnalysis.GLTheoremA.S11
open CFSG.Open
open scoped commutatorElement
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {J : Subgroup G}

omit [Finite G] in
public theorem lemma117_map_conj_eq_GLBConj_inv (a : G) (J : Subgroup G) :
    J.map (MulAut.conj a).toMonoidHom = GLBConj a⁻¹ J := by
  unfold GLBConj
  rw [inv_inv]

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b
open CFSG.Open
variable {G : Type} [Group G]

public theorem card_glbConj (g : G) (E : Subgroup G) : Nat.card (GLBConj g E) = Nat.card E := by
  unfold GLBConj
  exact Nat.card_congr (Subgroup.equivMapOfInjective E (MulAut.conj g⁻¹).toMonoidHom
    (MulAut.conj g⁻¹).injective).symm.toEquiv

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem gLBConj_sup (g : Q) (A B : Subgroup Q) :
    GLBConj g (A ⊔ B) = GLBConj g A ⊔ GLBConj g B :=
  Subgroup.map_sup _ _ _

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {X : Type*} {Y : Type*} [Group X] [Group Y]

public theorem map_glbConj (f : X →* Y) (x : X) (S : Subgroup X) :
    (GLBConj x S).map f = GLBConj (f x) (S.map f) := by
  simp only [GLBConj, Subgroup.map_map]
  congr 1
  ext s
  simp

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.GLTheoremA.S11
open CFSG.Open
open scoped commutatorElement

public theorem y10xD_glbConj_le {G : Type} [Group G] {C H : Subgroup G} {g : G} (hg : g ∈ C)
    (hH : H ≤ C) : GLBConj g H ≤ C := by
  intro z hz
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hz
  exact C.mul_mem (C.mul_mem (C.inv_mem hg) (hH hh)) (by simpa using hg)

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_GLBConj {p : ℕ} {E' : Subgroup G} (g : G) (h : IsElemAbelian p E') :
    IsElemAbelian p (GLBConj g E') := by
  obtain ⟨hc, hx⟩ := h
  refine ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, ?_⟩
  · obtain ⟨a, ha, ha'⟩ := Subgroup.mem_map.1 x.2
    obtain ⟨b, hb, hb'⟩ := Subgroup.mem_map.1 y.2
    show (x : G) * (y : G) = (y : G) * (x : G)
    rw [← ha', ← hb', ← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  · intro x hxg
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hxg
    show ((MulAut.conj g⁻¹).toMonoidHom a) ^ p = 1
    rw [← map_pow, hx a ha, map_one]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input223
open scoped commutatorElement
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem gLBConj_card (b : G) (K : Subgroup G) : Nat.card (GLBConj b K) = Nat.card K := by
  unfold GLBConj
  exact Nat.card_congr (K.equivMapOfInjective (MulAut.conj b⁻¹).toMonoidHom
    (MulAut.conj b⁻¹).injective).symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input223

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_gLBConj_iff' {M : Subgroup G} {g x : G} : x ∈ GLBConj g M ↔ g * x * g⁻¹ ∈ M := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro hx
    exact ⟨g * x * g⁻¹, hx, by simp [mul_assoc]⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2323
open CFSG.Open
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem gLBConj_inv_eq (k : X) (H : Subgroup X) :
    GLBConj k⁻¹ H = H.map (MulAut.conj k).toMonoidHom := by
  show H.map (MulAut.conj k⁻¹⁻¹).toMonoidHom = H.map (MulAut.conj k).toMonoidHom
  rw [inv_inv]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2323

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem a_gLBConj_sup (g : G) (X Y : Subgroup G) :
    GLBConj g (X ⊔ Y) = GLBConj g X ⊔ GLBConj g Y := by
  unfold GLBConj
  exact Subgroup.map_sup _ _ _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.PreuniquenessRankFour.Helpers
universe u
open CFSG.Open
open CFSG.Open

public theorem _root_.CFSG.AGLEmbedding.glbPrimeCore_le
    {ambient : Type u} [Group ambient] (prime : ℕ) (source : Subgroup ambient) :
    GLBPrimeCore prime source ≤ source := by
  apply sSup_le
  rintro candidate ⟨hcontained, _, _⟩
  exact hcontained

end CFSG.PreuniquenessRankFour.Helpers

namespace CFSG.AGLEmbeddingD2.McLaughlin
open CFSG.Open

public theorem glbStronglyEmbedded_subgroupOf_inf {G : Type*} [Group G] [Finite G] {p : ℕ}
    {M N : Subgroup G} (hstr : GLBStronglyEmbedded p M) (hNM : ¬ N ≤ M)
    (hp : p ∣ Nat.card (N ⊓ M : Subgroup G)) :
    GLBStronglyEmbedded p ((N ⊓ M).subgroupOf N) := by
  have hcard : Nat.card ((N ⊓ M).subgroupOf N) = Nat.card (N ⊓ M : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : N ⊓ M ≤ N)).toEquiv
  refine ⟨?_, by rw [hcard]; exact hp, ?_⟩
  · intro htop
    apply hNM
    intro x hx
    exact ((Subgroup.subgroupOf_eq_top.mp htop) hx).2
  · intro g hg hdvd
    have hgM : (g : G) ∉ M := fun hm =>
      hg (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mpr ⟨g.2, hm⟩))
    have hS : (((N ⊓ M).subgroupOf N ⊓ GLBConj g ((N ⊓ M).subgroupOf N) : Subgroup N).map
        N.subtype) ≤ M ⊓ GLBConj (g : G) M := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
      have hx1 : x ∈ (N ⊓ M).subgroupOf N := (Subgroup.mem_inf.mp hx).1
      have hx2 : g * x * g⁻¹ ∈ (N ⊓ M).subgroupOf N :=
        LocalAnalysis.GLTheoremB.mem_gLBConj.mp (Subgroup.mem_inf.mp hx).2
      refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp (Subgroup.mem_subgroupOf.mp hx1)).2,
        LocalAnalysis.GLTheoremB.mem_gLBConj.mpr ?_⟩
      have h3 := (Subgroup.mem_inf.mp (Subgroup.mem_subgroupOf.mp hx2)).2
      simpa using h3
    have hdvdS : p ∣ Nat.card (((N ⊓ M).subgroupOf N ⊓ GLBConj g ((N ⊓ M).subgroupOf N) :
        Subgroup N).map N.subtype : Subgroup G) := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ N.subtype Subtype.val_injective).toEquiv]
      exact hdvd
    exact hstr.2.2 (g : G) hgM (hdvdS.trans (Subgroup.card_dvd_of_le hS))

end CFSG.AGLEmbeddingD2.McLaughlin

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110
open CFSG.Open
variable {G : Type} [Group G]

public theorem isPGroup_conj {p : ℕ} (g : G) {H : Subgroup G} (hH : IsPGroup p H) :
    IsPGroup p (GLBConj g H) :=
  hH.map (MulAut.conj g⁻¹).toMonoidHom

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1110

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1314b
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_gLBConj {p : ℕ} {H : Subgroup G} (hH : IsPGroup p ↥H) (g : G) :
    IsPGroup p ↥(GLBConj g H) :=
  hH.map (MulAut.conj g⁻¹).toMonoidHom

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1314b
