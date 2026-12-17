module

public import CFSG.LocalAnalysis.GLTheoremB.Defs
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.GroupTheory.ElemAbelianClosure
public import CFSG.Open.GLBDefs

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

variable {G : Type*} [Group G]

theorem exists_le_isElemAbelian_card {p : ℕ} [Fact p.Prime] [Finite G] {E : Subgroup G}
    (hE : IsElemAbelian p E) {n : ℕ} (hn : p ^ n ∣ Nat.card E) :
    ∃ K : Subgroup G, K ≤ E ∧ IsElemAbelian p K ∧ Nat.card K = p ^ n := by
  obtain ⟨K', hK'⟩ := Sylow.exists_subgroup_card_pow_prime p hn
  refine ⟨K'.map E.subtype, Subgroup.map_subtype_le K', ?_, ?_⟩
  · exact RankFourTheoremC.crossRank_isElemAbelian_of_le hE (Subgroup.map_subtype_le K')
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hK']

theorem not_isCyclic_of_isElemAbelian {p : ℕ} [Fact p.Prime] [Finite G] {E : Subgroup G}
    (hE : IsElemAbelian p E) (hcard : p ^ 2 ≤ Nat.card E) : ¬ IsCyclic E := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have h1 : orderOf g = Nat.card E := orderOf_eq_card_of_forall_mem_zpowers hg
  have h2 : g ^ p = 1 := Subtype.ext (by simpa using hE.2 g.1 g.2)
  have h3 : orderOf g ≤ p := Nat.le_of_dvd (Fact.out : p.Prime).pos (orderOf_dvd_of_pow_eq_one h2)
  have h4 : p < p ^ 2 := by
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  omega

theorem exists_card_eq_pow {p : ℕ} [Fact p.Prime] [Finite G] {P : Subgroup G} (hP : IsPGroup p P) :
    ∃ k : ℕ, Nat.card P = p ^ k :=
  IsPGroup.iff_card.1 hP

theorem gLBConj_gLBConj (x y : G) (H : Subgroup G) :
    GLBConj x (GLBConj y H) = GLBConj (y * x) H := by
  ext z
  simp only [mem_gLBConj]
  rw [show y * (x * z * x⁻¹) * y⁻¹ = y * x * z * (y * x)⁻¹ by group]

theorem gLBConj_one (H : Subgroup G) : GLBConj 1 H = H := by
  ext z
  simp [mem_gLBConj]

theorem gLBConj_mono (g : G) {H K : Subgroup G} (h : H ≤ K) : GLBConj g H ≤ GLBConj g K :=
  fun _ hz => mem_gLBConj.2 (h (mem_gLBConj.1 hz))

theorem gLBConj_eq_of_mem_normalizer {g : G} {Q : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (Q : Set G)) : GLBConj g Q = Q := by
  ext z
  rw [mem_gLBConj]
  exact ((Subgroup.mem_normalizer_iff.1 hg) z).symm

theorem isPPlane_gLBConj {p : ℕ} (g : G) {D : Subgroup G} (hD : IsPPlane p D) :
    IsPPlane p (GLBConj g D) := by
  refine ⟨CFSG.SectionRank.isElemAbelian_map hD.1 _, ?_⟩
  rw [GLBConj, Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective]
  exact hD.2

theorem le_normalizer_gLBConj {Q D : Subgroup G} {y : G}
    (hy : y ∈ Subgroup.normalizer (Q : Set G)) (hD : Q ≤ Subgroup.normalizer (D : Set G)) :
    Q ≤ Subgroup.normalizer (GLBConj y D : Set G) := by
  intro q hq
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hq' : y * q * y⁻¹ ∈ Q := (Subgroup.mem_normalizer_iff.1 hy q).1 hq
  rw [mem_gLBConj, mem_gLBConj, show y * (q * h * q⁻¹) * y⁻¹ =
    (y * q * y⁻¹) * (y * h * y⁻¹) * (y * q * y⁻¹)⁻¹ by group]
  exact (Subgroup.mem_normalizer_iff.1 (hD hq') (y * h * y⁻¹))

theorem isConnectingStep_symm {p : ℕ} {X A B : Subgroup G} (h : IsConnectingStep p X A B) :
    IsConnectingStep p X B A :=
  ⟨h.2.1, h.1, Subgroup.le_centralizer_iff.1 h.2.2⟩

theorem reflTransGen_isConnectingStep_symm {p : ℕ} {X E E' : Subgroup G}
    (hr : Relation.ReflTransGen (IsConnectingStep p X) E E') :
    Relation.ReflTransGen (IsConnectingStep p X) E' E := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (isConnectingStep_symm hbc) ih

theorem IsTwoConnectedIn.symm' {p : ℕ} {X E E' : Subgroup G} (h : IsTwoConnectedIn p X E E') :
    IsTwoConnectedIn p X E' E :=
  ⟨h.2.1, h.1, reflTransGen_isConnectingStep_symm h.2.2⟩

theorem IsTwoConnectedIn.trans' {p : ℕ} {X E E' E'' : Subgroup G} (h₁ : IsTwoConnectedIn p X E E')
    (h₂ : IsTwoConnectedIn p X E' E'') : IsTwoConnectedIn p X E E'' :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem IsTwoConnectedIn.mono' {p : ℕ} {X Y E E' : Subgroup G} (hXY : X ≤ Y)
    (h : IsTwoConnectedIn p X E E') : IsTwoConnectedIn p Y E E' := by
  have hs : IsConnectingStep p X ≤ IsConnectingStep p Y := fun A B hAB =>
    ⟨⟨hAB.1.1.trans hXY, hAB.1.2⟩, ⟨hAB.2.1.1.trans hXY, hAB.2.1.2⟩, hAB.2.2⟩
  exact ⟨⟨h.1.1.trans hXY, h.1.2⟩, ⟨h.2.1.1.trans hXY, h.2.1.2⟩,
    Relation.ReflTransGen.mono hs _ _ h.2.2⟩

theorem isTwoConnectedIn_of_le {p : ℕ} {X A E : Subgroup G} (hA : IsNoncyclicElemAbelianIn p X A)
    (hE : IsNoncyclicElemAbelianIn p X E) (hAE : A ≤ E) : IsTwoConnectedIn p X A E :=
  ⟨hA, hE, Relation.ReflTransGen.single ⟨hA, hE, fun _ ha => Subgroup.mem_centralizer_iff.2
    fun _ he => StandardType.a8nr_comm_of_mem hE.2.1 he (hAE ha)⟩⟩

end CFSG.LocalAnalysis.GLTheoremB

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma136.l136_gLBConj_le {M K : Subgroup G} (hKM : K ≤ M) {g : G} (hg : g ∈ M) :
    GLBConj g K ≤ M := by
  have h := gLBConj_mono g hKM
  rwa [gLBConj_eq_of_mem_normalizer (Subgroup.le_normalizer hg)] at h

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims135

namespace CFSG.HardMathSupport.Timmesfeld.Balance
open CFSG
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem gLBConj_eq_of_mem {e : G} {H : Subgroup G} (he : e ∈ H) : GLBConj e H = H := by
  ext y
  rw [mem_gLBConj]
  constructor
  · intro h
    have := H.mul_mem (H.mul_mem (H.inv_mem he) h) he
    simpa [mul_assoc] using this
  · intro h
    exact H.mul_mem (H.mul_mem he h) (H.inv_mem he)

end CFSG.HardMathSupport.Timmesfeld.Balance

namespace CFSG.LocalAnalysis.GLTheoremA.I155X
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem glbConj_eq_self_of_mem {X : Subgroup G} {a : G} (ha : a ∈ X) :
    GLBConj a X = X := by
  ext y
  rw [mem_gLBConj]
  constructor
  · intro h
    have := X.mul_mem (X.mul_mem (X.inv_mem ha) h) ha
    simpa [mul_assoc] using this
  · intro h
    exact X.mul_mem (X.mul_mem ha h) (X.inv_mem ha)

end CFSG.LocalAnalysis.GLTheoremA.I155X

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

public theorem rank_ge_of_card {p : ℕ} [Fact p.Prime] {E : Subgroup G} (hE : IsElemAbelian p E)
    {k : ℕ} (hk : p ^ k ≤ Nat.card E) : k ≤ CFSG.Open.pRank p E := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Nat.card E = p ^ r :=
    exists_card_eq_pow (fun x => ⟨1, Subtype.ext (by simpa using hE.2 x x.2)⟩)
  rw [hr] at hk
  have hkr : k ≤ r := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hk
  exact hkr.trans (CFSG.SectionRank.le_pRank (Fact.out : p.Prime).one_lt le_rfl hE hr)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem kstar_eq_of_le_normalizer {A0 K : Subgroup G} (hN : A0 ≤ Subgroup.normalizer (K : Set G)) :
    (⨆ x ∈ A0, GLBConj x K) = K :=
  le_antisymm (iSup₂_le fun _ hx => (gLBConj_eq_of_mem_normalizer (hN hx)).le)
    (le_iSup₂_of_le (1 : G) A0.one_mem (gLBConj_one K).ge)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2311

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1112b.glbConj_one (K : Subgroup G) : GLBConj 1 K = K := by
  ext y
  rw [mem_gLBConj]
  simp

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts4

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input183
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem normalizer_of_gLBConj_eq {Y : Type} [Group Y] {X : Subgroup Y} {g : Y}
    (h : GLBConj g X = X) : g ∈ Subgroup.normalizer (X : Set Y) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hx := @mem_gLBConj Y _ g x X
  rw [h] at hx
  exact hx

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Input183

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG
open CFSG.Open
open scoped MatrixGroups

public theorem twoLocalRank_le_of_elemAbelian_bound {G : Type} [Group G] [Finite G] {p k : ℕ}
    (hp : p.Prime)
    (h : ∀ R E : Subgroup G, R ≠ ⊥ → IsPGroup 2 R →
      E ≤ Subgroup.normalizer (R : Set G) → IsElemAbelian p E → Nat.card E ≤ p ^ k) :
    GLATwoLocalRank p G ≤ k := by
  show sSup {k' | ∃ H : Subgroup G, IsTwoLocal H ∧ CFSG.Open.pRank p H = k'} ≤ k
  refine csSup_le' ?_
  rintro k' ⟨H, hH, rfl⟩
  obtain ⟨R, hR, hR2, rfl⟩ := hH
  exact CFSG.SectionRank.pRank_le hp.one_lt fun E hE hEel => h R E hR hR2 hE hEel

end CFSG.LocalAnalysis.GLTheoremA
