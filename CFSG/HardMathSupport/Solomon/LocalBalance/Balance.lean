module

public import CFSG.HardMathSupport.Solomon.LocalBalance.BarAut
public import CFSG.HardMathSupport.Solomon.Coordinator.Defs

public section

namespace CFSG.HardMathSupport.Solomon.LocalBalance

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator

abbrev barOf {G : Type*} [Group G] (p : ℕ) (L : Subgroup G) : Type _ :=
  ↥L ⧸ GLAPPrimeCore p ↥L

@[expose] def innerAut (K : Type*) [Group K] : Subgroup (MulAut K) :=
  (MulAut.conj : K →* MulAut K).range

@[expose] def localDeltaIn (p : ℕ) {M : Type*} [Group M] (H D : Subgroup M) : Subgroup M :=
  ⨅ (d : M) (_ : d ∈ D) (_ : d ≠ 1), GLAPPrimeCoreOf p (H ⊓ Subgroup.centralizer ({d} : Set M))

@[expose] def IsLocallyBalanced (p k : ℕ) {K : Type*} [Group K] (A : Subgroup (MulAut K)) : Prop :=
  ∀ D : Subgroup (MulAut K), IsEkIn p k A D → ∀ H : Subgroup (MulAut K), innerAut K ≤ H →
    D ≤ Subgroup.normalizer (H : Set (MulAut K)) → localDeltaIn p H D = ⊥

@[expose] def IsWeaklyLocallyBalanced (p k : ℕ) {K : Type*} [Group K]
    (A : Subgroup (MulAut K)) : Prop :=
  ∀ D : Subgroup (MulAut K), IsEkIn p k A D → ∀ H : Subgroup (MulAut K), innerAut K ≤ H →
    A ≤ Subgroup.normalizer (H : Set (MulAut K)) → ⁅localDeltaIn p H D, A⁆ = ⊥

variable {G : Type*} [Group G]

@[expose] noncomputable def autBar (p : ℕ) (B L : Subgroup G) : Subgroup (MulAut (barOf p L)) :=
  ((B ⊓ Subgroup.normalizer (L : Set G)).subgroupOf (Subgroup.normalizer (L : Set G))).map
    (barAut p L)

@[expose] def IsCompLocallyBalanced (p k : ℕ) (B L : Subgroup G) : Prop :=
  IsLocallyBalanced p k (autBar p B L)

@[expose] def IsCompWeaklyLocallyBalanced (p k : ℕ) (B L : Subgroup G) : Prop :=
  IsWeaklyLocallyBalanced p k (autBar p B L)

end CFSG.HardMathSupport.Solomon.LocalBalance

end

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance
open CFSG.HardMathSupport.Solomon.LocalBalance

public theorem innerAut_eq_top_of_forall {K : Type*} [Group K]
    (h : ∀ α : MulAut K, ∃ g : K, α = MulAut.conj g) : innerAut K = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  obtain ⟨g, hg⟩ := h σ
  exact ⟨g, hg.symm⟩

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance (barAut autBar barOf innerAut IsLocallyBalanced IsWeaklyLocallyBalanced)
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.barAut_eq_conj_mk {p : ℕ} {L : Subgroup G} {l : G} (hl : l ∈ L)
    (hlN : l ∈ Subgroup.normalizer (L : Set G)) :
    barAut p L ⟨l, hlN⟩ = MulAut.conj (QuotientGroup.mk (⟨l, hl⟩ : ↥L) : barOf p L) := by
  ext w
  induction w using QuotientGroup.induction_on with
  | H x =>
    rw [CFSG.HardMathSupport.Solomon.LocalBalance.barAut_mk]
    show (QuotientGroup.mk (L.normalizerMonoidHom ⟨l, hlN⟩ x) : barOf p L) = _
    rw [MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    rfl

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.HardMathSupport.Solomon.LocalBalance (innerAut)

public theorem map_innerAut_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (innerAut A).map (MulAut.congr e).toMonoidHom = innerAut B := by
  ext τ
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨e y, ?_⟩
    ext m
    simp [MulAut.congr_apply, map_mul, map_inv]
  · rintro ⟨m, rfl⟩
    refine ⟨MulAut.conj (e.symm m), ⟨e.symm m, rfl⟩, ?_⟩
    ext x
    simp [MulAut.congr_apply, map_mul, map_inv]

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma511Ns
open CFSG.Open
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma511L34Ns.barAut_eq_conj' {L : Subgroup G} {z : G} (hn : z ∈ Subgroup.normalizer (L : Set G))
    (hz : z ∈ L) :
    barAut 3 L ⟨z, hn⟩ = MulAut.conj (QuotientGroup.mk (⟨z, hz⟩ : ↥L) : barOf 3 L) := by
  ext w
  induction w using QuotientGroup.induction_on with
  | H x =>
    rw [barAut_mk]
    show (QuotientGroup.mk (L.normalizerMonoidHom ⟨z, hn⟩ x) : barOf 3 L) = _
    rw [MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    rfl

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma511Ns

namespace CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement
open CFSG.HardMathSupport.Solomon.LocalBalance

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.ys03_innerAut_normal (K : Type) [Group K] : (innerAut K).Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := hn
  refine ⟨g k, ?_⟩
  ext x
  simp [MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem autBar_le_autBar {p : ℕ} {F₁ F₂ L : Subgroup G} (h : F₁ ≤ F₂) :
    autBar p F₁ L ≤ autBar p F₂ L := by
  unfold autBar
  apply Subgroup.map_mono
  intro g hg
  exact Subgroup.mem_subgroupOf.2
    (Subgroup.mem_inf.2 ⟨h (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hg)).1, g.2⟩)

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123
open CFSG.HardMathSupport.Solomon.LocalBalance (barAut autBar barOf innerAut IsLocallyBalanced IsWeaklyLocallyBalanced)
open scoped MatrixGroups

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs27.innerAut_normal_local (Y : Type*) [Group Y] : (innerAut Y).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨y, rfl⟩ := hn
  refine ⟨g y, ?_⟩
  ext z
  simp [MulAut.conj_apply]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma123

namespace CFSG.HardMathSupport.Timmesfeld.LocalTwo
open CFSG.HardMathSupport.Solomon.LocalBalance
set_option linter.unusedSectionVars false

public theorem orderOf_eq_of_pow_eq_one_of_not_mem {K : Type*} [Group K] {p : ℕ} (hp : p.Prime)
    {x : MulAut K} (hxp : x ^ p = 1) (hxo : x ∉ innerAut K) : orderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact orderOf_eq_prime hxp fun h => hxo (by rw [h]; exact one_mem _)

end CFSG.HardMathSupport.Timmesfeld.LocalTwo

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L83
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance (barAut)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.K148F.k148f_barAut_pow_three {K : Subgroup G} {d : G} (hdK : d ∈ Subgroup.normalizer (K : Set G))
    (hd3 : d ^ 3 = 1) : (barAut 3 K ⟨d, hdK⟩) ^ 3 = 1 := by
  rw [← map_pow]
  have h : (⟨d, hdK⟩ : ↥(Subgroup.normalizer (K : Set G))) ^ 3 = 1 := Subtype.ext (by simpa using hd3)
  rw [h, map_one]

end CFSG.LocalAnalysis.GLTheoremA.S8.L83

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims136
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance (barAut autBar barOf innerAut localDeltaIn)
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barAut_eq_conj {L : Subgroup G} {l : G} (hl : l ∈ L)
    (hlN : l ∈ Subgroup.normalizer (L : Set G)) :
    barAut 3 L ⟨l, hlN⟩ = MulAut.conj (QuotientGroup.mk (⟨l, hl⟩ : ↥L) : barOf 3 L) := by
  ext w
  induction w using QuotientGroup.induction_on with
  | H x =>
    rw [CFSG.HardMathSupport.Solomon.LocalBalance.barAut_mk]
    show (QuotientGroup.mk (L.normalizerMonoidHom ⟨l, hlN⟩ x) : barOf 3 L) = _
    rw [MulAut.conj_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    rfl

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims136
