module

public import CFSG.LocalAnalysis.GLTheoremB.TwoGroupTools
public import CFSG.Assembly.Defs

public section

namespace CFSG.HardMathSupport.Solomon.LocalBalance

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB

theorem map_gLAPPrimeCore_le (p : ℕ) {H : Type*} [Group H] (σ : H ≃* H) :
    (GLAPPrimeCore p H).map σ.toMonoidHom ≤ GLAPPrimeCore p H := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  refine le_sSup ⟨hN.1.map σ.toMonoidHom σ.surjective, ?_⟩
  have h : Nat.card (N.map σ.toMonoidHom) = Nat.card N :=
    Subgroup.card_map_of_injective σ.injective
  rw [h]
  exact hN.2

theorem map_gLAPPrimeCore (p : ℕ) {H : Type*} [Group H] (σ : H ≃* H) :
    (GLAPPrimeCore p H).map σ.toMonoidHom = GLAPPrimeCore p H := by
  refine le_antisymm (map_gLAPPrimeCore_le p σ) ?_
  have h := Subgroup.map_mono (f := σ.toMonoidHom) (map_gLAPPrimeCore_le p σ.symm)
  rw [Subgroup.map_map] at h
  have hid : σ.toMonoidHom.comp σ.symm.toMonoidHom = MonoidHom.id H := by
    ext x; simp
  rwa [hid, Subgroup.map_id] at h

variable {G : Type*} [Group G]

@[expose] noncomputable def barAut (p : ℕ) (L : Subgroup G) :
    ↥(Subgroup.normalizer (L : Set G)) →* MulAut (↥L ⧸ GLAPPrimeCore p ↥L) :=
  quotAutHom (GLAPPrimeCore p ↥L) L.normalizerMonoidHom
    (fun γ => map_gLAPPrimeCore p (L.normalizerMonoidHom γ))

theorem barAut_mk (p : ℕ) (L : Subgroup G) (γ : ↥(Subgroup.normalizer (L : Set G))) (x : ↥L) :
    barAut p L γ (QuotientGroup.mk x) =
      QuotientGroup.mk (L.normalizerMonoidHom γ x) :=
  quotAutHom_mk _ _ _ γ x

end CFSG.HardMathSupport.Solomon.LocalBalance

end

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barAut_conj {L : Subgroup G} {l : G} (hl : l ∈ L)
    (hlN : l ∈ Subgroup.normalizer (L : Set G)) :
    barAut 3 L ⟨l, hlN⟩ = MulAut.conj (QuotientGroup.mk' (GLAPPrimeCore 3 ↥L) ⟨l, hl⟩) := by
  ext z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
  rw [barAut_mk]
  change QuotientGroup.mk (L.normalizerMonoidHom ⟨l, hlN⟩ y) =
    QuotientGroup.mk (⟨l, hl⟩ * y * ⟨l, hl⟩⁻¹)
  congr 1

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53Ns

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conj_mem_gLAPPrimeCoreOf_of_mem_normalizer {p : ℕ} {J : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (J : Set G)) {y : G} (hy : y ∈ GLAPPrimeCoreOf p J) :
    g * y * g⁻¹ ∈ GLAPPrimeCoreOf p J := by
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨J.normalizerMonoidHom ⟨g, hg⟩ y',
    map_gLAPPrimeCore_le p (J.normalizerMonoidHom ⟨g, hg⟩) ⟨y', hy', rfl⟩, ?_⟩
  rfl

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns.conj_mem_gLAPPrimeCoreOf' {p : ℕ} {J : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (J : Set G)) {y : G} (hy : y ∈ GLAPPrimeCoreOf p J) :
    g * y * g⁻¹ ∈ GLAPPrimeCoreOf p J := by
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨J.normalizerMonoidHom ⟨g, hg⟩ y',
    map_gLAPPrimeCore_le p (J.normalizerMonoidHom ⟨g, hg⟩) ⟨y', hy', rfl⟩, ?_⟩
  rfl

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510Ns
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma510Ns

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.HardMathSupport.Solomon.LocalBalance
open scoped commutatorElement

public theorem i91_barAut_of_mem {G : Type} [Group G] {p : ℕ} {L : Subgroup G} {l : G}
    (hl : l ∈ L) :
    barAut p L ⟨l, Subgroup.le_normalizer hl⟩ =
      MulAut.conj (QuotientGroup.mk (⟨l, hl⟩ : ↥L)) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [barAut_mk, MulAut.conj_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul]
    rfl

end CFSG.LocalAnalysis.GLTheoremA
