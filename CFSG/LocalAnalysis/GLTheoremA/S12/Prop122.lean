module

public import CFSG.LocalAnalysis.GLTheoremA.S12.Prop122C
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement

structure Concl122 (G : Type) [Group G] [Finite G] (p : ℕ) (B : Subgroup G) (x : G) (J : Subgroup G) : Prop where
  norm : B ≤ Subgroup.normalizer (J : Set G)
  qs : CFSG.Open.IsQuasisimple ↥J
  chev2 : IsChevSimple 2 (PSimple p J)
  half : S12.Half122 p B x J

namespace S12

variable {G : Type} [Group G] [Finite G] {m p : ℕ} {B : Subgroup G} {x : G} {L D K : Subgroup G} {y : G} {J : Subgroup G}

theorem prop122 (h : NbrCfg G m p B x L D K y J) (hin : Inputs122 G p) : Concl122 G p B x J :=
  ⟨nbr_norm h hin, qs_J h hin, chev2_J h hin, half_J h hin⟩

private noncomputable def fbridgeF (L : Subgroup G) :
    ↥L →* (PQuot p L ⧸ Subgroup.center (PQuot p L)) :=
  (QuotientGroup.mk' (Subgroup.center (PQuot p L))).comp (QuotientGroup.mk' (GLAPPrimeCore p ↥L))

omit [Finite G] in
private theorem fbridgeF_surjective (L : Subgroup G) : Function.Surjective (fbridgeF (p := p) L) := by
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (PQuot p L)) y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (GLAPPrimeCore p ↥L) z
  exact ⟨x, rfl⟩

omit [Finite G] in
private theorem fbridge_ker {L : Subgroup G} (hq : CFSG.Open.IsQuasisimple ↥L)
    (hO : GLAPPrimeCore p ↥L ≠ ⊤) : (fbridgeF (p := p) L).ker = Subgroup.center ↥L := by
  have hOZ : GLAPPrimeCore p ↥L ≤ Subgroup.center ↥L :=
    CFSG.LocalAnalysis.GLTheoremA.le_center_of_normal_of_isQuasisimple hq inferInstance hO
  ext n
  rw [MonoidHom.mem_ker]
  constructor
  · intro hn
    have hn2 : (QuotientGroup.mk (QuotientGroup.mk n : PQuot p L) :
        PQuot p L ⧸ Subgroup.center (PQuot p L)) = 1 := hn
    have hn' : (QuotientGroup.mk n : PQuot p L) ∈ Subgroup.center (PQuot p L) :=
      (QuotientGroup.eq_one_iff _).1 hn2
    have hmem : (QuotientGroup.mk n : ↥L ⧸ Subgroup.center ↥L) ∈
        Subgroup.center (↥L ⧸ Subgroup.center ↥L) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      have hc : (x * n)⁻¹ * (n * x) ∈ GLAPPrimeCore p ↥L := by
        have hc0 := Subgroup.mem_center_iff.1 hn' (QuotientGroup.mk x)
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hc0
        exact hc0
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      exact hOZ hc
    rw [HardMathSupport.Timmesfeld.ComponentBalance.center_quotient_eq_bot_of_quasisimple hq] at hmem
    exact (QuotientGroup.eq_one_iff n).1 (Subgroup.mem_bot.1 hmem)
  · intro hz
    have hn' : (QuotientGroup.mk n : PQuot p L) ∈ Subgroup.center (PQuot p L) := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.1 hz x]
    show (QuotientGroup.mk (QuotientGroup.mk n : PQuot p L) :
      PQuot p L ⧸ Subgroup.center (PQuot p L)) = 1
    exact (QuotientGroup.eq_one_iff _).2 hn'

private noncomputable def fbridgeE {L : Subgroup G} (hq : CFSG.Open.IsQuasisimple ↥L)
    (hO : GLAPPrimeCore p ↥L ≠ ⊤) :
    (↥L ⧸ Subgroup.center ↥L) ≃* (PQuot p L ⧸ Subgroup.center (PQuot p L)) :=
  (QuotientGroup.quotientMulEquivOfEq (fbridge_ker hq hO).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (fbridgeF (p := p) L) (fbridgeF_surjective L))

omit [Finite G] in
private theorem fbridgeE_mk {L : Subgroup G} (hq : CFSG.Open.IsQuasisimple ↥L)
    (hO : GLAPPrimeCore p ↥L ≠ ⊤) (l : ↥L) :
    fbridgeE hq hO (QuotientGroup.mk l) = QuotientGroup.mk (QuotientGroup.mk l) := rfl

theorem marking_of_fieldOn {X J : Subgroup G} {g : G} (hJ : GLAPComponent p X J) (hq : CFSG.Open.IsQuasisimple ↥J)
    (hf : FieldOn p g J) :
    GLAMarking J (fun lab _ _ I F θ => GLAPrimeField p lab I F (GLAInduces θ fun j j' => (j' : G) = g⁻¹ * j * g)) := by
  obtain ⟨-, lab, hlab, hraw⟩ := hf.2
  have hO := S10.bridge_O_ne_top hJ
  refine ⟨hq.1, lab, hlab, ?_⟩
  refine CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_ hraw
  rintro R' _ I' F' ⟨hs, hna, θ, htag, f, hfF, u, huI, hord, hind⟩
  refine ⟨hs, hna, (fbridgeE hq hO).trans θ, htag, f, hfF, u, huI, hord, ?_⟩
  intro l l' hll
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, fbridgeE_mk, fbridgeE_mk]
  exact hind (QuotientGroup.mk l) (QuotientGroup.mk l') ⟨l, l', rfl, rfl, hll⟩

end S12

end CFSG.LocalAnalysis.GLTheoremA
