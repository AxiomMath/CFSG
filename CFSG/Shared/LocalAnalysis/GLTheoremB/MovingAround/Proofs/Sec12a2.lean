module

public import CFSG.LocalAnalysis.GLTheoremB.UniqDefs
import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.Lemma119
import CFSG.Quasithin.Background.F1Models

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1245
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem twoPrimeComp_of_glaPComponent {X Js : Subgroup G} (hJs : GLAPComponent 3 X Js)
    (hcore : GLAPPrimeCoreOf 3 Js ≤ pCoreOf 2 Js) :
    IsTwoPrimeComp X Js ∧ CFSG.pCore 2 ↥Js = GLAPPrimeCore 3 ↥Js := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp3 : Nat.Prime 3 := by norm_num
  have hJX : Js ≤ X := hJs.1
  have hsn : IsSubnormal Js X := hJs.2.1
  have hcoreEq : CFSG.pCore 2 ↥Js = GLAPPrimeCore 3 ↥Js := by
    apply le_antisymm
    · have hcop : Nat.Coprime 3 (Nat.card (CFSG.pCore 2 ↥Js)) := by
        obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1
          (CFSG.pCore_isPGroup (p := 2) (G := ↥Js))
        rw [hn]
        exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp3 Nat.prime_two).2 (by norm_num))
      unfold GLAPPrimeCore CFSG.pPrimeCore
      exact le_sSup ⟨inferInstance, hcop⟩
    · intro x hx
      have hxG : (x : G) ∈ GLAPPrimeCoreOf 3 Js := Subgroup.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (hcore hxG)
      have : y = x := Subtype.ext hyx
      rwa [← this]
  let f : ↥Js →* ↥X ⧸ CFSG.pCore 2 ↥X :=
    (QuotientGroup.mk' (CFSG.pCore 2 ↥X)).comp (Subgroup.inclusion hJX)
  have hrange : f.range = (Js.subgroupOf X).map (QuotientGroup.mk' (CFSG.pCore 2 ↥X)) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Subgroup.inclusion hJX x, Subgroup.mem_subgroupOf.2 x.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨(y : G), Subgroup.mem_subgroupOf.1 hy⟩, rfl⟩
  have hker : f.ker = CFSG.pCore 2 ↥Js := by
    apply le_antisymm
    ·
      have hT2 : IsPGroup 2 ↥f.ker := by
        intro t
        have ht : Subgroup.inclusion hJX t.1 ∈ CFSG.pCore 2 ↥X := by
          rw [← QuotientGroup.eq_one_iff]
          exact t.2
        have hPX : IsPGroup 2 ↥(CFSG.pCore 2 ↥X) := CFSG.pCore_isPGroup (p := 2) (G := ↥X)
        obtain ⟨k, hk⟩ := hPX ⟨_, ht⟩
        have hk1 : (Subgroup.inclusion hJX t.1) ^ (2 ^ k) = 1 := by
          have := congrArg Subtype.val hk
          simpa using this
        have hk2 : t.1 ^ (2 ^ k) = 1 := by
          apply Subgroup.inclusion_injective hJX
          rw [map_pow, map_one]
          exact hk1
        exact ⟨k, Subtype.ext (by simpa using hk2)⟩
      exact le_sSup ⟨inferInstance, hT2⟩
    ·
      intro x hx
      have hsnN : IsSubnormal (pCoreOf 2 Js) X :=
        GLTheoremA.I142N.isSubnormal_trans' (GLTheoremA.S11.y10xB_isSubnormal_of_normal_in
          (CFSG.LieType.BorelTits.pCoreOf_le 2 Js)
          ((Subgroup.normal_subgroupOf_iff_le_normalizer
            (CFSG.LieType.BorelTits.pCoreOf_le 2 Js)).2
              (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Js))) hsn
      have hle := AGLEmbedding.SubnormalCommute.le_pCoreOf_of_isSubnormal hsnN
        (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 Js)
      have hxG : (x : G) ∈ pCoreOf 2 Js := Subgroup.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (hle hxG)
      have hyx' : y = Subgroup.inclusion hJX x := Subtype.ext hyx
      show f x = 1
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rwa [← hyx']
  have hqs : CFSG.Open.IsQuasisimple (↥Js ⧸ CFSG.pCore 2 ↥Js) := by
    have h0 := l119_isQuasisimple_barOf (p := 3) hp3 hJs
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
      (QuotientGroup.quotientMulEquivOfEq hcoreEq.symm) h0
  have hq' : CFSG.Open.IsQuasisimple
      ↥((Js.subgroupOf X).map (QuotientGroup.mk' (CFSG.pCore 2 ↥X))) := by
    let e1 : (↥Js ⧸ f.ker) ≃* ↥f.range := QuotientGroup.quotientKerEquivRange f
    let e2 : ↥f.range ≃*
        ↥((Js.subgroupOf X).map (QuotientGroup.mk' (CFSG.pCore 2 ↥X))) :=
      MulEquiv.subgroupCongr hrange
    let e3 : ↥Js ⧸ CFSG.pCore 2 ↥Js ≃* ↥Js ⧸ f.ker :=
      QuotientGroup.quotientMulEquivOfEq hker.symm
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
      ((e3.trans e1).trans e2) hqs
  have hsn' : IsSubnormal ((Js.subgroupOf X).map (QuotientGroup.mk' (CFSG.pCore 2 ↥X))) ⊤ := by
    have h1 := (glaPComponent_top hJs).2.1
    have h2 := IsSubnormal.map (QuotientGroup.mk' (CFSG.pCore 2 ↥X)) h1
    rwa [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h2
  exact ⟨⟨hJX, hsn, glaPComponent_perfect hJs, le_top, hsn', hq'⟩, hcoreEq⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1245
