module

public import Mathlib.GroupTheory.PGroup
public import CFSG.GroupTheory.PCore.Construction
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.HallSubgroups.Core
import Mathlib.Data.Rat.Floor

public section

namespace CFSG

open scoped Pointwise

variable (p : ℕ) (G : Type*) [Group G]

@[expose]
def oddCore : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Odd (Nat.card N)}

instance oddCore_normal : (oddCore G).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

end CFSG

end

namespace CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoTen.Hyp

public theorem _root_.CFSG.ComponentClassification.BMCase.gmat_oddCore_eq_pPrimeCore_two (X : Type*) [Group X] :
    CFSG.oddCore X = CFSG.pPrimeCore 2 X := by
  unfold CFSG.oddCore CFSG.pPrimeCore
  congr 1
  ext N
  simp [Nat.coprime_two_left]

end CFSG.ProperTwoGeneratedCore.Lemma37.TwoANine.JankoTen.Hyp

namespace CFSG.EvenSporadicStandard.RuStd.S2.Close

public theorem _root_.CFSG.ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore (X : Type*) [Group X] [Finite X] : Odd (Nat.card (CFSG.oddCore X)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : CFSG.oddCore X ≤ CFSG.pPrimeCore 2 X :=
    sSup_le fun N hN => le_sSup ⟨hN.1, Nat.coprime_two_left.mpr hN.2⟩
  have hdvd : Nat.card (CFSG.oddCore X) ∣ Nat.card (CFSG.pPrimeCore 2 X) :=
    Subgroup.card_dvd_of_le hle
  exact Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_right hdvd (CFSG.pPrimeCore_coprime_card (p := 2) (G := X)))

end CFSG.EvenSporadicStandard.RuStd.S2.Close

namespace CFSG.OddStandard.SmallF3.Omega

public theorem _root_.CFSG.GH74.GLS.SP.Local.zstar_odd_card_oddCore {H : Type*} [Group H] [Finite H] :
    Odd (Nat.card (CFSG.oddCore H)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : CFSG.oddCore H ≤ CFSG.pPrimeCore 2 H :=
    sSup_le fun N hN => le_sSup ⟨hN.1, Nat.coprime_two_left.mpr hN.2⟩
  exact Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_right (Subgroup.card_dvd_of_le hle)
      (CFSG.pPrimeCore_coprime_card (p := 2) (G := H)))

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Adapters

public theorem _root_.CFSG.OddStandard.AltStdSec.orderOf_odd_of_mem_oddCore {G : Type*} [Group G] [Finite G] {m : G}
    (hm : m ∈ oddCore G) : Odd (orderOf m) := by
  have hle : oddCore G ≤ CFSG.pPrimeCore 2 G :=
    sSup_le fun N hN => le_sSup ⟨hN.1, Nat.coprime_two_left.mpr hN.2⟩
  have hdvd : orderOf m ∣ Nat.card (CFSG.pPrimeCore 2 G) := by
    have := orderOf_dvd_natCard (⟨m, hle hm⟩ : CFSG.pPrimeCore 2 G)
    rwa [Subgroup.orderOf_mk] at this
  exact Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_right hdvd (CFSG.pPrimeCore_coprime_card (p := 2) (G := G)))

end CFSG.Adapters

namespace CFSG.LargeExtraspecial.OrthoF2

public theorem _root_.CFSG.Quasithin.G11.g12_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

end CFSG.LargeExtraspecial.OrthoF2

namespace CFSG.Quasithin.H13.Ch9.KGFF

public theorem _root_.CFSG.ClassicalInvolution.Q3.oddCore_characteristic_of_finite (X : Type*) [Group X] [Finite X] :
    (CFSG.oddCore X).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ
  refine sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  refine le_sSup ⟨hN.1.map φ.toMonoidHom φ.surjective, ?_⟩
  rw [Subgroup.card_map_of_injective φ.injective]
  exact hN.2

end CFSG.Quasithin.H13.Ch9.KGFF

namespace CFSG.LieType.Ree.LargeReeInvolution
variable {G : Type*} [Group G]

public theorem oddCore_eq_bot_of_forall (h : ∀ M : Subgroup G, M.Normal → Odd (Nat.card M) → M = ⊥) :
    CFSG.oddCore G = ⊥ :=
  sSup_eq_bot.2 fun M hM => h M hM.1 hM.2

end CFSG.LieType.Ree.LargeReeInvolution

namespace CFSG.QuasithinUnique.Setup.Family
variable {n : ℕ}

public theorem pow_three_domain (a : Fin n → Multiplicative (ZMod 3)) : a ^ 3 = 1 := by
  have h3 : ∀ x : ZMod 3, 3 • x = 0 := by decide
  funext j
  show (a j) ^ 3 = 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_pow, toAdd_one]
  exact h3 _

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem _root_.CFSG.Quasithin.H13.NQBlock.multiplicative_mul_self (w : Multiplicative V) : w * w = 1 := by
  have h : Multiplicative.toAdd w + Multiplicative.toAdd w = 0 := by
    rw [← two_smul (ZMod 2)]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  have h' := congrArg Multiplicative.ofAdd h
  simpa [ofAdd_add] using h'

end CFSG.Quasithin.Background.Harris.IrreducibleModulesAndBounds

namespace CFSG

public theorem _root_.CFSG.nt1_neg_one_ne_one {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) : (-1 : ZMod r) ≠ 1 :=
  haveI : Fact (2 < r) := ⟨lt_of_le_of_ne (Fact.out : r.Prime).two_le (Ne.symm hr2)⟩
  ZMod.neg_one_ne_one

end CFSG

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck156

public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.lit_oddCore_characteristic (G : Type*) [Group G] :
    (CFSG.oddCore G).Characteristic := by
  refine Subgroup.characteristic_iff_le_comap.2 fun φ => sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  refine le_sSup ⟨hN.1.map _ φ.surjective, ?_⟩
  rw [Subgroup.card_map_of_injective φ.injective]
  exact hN.2

end CFSG.RankThree.PartTwo.Sec15.Liebeck156

namespace CFSG.Wreathed.ReducedInvolution

public theorem _root_.CFSG.ComponentClassification.StandardRecognition.map_oddCore_le_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (CFSG.oddCore G).map e.toMonoidHom ≤ CFSG.oddCore G' := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  apply le_sSup
  refine ⟨hN.1.map e.toMonoidHom e.surjective, ?_⟩
  rw [Subgroup.card_map_of_injective e.injective]
  exact hN.2

end CFSG.Wreathed.ReducedInvolution

namespace CFSG.Quasithin.SBc15

end CFSG.Quasithin.SBc15

namespace CFSG.ClassicalInvolution.Q3.TL4.AECov
variable {A : Type*} [CommGroup A]

public theorem _root_.CFSG.CGT.Stroth77.pow_val_add_of_sq {x : A} (hx : x * x = 1) (a b : ZMod 2) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  fin_cases a <;> fin_cases b
  · show x ^ 0 = x ^ 0 * x ^ 0
    rw [pow_zero, one_mul]
  · show x ^ 1 = x ^ 0 * x ^ 1
    rw [pow_zero, one_mul]
  · show x ^ 1 = x ^ 1 * x ^ 0
    rw [pow_zero, mul_one]
  · show x ^ 0 = x ^ 1 * x ^ 1
    rw [pow_zero, pow_one, hx]

end CFSG.ClassicalInvolution.Q3.TL4.AECov

namespace CFSG

public theorem w6_add_self (v : Fin 6 → ZMod 2) : v + v = 0 := by
  funext k
  exact CharTwo.add_self_eq_zero (v k)

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

end CFSG.LocalAnalysis.GLTheoremA.T173A

namespace CFSG.QuasithinUnique.Setup.Family
open Matrix

public theorem center_cube {K : Type} [Field K] {x : SpecialLinearGroup (Fin 3) K}
    (hx : x ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K)) : x ^ 3 = 1 := by
  obtain ⟨r, hr, hrx⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hx
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hr3 : r ^ 3 = 1 := by simpa using hr
  have h3 : (x : Matrix (Fin 3) (Fin 3) K) ^ 3 = 1 := by
    rw [← hrx, ← map_pow, hr3, map_one]
  have := congrFun (congrFun h3 i) j
  rwa [← Matrix.SpecialLinearGroup.coe_pow] at this

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.Quasithin.G112A2
open Module

end CFSG.Quasithin.G112A2

namespace CFSG.Quasithin.F53.Stellmacher.S35.Fin.QuadK

public theorem zmod2_swap : ∀ x y : ZMod 2, x + -y = y + -x := by decide

end CFSG.Quasithin.F53.Stellmacher.S35.Fin.QuadK

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.ff_odd_card_oddCore (Q : Type) [Group Q] [Finite Q] : Odd (Nat.card (CFSG.oddCore Q)) := by
  have hle : CFSG.oddCore Q ≤ CFSG.pPrimeCore 2 Q :=
    sSup_le fun N hN => le_sSup ⟨hN.1, Nat.coprime_two_left.mpr hN.2⟩
  have hdvd : Nat.card (CFSG.oddCore Q) ∣ Nat.card (CFSG.pPrimeCore 2 Q) :=
    Subgroup.card_dvd_of_le hle
  have hcop : Nat.Coprime 2 (Nat.card (CFSG.oddCore Q)) :=
    Nat.Coprime.coprime_dvd_right hdvd CFSG.pPrimeCore_coprime_card
  exact Nat.coprime_two_left.mp hcop

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.Quasithin.MulAutTwo
open Module
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.card_eq_pow_finrank_fag [Finite V] [Module (ZMod 2) (Additive V)] :
    Nat.card V = 2 ^ finrank (ZMod 2) (Additive V) := by
  have : Module.Finite (ZMod 2) (Additive V) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive V)
  rw [Nat.card_zmod] at h
  exact h

end CFSG.Quasithin.MulAutTwo

namespace CFSG.LargeExtraspecial.S4
open Matrix
variable {m : ℕ} {K : Type} [Field K]

public theorem _root_.CFSG.gl_inv_mulVec_self (A : GL (Fin m) K) (x : Fin m → K) :
    ((A⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ ((A : Matrix (Fin m) (Fin m) K) *ᵥ x) =
      x := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

end CFSG.LargeExtraspecial.S4

namespace CFSG.Quasithin.HSType

public theorem zmod2_eq_one_or : ∀ a b : Multiplicative (ZMod 2), b ≠ 1 → a = 1 ∨ a = b := by decide

end CFSG.Quasithin.HSType

namespace CFSG.ClassicalInvolution

public theorem pPrimeCore_two_eq_oddCore (G : Type*) [Group G] : CFSG.pPrimeCore 2 G = CFSG.oddCore G := by
  unfold CFSG.pPrimeCore CFSG.oddCore
  congr 1
  ext N
  exact and_congr_right fun _ => Nat.coprime_two_left

end CFSG.ClassicalInvolution

namespace CFSG.EvenSporadicStandard.RuStd.S2.Glue

public theorem _root_.CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog.le_oddCore_of_normal {X : Type*} [Group X] {N : Subgroup X} (hN : N.Normal)
    (hodd : Odd (Nat.card N)) : N ≤ CFSG.oddCore X :=
  le_sSup ⟨hN, hodd⟩

end CFSG.EvenSporadicStandard.RuStd.S2.Glue

namespace CFSG.AGLEmbeddingD2.McLaughlin.FiveThreeAlt

end CFSG.AGLEmbeddingD2.McLaughlin.FiveThreeAlt

namespace CFSG.EvenSporadicStandard.Induction

public theorem _root_.CFSG.Wreathed.OddEigenCyclicActor.oddCore_map_equiv_le {A B : Type*} [Group A] [Group B] [Finite A] (e : A ≃* B) :
    (CFSG.oddCore A).map e.toMonoidHom ≤ CFSG.oddCore B := by
  have hN : ((CFSG.oddCore A).map e.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance _ e.surjective
  have hodd : Odd (Nat.card ((CFSG.oddCore A).map e.toMonoidHom)) := by
    rw [Subgroup.card_map_of_injective e.injective]
    exact ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore A
  exact le_sSup ⟨hN, hodd⟩

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.LyonsUnitaryFour

public theorem _root_.CFSG.ABGTheoremB.Setting.oddCore_map_mulEquiv_aux {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (e : X ≃* Y) : (CFSG.oddCore X).map e.toMonoidHom = CFSG.oddCore Y := by
  apply le_antisymm
  · exact le_sSup ⟨(CFSG.oddCore_normal X).map _ e.surjective,
      by rw [Subgroup.card_map_of_injective e.injective]; exact ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X⟩
  · have hle : (CFSG.oddCore Y).map e.symm.toMonoidHom ≤ CFSG.oddCore X :=
      le_sSup ⟨(CFSG.oddCore_normal Y).map _ e.symm.surjective,
        by rw [Subgroup.card_map_of_injective e.symm.injective]; exact ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore Y⟩
    intro y hy
    exact ⟨e.symm y, hle ⟨y, hy, rfl⟩, by simp⟩

end CFSG.LyonsUnitaryFour

namespace CFSG.ABGTheoremB.Setting

public theorem _root_.CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog.eq_one_of_mem_oddCore_of_two_pow {H : Type*} [Group H] [Finite H] {o : H}
    (ho : o ∈ CFSG.oddCore H) {t : ℕ} (hot : o ^ 2 ^ t = 1) : o = 1 := by
  have hcop : Nat.Coprime (orderOf o) (2 ^ t) :=
    Nat.Coprime.pow_right t (Nat.coprime_two_right.mpr (OddStandard.AltStdSec.orderOf_odd_of_mem_oddCore ho))
  exact orderOf_eq_one_iff.mp (hcop.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hot))

end CFSG.ABGTheoremB.Setting

namespace CFSG.Quasithin.ShultG53

end CFSG.Quasithin.ShultG53

namespace CFSG.Wreathed.ReducedInvolution

public theorem _root_.CFSG.ComponentClassification.AschbacherTheorem3.map_oddCore_equiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (CFSG.oddCore G).map e.toMonoidHom = CFSG.oddCore G' := by
  refine le_antisymm (ComponentClassification.StandardRecognition.map_oddCore_le_of_mulEquiv e) fun x hx => ?_
  rw [Subgroup.mem_map_equiv]
  exact ComponentClassification.StandardRecognition.map_oddCore_le_of_mulEquiv e.symm (Subgroup.mem_map_of_mem e.symm.toMonoidHom hx)

end CFSG.Wreathed.ReducedInvolution

namespace CFSG.StandardType.RankOneXfer

public lemma ggCard_eq_two_pow (F : Type*) [Field F] [Finite F] [CharP F 2] :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card F = 2 ^ n := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  exact ⟨(n : ℕ), n.2, by rw [Nat.card_eq_fintype_card, hq]⟩

end CFSG.StandardType.RankOneXfer

namespace CFSG.QuasiDihedralFusion

public theorem _root_.CFSG.OddStandard.SmallF3.oddCore_eq_bot_of_mulEquiv_local {A : Type*} {B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : CFSG.oddCore A = ⊥) : CFSG.oddCore B = ⊥ := by
  rw [ComponentClassification.BMCase.gmat_oddCore_eq_pPrimeCore_two] at h ⊢
  rw [← CFSG.pPrimeCore_map_iso 2 e, h, Subgroup.map_bot]

end CFSG.QuasiDihedralFusion

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG
open scoped IsMulCommutative
open CFSG
variable {G : Type} [Group G]

public theorem frattini_ne_bot_of_sq [Finite G] {D : Subgroup G} (hD : IsPGroup 2 D) {y : G} (hy : y ∈ D)
    (hy2 : y * y ≠ 1) : frattini D ≠ ⊥ := by
  intro hbot
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (IsPGroup 2 D) := ⟨hD⟩
  have hel : IsElementaryAbelian 2 D := (frattini_eq_bot_iff_isElementaryAbelian (p := 2)).mp hbot
  exact hy2 (by
    rw [← sq]
    exact elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := D) y hy)

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.OddStandard.SmallF3.Omega.LayerS6

public theorem _root_.CFSG.QuasithinUnique.oddCore_eq_bot_of_isSimpleGroup_of_even {X : Type*} [Group X] [Finite X] [IsSimpleGroup X]
    (hX : Even (Nat.card X)) : CFSG.oddCore X = ⊥ := by
  rcases (CFSG.oddCore_normal (G := X)).eq_bot_or_eq_top with h | h
  · exact h
  · have hodd := ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X
    rw [h, Subgroup.card_top] at hodd
    exact absurd hX (Nat.not_even_iff_odd.2 hodd)

end CFSG.OddStandard.SmallF3.Omega.LayerS6

namespace CFSG.EvenSporadicStandard.M12Std.Rbc
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.Zassenhaus.asm_oddCore_eq_bot (hs : IsSimpleGroup G) {t : G} (ht : orderOf t = 2) :
    CFSG.oddCore G = ⊥ := by
  have : (CFSG.oddCore G).Normal := inferInstance
  rcases hs.eq_bot_or_eq_top_of_normal (CFSG.oddCore G) with h | h
  · exact h
  · exfalso
    have hodd := ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore G
    rw [h, Subgroup.card_top] at hodd
    have h2 : 2 ∣ Nat.card G := ht ▸ orderOf_dvd_natCard t
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

end CFSG.EvenSporadicStandard.M12Std.Rbc

namespace CFSG.OddStandard.SmallF3.Omega

public theorem comap_oddCore_eq {P P' : Type*} [Group P] [Group P'] [Finite P] [Finite P']
    (φ : P →* P') (hφ : Function.Surjective φ) (hker : Odd (Nat.card φ.ker)) :
    (oddCore P').comap φ = oddCore P := by
  apply le_antisymm
  · have hn : ((oddCore P').comap φ).Normal := (oddCore_normal (G := P')).comap φ
    let g := φ.domRestrict ((oddCore P').comap φ)
    have hcard := Subgroup.card_ker_mul_card_range g
    have hrange : Nat.card g.range ∣ Nat.card (oddCore P') := by
      apply Subgroup.card_dvd_of_le
      rintro _ ⟨v, rfl⟩
      exact v.2
    have hkerdvd : Nat.card g.ker ∣ Nat.card φ.ker := by
      have hsub : g.ker.map ((oddCore P').comap φ).subtype ≤ φ.ker := by
        rintro _ ⟨v, hv, rfl⟩
        exact MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hv)
      rw [← Subgroup.card_map_of_injective (K := g.ker)
        ((oddCore P').comap φ).subtype_injective]
      exact Subgroup.card_dvd_of_le hsub
    have hodd : Odd (Nat.card ((oddCore P').comap φ)) := by
      rw [← hcard]
      exact (hker.of_dvd_nat hkerdvd).mul
        ((ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore P').of_dvd_nat hrange)
    exact le_sSup ⟨hn, hodd⟩
  · rw [← Subgroup.map_le_iff_le_comap]
    have hn : ((oddCore P).map φ).Normal := (oddCore_normal (G := P)).map φ hφ
    have hodd : Odd (Nat.card ((oddCore P).map φ)) :=
      (ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore P).of_dvd_nat (Subgroup.card_map_dvd _ φ)
    exact le_sSup ⟨hn, hodd⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.EvenSporadicStandard.HSStd
open Subgroup
variable {K : Type*} [Group K]

public theorem eq_one_of_sq_mem_oddCore [Finite K] {g : K} (hg : g ∈ CFSG.oddCore K) (h : g * g = 1) :
    g = 1 := by
  have h1 : orderOf g ∣ Nat.card (CFSG.oddCore K) :=
    Subgroup.orderOf_dvd_natCard (CFSG.oddCore K) hg
  have hodd : Odd (orderOf g) := Odd.of_dvd_nat GH74.GLS.SP.Local.zstar_odd_card_oddCore h1
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
  have : orderOf g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · exact h
    · rw [h] at hodd
      exact absurd hodd (by decide)
  exact orderOf_eq_one_iff.1 this

end CFSG.EvenSporadicStandard.HSStd

namespace CFSG.LocalAnalysis.WeakClosure81
open scoped MatrixGroups
variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

public theorem multiplicative_sq_eq_one (v : Multiplicative W) : v ^ 2 = 1 := by
  rw [← ofAdd_toAdd v, ← ofAdd_nsmul]
  have : (2 : ℕ) • Multiplicative.toAdd v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  rw [this]
  rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.JonesParshall.Curtis
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

public theorem add_self_zmod2 (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

end CFSG.Quasithin.JonesParshall.Curtis

namespace CFSG.Adapters

public theorem not_mem_oddCore_of_orderOf_eq_two {G : Type*} [Group G] [Finite G] {t : G}
    (ht : orderOf t = 2) : t ∉ oddCore G := fun h => by
  have := OddStandard.AltStdSec.orderOf_odd_of_mem_oddCore h
  rw [ht] at this
  exact (Nat.not_odd_iff_even.mpr even_two) this

end CFSG.Adapters

namespace CFSG.RankThree.PartTwo.Sec4.Census

public theorem pow_val_add_of_mul_self {M : Type*} [Monoid M] {g : M} (hg : g * g = 1)
    (a b : ZMod 2) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (by rw [sq]; exact hg), pow_add]

end CFSG.RankThree.PartTwo.Sec4.Census

namespace CFSG.Quasithin.H13.L14323

public theorem card_submodule {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (S : Submodule (ZMod 2) W) : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
  have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S), Nat.card_zmod]

end CFSG.Quasithin.H13.L14323

namespace CFSG.QuasithinUnique.Lin2
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

public theorem sl2_eq_one_of_fix {g : SL(2, F)}
    (h : ∀ w : Fin 2 → F, (g : Matrix (Fin 2) (Fin 2) F).mulVec w = w) : g = 1 := by
  apply Subtype.ext
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply] using this

end CFSG.QuasithinUnique.Lin2

namespace CFSG.Quasithin.G11.Harris.L2
open scoped MatrixGroups
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem finrank_eq_mul_of_card {D : Type*} [Field D] [Module D V] [Finite V]
    {d : ℕ} (hD : Nat.card D = 2 ^ d) : Module.finrank (ZMod 2) V = d * Module.finrank D V := by
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have : Module.Finite D V := Module.Finite.of_finite
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  have h2 := Module.natCard_eq_pow_finrank (K := D) (V := V)
  rw [Nat.card_zmod] at h1
  rw [hD, ← pow_mul] at h2
  rw [h1] at h2
  exact Nat.pow_right_injective le_rfl h2

end CFSG.Quasithin.G11.Harris.L2

namespace CFSG.ComponentClassification.HarrisLit.Hin
open Subgroup
open Matrix
variable {K : Type} [Field K]

public theorem mem_center_of_eq_smul {g : Matrix.SpecialLinearGroup (Fin 2) K} {r : K}
    (hg : (g : Matrix (Fin 2) (Fin 2) K) = r • 1) :
    g ∈ center (Matrix.SpecialLinearGroup (Fin 2) K) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨r, ?_, ?_⟩
  · have h := g.2
    rw [hg, det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact h
  · rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

end CFSG.ComponentClassification.HarrisLit.Hin

namespace CFSG.ComponentClassification.AschbacherTheorem3
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

public theorem odd_card_oddCore_map (A : Subgroup X) :
    Odd (Nat.card ((CFSG.oddCore A).map A.subtype)) := by
  rw [Subgroup.card_map_of_injective A.subtype_injective]
  exact ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore A

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.ComponentClassification.AS76b.Lemma22Full
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem oddCore_eq_pPrimeCore : CFSG.oddCore X = CFSG.pPrimeCore 2 X := by
  unfold CFSG.oddCore CFSG.pPrimeCore
  congr 1
  ext K
  exact and_congr_right fun _ => Nat.coprime_two_left.symm

end CFSG.ComponentClassification.AS76b.Lemma22Full

namespace CFSG.BrauerSuzuki.Helpers

public theorem normal_odd_le_oddCore {G : Type*} [Group G] (N : Subgroup G)
    (hN : N.Normal) (hodd : Odd (Nat.card N)) : N ≤ oddCore G := by
  exact (le_sSup ⟨hN, hodd⟩ : N ≤ oddCore G)

end CFSG.BrauerSuzuki.Helpers

namespace CFSG.GH74.Uniqueness.SU.SU13.TB

public theorem oddCore_eq_pPrimeCore (X : Type) [Group X] [Finite X] :
    CFSG.oddCore X = CFSG.pPrimeCore 2 X := by
  apply le_antisymm
  · refine sSup_le fun N hN => ?_
    exact le_sSup ⟨hN.1, Nat.coprime_two_left.mpr hN.2⟩
  · have hn : (CFSG.pPrimeCore 2 X).Normal := CFSG.pPrimeCore_normal
    exact le_sSup ⟨hn, Nat.coprime_two_left.mp (CFSG.pPrimeCore_coprime_card (G := X) (p := 2))⟩

end CFSG.GH74.Uniqueness.SU.SU13.TB

namespace CFSG.GH74.GLS.Stage4.Rest.T6

public theorem oddCore_map_le (Q : Type) [Group Q] [Finite Q] (α : Q ≃* Q) :
    (CFSG.oddCore Q).map α.toMonoidHom ≤ CFSG.oddCore Q := by
  have hn : ((CFSG.oddCore Q).map α.toMonoidHom).Normal :=
    (inferInstance : (CFSG.oddCore Q).Normal).map α.toMonoidHom α.surjective
  have hodd : Odd (Nat.card ↥((CFSG.oddCore Q).map α.toMonoidHom)) := by
    rw [Subgroup.card_map_of_injective α.injective]
    exact OddStandard.SmallF3.Omega.ff_odd_card_oddCore Q
  exact le_sSup ⟨hn, hodd⟩

end CFSG.GH74.GLS.Stage4.Rest.T6
