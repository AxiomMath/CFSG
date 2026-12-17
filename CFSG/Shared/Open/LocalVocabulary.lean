module

public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Frattini.Core
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open scoped commutatorElement
variable {A : Type} {G : Type} [Group A] [Group G]

public theorem pCoreOf_map_of_injective {f : A →* G} (hf : Function.Injective f) (K : Subgroup A) :
    CFSG.Open.pCoreOf 2 (K.map f) = (CFSG.Open.pCoreOf 2 K).map f := by
  let e : ↥K ≃* ↥(K.map f) := Subgroup.equivMapOfInjective K f hf
  have hcomp : (K.map f).subtype.comp e.toMonoidHom = f.comp K.subtype := by
    ext x
    rfl
  simp only [CFSG.Open.pCoreOf]
  rw [← CFSG.pCore_map_iso 2 e, Subgroup.map_map, hcomp, ← Subgroup.map_map]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.Quasithin.B6
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_iff {A : Subgroup G} :
    IsElemAbelian 2 A ↔ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ a ∈ A, a ^ 2 = 1 := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, h.2⟩
    have := h.1
    exact setLike_mul_comm ha hb
  · rintro ⟨hc, h2⟩
    exact ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, h2⟩

end CFSG.Quasithin.B6

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ASVolI.burnsideI23x_pCoreOf_isPGroup (A : Subgroup G) : IsPGroup 2 (CFSG.Open.pCoreOf 2 A) :=
  CFSG.pCore_isPGroup.map A.subtype

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.GTwo

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma isElemAbelian_map_of_injective {p : ℕ} {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian p E) (f : G →* G) (hf : Function.Injective f) :
    CFSG.Open.IsElemAbelian p (E.map f) := by
  refine ⟨isMulCommutative_map_of_injective hE.1 f hf, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Subgroup.mem_map.mp hx
  rw [← hxa, ← map_pow]
  simpa using congrArg f (hE.2 a ha)

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.HardMathSupport.Cooperstein.Proving
variable {G : Type} [Group G]

public theorem pCoreOf_two_conj_mem (X : Subgroup G) {x q : G} (hx : x ∈ X)
    (hq : q ∈ CFSG.Open.pCoreOf 2 X) : x * q * x⁻¹ ∈ CFSG.Open.pCoreOf 2 X := by
  obtain ⟨⟨q', hq'X⟩, hmem, rfl⟩ := Subgroup.mem_map.mp hq
  have hn : (CFSG.Open.pCore 2 X).Normal := by
    exact CFSG.pCore_normal
  have hc := hn.conj_mem _ hmem ⟨x, hx⟩
  exact Subgroup.mem_map.mpr ⟨_, hc, by simp⟩

end CFSG.HardMathSupport.Cooperstein.Proving

namespace CFSG.ComponentClassification.Asc76X
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isElemAbelian_of_frattini_eq_bot {T : Subgroup G} (hT : IsPGroup 2 T)
    (h : frattini T = ⊥) : IsElemAbelian 2 T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (IsPGroup 2 T) := ⟨hT⟩
  have hF := CFSG.frattini_eq_closure_commutator_union_powers (R := T) (p := 2)
  rw [h] at hF
  have hsq : ∀ y : T, y ^ 2 = 1 := fun y => by
    have : y ^ 2 ∈ (⊥ : Subgroup T) := hF ▸ subset_closure (Or.inr ⟨y, rfl⟩)
    rwa [mem_bot] at this
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => by simpa using congrArg Subtype.val (hsq ⟨x, hx⟩)⟩
  have hc : ⁅a, b⁆ ∈ (⊥ : Subgroup T) :=
    hF ▸ subset_closure (Or.inl (commutator_mem_commutator (mem_top a) (mem_top b)))
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
  exact hc

end CFSG.ComponentClassification.Asc76X

namespace CFSG.RankThree.PartTwo.Sec19.SimsTheoremC
open CFSG
variable {G : Type} [Group G]

public theorem normalizer_le_normalizer_pCoreOf (J : Subgroup G) :
    Subgroup.normalizer (J : Set G) ≤ Subgroup.normalizer (CFSG.Open.pCoreOf 2 J : Set G) := by
  have hmap : ∀ g ∈ Subgroup.normalizer (J : Set G), ∀ x ∈ CFSG.Open.pCoreOf 2 J,
      g * x * g⁻¹ ∈ CFSG.Open.pCoreOf 2 J := by
    intro g hg x hx
    obtain ⟨y, hy, rfl⟩ := hx
    let φ : J ≃* J := (MulAut.conj g).subgroupMap J |>.trans
      (MulEquiv.subgroupCongr (Subgroup.mem_normalizer_iff_map_conj_eq.mp hg))
    have hfix := (inferInstance : (pCore 2 ↥J).Characteristic).fixed φ
    have hy' : φ y ∈ pCore 2 ↥J := by
      have : y ∈ (pCore 2 ↥J).comap φ.toMonoidHom := by rw [hfix]; exact hy
      exact Subgroup.mem_comap.mp this
    exact ⟨φ y, hy', rfl⟩
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => hmap g hg x hx, fun hx => ?_⟩
  have := hmap g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  simpa [mul_assoc] using this

end CFSG.RankThree.PartTwo.Sec19.SimsTheoremC

namespace CFSG.LocalAnalysis.RankThreeUC.ConstrainedNormalCoreNontrivial
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_le {J : Subgroup G} : CFSG.Open.pCoreOf 2 J ≤ J := Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.RankThreeUC.ConstrainedNormalCoreNontrivial

namespace CFSG.StandardType.SporadicShape
open CFSG
open CFSG.Open

public lemma l937z_rd_pCoreOf_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (K : Subgroup G) :
    pCoreOf 2 (K.map e.toMonoidHom) = (pCoreOf 2 K).map e.toMonoidHom := by
  let f : G →* H := e.toMonoidHom
  let eK : ↥K ≃* ↥(K.map f) := K.equivMapOfInjective f e.injective
  have hcomp : (K.map f).subtype.comp eK.toMonoidHom = f.comp K.subtype := by
    ext k
    rfl
  calc
    pCoreOf 2 (K.map f) = (CFSG.pCore 2 ↥(K.map f)).map (K.map f).subtype := rfl
    _ = ((CFSG.pCore 2 ↥K).map eK.toMonoidHom).map (K.map f).subtype := by
          rw [CFSG.pCore_map_iso 2 eK]
    _ = (CFSG.pCore 2 ↥K).map ((K.map f).subtype.comp eK.toMonoidHom) :=
          Subgroup.map_map (CFSG.pCore 2 ↥K) (K.map f).subtype eK.toMonoidHom
    _ = (CFSG.pCore 2 ↥K).map (f.comp K.subtype) := by rw [hcomp]
    _ = ((CFSG.pCore 2 ↥K).map K.subtype).map f :=
          (Subgroup.map_map (CFSG.pCore 2 ↥K) f K.subtype).symm
    _ = (pCoreOf 2 K).map f := rfl

end CFSG.StandardType.SporadicShape

namespace CFSG.LocalAnalysis.WeakClosure81.Sp44
open CFSG.Open
open Subgroup

public theorem w183finSp44_isElemAbelian_closure_pair {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    IsElemAbelian 2 (Subgroup.closure ({a, b} : Set G)) :=
  ⟨Subgroup.isMulCommutative_closure (by
      intro x hx y hy _
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · rw [hx, hy]; exact hab
      · rw [hx, hy]; exact hab.symm
      · rw [hx, hy]),
    by
      intro x hx
      rw [mem_four_iff ha hb hab] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · simpa [pow_two] using ha
      · simpa [pow_two] using hb
      · have h4 : (a * b) * (a * b) = (a * a) * (b * b) :=
          (Commute.mul_mul_mul_comm hab a b).symm
        rw [pow_two, h4, ha, one_mul, hb]⟩

end CFSG.LocalAnalysis.WeakClosure81.Sp44

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {G : Type*} [Group G]

public theorem s6_pCoreOf_two {P : Subgroup G} {f : G} (hf : f ∈ Open.pCoreOf 2 P) :
    ∃ k : ℕ, f ^ (2 ^ k) = 1 := by
  rw [Quasithin.S153M.pCoreTwo_pCoreOf_eq] at hf
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥P)) ⟨f', hf'⟩
  refine ⟨k, ?_⟩
  have := congrArg (fun x : CFSG.pCore 2 ↥P => ((x : ↥P) : G)) hk
  simpa using this

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma isElemAbelian_top_iff {X : Subgroup G} :
    IsElemAbelian 2 (⊤ : Subgroup X) ↔ IsElemAbelian 2 X := by
  constructor
  · intro h
    refine ⟨IsMulCommutative.of_comm ?_, ?_⟩
    · intro a b
      exact congrArg Subtype.val
        (h.1.is_comm.comm (⟨a, trivial⟩ : ↥(⊤ : Subgroup X)) ⟨b, trivial⟩)
    · intro x hx
      have hx2 := h.2 ⟨x, hx⟩ trivial
      simpa using congrArg (fun z : X => (z : G)) hx2
  · intro h
    have := h.1
    refine ⟨IsMulCommutative.of_comm ?_, ?_⟩
    · intro a b
      exact Subtype.ext (mul_comm' a.1 b.1)
    · intro x _
      exact Subtype.ext (h.2 (x : G) x.2)

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.HardMathSupport.Cooperstein.Transport
open CFSG.Open
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem pCoreOf_map_mulEquiv (p : ℕ) (f : G ≃* G') (H : Subgroup G) :
    pCoreOf p (H.map f.toMonoidHom) = (pCoreOf p H).map f.toMonoidHom := by
  let e : H ≃* ↥(H.map f.toMonoidHom) := H.equivMapOfInjective f.toMonoidHom f.injective
  have hcore : (CFSG.pCore p H).map e.toMonoidHom = CFSG.pCore p ↥(H.map f.toMonoidHom) :=
    CFSG.pCore_map_iso p e
  have hh : (H.map f.toMonoidHom).subtype.comp e.toMonoidHom = f.toMonoidHom.comp H.subtype :=
    MonoidHom.ext fun x => rfl
  unfold pCoreOf
  rw [← hcore, Subgroup.map_map, Subgroup.map_map, hh]

end CFSG.HardMathSupport.Cooperstein.Transport
