module

public import CFSG.Quasithin.Background.AutOnBasics
public import CFSG.Quasithin.Background.A4Aut
public import CFSG.Quasithin.EmptyFaithful.Setting
public import CFSG.Quasithin.Background.BlueprintB2Reduced
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.H13.StatementsFSU
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Shared.Quasithin.Background.AutOnBasics

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint
open scoped IsMulCommutative commutatorElement

variable {G : Type} [Group G]

theorem conjClosure_eq_self_of_normalizes {K T : Subgroup G}
    (h : T ≤ Subgroup.normalizer (K : Set G)) : conjClosure K T = K :=
  le_antisymm (conjClosure_le fun _ ht k hk => (Subgroup.mem_normalizer_iff.1 (h ht) k).1 hk)
    (le_conjClosure K T)

section Action

variable {K V : Subgroup G} [IsMulCommutative ↥V]

theorem fixV_autOn_eq_bot_iff (hKV : K ≤ Subgroup.normalizer (V : Set G)) :
    fixV (autOn K V) = ⊥ ↔ V ⊓ Subgroup.centralizer (K : Set G) = ⊥ := by
  rw [Vol2.Ch11.SecA.fixV_autOn_eq_subgroupOf hKV]
  constructor
  · intro h
    rw [eq_bot_iff]
    rintro x ⟨hxV, hxC⟩
    have : (⟨x, hxV⟩ : ↥V) ∈ (Subgroup.centralizer (K : Set G)).subgroupOf V := hxC
    rw [h, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val this
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    have : (x : G) ∈ V ⊓ Subgroup.centralizer (K : Set G) := ⟨x.2, hx⟩
    rw [h, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    exact Subtype.ext this

omit [IsMulCommutative ↥V] in
theorem nonempty_autOn_mulEquiv_of_simple {Γ : Type*} [Group Γ] [IsSimpleGroup Γ]
    (hKV : K ≤ Subgroup.normalizer (V : Set G))
    (hO2 : pCoreOf 2 K ≤ Subgroup.centralizer (V : Set G))
    (hne : ¬ K ≤ Subgroup.centralizer (V : Set G)) (e : ↥K ⧸ CFSG.pCore 2 ↥K ≃* Γ) :
    Nonempty (↥(autOn K V) ≃* Γ) := by
  set α : ↥K →* MulAut ↥V := A4.actionOn V K hKV with hα
  have hrange : α.range = autOn K V := by
    ext a
    rw [MonoidHom.mem_range, A4.mem_autOn_iff hKV]
  set α' : ↥K →* ↥(autOn K V) := α.codRestrict (autOn K V) fun k => hrange ▸ ⟨k, rfl⟩
  have hα'surj : Function.Surjective α' := by
    rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := (A4.mem_autOn_iff hKV).mp ha
    exact ⟨k, rfl⟩
  have hker : CFSG.pCore 2 ↥K ≤ α'.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    show α k = 1
    rw [hα, A4.actionOn_eq_one_iff]
    apply hO2
    exact ⟨k, hk, rfl⟩
  set β : Γ →* ↥(autOn K V) :=
    (QuotientGroup.lift (CFSG.pCore 2 ↥K) α' hker).comp e.symm.toMonoidHom with hβ
  have hβsurj : Function.Surjective β := by
    intro a
    obtain ⟨k, rfl⟩ := hα'surj a
    exact ⟨e (k : ↥K ⧸ CFSG.pCore 2 ↥K), by simp [hβ]⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal β.ker with h | h
  · exact ⟨(MulEquiv.ofBijective β ⟨(MonoidHom.ker_eq_bot_iff β).mp h, hβsurj⟩).symm⟩
  · exfalso
    apply hne
    intro k hk
    have h1 : α' ⟨k, hk⟩ = 1 := by
      obtain ⟨g, hg⟩ := hβsurj (α' ⟨k, hk⟩)
      rw [← hg]
      exact (MonoidHom.mem_ker).mp (h ▸ Subgroup.mem_top g)
    have h2 : α ⟨k, hk⟩ = 1 := congrArg Subtype.val h1
    rw [hα, A4.actionOn_eq_one_iff] at h2
    exact h2

end Action

section Invariant

variable {K V : Subgroup G}

theorem invariant_subgroupOf_of_le_normalizer (hKV : K ≤ Subgroup.normalizer (V : Set G))
    {W : Subgroup G} (hKW : K ≤ Subgroup.normalizer (W : Set G)) :
    ∀ h ∈ autOn K V, ∀ w ∈ W.subgroupOf V, (h : MulAut ↥V) w ∈ W.subgroupOf V := by
  intro h hh w hw
  obtain ⟨⟨k, hk⟩, rfl⟩ := (A4.mem_autOn_iff hKV).mp hh
  rw [Subgroup.mem_subgroupOf, A4.actionOn_apply_coe]
  exact (Subgroup.mem_normalizer_iff.mp (hKW hk) _).mp (Subgroup.mem_subgroupOf.mp hw)

end Invariant

section Sylow

variable [Finite G]

theorem pCoreOf_le_centralizer_of_isPrimeReduced_sup {L T V : Subgroup G}
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) (hVLT : V ≤ L ⊔ T)
    (hred : IsPrimeReduced 2 (V.subgroupOf (L ⊔ T))) :
    pCoreOf 2 L ≤ Subgroup.centralizer (V : Set G) := by
  have hE : L ⊔ T ≤ Subgroup.normalizer (pCoreOf 2 L : Set G) :=
    (sup_le Subgroup.le_normalizer hTL).trans
      (LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 L)
  have hle : pCoreOf 2 L ≤ pCoreOf 2 (L ⊔ T) :=
    LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((Subgroup.map_subtype_le _).trans le_sup_left) hE (LieType.BorelTits.pCoreOf_isPGroup 2 L)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hle hx
  have hy' : y ∈ CFSG.pCore 2 ↥(L ⊔ T) := by assumption
  have hyc := pCore_le_centralizer_of_isPrimeReduced hred hy'
  rw [Subgroup.mem_centralizer_iff] at hyc ⊢
  intro v hv
  exact congrArg Subtype.val (hyc ⟨v, hVLT hv⟩ hv)

end Sylow

end CFSG.Quasithin.H13

end

namespace CFSG.Quasithin.H13.S126L1b
open CFSG.Open
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type} [Group G] {V : Subgroup G} [IsMulCommutative ↥V]

omit [IsMulCommutative ↥V] in
public theorem isElemAbelian_of_reduced {X : Subgroup G} (hVX : V ≤ X)
    (hred : IsPrimeReduced 2 (V.subgroupOf X)) : IsElemAbelian 2 V := by
  have := hred.isElementaryAbelian
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · have h := mul_comm (⟨⟨a, hVX a.2⟩, Subgroup.mem_subgroupOf.mpr a.2⟩ : ↥(V.subgroupOf X))
      ⟨⟨b, hVX b.2⟩, Subgroup.mem_subgroupOf.mpr b.2⟩
    exact congrArg (fun z : ↥(V.subgroupOf X) => ((z : ↥X) : G)) h
  · have h2 := CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := V.subgroupOf X)
      (⟨x, hVX hx⟩ : ↥X) (Subgroup.mem_subgroupOf.mpr hx)
    simpa using congrArg Subtype.val h2

end CFSG.Quasithin.H13.S126L1b

namespace CFSG.Quasithin.H13.Lem12
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem autOn_pCoreOf_le {X V : Subgroup G} (hX : X ≤ Subgroup.normalizer (V : Set G)) :
    autOn (pCoreOf 2 X) V ≤ pCoreOf 2 (autOn X V) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPX := pCoreOf_le 2 X
  refine le_pCoreOf_of_le_normalizer 2 (A4.autOn_mono hPX)
    (autOn_le_normalizer (hPX.trans hX) hX (le_normalizer_pCoreOf 2 X)) ?_
  exact ((pCoreOf_isPGroup 2 X).comap_of_injective _
    (Subgroup.normalizer (V : Set G)).subtype_injective).map (conjAct V)

end CFSG.Quasithin.H13.Lem12
