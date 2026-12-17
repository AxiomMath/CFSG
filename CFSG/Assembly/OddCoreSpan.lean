module

public import CFSG.Assembly.OddCoreBalance
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Assembly.Dichotomy

variable {G X : Type*} [Group G] [Group X]

@[expose] def involutionOddCore (a : G) : Subgroup G :=
  (oddCore (Subgroup.centralizer ({a} : Set G))).map
    (Subgroup.centralizer ({a} : Set G)).subtype

@[expose] def oddCoreSpan (A : Subgroup G) : Subgroup G :=
  ⨆ (a : G) (_ : a ∈ A) (_ : a ≠ 1), involutionOddCore a

@[simp] theorem oddCoreSpan_bot : oddCoreSpan (⊥ : Subgroup G) = ⊥ := by
  apply bot_unique
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun hne => ?_
  exact False.elim (hne (Subgroup.mem_bot.mp ha))

theorem involutionOddCore_le_span (A : Subgroup G) {a : G} (ha : a ∈ A) (hne : a ≠ 1) :
    involutionOddCore a ≤ oddCoreSpan A :=
  le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le hne le_rfl))

theorem oddCoreSpan_mono {A B : Subgroup G} (hBA : B ≤ A) :
    oddCoreSpan B ≤ oddCoreSpan A := by
  refine iSup_le fun b => iSup_le fun hb => iSup_le fun hne => ?_
  exact involutionOddCore_le_span A (hBA hb) hne

theorem involutionOddCore_map (e : G ≃* X) (a : G) :
    (involutionOddCore a).map e.toMonoidHom = involutionOddCore (e a) := by
  let C := Subgroup.centralizer ({a} : Set G)
  let D := Subgroup.centralizer ({e a} : Set X)
  let f : C ≃* D := (e.subgroupMap C).trans
    (MulEquiv.subgroupCongr (map_centralizer_singleton_eq e a))
  have hf : D.subtype.comp f.toMonoidHom = e.toMonoidHom.comp C.subtype := by
    ext x
    rfl
  have hcore : (oddCore C).map f.toMonoidHom = oddCore D := by
    rw [oddCore_eq_pPrimeCore, oddCore_eq_pPrimeCore]
    exact CFSG.pPrimeCore_map_iso 2 f
  change ((oddCore C).map C.subtype).map e.toMonoidHom = (oddCore D).map D.subtype
  rw [Subgroup.map_map, ← hf, ← Subgroup.map_map, hcore]

theorem oddCoreSpan_map (e : G ≃* X) (A : Subgroup G) :
    (oddCoreSpan A).map e.toMonoidHom = oddCoreSpan (A.map e.toMonoidHom) := by
  simp only [oddCoreSpan, Subgroup.map_iSup, involutionOddCore_map]
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun ha => iSup_le fun hne => ?_
    exact le_iSup_of_le (e a)
      (le_iSup_of_le (Subgroup.mem_map_of_mem e.toMonoidHom ha)
        (le_iSup_of_le (fun h => hne (e.injective (by simpa using h))) le_rfl))
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun hne => ?_
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    exact le_iSup_of_le a (le_iSup_of_le ha
      (le_iSup_of_le (fun h => hne (by rw [h, map_one])) le_rfl))

theorem oddCoreSpan_conj (A : Subgroup G) (g : G) :
    oddCoreSpan (A.map (MulAut.conj g⁻¹).toMonoidHom) =
      (oddCoreSpan A).map (MulAut.conj g⁻¹).toMonoidHom :=
  (oddCoreSpan_map (MulAut.conj g⁻¹) A).symm

theorem normalizer_le_oddCoreSpan_normalizer (A : Subgroup G) :
    Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (oddCoreSpan A : Set G) := by
  intro g hg
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  have heq := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  simpa only [MulEquiv.toMonoidHom_eq_coe, heq] using oddCoreSpan_map (MulAut.conj g) A

end CFSG.Assembly.Dichotomy

end

namespace CFSG.GH74.GLS.Prop27
open CFSG
open Subgroup
open CFSG.Assembly.Dichotomy

public theorem conj_mem_involutionOddCore' {Y : Type} [Group Y] {v a h : Y}
    (ha : a ∈ centralizer ({v} : Set Y)) (hh : h ∈ involutionOddCore v) :
    a * h * a⁻¹ ∈ involutionOddCore v := by
  obtain ⟨h₀, hh₀, rfl⟩ := hh
  exact ⟨⟨a, ha⟩ * h₀ * ⟨a, ha⟩⁻¹,
    (CFSG.Assembly.oddCore_normal _).conj_mem h₀ hh₀ ⟨a, ha⟩, rfl⟩

end CFSG.GH74.GLS.Prop27

namespace CFSG.GH74.GLS.Prop27
open CFSG
open Subgroup
open CFSG.Assembly.Dichotomy

public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.Orth15.involutionOddCore_le_centralizer' {Y : Type} [Group Y] (v : Y) :
    involutionOddCore v ≤ centralizer ({v} : Set Y) :=
  Subgroup.map_subtype_le _

end CFSG.GH74.GLS.Prop27

namespace CFSG.GH74.GLS.Prop27
open CFSG
open Subgroup
open CFSG.Assembly.Dichotomy

public theorem involutionOddCore_eq_bot_iff' {Y : Type} [Group Y] (v : Y) :
    involutionOddCore v = ⊥ ↔ pPrimeCore 2 ↥(centralizer ({v} : Set Y)) = ⊥ := by
  unfold involutionOddCore
  rw [Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _),
    CFSG.Assembly.Dichotomy.oddCore_eq_pPrimeCore]

end CFSG.GH74.GLS.Prop27

namespace CFSG.Assembly.Dichotomy.CentralizerContainment
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Balance.conj_mem_involutionOddCore {u a h : G}
    (ha : a ∈ Subgroup.centralizer ({u} : Set G)) (hh : h ∈ involutionOddCore u) :
    a * h * a⁻¹ ∈ involutionOddCore u := by
  obtain ⟨h₀, hh₀, rfl⟩ := hh
  exact ⟨⟨a, ha⟩ * h₀ * ⟨a, ha⟩⁻¹,
    (CFSG.Assembly.oddCore_normal _).conj_mem h₀ hh₀ ⟨a, ha⟩, rfl⟩

end CFSG.Assembly.Dichotomy.CentralizerContainment
