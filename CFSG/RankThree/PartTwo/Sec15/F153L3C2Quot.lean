module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.RankThree.PartTwo.Sec15.F153L3C2

open scoped commutatorElement

variable {G : Type} [Group G]

theorem quot_pCore_two_eq_bot (Y : Subgroup G) :
    CFSG.pCore 2 (↥Y ⧸ CFSG.pCore 2 ↥Y) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (CFSG.pCore 2 ↥Y) x
  have hM : IsPGroup 2 ((CFSG.pCore 2 (↥Y ⧸ CFSG.pCore 2 ↥Y)).comap
      (QuotientGroup.mk' (CFSG.pCore 2 ↥Y))) :=
    IsPGroup.comap_of_ker_isPGroup
      (CFSG.pCore_isPGroup (p := 2) (G := ↥Y ⧸ CFSG.pCore 2 ↥Y))
      (QuotientGroup.mk' (CFSG.pCore 2 ↥Y))
      (by rw [QuotientGroup.ker_mk']; exact CFSG.pCore_isPGroup)
  have hMle : (CFSG.pCore 2 (↥Y ⧸ CFSG.pCore 2 ↥Y)).comap
      (QuotientGroup.mk' (CFSG.pCore 2 ↥Y)) ≤ CFSG.pCore 2 ↥Y :=
    le_sSup ⟨inferInstance, hM⟩
  have hy : y ∈ (CFSG.pCore 2 (↥Y ⧸ CFSG.pCore 2 ↥Y)).comap
      (QuotientGroup.mk' (CFSG.pCore 2 ↥Y)) := hx
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff y).mpr (hMle hy))

theorem odd_card_center_quot [Finite G] (Y : Subgroup G) :
    Odd (Nat.card (Subgroup.center (↥Y ⧸ CFSG.pCore 2 ↥Y))) :=
  Quasithin.SteinbergCD.odd_card_center_of_pCore_eq_bot (quot_pCore_two_eq_bot Y)

theorem mulAut_eq_one_of_central {Q : Type*} [Group Q] (hq : CFSG.IsQuasisimple Q) (φ : MulAut Q)
    (h : ∀ q, φ q * q⁻¹ ∈ Subgroup.center Q) : φ = 1 := by
  obtain ⟨hperf, -, -⟩ := hq
  have hcomm : ∀ a b : Q, φ ⁅a, b⁆ = ⁅a, b⁆ := by
    intro a b
    calc φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := map_commutatorElement φ a b
      _ = ⁅(φ a * a⁻¹) * a, (φ b * b⁻¹) * b⁆ := by simp
      _ = ⁅a, b⁆ := commutatorElement_mul_central' (h a) (h b) a b
  have hle : commutator Q ≤ MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id Q) :=
    Subgroup.commutator_le.2 fun a _ b _ => hcomm a b
  have htop : MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id Q) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact hle (by rw [hperf.commutator_eq_top]; trivial)
  ext q
  have : q ∈ MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id Q) := htop ▸ Subgroup.mem_top q
  simpa using this

end CFSG.RankThree.PartTwo.Sec15.F153L3C2
