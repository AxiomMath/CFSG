module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace CFSG.StandardType.GGL48TW.Cent
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_conj_mem {H : Subgroup G} [Finite H] {g : G}
    (key : ∀ y ∈ H, g * y * g⁻¹ ∈ H) : g ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff]
  intro y
  refine ⟨key y, fun hy => ?_⟩
  let f : H → H := fun z => ⟨g * z * g⁻¹, key z z.2⟩
  have hf : Function.Injective f := fun z z' hzz' => Subtype.ext (by
    have := congrArg Subtype.val hzz'
    simpa [f] using this)
  obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.mp hf) ⟨g * y * g⁻¹, hy⟩
  have : (z : G) = y := by
    have := congrArg Subtype.val hz
    simpa [f] using this
  exact this ▸ z.2

end CFSG.StandardType.GGL48TW.Cent

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem w85g_exists_third {m : ℕ} (hm : 3 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ j : Fin m, j ≠ a ∧ j ≠ b := by
  have hb : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hcard : ((Finset.univ.erase a).erase b).card = m - 2 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 0 < ((Finset.univ.erase a).erase b).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  exact ⟨j, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1⟩

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG

public theorem exists_not_mem {n : ℕ} {s : Finset (Fin n)} (h : s.card < n) : ∃ b, b ∉ s := by
  by_contra hcon
  push Not at hcon
  have : s = Finset.univ := Finset.eq_univ_of_forall hcon
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

end CFSG
