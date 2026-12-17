module

public import CFSG.Quasithin.Vol2.Ch10SecV1SG
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public noncomputable section

namespace CFSG.Quasithin.Vol2.Ch10.V1C.A319

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.SectionRank
open scoped Matrix

variable {H : Type} [Group H] {L : Subgroup H} {K : Type} [Field K]
  (φ : ↥L ⧸ CFSG.pCore 2 ↥L ≃* ↥(StatedSL 3 K))

theorem det_mat (l : ↥L) : (mat φ l).det = 1 := by
  have h := (specialLinearGroupEquivStatedSL 3 K).apply_symm_apply (φ (QuotientGroup.mk l))
  rw [mat, ← h, specialLinearGroupEquivStatedSL_coe]
  exact ((specialLinearGroupEquivStatedSL 3 K).symm (φ (QuotientGroup.mk l))).2

theorem mat_pow (l : ↥L) (n : ℕ) : mat φ (l ^ n) = mat φ l ^ n := by
  induction n with
  | zero => simp [mat]
  | succ n ih => rw [pow_succ, mat_mul, ih, pow_succ]

theorem mat_one : mat φ (1 : ↥L) = 1 := by
  simp [mat]

@[expose] def O2 (L : Subgroup H) : Subgroup H := (CFSG.pCore 2 ↥L).map L.subtype

theorem O2_le : O2 L ≤ L := by
  rintro _ ⟨l, -, rfl⟩
  exact l.2

theorem O2_normal (hL : L.Normal) : (O2 L).Normal :=
  ⟨fun n hn g => (Subgroup.mem_normalizer_iff.mp
    (Holt.General.NoRelevant.normalizer_le_normalizer_map (CFSG.pCore 2 ↥L)
      (normalizer_of_normal hL g)) n).mp hn⟩

theorem mat_eq_one_iff (l : ↥L) : mat φ l = 1 ↔ (l : H) ∈ O2 L := by
  constructor
  · intro h
    exact ⟨l, mem_pCore_of_mat φ h, rfl⟩
  · rintro ⟨l', hl', hl⟩
    have e : l' = l := Subtype.ext hl
    subst e
    have h1 : (QuotientGroup.mk l' : ↥L ⧸ CFSG.pCore 2 ↥L) = 1 :=
      (QuotientGroup.eq_one_iff l').mpr hl'
    simp [mat, h1]

end CFSG.Quasithin.Vol2.Ch10.V1C.A319
