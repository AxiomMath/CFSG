module

public import CFSG.Sporadic.Th.TableSpec

public section

namespace CFSG.Sporadic.Th

open Native

theorem parAll_chunks (n c c' : ℕ) (p : ℕ → Bool) : parAll n c p = parAll n c' p :=
  Bool.eq_iff_iff.mpr ⟨fun h => KC.VecK.parAll_of (parAll_eq_true h),
    fun h => KC.VecK.parAll_of (parAll_eq_true h)⟩

theorem orbitOK_chunks (tA tB : Array V4) (w : Key) (st : BFSState) (c c' : ℕ) :
    orbitOK tA tB w st c = orbitOK tA tB w st c' := by
  unfold orbitOK
  rw [parAll_chunks _ c c']

theorem globalChecks_chunks (n : ℕ) (alpha beta betaInv gpl : Table) (ch : Chain) (c c' : ℕ) :
    globalChecks n alpha beta betaInv gpl ch c = globalChecks n alpha beta betaInv gpl ch c' := by
  unfold globalChecks
  rw [parAll_chunks _ c c', parAll_chunks _ c c']

theorem tableChecks_chunks (n : ℕ) (alpha beta betaInv gpl : Table) (c c' : ℕ) :
    tableChecks n alpha beta betaInv gpl c = tableChecks n alpha beta betaInv gpl c' := by
  unfold tableChecks
  simp only [globalChecks_chunks _ _ _ _ _ _ c c', parAll_chunks _ c c']

theorem thCertificate_chunks (c c' : ℕ) : thCertificate c = thCertificate c' := by
  unfold thCertificate
  simp only [orbitOK_chunks _ _ _ _ c c', tableChecks_chunks _ _ _ _ _ c c']

end CFSG.Sporadic.Th
