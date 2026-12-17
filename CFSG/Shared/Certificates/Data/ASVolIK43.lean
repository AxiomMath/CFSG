module

public import CFSG.Certificates.Kernel.HMathieu.TabSound
public import Certificates.Data.ASVolIK43

namespace CFSG.KS.ASVolI
open CFSG.ASVolI.K43Data
open CFSG.KC.HMathieu
open CFSG.Quasithin.H.Mathieu
variable {E : List ℕ}

public theorem tArr_eq (H : Packed T24s2 E) {p : ℕ} (hp : p < E.length) : tArr p = unpk (E.getD p 0) := by
  unfold tArr
  exact elems_get H hp

end CFSG.KS.ASVolI

namespace CFSG.KS.ASVolI
open CFSG.ASVolI.K43Data
open CFSG.KC.HMathieu
open CFSG.KC.Enum
open CFSG.KS

public theorem arrMul_unpk (p : ℕ) {q : ℕ} (hq : vpK q = true) :
    arrMul (unpk p) (unpk q) = unpk (pc24 p q) := by
  apply Array.ext (by simp [arrMul, size_unpk])
  intro i h1 h2
  have hi : i < 24 := by simpa [size_unpk] using h2
  rw [← getElem!_pos (unpk (pc24 p q)) i h2, unpk_get _ hi, pg_pc24 p q hi]
  simp only [arrMul, Array.getElem_ofFn]
  rw [unpk_get q hi, unpk_get p ((vpK_spec hq).2 i hi)]

end CFSG.KS.ASVolI
