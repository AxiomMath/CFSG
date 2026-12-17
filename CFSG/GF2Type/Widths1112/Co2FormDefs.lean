module

public import CFSG.GF2Type.Widths1112.Co2Setup

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.GF2Type.Widths1112

open CFSG.Blueprint CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.Co2.Native
  CFSG.GF2W1112 Matrix

@[expose] noncomputable def Qm22 : Matrix (Fin 22) (Fin 22) (ZMod 2) := rowsMatrix 22 w12Co2QRows

@[expose] noncomputable def q₀₂ (v : Vec22) : ZMod 2 := v ⬝ᵥ (Qm22 *ᵥ v)

@[expose] noncomputable def bil₀₂ (u v : Vec22) : ZMod 2 := u ⬝ᵥ ((Qm22 + Qm22ᵀ) *ᵥ v)

@[expose] noncomputable def co2Orbit (i : ℕ) : Set Vec22 :=
  Set.range fun g : NativeSporadic.Co2 => co2Act g (toVecD 22 (w12Co2Rep i))

end CFSG.GF2Type.Widths1112

end

namespace CertificateChecks.KernelCo2W11
open CFSG.GF2Type.Widths1112
open CFSG.Blueprint
open CFSG.Sporadic.SmallF2
open CFSG.GF2W1112
open Matrix

public theorem orb_act (i : ℕ) (g : NativeSporadic.Co2) {v : Vec22} (hv : v ∈ co2Orbit i) :
    co2Act g v ∈ co2Orbit i := by
  obtain ⟨h, rfl⟩ := hv
  exact ⟨g * h, co2Act_mul g h _⟩

end CertificateChecks.KernelCo2W11
