module

public import CFSG.Quasithin.Vol2.GoldschmidtF431D4Model

public section

namespace CFSG.Quasithin.D4Hex

open CFSG.LargeExtraspecial.S63 CFSG.Quasithin CFSG.D4Hex CFSG.Monster.B.Co2
  CFSG.Monster.B.Co2.Native
open scoped Pointwise

@[expose] def line0 : Finset (Fin 819) := {pt0, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩}


@[expose] noncomputable def d4H : Subgroup D := Subgroup.centralizer ({d4z} : Set D)

@[expose] noncomputable def d4N : Subgroup D := MulAction.stabilizer D line0

@[expose] noncomputable def d4B : Subgroup D := d4H ⊓ d4N

theorem mem_d4H_iff (g : D) : g ∈ d4H ↔ g • pt0 = pt0 := by
  rw [smul_pt0_iff, d4H, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]

theorem mem_d4H_iff_act (g : D) : g ∈ d4H ↔ act g pt0 = pt0 := mem_d4H_iff g

theorem smul_line0 (g : D) : g • line0 = line0.image (act g) := by
  ext p
  simp only [Finset.mem_smul_finset, Finset.mem_image, smul_pt_def]

theorem mem_d4N_iff (g : D) : g ∈ d4N ↔ g • line0 = line0 := Iff.rfl

theorem mem_d4N_iff_image (g : D) : g ∈ d4N ↔ line0.image (act g) = line0 := by
  rw [mem_d4N_iff, smul_line0]

theorem mem_d4B_iff (g : D) : g ∈ d4B ↔ g • pt0 = pt0 ∧ g • line0 = line0 := by
  rw [d4B, Subgroup.mem_inf, mem_d4H_iff]
  rfl

end CFSG.Quasithin.D4Hex

end

namespace CFSG.Quasithin.D4Hex

public theorem pt0_mem_base_line : pt0 ∈ line0 :=
  Finset.mem_insert_self _ _

end CFSG.Quasithin.D4Hex

namespace CFSG.Quasithin.Background.Harris.R1.D4Vert
open CFSG.Quasithin
open CFSG.Quasithin.D4Hex

public theorem B_le_N : d4B ≤ d4N := inf_le_right

end CFSG.Quasithin.Background.Harris.R1.D4Vert

namespace CFSG.Quasithin.Background.Harris.R1.D4Vert
open CFSG.Quasithin
open CFSG.Quasithin.D4Hex

public theorem B_le_H : d4B ≤ d4H := inf_le_left

end CFSG.Quasithin.Background.Harris.R1.D4Vert

namespace CFSG.Quasithin.D4Hex
open CFSG.LargeExtraspecial.S63
open CFSG.Quasithin

public theorem mem_d4H_iff_comm (x : D) : x ∈ d4H ↔ x * d4z = d4z * x :=
  Subgroup.mem_centralizer_singleton_iff

end CFSG.Quasithin.D4Hex
