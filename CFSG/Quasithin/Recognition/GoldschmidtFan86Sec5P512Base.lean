module

public import CFSG.Quasithin.Recognition.GoldschmidtFan86Sec6P62DCin
public import CFSG.Quasithin.Recognition.GoldschmidtFan86Sec5P514Lbl0
public import CFSG.Quasithin.Recognition.GoldschmidtFan86Sec5P51b
public import CFSG.Quasithin.Recognition.GoldschmidtFan86Sec5Stmt

public section

namespace CFSG.Quasithin.Fan86

open SimpleGraph CFSG.Quasithin.F6.GoldAmL3T

variable {V G : Type*} [Group G] [MulAction G V] {Γ : SimpleGraph V}

namespace P512

theorem coreSat2 {F : FanTree Γ G} (h510 : Fan510 F) (h511 : Fan511 F) (h40 : Fan40 F)
    {T : Track Γ G} (hT : InXi T) {z : G} (hz : z ∈ T.line.ZZ) (hz1 : z ≠ 1) :
    T.line.CoreSat z fun a b tL tR => b - a = 2 ∧ tR - b = a - tL := by
  obtain ⟨i, hi⟩ := hT
  by_cases h1 : i = 1
  · subst h1
    obtain ⟨hex, hall⟩ := h510 h40 T hi z hz hz1
    exact ⟨hex, fun a b tL tR hf => ⟨(hall a b tL tR hf).1, (hall a b tL tR hf).2.1⟩⟩
  · exact h511 h40 i T h1 hi z hz hz1

theorem cinv_conj {v : V} {z : G} (hz : z ∈ Cinv G v) (g : G) :
    g * z * g⁻¹ ∈ Cinv G (g • v) := by
  have := P514.Lb_cinv hz ⟨g, rfl⟩
  rwa [P514.Lb_eq hz (g := g) rfl] at this

theorem cinv_cen_left (F : FanTree Γ G) (ℓ : Line Γ) {i : ℤ} {z : G}
    (hz : z ∈ Cinv G (ℓ.vert i)) : z ∈ Cen (ℓ.edgeStab (G := G) i : Set G) := by
  have hK := P62.cinv_mem_nbrStab F hz
  refine ⟨⟨hz.2.2.1, MulAction.mem_stabilizer_iff.2 (mem_nbrStab.1 hK _ (ℓ.adj i))⟩,
    fun h hh => hz.2.2.2 h hh.1⟩

theorem cinv_cen_right (F : FanTree Γ G) (ℓ : Line Γ) {i : ℤ} {z : G}
    (hz : z ∈ Cinv G (ℓ.vert (i + 1))) : z ∈ Cen (ℓ.edgeStab (G := G) i : Set G) := by
  have hK := P62.cinv_mem_nbrStab F hz
  refine ⟨⟨MulAction.mem_stabilizer_iff.2 (mem_nbrStab.1 hK _ (ℓ.adj i).symm), hz.2.2.1⟩,
    fun h hh => hz.2.2.2 h hh.2⟩

end P512

end CFSG.Quasithin.Fan86
