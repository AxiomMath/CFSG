module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LieType.BorelTits.Kempf
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Kc3J4D4Data
public import CFSG.Quasithin.Background.F7Geometry
public import CFSG.Quasithin.EmptyFaithful.S152XA5
public import CFSG.Quasithin.EmptyFaithful.SzF53BasFin
public import CFSG.Quasithin.MS93.S46I469Grp
public import CFSG.Quasithin.Recognition.GoldschmidtF112FA5Transv

public section

namespace CFSG.Quasithin.Kleidman.F204

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin CFSG.Quasithin.S152X
open CFSG.Quasithin.F7 CFSG.Quasithin.FA5
open CFSG.Quasithin.F53
open CFSG.Quasithin.CosetGeom

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [Finite G] {L1 L2 S D X : Subgroup G}

@[expose] def commMap {Z : Subgroup G} (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) {k : G}
    (hk : k ∈ Subgroup.normalizer (Z : Set G)) : ↥Z →* ↥Z where
  toFun z := ⟨k * z * k⁻¹ * (z : G)⁻¹,
    Z.mul_mem ((Subgroup.mem_normalizer_iff.mp hk z).mp z.2) (Z.inv_mem z.2)⟩
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    have ha := (Subgroup.mem_normalizer_iff.mp hk a).mp a.2
    have hb := (Subgroup.mem_normalizer_iff.mp hk b).mp b.2
    show k * ((a : G) * b) * k⁻¹ * ((a : G) * b)⁻¹ =
      (k * a * k⁻¹ * (a : G)⁻¹) * (k * b * k⁻¹ * (b : G)⁻¹)
    have e1 := hZ _ ha _ (Z.inv_mem b.2)
    have e2 := hZ _ (Z.inv_mem a.2) _ (Z.mul_mem hb (Z.inv_mem b.2))
    calc k * ((a : G) * b) * k⁻¹ * ((a : G) * b)⁻¹
        = (k * a * k⁻¹) * ((k * b * k⁻¹) * (b : G)⁻¹) * (a : G)⁻¹ := by group
      _ = (k * a * k⁻¹) * ((a : G)⁻¹ * ((k * b * k⁻¹) * (b : G)⁻¹)) := by rw [mul_assoc, e2]
      _ = _ := by group

theorem commMap_apply {Z : Subgroup G} (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) {k : G}
    (hk : k ∈ Subgroup.normalizer (Z : Set G)) (z : ↥Z) :
    ((commMap hZ hk z : ↥Z) : G) = k * z * k⁻¹ * (z : G)⁻¹ := rfl

end CFSG.Quasithin.Kleidman.F204
