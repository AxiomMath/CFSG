module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core

public section

namespace CFSG.WholeGroup

variable {G : Type*} [Group G]

@[expose, reducible] def layerOf (C : Subgroup G → Prop) : Subgroup G :=
  sSup {K : Subgroup G | C K}

@[expose, reducible] def fstarOf (E : Subgroup G) : Subgroup G :=
  fittingSubgroup G ⊔ E

theorem layerOf_congr {C D : Subgroup G → Prop} (h : ∀ K, C K ↔ D K) : layerOf C = layerOf D := by
  simp only [layerOf, h]

theorem fstarOf_layerOf_congr {C D : Subgroup G → Prop} (h : ∀ K, C K ↔ D K) :
    fstarOf (layerOf C) = fstarOf (layerOf D) := by
  rw [layerOf_congr h]

end CFSG.WholeGroup

end

namespace CFSG.Quasithin.Ch1Sec3
open CFSG
open scoped IsMulCommutative
open scoped commutatorElement
variable {Γ : Type*} [Group Γ] [Finite Γ]

public theorem le_pCore_of_le_fittingSubgroup {p : ℕ} [hp : Fact p.Prime] {P : Subgroup Γ}
    (hP : IsPGroup p P) (h : P ≤ CFSG.fittingSubgroup Γ) : P ≤ CFSG.pCore p Γ := by
  set F := CFSG.fittingSubgroup Γ
  have hP' : IsPGroup p (P.subgroupOf F) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe h).symm
  obtain ⟨S, hS⟩ := hP'.exists_le_sylow
  have h1 := Sylow.map_le_pCore (CFSG.fittingSubgroup_normal) (CFSG.fittingSubgroup_nilpotent) p S
  calc P = (P.subgroupOf F).map F.subtype := (Subgroup.map_subgroupOf_eq_of_le h).symm
    _ ≤ (S : Subgroup F).map F.subtype := Subgroup.map_mono hS
    _ ≤ CFSG.pCore p Γ := h1

end CFSG.Quasithin.Ch1Sec3
