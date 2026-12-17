module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10FrameSyl
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
public import Mathlib.GroupTheory.Sylow

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint CFSG.GH74.KGroups CFSG.ComponentClassification.CatFactsSmall.PSp43

local notation "P45" => Equiv.Perm (Fin 45)

variable {G : Type} [Group G]

theorem twoCoreIn_eq_of_normal_sylow [Finite G] {X P : Subgroup G} (hPX : P ≤ X)
    (hP2 : IsPGroup 2 P) (hn : (P.subgroupOf X).Normal) (hidx : ¬ 2 ∣ (P.subgroupOf X).index) :
    twoCoreIn X = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm ?_ (le_twoCoreIn_of_normal hPX hP2 hn)
  have hP2' : IsPGroup 2 (P.subgroupOf X) := hP2.comap_subtype
  have hR2 : IsPGroup 2 ((twoCoreIn X).subgroupOf X) := (isPGroup_twoCoreIn X).comap_subtype
  have := twoCoreIn_normal_in X
  let S : Sylow 2 ↥X := hP2'.toSylow hidx
  have hScoe : (S : Subgroup ↥X) = P.subgroupOf X := IsPGroup.toSylow_coe hP2' hidx
  have hle : (twoCoreIn X).subgroupOf X ≤ (S : Subgroup ↥X) := hR2.le_sylow_of_normal S
  intro x hx
  have hxS : (⟨x, twoCoreIn_le X hx⟩ : ↥X) ∈ (S : Subgroup ↥X) := hle hx
  rw [hScoe] at hxS
  exact hxS

namespace PspFrame

variable {L : Subgroup G} (F : PspFrame L) {X : Subgroup G}

theorem img_twoCoreIn (hX : X ≤ L) : F.img (twoCoreIn X) = twoCoreIn (F.img X) := by
  have h2 := CFSG.pCore_map_iso 2 (F.imgEquiv hX)
  ext p
  constructor
  · intro hp
    obtain ⟨l, hl, rfl⟩ := mem_img.1 hp
    have hlX : (l : G) ∈ X := twoCoreIn_le X hl
    have hψ : F.ψ l ∈ F.img X := mem_img.2 ⟨l, hlX, rfl⟩
    rw [mem_twoCoreIn_iff hψ]
    have h1 : (⟨(l : G), hlX⟩ : ↥X) ∈ CFSG.pCore 2 ↥X := (mem_twoCoreIn_iff hlX).1 hl
    rw [← h2]
    exact Subgroup.mem_map.2 ⟨⟨(l : G), hlX⟩, h1, Subtype.ext rfl⟩
  · intro hp
    have hpX : p ∈ F.img X := twoCoreIn_le _ hp
    have h1 := (mem_twoCoreIn_iff hpX).1 hp
    rw [← h2] at h1
    obtain ⟨x, hx, hxp⟩ := Subgroup.mem_map.1 h1
    refine mem_img.2 ⟨⟨(x : G), hX x.2⟩, (mem_twoCoreIn_iff x.2).2 hx, ?_⟩
    exact congrArg Subtype.val hxp

end PspFrame

end CFSG.OddStandard.SmallF3.Omega
