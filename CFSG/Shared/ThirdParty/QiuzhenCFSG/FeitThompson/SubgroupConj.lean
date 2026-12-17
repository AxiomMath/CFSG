module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

namespace CFSG.GorensteinWalter
universe u
open CFSG
open scoped Pointwise commutatorElement

/-- If `R` acts on `W` with coprime orders and `[[W,R],R]=1`, then
`[W,R]=1`. -/
public theorem commutator_eq_bot_of_coprime_double_commutator_eq_bot
    {Q : Type u} [Group Q] [Finite Q]
    (W R : Subgroup Q)
    (hRnormW : R ≤ Subgroup.normalizer (W : Set Q))
    (hcoprime : Nat.Coprime (Nat.card R) (Nat.card W))
    (hdouble : ⁅⁅W, R⁆, R⁆ = (⊥ : Subgroup Q)) :
    ⁅W, R⁆ = (⊥ : Subgroup Q) := by
  classical
  have : Subgroup.Normalizes R W := ⟨hRnormW⟩
  have hcommAction2_eq_commAction :
      commutatorAction₂ (A := R) (G := W) =
        commutatorAction (A := R) (G := W) :=
    commutatorAction₂_eq_commutatorAction_of_coprime
      (G := W) (A := R) hcoprime
  have hcommAction_map :
      (commutatorAction (A := R) (G := W)).map W.subtype = ⁅W, R⁆ := by
    simpa using commutatorAction_subgroup_conj_map_eq_commutator W R hRnormW
  have hcommAction2_map_le :
      (commutatorAction₂ (A := R) (G := W)).map W.subtype ≤ ⁅⁅W, R⁆, R⁆ := by
    let C : Subgroup W := commutatorAction (A := R) (G := W)
    let S : Set W :=
      {x : W | ∃ a : R, ∃ h : W, h ∈ C ∧ x = h⁻¹ * (a • h)}
    calc
      (commutatorAction₂ (A := R) (G := W)).map W.subtype =
          (Subgroup.closure S).map W.subtype := by
        rfl
      _ = Subgroup.closure (W.subtype '' S) := by
        simpa using (MonoidHom.map_closure (f := W.subtype) S)
      _ ≤ ⁅⁅W, R⁆, R⁆ := by
        refine (Subgroup.closure_le (K := ⁅⁅W, R⁆, R⁆)).2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases hy with ⟨a, h, hhC, rfl⟩
        have hhcomm : (h : Q) ∈ ⁅W, R⁆ := by
          rw [← hcommAction_map]
          exact Subgroup.mem_map_of_mem W.subtype hhC
        have hcomm : ⁅(h : Q)⁻¹, (a : Q)⁆ ∈ ⁅⁅W, R⁆, R⁆ :=
          Subgroup.commutator_mem_commutator
            ((⁅W, R⁆ : Subgroup Q).inv_mem hhcomm) a.2
        simpa [commutatorElement_def,
          Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
          hRnormW, mul_assoc] using hcomm
  have hle : ⁅W, R⁆ ≤ (⊥ : Subgroup Q) := by
    intro x hx
    have hx_commAction :
        x ∈ (commutatorAction (A := R) (G := W)).map W.subtype := by
      rwa [hcommAction_map]
    have hx_commAction2 :
        x ∈ (commutatorAction₂ (A := R) (G := W)).map W.subtype := by
      rwa [hcommAction2_eq_commAction]
    have hx_double := hcommAction2_map_le hx_commAction2
    rwa [hdouble] at hx_double
  exact le_antisymm hle bot_le

end CFSG.GorensteinWalter

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.CoreA
open Subgroup
open scoped commutatorElement
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
public theorem commutator_commutator_eq_of_coprime {P X : Subgroup A}
    (hXP : X ≤ normalizer (P : Set A)) (hcop : Nat.Coprime (Nat.card X) (Nat.card P)) :
    ⁅⁅P, X⁆, X⁆ = ⁅P, X⁆ := by
  classical
  have : Subgroup.Normalizes X P := ⟨hXP⟩
  have h2 : CFSG.commutatorAction₂ (A := ↥X) (G := ↥P) =
      CFSG.commutatorAction (A := ↥X) (G := ↥P) :=
    CFSG.commutatorAction₂_eq_commutatorAction_of_coprime (G := ↥P) (A := ↥X) hcop
  have hmap : (CFSG.commutatorAction (A := ↥X) (G := ↥P)).map P.subtype = ⁅P, X⁆ :=
    CFSG.commutatorAction_subgroup_conj_map_eq_commutator P X hXP
  have hmap2 : (CFSG.commutatorAction₂ (A := ↥X) (G := ↥P)).map P.subtype ≤ ⁅⁅P, X⁆, X⁆ := by
    let C : Subgroup ↥P := CFSG.commutatorAction (A := ↥X) (G := ↥P)
    let S : Set ↥P := {x : ↥P | ∃ a : ↥X, ∃ h : ↥P, h ∈ C ∧ x = h⁻¹ * (a • h)}
    calc (CFSG.commutatorAction₂ (A := ↥X) (G := ↥P)).map P.subtype =
          (Subgroup.closure S).map P.subtype := rfl
      _ = Subgroup.closure (P.subtype '' S) := by
        simpa using (MonoidHom.map_closure (f := P.subtype) S)
      _ ≤ ⁅⁅P, X⁆, X⁆ := by
        refine (Subgroup.closure_le (K := ⁅⁅P, X⁆, X⁆)).2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases hy with ⟨a, h, hhC, rfl⟩
        have hhcomm : (h : A) ∈ ⁅P, X⁆ := by
          rw [← hmap]
          exact Subgroup.mem_map_of_mem P.subtype hhC
        have hcomm : ⁅(h : A)⁻¹, (a : A)⁆ ∈ ⁅⁅P, X⁆, X⁆ :=
          Subgroup.commutator_mem_commutator ((⁅P, X⁆ : Subgroup A).inv_mem hhcomm) a.2
        simpa [commutatorElement_def, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
          hXP, mul_assoc] using hcomm
  refine le_antisymm ?_ fun x hx => ?_
  · exact (Subgroup.le_normalizer_iff_commutator_le_left).mp
      (Subgroup.normalizer_commutator_ge_right P X)
  · rw [← hmap, ← h2] at hx
    exact hmap2 hx

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.CoreA

namespace CFSG.Quasithin.H13.S126Cop
open CFSG
open scoped commutatorElement
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_comm_sup_inf [Finite G] {P X : Subgroup G}
    (hXP : X ≤ Subgroup.normalizer (P : Set G)) (hsolv : Group.IsSolvable ↥P)
    (hcop : Nat.Coprime (Nat.card X) (Nat.card P)) :
    P ≤ ⁅P, X⁆ ⊔ (P ⊓ Subgroup.centralizer (X : Set G)) := by
  have : Subgroup.Normalizes X P := ⟨hXP⟩
  have hsup := CFSG.fixedPointSubgroup_sup_commutatorAction_eq_top_of_solvable_coprime
    (A := ↥X) (G := ↥P) hsolv hcop
  have hcommMap : (CFSG.commutatorAction (A := ↥X) (G := ↥P)).map P.subtype = ⁅P, X⁆ :=
    CFSG.commutatorAction_subgroup_conj_map_eq_commutator P X hXP
  have hfixEq : CFSG.fixedPointSubgroup ↥X ↥P =
      (P ⊓ Subgroup.centralizer (X : Set G)).subgroupOf P := by
    simpa [CFSG.subgroupCentralizerIn] using
      CFSG.fixedPointSubgroup_subgroup_conj_eq_subgroupCentralizerIn P X hXP
  intro x hx
  have htop : (⟨x, hx⟩ : ↥P) ∈ CFSG.fixedPointSubgroup ↥X ↥P ⊔
      CFSG.commutatorAction (A := ↥X) (G := ↥P) := by
    rw [hsup]
    exact Subgroup.mem_top _
  have hmap := Subgroup.mem_map_of_mem P.subtype htop
  rw [Subgroup.map_sup, hcommMap, hfixEq, Subgroup.map_subgroupOf_eq_of_le inf_le_left] at hmap
  rw [sup_comm]
  exact hmap

end CFSG.Quasithin.H13.S126Cop
