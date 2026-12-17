module

public import CFSG.Quasithin.Background.Basic
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Quasithin.Recognition.GoldschmidtFan86UnivAct

public section

namespace CFSG.Quasithin.MS93

open CFSG.Quasithin CFSG.Quasithin.Fan86.Univ

universe u v

variable {A B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

structure Hyp20 : Prop where
  finite_edge : Finite C
  nontrivial_edge : Nontrivial C
  isPGroup_edge : IsPGroup 2 C
  normal_edgeB : X.edgeB.Normal
  faithful : X.IsFaithful

@[expose] def IsMVtx (δ : Vtx X) : Prop := δ.isLeft = true

@[expose] def stab (δ : Vtx X) : Subgroup X.Universal := MulAction.stabilizer X.Universal δ

@[expose] def kerAt (δ : Vtx X) (i : ℕ) : Subgroup X.Universal :=
  ⨅ ρ ∈ {ρ : Vtx X | X.treeGraph.dist δ ρ ≤ i}, stab X ρ

@[expose] def Qv (δ : Vtx X) : Subgroup X.Universal := kerAt X δ 1

@[expose] def ZH (β : Vtx X) : Subgroup X.Universal := omegaOneCenterOf (Qv X β)

@[expose] def ZM (α : Vtx X) : Subgroup X.Universal :=
  ⨆ ρ ∈ X.treeGraph.neighborSet α, ZH X ρ

@[expose] def Zv (δ : Vtx X) : Subgroup X.Universal := if δ.isLeft then ZM X δ else ZH X δ

@[expose] def CM (α : Vtx X) : Subgroup X.Universal :=
  stab X α ⊓ Subgroup.centralizer (ZM X α : Set X.Universal)

@[expose] def Vi (δ : Vtx X) (i : ℕ) : Subgroup X.Universal :=
  ⨆ ρ ∈ {ρ : Vtx X | X.treeGraph.dist δ ρ ≤ i}, Zv X ρ

abbrev Vv (δ : Vtx X) : Subgroup X.Universal := Vi X δ 2

@[expose] def XM (α : Vtx X) : Subgroup X.Universal := omegaOneCenterOf (Qv X α)

@[expose] noncomputable def critDist : ℕ :=
  sInf {n | ∃ α α' : Vtx X, IsMVtx X α ∧ X.treeGraph.dist α α' = n ∧ ¬ ZM X α ≤ Qv X α'}

@[expose] def IsCritical (α α' : Vtx X) : Prop :=
  IsMVtx X α ∧ X.treeGraph.dist α α' = critDist X ∧ ¬ ZM X α ≤ Qv X α'

theorem zv_of_isMVtx {δ : Vtx X} (h : IsMVtx X δ) : Zv X δ = ZM X δ := by
  simp [Zv, show δ.isLeft = true from h]

theorem zv_of_not_isMVtx {δ : Vtx X} (h : ¬ IsMVtx X δ) : Zv X δ = ZH X δ := by
  have h' : δ.isLeft = false := by simpa [IsMVtx] using h
  simp [Zv, h']

end CFSG.Quasithin.MS93

end

namespace CFSG.Quasithin.MS93.PU
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
universe u v
variable {A : Type u} {B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

public theorem stab_smul (g : X.Universal) (δ : Vtx X) :
    stab X (g • δ) = (stab X δ).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g δ

end CFSG.Quasithin.MS93.PU

namespace CFSG.Quasithin.MS93.PU
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
universe u v
variable {A : Type u} {B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

public theorem isMVtx_baseA : IsMVtx X (baseA X) := rfl

end CFSG.Quasithin.MS93.PU

namespace CFSG.Quasithin.MS93.PU
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
universe u v
variable {A : Type u} {B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

public theorem isMVtx_smul (g : X.Universal) (δ : Vtx X) : IsMVtx X (g • δ) ↔ IsMVtx X δ := by
  rcases δ with q | q <;> rfl

end CFSG.Quasithin.MS93.PU

namespace CFSG.Quasithin.MS93.PU
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
universe u v
variable {A : Type u} {B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

public theorem not_isMVtx_baseB : ¬ IsMVtx X (baseB X) := by
  simp [IsMVtx, baseB, GoldAmalgam.vtx]

end CFSG.Quasithin.MS93.PU

namespace CFSG.Quasithin.MS93.S45
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open SimpleGraph
universe u v
variable {A : Type u} {B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

public theorem zv_le_vi {δ ρ : Vtx X} {i : ℕ} (hd : X.treeGraph.dist δ ρ ≤ i) : Zv X ρ ≤ Vi X δ i :=
  le_iSup₂_of_le (f := fun ρ (_ : ρ ∈ {ρ : Vtx X | X.treeGraph.dist δ ρ ≤ i}) => Zv X ρ) ρ hd
    le_rfl

end CFSG.Quasithin.MS93.S45
