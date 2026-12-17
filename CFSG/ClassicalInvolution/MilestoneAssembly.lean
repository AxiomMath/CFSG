module

public import CFSG.ClassicalInvolution.MilestoneAssemblyCore
public import CFSG.ClassicalInvolution.MainReduction
public import CFSG.ClassicalInvolution.Generic.StepPerfect
public import CFSG.ClassicalInvolution.SmallCases.Hat2A7Induction
public import CFSG.ClassicalInvolution.OrderForm
public import CFSG.ClassicalInvolution.Orders.OddLieType
public import CFSG.ClassicalInvolution.SolvableCase.M12
import CFSG.Shared.LocalAnalysis.ComponentClassification.GeneralizedFitting

public section

namespace CFSG.ClassicalInvolution.MilestoneAssembly

open CFSG.Open CFSG.ClassicalInvolution.Hat2A7

theorem cit2A7Case_of_inductive2A7 (h : CITInductive2A7) : Generic.CIT2A7Case := by
  intro F _ _ _ hnab z hz K hzK hK hw _
  obtain ⟨L, hL⟩ := exists_isClassical2A7_of_witness hz hzK hK hw
  exact (false_of_inductive2A7 h hnab hL).elim

theorem cit2A7Case_of_inputs (GS : GoldschmidtMilestone) (TW : TwinExclusion)
    (LOC : LocalOddCentralStep2A7) (red : StepReduction2A7) : Generic.CIT2A7Case :=
  cit2A7Case_of_inductive2A7 (citInductive2A7_of_step
    (red (coreStep2A7_of_inputs (goldschmidtStronglyClosedExponent_of_milestone GS) TW LOC)))

theorem partOneSolvable_of_inputs (hB : NormalOddByQuaternion) (hn : PartOneSolvableNonTight) :
    PartOneSolvable :=
  partOneSolvable_of_tight_of_nonTight
    (partOneSolvableTight_of_normalOddByQuaternion hB m12NoSolvableTightClassical) hn

theorem citSimplePerfect_of_open
    (hMFZ : ∀ (p : ℕ) [Fact p.Prime], RouteD.Gaps.FundNoncentral p)
    (hcore : ∀ (p f : ℕ) [Fact p.Prime], CoreOpen p f)
    (hexc : ∀ (p f : ℕ) [Fact p.Prime], ModelFacts.ClassicalMembersFundamentalExc p f)
    (GS : GoldschmidtMilestone) (TW : TwinExclusion) (LOC : LocalOddCentralStep2A7)
    (red : StepReduction2A7) : CITSimplePerfect :=
  Generic.citSimplePerfect_of_cases
    (Generic.citSimplePerfectSL2_of_citInductiveU
      (fun p f _ => citInductiveU_of_open (hMFZ p) (hcore p f) (hexc p f))
      ModelFacts.modelClauseZero)
    (cit2A7Case_of_inputs GS TW LOC red)

structure MilestoneInputs : Prop where
  mfz : ∀ (p : ℕ) [Fact p.Prime], RouteD.Gaps.FundNoncentral p
  core : ∀ (p f : ℕ) [Fact p.Prime], CoreOpen p f
  exc : ∀ (p f : ℕ) [Fact p.Prime], ModelFacts.ClassicalMembersFundamentalExc p f
  goldschmidt : GoldschmidtMilestone
  twin : TwinExclusion
  localOddCentral2A7 : LocalOddCentralStep2A7
  stepReduction2A7 : StepReduction2A7
  nonTight : PartOneSolvableNonTight
  normalOddByQuaternion : NormalOddByQuaternion

theorem models_of_named_inputs
    (hMFZ : ∀ (p : ℕ) [Fact p.Prime], RouteD.Gaps.FundNoncentral p)
    (hcore : ∀ (p f : ℕ) [Fact p.Prime], CoreOpen p f)
    (hexc : ∀ (p f : ℕ) [Fact p.Prime], ModelFacts.ClassicalMembersFundamentalExc p f)
    (GS : GoldschmidtMilestone) (TW : TwinExclusion) (LOC : LocalOddCentralStep2A7)
    (red : StepReduction2A7) (hNT : PartOneSolvableNonTight) (hB : NormalOddByQuaternion)
    (G : Type) [Group G] [Finite G]
    [IsSimpleGroup (genFittingFStar G)]
    (hFnonab : ∃ a b : genFittingFStar G, a * b ≠ b * a)
    (z : G) (hz : orderOf z = 2)
    (J : Subgroup G) (hzJ : z ∈ J) (hJ : IsSubnormal J (Subgroup.centralizer ({z} : Set G)))
    (S : Sylow 2 J)
    (hS : ∃ r : ℕ, 3 ≤ r ∧ Nonempty ((S : Subgroup J) ≃* QuaternionGroup (2 ^ (r - 2)))) :
    (classicalInvolutionWitness J → CFSG.Blueprint.OddLieType (genFittingFStar G) ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M11) ∧
    (classicalInvolutionTightlyEmbedded J → CFSG.Blueprint.OddLieType (genFittingFStar G) ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M11 ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M12) :=
  models_of_citSimplePerfect (citSimplePerfect_of_open hMFZ hcore hexc GS TW LOC red)
    (partOneSolvable_of_inputs hB hNT) hB G hFnonab z hz J hzJ hJ S hS

theorem order_of_named_inputs
    (hMFZ : ∀ (p : ℕ) [Fact p.Prime], RouteD.Gaps.FundNoncentral p)
    (hcore : ∀ (p f : ℕ) [Fact p.Prime], CoreOpen p f)
    (hexc : ∀ (p f : ℕ) [Fact p.Prime], ModelFacts.ClassicalMembersFundamentalExc p f)
    (GS : GoldschmidtMilestone) (TW : TwinExclusion) (LOC : LocalOddCentralStep2A7)
    (red : StepReduction2A7) (hNT : PartOneSolvableNonTight) (hB : NormalOddByQuaternion)
    (G : Type) [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] [IsSimpleGroup F]
    (hFnonab : ∃ a b : F, a * b ≠ b * a)
    (hFstar : Subgroup.centralizer (F : Set G) = ⊥)
    (z : G) (hz : orderOf z = 2)
    (J : Subgroup G) (hzJ : z ∈ J) (hJ : IsSubnormal J (Subgroup.centralizer ({z} : Set G)))
    (S : Sylow 2 J)
    (hS : ∃ r : ℕ, 3 ≤ r ∧ Nonempty ((S : Subgroup J) ≃* QuaternionGroup (2 ^ (r - 2)))) :
    (classicalInvolutionWitness J →
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card F ∈ lieOrdersChar p) ∨ Nonempty (F ≃* M11)) ∧
    (classicalInvolutionTightlyEmbedded J →
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card F ∈ lieOrdersChar p) ∨ Nonempty (F ≃* M11) ∨
        Nonempty (F ≃* classicalInvolutionM12)) :=
  orderForm_of_modelsForm (fun _ _ h => card_mem_lieOrdersChar_of_oddLieType h)
    (fun G _ _ _ hFnonab z hz J hzJ hJ S hS =>
      models_of_named_inputs hMFZ hcore hexc GS TW LOC red hNT hB G hFnonab z hz J hzJ hJ S hS)
    G F hFnonab hFstar z hz J hzJ hJ S hS

theorem MilestoneInputs.models (h : MilestoneInputs)
    (G : Type) [Group G] [Finite G]
    [IsSimpleGroup (genFittingFStar G)]
    (hFnonab : ∃ a b : genFittingFStar G, a * b ≠ b * a)
    (z : G) (hz : orderOf z = 2)
    (J : Subgroup G) (hzJ : z ∈ J) (hJ : IsSubnormal J (Subgroup.centralizer ({z} : Set G)))
    (S : Sylow 2 J)
    (hS : ∃ r : ℕ, 3 ≤ r ∧ Nonempty ((S : Subgroup J) ≃* QuaternionGroup (2 ^ (r - 2)))) :
    (classicalInvolutionWitness J → CFSG.Blueprint.OddLieType (genFittingFStar G) ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M11) ∧
    (classicalInvolutionTightlyEmbedded J → CFSG.Blueprint.OddLieType (genFittingFStar G) ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M11 ∨
      CFSG.Blueprint.NativeSporadic.IsSporadic (genFittingFStar G) .M12) :=
  models_of_named_inputs h.mfz h.core h.exc h.goldschmidt h.twin h.localOddCentral2A7
    h.stepReduction2A7 h.nonTight h.normalOddByQuaternion G hFnonab z hz J hzJ hJ S hS

theorem MilestoneInputs.order (h : MilestoneInputs)
    (G : Type) [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] [IsSimpleGroup F]
    (hFnonab : ∃ a b : F, a * b ≠ b * a)
    (hFstar : Subgroup.centralizer (F : Set G) = ⊥)
    (z : G) (hz : orderOf z = 2)
    (J : Subgroup G) (hzJ : z ∈ J) (hJ : IsSubnormal J (Subgroup.centralizer ({z} : Set G)))
    (S : Sylow 2 J)
    (hS : ∃ r : ℕ, 3 ≤ r ∧ Nonempty ((S : Subgroup J) ≃* QuaternionGroup (2 ^ (r - 2)))) :
    (classicalInvolutionWitness J →
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card F ∈ lieOrdersChar p) ∨ Nonempty (F ≃* M11)) ∧
    (classicalInvolutionTightlyEmbedded J →
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.card F ∈ lieOrdersChar p) ∨ Nonempty (F ≃* M11) ∨
        Nonempty (F ≃* classicalInvolutionM12)) :=
  order_of_named_inputs h.mfz h.core h.exc h.goldschmidt h.twin h.localOddCentral2A7
    h.stepReduction2A7 h.nonTight h.normalOddByQuaternion G F hFnonab hFstar z hz J hzJ hJ S hS

end CFSG.ClassicalInvolution.MilestoneAssembly

end

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Gold
open CFSG
open CFSG.Open
open CFSG.ClassicalInvolution
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Sylow 2 G}

public theorem mem_of_stronglyClosed_abelian_fstar [IsSimpleGroup (genFittingFStar G)]
    (hnab : ∃ a b : genFittingFStar G, a * b ≠ b * a) (hO : classicalInvolutionOddCore G = ⊥)
    (T : Sylow 2 G) {A : Subgroup G} (hAT : A ≤ (T : Subgroup G)) (hAab : IsMulCommutative A)
    (hcl : fusionStronglyClosed (A : Set G) (T : Subgroup G))
    (hFA : genFittingFStar G ≤ Subgroup.normalClosure (A : Set G)) {x : G}
    (hxT : x ∈ (T : Subgroup G)) (hxF : x ∈ genFittingFStar G) (hx2 : x * x = 1) : x ∈ A := by
  obtain ⟨-, hb, -⟩ := CFSG.Milestones.cl_lit_goldschmidt_strongly_closed_abelian G T A hAT hAab hcl
  set M : Subgroup G := Subgroup.normalClosure (A : Set G) with hM
  set F : Subgroup G := genFittingFStar G with hFdef
  have hMn : M.Normal := Subgroup.normalClosure_normal
  have hFn : F.Normal := Quasithin.G11.SzG11S.B5b.fstar_normal G
  have hO' : goldschmidtOddCore G = ⊥ := hO
  have hodd : goldschmidtOddCore ↥M = ⊥ :=
    CFSG.Goldschmidt.G310.goldschmidtOddCore_eq_bot_of_isSubnormal hO' hMn.isSubnormal
  set π := QuotientGroup.mk' (goldschmidtOddCore ↥M) with hπ
  have hπinj : Function.Injective π := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
    exact hodd
  set K : Subgroup (↥M ⧸ goldschmidtOddCore ↥M) := (F.subgroupOf M).map π with hK
  have hKn : K.Normal := (Subgroup.normal_subgroupOf).map π (QuotientGroup.mk'_surjective _)
  let e : ↥K ≃* ↥F :=
    (Subgroup.equivMapOfInjective (F.subgroupOf M) π hπinj).symm.trans
      (Subgroup.subgroupOfEquivOfLe hFA)
  have hKs : IsSimpleGroup ↥K := e.isSimpleGroup
  have hKnab : ∃ a b : ↥K, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hnab
    refine ⟨e.symm a, e.symm b, fun h' => hab (e.symm.injective ?_)⟩
    rw [map_mul, map_mul, h']
  obtain ⟨hquasi, -⟩ := CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hKnab
  have hcomp : IsComponentOf K ⊤ :=
    ⟨le_top, IsSubnormal.step le_top inferInstance (IsSubnormal.refl ⊤),
      Group.isPerfect_def.mp hquasi.1, hquasi.2.1⟩
  have hKE : K ≤ goldschmidtLayer (↥M ⧸ goldschmidtOddCore ↥M) := le_sSup hcomp
  set xm : ↥M := ⟨x, hFA hxF⟩ with hxm
  have hxK : π xm ∈ K := Subgroup.mem_map.mpr ⟨xm, Subgroup.mem_subgroupOf.mpr hxF, rfl⟩
  have hxsub : xm ∈ (T : Subgroup G).subgroupOf M := Subgroup.mem_subgroupOf.mpr hxT
  have hy2 : π xm ^ 2 = 1 := by
    have : xm ^ 2 = 1 := Subtype.ext (by simpa [sq] using hx2)
    rw [← map_pow, this, map_one]
  have hyc : π xm ∈ Subgroup.closure {u | u ∈ ((T : Subgroup G).subgroupOf M).map π ⊓
      goldschmidtLayer (↥M ⧸ goldschmidtOddCore ↥M) ∧ u ^ 2 = 1} :=
    Subgroup.subset_closure ⟨⟨Subgroup.mem_map.mpr ⟨xm, hxsub, rfl⟩, hKE hxK⟩, hy2⟩
  have hyA : π xm ∈ (A.subgroupOf M).map π := by
    rw [hb]
    exact Subgroup.mem_sup_right hyc
  obtain ⟨a, haA, hae⟩ := Subgroup.mem_map.1 hyA
  have hax : a = xm := hπinj hae
  have haA' : (a : G) ∈ A := Subgroup.mem_subgroupOf.1 haA
  rw [hax] at haA'
  exact haA'

end CFSG.CGT.PushingUpLit.SolKNA.R4.Gold
