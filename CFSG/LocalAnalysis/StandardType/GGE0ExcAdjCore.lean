module

public import CFSG.LocalAnalysis.StandardType.GGE0ModelFrame
public import CFSG.LocalAnalysis.StandardType.GGE0ExcNoSuzukiRee
public import CFSG.LocalAnalysis.StandardType.GGE0MarkBridge
public import CFSG.LocalAnalysis.StandardType.GGE0ExcAdjNormal
public import CFSG.LocalAnalysis.StandardType.GGE0ExcAdjAct
public import CFSG.LieType.Chevalley.AdjointCenter
public import CFSG.LocalAnalysis.GLTheoremA.CatA.T171ShapeFamInBCDCharTwo

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem ggE0Model_adjointGroup
    {τ : Tag} (hτ : τ = .F4 ∨ τ = .E7 ∨ τ = .E8)
    (hS2 : ExcNoSuzukiReeAdj τ) (K : Type) [Field K] [Finite K] [CharP K 2]
 :
    GGE0Model ↥(adjointGroup τ K)
      (MulAut.conj : ↥(adjointGroup τ K) →* MulAut ↥(adjointGroup τ K)).range := by
  intro p β E hp hp2 hβ1 hβp hβI hEI hEexp hEβ X hX
  have hcenter : Subgroup.center ↥(adjointGroup τ K) = ⊥ :=
    CFSG.LieType.Chevalley.center_adjointGroup_eq_bot (K := K)
  have hker : (MulAut.conj : ↥(adjointGroup τ K) →* MulAut ↥(adjointGroup τ K)).ker =
      Subgroup.center ↥(adjointGroup τ K) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h y
      have hy : g * y * g⁻¹ = y := by
        rw [← MulAut.conj_apply, h, MulAut.one_apply]
      calc y * g = (g * y * g⁻¹) * g := by rw [hy]
        _ = g * y := by group
    · intro h
      refine MulEquiv.ext fun y => ?_
      rw [MulAut.conj_apply, ← h y, mul_assoc, mul_inv_cancel, mul_one, MulAut.one_apply]
  have hcj : Function.Injective
      (MulAut.conj : ↥(adjointGroup τ K) →* MulAut ↥(adjointGroup τ K)) := by
    rw [← MonoidHom.ker_eq_bot_iff, hker, hcenter]
  obtain ⟨s, hs⟩ := hβI
  have hs1 : s ≠ 1 := by
    intro h
    exact hβ1 (by rw [← hs, h, map_one])
  have hsp : s ^ p = 1 := by
    apply hcj
    rw [map_pow, hs, hβp, map_one]
  let E' : Subgroup ↥(adjointGroup τ K) := E.comap MulAut.conj
  let X' : Subgroup ↥(adjointGroup τ K) := X.comap MulAut.conj
  have hEeq : E'.map MulAut.conj = E := Subgroup.map_comap_eq_self hEI
  have hXle : X ≤ (MulAut.conj : ↥(adjointGroup τ K) →* MulAut ↥(adjointGroup τ K)).range :=
    hX.1.trans inf_le_left
  have hXeq : X'.map MulAut.conj = X := Subgroup.map_comap_eq_self hXle
  have hE'exp : ∀ ε ∈ E', ε ^ p = 1 := by
    intro ε hε
    apply hcj
    rw [map_pow, hEexp (MulAut.conj ε) hε, map_one]
  have hE'cent : E' ≤ Subgroup.centralizer {s} := by
    intro ε hε
    have h1 : Commute (MulAut.conj ε) β :=
      Subgroup.mem_centralizer_singleton_iff.mp (hEβ hε)
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    apply hcj
    simpa only [map_mul, hs] using h1.eq
  have hcent : (MulAut.conj : ↥(adjointGroup τ K) →* MulAut ↥(adjointGroup τ K)).range ⊓
      Subgroup.centralizer {β} = (Subgroup.centralizer {s}).map MulAut.conj := by
    rw [← hs]
    ext x
    constructor
    · rintro ⟨hxr, hxc⟩
      obtain ⟨w, hw⟩ := hxr
      rw [← hw] at hxc ⊢
      refine ⟨w, Subgroup.mem_centralizer_singleton_iff.mpr ?_, rfl⟩
      rw [commute_iff_eq]
      apply hcj
      simpa only [map_mul] using (Subgroup.mem_centralizer_singleton_iff.mp hxc).eq
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      rw [commute_iff_eq, ← map_mul, ← map_mul,
        (Subgroup.mem_centralizer_singleton_iff.mp hw).eq]
  have hX'map : IsComponentOf (X'.map MulAut.conj)
      ((Subgroup.centralizer {s}).map MulAut.conj) := by
    rw [hXeq, ← hcent]
    exact hX
  have hX' : IsComponentOf X' (Subgroup.centralizer {s}) :=
    isComponentOf_of_map_map MulAut.conj hcj X' (Subgroup.centralizer {s}) hX'map
  have hN : E' ≤ Subgroup.normalizer (X' : Set ↥(adjointGroup τ K)) :=
    hE'cent.trans (ggE0_adjoint_normalizes hτ hp hp2 hs1 hsp hX')
  have hS2' : LargeEvenMarking ↥X' (fun _ _ _ _ _ _ => True) →
      LargeEvenMarking ↥X' (fun lab _ _ _ _ _ => GGChevStTag lab) :=
    fun hm => hS2 K p hp hp2 s hsp X' hX' hm
  have hI' : LargeEvenMarking ↥X' (fun _ _ _ _ _ _ => True) →
      ∀ ε ∈ E', CFSG.LocalAnalysis.GLTheoremA.S10.InnDiagOn 2 (Subgroup.zpowers ε) X' :=
    fun hm ε hε => ggE0_adjoint_innDiagOn hτ hp hp2 hs1 hsp (hE'exp ε hε) (hE'cent hε) hX' hm
  have hconcl' : GGE0Concl E' X' :=
    ggE0Concl_of_innDiagOn_family (G := ↥(adjointGroup τ K)) hp hp2 hE'exp hN hS2' hI'
  rw [← hEeq, ← hXeq]
  exact (ggE0Concl_map_iff_tmp MulAut.conj hcj E' X').mpr hconcl'

end CFSG.StandardType
