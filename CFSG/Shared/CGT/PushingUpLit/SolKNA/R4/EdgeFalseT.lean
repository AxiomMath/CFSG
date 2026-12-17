module

public import CFSG.CGT.PushingUpLit.SolKNA.R4.RonanResE3S3Defs
import CFSG.CGT.PushingUpLit.SolKNA.R4.EdgeFalseT

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.RonanRes
open CFSG
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TC.Graph
open scoped commutatorElement
variable {r : ℕ} {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y} {J : Subgroup Y} {u : Y}

public theorem _root_.CFSG.CGT.PushingUpLit.SolKNA.R4.RonanRes.E3FrameR.exists_secClsR (hF : E3FrameR r n R S t J u)
    (htu : t ∈ Subgroup.centralizer ({u} : Set Y))
    (ht : (⟨t, htu⟩ : Subgroup.centralizer ({u} : Set Y)) ∈ secH R u) :
    ∃ Sq : Sylow 2 ↥(secR R u), TightDatum (secR R u) Sq (E3.secT htu ht) ∧
      TightClsR r (SecQ R u) (secR R u) Sq (E3.secT htu ht) := by
  have hd := hF.large.datum
  have hq := hF.large.cls.1
  have hJ := hF.maxAdj.1.2
  obtain ⟨-, hu2, hut, -, huK, -⟩ := hd.edge_involution hJ hF.inv
  have hcomm : ∀ r ∈ R, ⁅u, r⁆ ∈ oddCoreImg R := (hd.act_eq_one_iff hut).mp huK
  have huN : u ∈ Subgroup.normalizer (R : Set Y) := hd.le_normalizer hut
  have huC : u ∈ centralizerModOdd ⊤ R :=
    ⟨Subgroup.mem_top u, huN, mem_normalizer_oddCore_of_mem_normalizer huN, hcomm⟩
  obtain ⟨S', hS'⟩ := hd.exists_sylow_le_centralizer
    (RankThree.GF2n.Stroth80.isPGroup_two_zpowers_of_sq hu2) (Subgroup.zpowers_le.mpr huC)
  have hS'u : (S' : Subgroup R).map R.subtype ≤ Subgroup.centralizer ({u} : Set Y) :=
    hS'.trans (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers u)))
  obtain ⟨S₁, hd₁, ⟨e₁⟩⟩ := (hd.ofSylow S').restrict hS'u
  have hq' : Nonempty (↥(S₁ : Subgroup (R.subgroupOf (Subgroup.centralizer ({u} : Set Y)))) ≃*
      QuaternionGroup (2 ^ (r - 2))) := ⟨e₁.trans ((Sylow.equiv S' S).trans hq.some)⟩
  obtain ⟨_ht, S₂, hd₂, -, hcls⟩ := exists_clsR_subnormalClosure hd₁ hq'
  exact ⟨_, OddQ.datum hd₂ (CFSG.ComponentClassification.OddCore.odd_card _), hcls⟩

end CFSG.CGT.PushingUpLit.SolKNA.R4.RonanRes
