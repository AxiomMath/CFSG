module

public import CFSG.ClassicalInvolution.AschTight.S19QSec
public import CFSG.ClassicalInvolution.AschTight.S19BFus
public import CFSG.ClassicalInvolution.AschTight.S19BCtl
public import CFSG.ClassicalInvolution.AschTight.S19CTop
public import CFSG.ClassicalInvolution.AschTight.S1911SecE
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

public section

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S19Q

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77

variable {G : Type} [Group G] [Finite G]

variable {p f : ℕ} [Fact p.Prime] [IsSimpleGroup G] {K : Subgroup G} {z : G} {S : Sylow 2 G}
  {W L : Subgroup G} {t : G} {V : Subgroup G}

theorem section_inputs_of_mem_sec19BPrime (hd : Sec19DataT p f K z S W L t V) {x : G}
    (hx : x ∈ S19B.sec19BPrime K S W L) (hx1 : x ≠ 1) :
    ∃ hzx : z ∈ Subgroup.centralizer ({x} : Set G),
      IsClassicalMember p f (S1911.perfectCoreIn K x) ⟨z, hzx⟩ ∧
      HypOmegaMod p f (S1911.conjFamily (S1911.perfectCoreIn K x)) ∧
      Disconnected.DEdgeless (S1911.conjFamily (S1911.perfectCoreIn K x)) ∧
      Nat.card ↥(Subgroup.centralizer ({x} : Set G)) < Nat.card G ∧
      (⊤ : Subgroup (↥(S1911.conjGen (S1911.perfectCoreIn K x)) ⧸
        classicalInvolutionOddCore ↥(S1911.conjGen (S1911.perfectCoreIn K x)))) ∉
        oddQuotientFamily (restrictFamily (S1911.conjFamily (S1911.perfectCoreIn K x))
          (S1911.conjGen (S1911.perfectCoreIn K x))) := by
  obtain ⟨⟨⟨hxS, hxR⟩, hxW⟩, hxL⟩ := hx
  have hd0 := hd.toSec19Data
  have h5 : 5 ≤ p ^ f := hd0.tight.branch.five
  have hx2 : IsPGroup 2 (Subgroup.zpowers x) := S.isPGroup.to_le (Subgroup.zpowers_le.mpr hxS)
  have hxK : x ∈ centralizerModOdd ⊤ K := S19B.mem_centralizerModOdd_K hd hxS hxR
  have hzx : z ∈ Subgroup.centralizer ({x} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp (hd0.hSz hxS)).symm
  have hmem : IsClassicalMember p f (S1911.perfectCoreIn K x) ⟨z, hzx⟩ :=
    isClassicalMember_perfectCore_of_cStar hd0 hx2 hxK hzx
  obtain ⟨g, hgx, hgz⟩ := S19B.exists_conj_eq_t_of_centralizes hd hxS hxR hxW hxL
  have hgC : g ∈ Subgroup.centralizer ({x} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr hgx
  have htS : t ∈ (S : Subgroup G) := hd.hWS (hd.leW hd.memT)
  have htz := Subgroup.mem_centralizer_singleton_iff.mp (hd0.hSz htS)
  exact ⟨hzx, hmem, S1911.hypOmegaMod_conjFamily hd0 hzx hmem,
    S1911.dEdgeless_conjFamily hd0 h5 hzx hmem,
    card_centralizer_lt hd0.tight.branch.nonabelian hx1,
    S19C.top_not_mem_secFamily hd0 hzx (Subgroup.mem_subgroupOf.mp hmem.mem)
      ⟨g, hgC⟩ (by rw [hgz]; exact hd.ne) (by rw [hgz]; exact htz)⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.S19Q
