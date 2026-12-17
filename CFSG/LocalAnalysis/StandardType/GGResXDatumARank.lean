module

public import CFSG.LocalAnalysis.StandardType.GGResXDatumA
public import CFSG.LocalAnalysis.StandardType.GGResHdRoNarrowDefs
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem ggResXDatumA_core_L (hT : GGTBTorANarrow) (hLift : GGTBTorLiftADepRows) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs L) :
    ∃ (lab : LargeEvenLabel) (hN : Bs ≤ Subgroup.normalizer (L : Set G)),
      LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥L ⧸ Subgroup.center ↥L) ∧
        (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
        p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
        GGTorusTorData (ggTorM lab) lab.rank (CartanMatrix.A lab.rank)
          (CoxeterMatrix.A lab.rank) ↥L (ggGamma L hN).range := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := hH.1.1.2.2.2.2.2.1.2.1
  obtain ⟨hperf, lab, hlab, hraw⟩ := h
  have hHas : GGHasLabel lab (↥L ⧸ Subgroup.center ↥L) :=
    largeEvenRawDatum_mono (fun R _ I F hQ => by
      obtain ⟨-, -, θ, -⟩ := hQ
      exact ⟨θ⟩) hraw
  obtain ⟨R₀, _instR₀, I₀, F₀, hQ0⟩ := largeEvenRawDatum_exists hraw
  obtain ⟨-, -, θ0, hBody0⟩ := hQ0
  obtain ⟨hP, -, -⟩ := hBody0
  have hWl : LargeEvenLabelAll lab (fun R _ I _ =>
      GGTorusTorW p (lab.rank - 1 - ggTorEnn p lab) (ggTorM lab) lab.rank
        (CartanMatrix.A lab.rank) (CoxeterMatrix.A lab.rank) R I) :=
    hT p hp hp2 lab hlab hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hLl : LargeEvenLabelAll lab (fun R _ _ _ =>
      GGTorusLift p (lab.rank - 1 - ggTorEnn p lab) R) :=
    hLift p hp hp2 lab hlab hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hBoth := largeEvenLabelAll_and hWl hLl
  obtain ⟨R, _instR, I, F, hQ, hWtor, hlift⟩ := largeEvenRawDatum_exists (hBoth _ hraw)
  obtain ⟨-, -, θ, hP', hN, hBsI⟩ := hQ
  have hTB := ggTorusTBGroup_of_L hH.1 hperf θ hN
    (fun b hb => ggLAut_mem_of_induces L θ hN hBsI hb) hlift
  refine ⟨lab, hN, hlab, hHas, hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2, ?_⟩
  exact hWtor ↥L (ggQuotHom θ) (ggGamma L hN).range hTB

theorem ggResXDatumA_core_K (hT : GGTBTorANarrow) (hLift : GGTBTorLiftADepRows) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs K) :
    ∃ (lab : LargeEvenLabel) (hN : Bs ≤ Subgroup.normalizer (K : Set G)),
      LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥K ⧸ Subgroup.center ↥K) ∧
        (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
        p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
        GGTorusTorData (ggTorM lab) lab.rank (CartanMatrix.A lab.rank)
          (CoxeterMatrix.A lab.rank) ↥K (ggGamma K hN).range := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := hH.1.1.2.2.2.2.2.1.2.1
  obtain ⟨hperf, lab, hlab, hraw⟩ := h
  have hHas : GGHasLabel lab (↥K ⧸ Subgroup.center ↥K) :=
    largeEvenRawDatum_mono (fun R _ I F hQ => by
      obtain ⟨-, -, θ, -⟩ := hQ
      exact ⟨θ⟩) hraw
  obtain ⟨R₀, _instR₀, I₀, F₀, hQ0⟩ := largeEvenRawDatum_exists hraw
  obtain ⟨-, -, θ0, hBody0⟩ := hQ0
  obtain ⟨hP, -, -⟩ := hBody0
  have hWl : LargeEvenLabelAll lab (fun R _ I _ =>
      GGTorusTorW p (lab.rank - 1 - ggTorEnn p lab) (ggTorM lab) lab.rank
        (CartanMatrix.A lab.rank) (CoxeterMatrix.A lab.rank) R I) :=
    hT p hp hp2 lab hlab hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hLl : LargeEvenLabelAll lab (fun R _ _ _ =>
      GGTorusLift p (lab.rank - 1 - ggTorEnn p lab) R) :=
    hLift p hp hp2 lab hlab hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hBoth := largeEvenLabelAll_and hWl hLl
  obtain ⟨R, _instR, I, F, hQ, hWtor, hlift⟩ := largeEvenRawDatum_exists (hBoth _ hraw)
  obtain ⟨-, -, θ, hP', hN, hBsI⟩ := hQ
  have hnb : GGNbr p B x D J y K := hH.2.2.2.2.1
  have hTB := ggTorusTBGroup_of_nbr hH.1 hnb hperf θ hN
    (fun b hb => ggLAut_mem_of_induces K θ hN hBsI hb) hlift
  refine ⟨lab, hN, hlab, hHas, hP'.1, hP'.2.1, hP'.2.2.1, hP'.2.2.2, ?_⟩
  exact hWtor ↥K (ggQuotHom θ) (ggGamma K hN).range hTB


theorem ggResXDatumA_of_tbTorA_rank (hT : GGTBTorANarrow) (hLift : GGTBTorLiftADepRows) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs L) :
    ∃ lab : LargeEvenLabel, LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥L ⧸ Subgroup.center ↥L) ∧
      (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧ p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
      GGResXDatumA p Bs L lab.rank := by
  have hBs : IsElemAbelian p Bs := hH.1.tableB_facts.2.1
  have hS : ∀ g ∈ Subgroup.centralizer (Bs : Set G), g ^ p = 1 → g ∈ Bs := hH.1.2.1.2.2.2
  obtain ⟨lab, hN, hlab, hHas, htag, hrank, hdvd, hdvdM, hTor⟩ :=
    ggResXDatumA_core_L hT hLift hH h
  exact ⟨lab, hlab, hHas, htag, hrank, hdvd, hdvdM,
    l05nTA_datum_of_torData hH.1.1.2.2.2.2.2.1.2.1 (l05nPlB1_odd_ggTorM hlab) hdvdM hBs hS hN
      (ggResII_isWeyl_A (by omega)) (ggIntCartan_A lab.rank) hTor⟩

theorem ggResXDatumA_of_tbTor_rank (hT : GGTBTorAll) (hLift : GGTBTorLiftRows) {G : Type} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs L) :
    ∃ lab : LargeEvenLabel, LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥L ⧸ Subgroup.center ↥L) ∧
      (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧ p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
      GGResXDatumA p Bs L lab.rank := by
  exact ggResXDatumA_of_tbTorA_rank (ggTBTorANarrow_of_all hT) (ggTBTorLiftADepRows_of_rows hLift)
    hH h

theorem ggResXDatumA_of_tbTorA_rank_K (hT : GGTBTorANarrow) (hLift : GGTBTorLiftADepRows)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs K) :
    ∃ lab : LargeEvenLabel, LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥K ⧸ Subgroup.center ↥K) ∧
      (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧ p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
      GGResXDatumA p Bs K lab.rank := by
  have hBs : IsElemAbelian p Bs := hH.1.tableB_facts.2.1
  have hS : ∀ g ∈ Subgroup.centralizer (Bs : Set G), g ^ p = 1 → g ∈ Bs := hH.1.2.1.2.2.2
  obtain ⟨lab, hN, hlab, hHas, htag, hrank, hdvd, hdvdM, hTor⟩ :=
    ggResXDatumA_core_K hT hLift hH h
  exact ⟨lab, hlab, hHas, htag, hrank, hdvd, hdvdM,
    l05nTA_datum_of_torData hH.1.1.2.2.2.2.2.1.2.1 (l05nPlB1_odd_ggTorM hlab) hdvdM hBs hS hN
      (ggResII_isWeyl_A (by omega)) (ggIntCartan_A lab.rank) hTor⟩

theorem ggResXDatumA_of_tbTor_rank_K (hT : GGTBTorAll) (hLift : GGTBTorLiftRows) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (h : GGInnerDiagOnLabel (fun p lab => (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧
      p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab) p Bs K) :
    ∃ lab : LargeEvenLabel, LargeEvenInLambda2 lab ∧ GGHasLabel lab (↥K ⧸ Subgroup.center ↥K) ∧
      (lab.tag = .A ∨ lab.tag = .twA) ∧ 6 ≤ lab.rank ∧ p ∣ lab.rank + 1 ∧ p ∣ ggTorM lab ∧
      GGResXDatumA p Bs K lab.rank := by
  exact ggResXDatumA_of_tbTorA_rank_K (ggTBTorANarrow_of_all hT)
    (ggTBTorLiftADepRows_of_rows hLift) hH h

end CFSG.StandardType
