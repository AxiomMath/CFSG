
module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatRows
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatIncl
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatOfFacts
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHeCertificateBase
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicHe
import all CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicHe
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
public import Certificates.Data.CFSGNative.He.Certificate
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHeKInputs
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatCore
public import CFSG.Quasithin.EmptyFaithful.S151S9TThreeDFact
public import Certificates.Certificate4141
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicBase
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRep
public import CFSG.Sporadic.He
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicHeInputs
import Certificates.Kernel.LocalQT.Base.C4141
import Certificates.Kernel.LocalQT.Base.C4141H

public section

namespace CFSG.QuasithinUnique.Ch1.SporLat.He

open CFSG.QuasithinUnique.K1.SporadicPerm
open CFSG.Open (pCoreOf)

theorem he_delta_valid : PtValid 8330 heDelta := by decide

theorem he_ta
    : (tab 8330 (CFSG.Sporadic.He.a : CFSG.Sporadic.He.J)).toArray = heTa := by
  have : tab 8330 (CFSG.Sporadic.He.a : CFSG.Sporadic.He.J) = heTa.toList := by
    rw [tab_eq_of_rep (n := 8330) _ (CFSG.Sporadic.He.a : CFSG.Sporadic.He.J)
      CFSG.Sporadic.He.rep_alpha]
    simp [heTa, CFSG.Sporadic.He.orb]
  rw [this, Array.toArray_toList]

theorem he_tb
    : (tab 8330 (CFSG.Sporadic.He.b : CFSG.Sporadic.He.J)).toArray = heTb := by
  have : tab 8330 (CFSG.Sporadic.He.b : CFSG.Sporadic.He.J) = heTb.toList := by
    rw [tab_eq_of_rep (n := 8330) _ (CFSG.Sporadic.He.b : CFSG.Sporadic.He.J)
      CFSG.Sporadic.He.rep_beta]
    simp [heTb, CFSG.Sporadic.He.orb]
  rw [this, Array.toArray_toList]

theorem he_cert' : BaseCertS 8330 heB
    (slpTabsA (tab 8330 (CFSG.Sporadic.He.a : CFSG.Sporadic.He.J)).toArray
      (tab 8330 (CFSG.Sporadic.He.b : CFSG.Sporadic.He.J)).toArray heProg) heQp
    170 249 253 251 255 heEnum.1 heEnum.2.1 heEnum.2.2 10 := by
  rw [he_ta, he_tb]
  have : slpTabsA heTa heTb heProg = heSLP := by simp [heSLP]
  rw [this]
  exact KD.LQT.C4141.cert

@[expose] noncomputable def heSg : List CFSG.Sporadic.He.J :=
  heQp.map fun p => (slpElts CFSG.Sporadic.He.a CFSG.Sporadic.He.b heProg).getD p.1 1

theorem he_sGens :
    genTabs 8330 heSg = heSTabsC ∧ Nat.card (Subgroup.closure {x | x ∈ heSg}) = 2 ^ 10 := by
  have := sGens_of_baseCertS (n := 8330) heB he_base_lt he_base_property CFSG.Sporadic.He.a
    CFSG.Sporadic.He.b heProg KD.LQT.C4141.valid heQp 170 249 253 251 255 heEnum.1 heEnum.2.1
    heEnum.2.2 10 he_cert'
  refine ⟨?_, this.2⟩
  rw [heSg, this.1, he_ta, he_tb]
  rfl

theorem heLatK_mw_size : heLatK.mw.size = 11 := rfl

@[expose] noncomputable def heCtx
    (hHe : HeOverFacts)
    : LatCtx CFSG.Sporadic.He.J 8330 (List ℕ) :=
  LatCtx.ofFacts ptLab (PtValid 8330) ptLab_lawful heDelta he_delta_valid CFSG.Sporadic.He.a
    CFSG.Sporadic.He.b heTa heTb he_ta he_tb CFSG.Sporadic.He.closure_ab heLatK heSg 10
    he_sGens.1 he_sGens.2 3935925 (by rw [KD.HeDc.he_card, mul_comm]) hHe.facts.1 hHe.facts.2.2.2.1
    (fun Z hZ => by
      obtain ⟨j, hj, e⟩ := hHe.facts.2.2.2.2 Z hZ
      exact ⟨j, by rw [heLatK_mw_size]; exact hj, e⟩)

section Cert

variable (hHe : HeOverFacts)

theorem he_D_Om : (heCtx hHe).D.Om = heLatK.Om := rfl

theorem he_D_mt : (heCtx hHe).D.mt = heLatK.mt := rfl

theorem he_D_mw : (heCtx hHe).D.mw = heLatK.mw := rfl

theorem he_D_sTabs : (heCtx hHe).D.sTabs = heLatK.sTabs := rfl

theorem he_orbit_card : (heCtx hHe).D.O.lbl.size = 3935925 := LatCtx.ofFacts_O_size ..

theorem he_Om_map :
    (heCtx hHe).D.Om.map (fun o => o.lbl.size) = #[1, 3, 9, 135, 135, 9, 3, 21, 3, 9, 3] := by
  rw [he_D_Om hHe]
  simp only [heLatK, List.map_toArray, List.map_cons, List.map_nil]
  rfl

theorem he_o2OK : O2OK ptAct (heCtx hHe).D heOtK := by
  have h := hHe.facts.2.1
  unfold O2OK at h ⊢
  rw [he_D_mw hHe, he_D_Om hHe, he_D_sTabs hHe]
  exact h

theorem he_mw_lit : (heCtx hHe).D.mw = heMwLit := rfl

theorem he_labels2 : ∀ x ∈ (heCtx hHe).D.Om[2]!.lbl.toList, x ∈ heLabels2 := by
  rw [he_D_Om hHe]
  decide

theorem he_labels7 : ∀ x ∈ (heCtx hHe).D.Om[7]!.lbl.toList, x ∈ heLabels7 := by
  rw [he_D_Om hHe]
  decide

end Cert

theorem he_J
    (hHe : HeOverFacts) : (heCtx hHe).J = 11 := by
  unfold LatCtx.J
  rw [he_D_mw hHe, heLatK_mw_size]

theorem he_complete
    (hHe : HeOverFacts)
    : ∀ Z : Subgroup CFSG.Sporadic.He.J, (heCtx hHe).S ≤ Z →
    ∃ j ≤ 11, Z = memberOrTop 11 (heCtx hHe).Y j := by
  intro Z hZ
  obtain ⟨j, hj, rfl⟩ := (heCtx hHe).complete Z hZ
  rw [he_J hHe] at hj ⊢
  exact ⟨j, hj, by simp⟩

theorem he_card_S
    (hHe : HeOverFacts)
    : Nat.card (heCtx hHe).S = 1024 := by
  rw [(heCtx hHe).S_card]; rfl

theorem he_Om_size
    (hHe : HeOverFacts)
    (j : ℕ) (hj : j < 11) :
    (heCtx hHe).D.Om[j]!.lbl.size = #[1, 3, 9, 135, 135, 9, 3, 21, 3, 9, 3][j]! := by
  rw [he_D_Om hHe]
  interval_cases j <;> rfl

theorem he_Ot_size (j : ℕ) (hj : j < 11) :
    heOtK[j]!.lbl.size = #[1, 2, 4, 16, 16, 4, 2, 8, 2, 4, 2][j]! := by
  interval_cases j <;> rfl

theorem he_member_card
    (hHe : HeOverFacts)
    (j : ℕ) (hj : j < 11) :
    Nat.card ((heCtx hHe).Y j) = #[1, 3, 9, 135, 135, 9, 3, 21, 3, 9, 3][j]! * 1024 := by
  have h1 : j < (heCtx hHe).J := by rw [he_J hHe]; exact hj
  rw [(heCtx hHe).Y_card h1, he_Om_size hHe j hj]
  rfl

theorem he_Y_le_iff
    (hHe : HeOverFacts)
    {j jj : ℕ} (hj : j < 11) (hjj : jj < 11) :
    (heCtx hHe).Y j ≤ (heCtx hHe).Y jj ↔ jj ∈ heIncl[j]! :=
  hHe.facts.2.2.1 j hj jj hjj

def heMems : List Mem :=
  [⟨1024, 1024, 1024⟩, ⟨3072, 512, 3072⟩, ⟨9216, 256, 9216⟩, ⟨138240, 64, 138240⟩,
    ⟨138240, 64, 138240⟩, ⟨9216, 256, 9216⟩, ⟨3072, 512, 3072⟩, ⟨21504, 128, 21504⟩,
    ⟨3072, 512, 3072⟩, ⟨9216, 256, 9216⟩, ⟨3072, 512, 3072⟩]

theorem he_rows_default
    (hHe : HeOverFacts)
    : (List.range 11).map (defaultRow 10 (heCtx hHe).D heOtK) = heMems := by
  have h : (List.range 11).map (defaultRow 10 (heCtx hHe).D heOtK) =
      (List.range 11).map fun j => (⟨#[1, 3, 9, 135, 135, 9, 3, 21, 3, 9, 3][j]! * 2 ^ 10,
        2 ^ 10 / #[1, 2, 4, 16, 16, 4, 2, 8, 2, 4, 2][j]!,
        #[1, 3, 9, 135, 135, 9, 3, 21, 3, 9, 3][j]! * 2 ^ 10⟩ : Mem) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [defaultRow, he_Om_size hHe j hj', he_Ot_size j hj']
  rw [h]
  rfl

theorem he_row
    (hHe : HeOverFacts)
    (j : ℕ) (hj : j < 11) : ∃ m ∈ heMems, MemStmt ((heCtx hHe).Y j) m := by
  refine (heCtx hHe).rows_of_default (Ot := heOtK) (he_o2OK hHe) heMems ?_ j
    (by rw [he_J hHe]; exact hj)
  rw [he_J hHe]
  exact he_rows_default hHe

theorem he_S_sylow
    (hHe : HeOverFacts)
    : IsSylowTwoOf (heCtx hHe).S ⊤ := by
  refine K1.isSylowTwoOf_top_iff.mpr ⟨(heCtx hHe).S_isPGroup, ?_⟩
  have h1 := Subgroup.card_mul_index (heCtx hHe).S
  rw [(heCtx hHe).S_card, KD.HeDc.he_card] at h1
  have h2 : (heCtx hHe).S.index = 3935925 := by
    have : (heCtx hHe).k = 10 := rfl
    rw [this] at h1
    omega
  rw [h2]
  norm_num

open CFSG.Blueprint.NativeSporadic in
theorem he_overgroups
    (hHe : HeOverFacts)
    {X : Type} [Group X] [Finite X] (hX : Nonempty (X ≃* Carrier .He))
    {T Y : Subgroup X} (hT : IsSylowTwoOf T ⊤) (hTY : T ≤ Y) :
    Y = ⊤ ∨ ∃ m ∈ heMems, Nat.card Y = m.order ∧ Nat.card (pCoreOf 2 Y) = m.o2 ∧
      ∀ (N : Subgroup Y) [N.Normal], IsPGroup 2 (Y ⧸ N) → Nat.card (Y ⧸ N) ≤ m.quot2 := by
  obtain ⟨e⟩ := hX
  have hX' : Nonempty (X ≃* CFSG.Sporadic.He.J) := ⟨e.trans CFSG.Sporadic.He.heEquivJ⟩
  have hall : ∀ Z : Subgroup CFSG.Sporadic.He.J, (heCtx hHe).S ≤ Z →
      ∃ j ≤ 11, Z = memberOrTop 11 (heCtx hHe).Y j := he_complete hHe
  exact overgroups_of_lattice (heCtx hHe).S (he_S_sylow hHe) 11 (heCtx hHe).Y heMems hall
    (fun j hj => he_row hHe j hj) hX' hT hTY

end CFSG.QuasithinUnique.Ch1.SporLat.He
