module

public import CFSG.Quasithin.H13.GoldschmidtC137H6ToBase
public import CFSG.Quasithin.H13.GoldschmidtC137CPt1
public import CFSG.Quasithin.H13.GoldschmidtC137H6Pst
public import CFSG.Quasithin.EmptyFaithful.A38c5Aut
public import CFSG.Quasithin.H13.GoldschmidtC137S6Rst

public section

namespace CFSG.Quasithin.H13.U3.GC137

open Subgroup CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.QuasithinUnique CFSG.Quasithin.B3

variable {G : Type} [Group G]

namespace H6Ctx

variable [Finite G] {X T V L P : Subgroup G} (h : H6Ctx X T V L P)
include h

theorem R_le_N : pCoreOf 2 P ≤ normalizer (V : Set G) :=
  h.toBase.R_le_N

theorem R_le_X : pCoreOf 2 P ≤ X :=
  h.toBase.R_le_X

end H6Ctx

namespace H6Frame

variable [Finite G] {X T V L P : Subgroup G} {h : H6Ctx X T V L P} (F : H6Frame h)

theorem pstar_cases (hPpg : IsPGroup 2 ↥(P ⊓ centralizer (V : Set G)))
    (hPmax : ∀ K : Subgroup (MulAut (IntMod V h.hVe)), autI h.hVe P ≤ K → K ≤ autI h.hVe X →
      K = autI h.hVe P ∨ K = autI h.hVe X)
    (hPne : autI h.hVe P ≠ autI h.hVe X) :
    (autI h.hVe P = H1.map F.ρ ∧ autI h.hVe (pCoreOf 2 P) = R1.map F.ρ) ∨
      (autI h.hVe P = H2.map F.ρ ∧ autI h.hVe (pCoreOf 2 P) = R2.map F.ρ) := by
  have hR : autI h.hVe (pCoreOf 2 P) = pCoreOf 2 (autI h.hVe P) :=
    A38c5.autI_pCoreOf h.hVe (h.hPX.le.trans h.hXN) hPpg
  rw [hR]
  rcases F.autI_P_cases hPmax hPne with hP | hP
  · left
    refine ⟨hP, ?_⟩
    rw [hP, LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi.pCoreOf_map_injective 2 F.ρ F.inj, pCoreOf_H1]
  · right
    refine ⟨hP, ?_⟩
    rw [hP, LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi.pCoreOf_map_injective 2 F.ρ F.inj, pCoreOf_H2]

theorem point_J_cases (hP : autI h.hVe P = H1.map F.ρ)
    (hR : autI h.hVe (pCoreOf 2 P) = R1.map F.ρ)
    (hJ : ¬ thompsonJ (pCoreOf 2 P) ≤ centralizer (V : Set G)) :
    autI h.hVe (thompsonJ (pCoreOf 2 P)) = Z1.map F.ρ ∨
      autI h.hVe (thompsonJ (pCoreOf 2 P)) = R1.map F.ρ :=
  F.toC137B.point_J_cases hP hR hJ

theorem point_no_strong (hR : autI h.hVe (pCoreOf 2 P) = R1.map F.ρ) :
    ∀ B, ¬ IsStrongFFStarOffender (autI h.hVe (pCoreOf 2 P)) B :=
  F.toC137B.point_no_strong hR

end H6Frame

end CFSG.Quasithin.H13.U3.GC137
