module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.QuasithinUnique.EscapingLocalAux
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Background.C4Defs
public import CFSG.Quasithin.EmptyFaithful.S153H32
public import CFSG.Quasithin.EmptyFaithful.SBc11Ctx
public import CFSG.Quasithin.Vol2.Ch12Sec2OrbitG2Cert
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.SzC4

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin CFSG.Quasithin.SBc11
open scoped commutatorElement

section Basic

variable {G : Type} [Group G] [Finite G] {T Mc M V₁ V₂ Yp I L : Subgroup G} {t : G}

theorem s8_Q_le_S (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) : c134Q I L ≤ Sgp153 T V₁ := by
  obtain ⟨-, hLI, -, -, hsyl, -⟩ := ctx_basic c
  have hQP : c134Q I L ≤ pCoreOf 2 I :=
    Subgroup.le_normalizer_iff_commutator_le_left.mp (hLI.trans (le_normalizer_pCoreOf 2 I))
  exact hQP.trans (EscapingLocal.pCoreOf_le_of_isSylowTwoOf hsyl)

theorem s8_I_le_normalizer_Q (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) :
    I ≤ Subgroup.normalizer (c134Q I L : Set G) := fun _ hg =>
  cf_mem_normalizer_commutator (le_normalizer_pCoreOf 2 I hg) ((ctx_basic c).2.2.1 hg)

theorem s8_pCore_L_le (c : Ctx15331 T Mc M V₁ V₂ Yp I L t) : pCoreOf 2 L ≤ pCoreOf 2 I := by
  obtain ⟨-, hLI, hIL, -, -, -⟩ := ctx_basic c
  exact le_pCoreOf_of_le_normalizer 2 ((pCoreOf_le 2 L).trans hLI)
    (fun _ hg => normalizer_le_normalizer_pCoreOf 2 L (hIL hg)) (pCoreOf_isPGroup 2 L)

omit [Finite G] in
theorem s8_sq_eq_one_of_isE2 {n : ℕ} {X : Type} [Group X] (h : IsE2 n X) (x : X) :
    x * x = 1 := by
  obtain ⟨e⟩ := h
  rw [← pow_two]
  apply e.injective
  rw [map_pow, map_one]
  ext i
  simp [show (2 : ZMod 2) = 0 from by decide]

end Basic

end CFSG.Quasithin.SzC4
