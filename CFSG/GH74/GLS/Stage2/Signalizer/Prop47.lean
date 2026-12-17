module

import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank
public import CFSG.GH74.GLS.Stage2.Local.Basic
public import CFSG.GH74.GLS.Stage2.Signalizer.Stmt42
import CFSG.Shared.GH74.GLS.Stage2.Local.Basic

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Bg
open scoped commutatorElement

section Ctx

variable {G : Type} [Group G] [Finite G] {z : G} {k : Kind} {S : Subgroup G}

theorem not_SDorWr (hsd : SDWr_rank2) (h : Stage2Ctx G z k S) : ¬ SDorWr S := fun hS => by
  have h1 := hsd G S hS
  have h2 := Final.Thm4.three_le_pRank_S h
  omega

end Ctx

end CFSG.GH74.GLS.Stage2.Signalizer
