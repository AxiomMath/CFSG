module

public import CFSG.GH74.Generic.Certificates
import CFSG.GH74.E2.CompCertsU34
import CFSG.GH74.Generic.Context

namespace CFSG.GH74.Generic.BProg.B3.S1IdentTable
open CFSG
open CFSG.GH74
open CFSG.GH74.Generic
open CFSG.Blueprint
open Subgroup
open scoped MatrixGroups

public theorem rankCertified_u34 {S : Type} [Group S] (h : LieModel S .PSU 3 2 2) :
    RankCertified S 3 := by
  obtain ⟨-, -, F', _, _, hF', ⟨e'⟩⟩ := lieModel_psu_data h
  exact (CFSG.GH74.E2.rankCertified_SU3_four (q := 2 ^ 2) (by norm_num) hF').of_mulEquiv e'.symm

end CFSG.GH74.Generic.BProg.B3.S1IdentTable
