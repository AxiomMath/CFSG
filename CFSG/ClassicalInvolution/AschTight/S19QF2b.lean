module

public import CFSG.ClassicalInvolution.AschTight.S1911P3f

public section

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S19Q

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.RankThreeCoreUniqueness.Helpers

variable {G : Type} [Group G]

abbrev secY (K : Subgroup G) (a : G) : Subgroup ↥(Subgroup.centralizer ({a} : Set G)) :=
  S1911.conjGen (S1911.perfectCoreIn K a)

instance secY_normal (K : Subgroup G) (a : G) : (secY K a).Normal := S1911.conjGen_normal _

abbrev secE (K : Subgroup G) (a : G) : Type :=
  ↥(secY K a) ⧸ classicalInvolutionOddCore ↥(secY K a)

abbrev secFam (K : Subgroup G) (a : G) : Set (Subgroup (secE K a)) :=
  oddQuotientFamily (restrictFamily (S1911.conjFamily (S1911.perfectCoreIn K a))
    (omegaGen (S1911.conjFamily (S1911.perfectCoreIn K a))))

abbrev secK (K : Subgroup G) (a : G) : Subgroup (secE K a) :=
  S1911.secImg (secY K a) (S1911.perfectCoreIn K a)

variable [Finite G] {p f : ℕ} [Fact p.Prime] {K : Subgroup G} {z : G}
  {S : Sylow 2 G} {W : Subgroup G}

end CFSG.ClassicalInvolution.Disconnected.AschTight.S19Q
