module

public import CFSG.Quasithin.EmptyFaithful.S1421QA15Defs
public import CFSG.Quasithin.Vol2.Ch5Sec1Lem5112Ctx

namespace CFSG.Quasithin.QA24
open CFSG.Open
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {M : Subgroup G} {H : Subgroup G} {K1 : Subgroup G} {L : Subgroup G} {M₁ : Subgroup G}

public theorem _root_.CFSG.Quasithin.S1421.Core3Ctx.embLoc (h37 : A37ForSQTK) (c : S1421.Core3Ctx T M H K1 L M₁) :
    H13.EmbLoc G (S1421.sOf T K1) (S1421.g0Of T M H K1) K1 L := by
  have hB : K1 ∈ lFamily (S1421.sOf T K1) := c.st.notation_.cComp_mem
  have hQ := sqtkHyp_quotient_of_pCoreOf_ne_bot c.st.hyp.qtke c.st.hyp.simple
    c.st.hyp.nonabelian c.pCore_ne
  refine ⟨c.st.hyp.simple, c.st.hyp.nonabelian, c.st.hyp.qtke, c.pCore_ne,
    S1421.isSylowTwoOf_g0 c.inM c.sylow, K1_le_g0 T M H K1, hB, inf_le_right,
    ⟨c.mem, c.lt_L.le, fun Y hY hK1Y => ?_⟩, c.lt_L⟩
  exact lemma_1_2_4_unique (h37 _ hQ) hB hY c.mem hK1Y c.lt_L.le

end CFSG.Quasithin.QA24
