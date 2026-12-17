module

public import CFSG.LocalAnalysis.StandardType.GGNSJoinRMDefs
public import CFSG.LocalAnalysis.StandardType.GGSecFiveRMPrimeInputs
import CFSG.LocalAnalysis.StandardType.GGSecFiveReflMaxBasic
import CFSG.LocalAnalysis.StandardType.GGSecFiveRankOneConj
import CFSG.LocalAnalysis.StandardType.GGSecFivePumpAbsorb
import CFSG.LocalAnalysis.ComponentInitial.SolvableCoreComponents

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

public theorem nsRG_ggFixG_eq_ggHyperplane {G : Type} [Group G] (Bs : Subgroup G)
    (r : MulAut ↥Bs) : ggFixG Bs r = ggHyperplane Bs r := by
  have h : ggFix r = MonoidHom.eqLocus (r : ↥Bs →* ↥Bs) (MonoidHom.id ↥Bs) := by
    ext b; rfl
  rw [ggFixG, ggHyperplane, h]

theorem nsRealized_of_quasisimple_rankOne {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {𝒦 : Finset (Subgroup G)}
    (hcfg : GGSecFiveRouteCfg' p B Bs x L D J 𝒦) {r : MulAut ↥Bs} (hrA : r ∈ ggAutomizer L Bs)
    (hr : GGIsReflection p r) (hqs : CFSG.Assembly.IsQuasisimple ↥(ggRankOneIn L Bs r))
    (hpd : p ∣ Nat.card ↥(ggRankOneIn L Bs r)) : GGRealized p Bs r := by
  have hconf : GGConfig p B Bs x L D J := hcfg.1.1
  obtain ⟨hp, -, hxBs, -, -⟩ := hconf.tableB_facts
  have hS : LargeEvenSStar p B x L := hconf.1.2.2.2.2.2.2.1
  have hLcomp : CFSG.Assembly.IsComponentOf L (Subgroup.centralizer ({x} : Set G)) :=
    hS.2.2.2.1
  have hqs' : CFSG.Assembly.IsQuasisimple ↥(ggRankOneIn L Bs r) ∧ p ∣ Nat.card ↥(ggRankOneIn L Bs r) :=
    ⟨hqs, hpd⟩
  have hqs := hqs'
  have hY : Subgroup.centralizer (ggHyperplane Bs r : Set G) ≤
      Subgroup.centralizer ({x} : Set G) := by
    refine Subgroup.centralizer_le (Set.singleton_subset_iff.mpr ?_)
    exact ⟨⟨x, hxBs⟩, ggRM_AL_fixes_x hcfg hxBs r hrA, rfl⟩
  have hcompH : CFSG.Assembly.IsComponentOf (ggRankOneIn L Bs r)
      (Subgroup.centralizer (ggFixG Bs r : Set G)) := by
    rw [nsRG_ggFixG_eq_ggHyperplane Bs r]
    exact nsRG_rankOneIn_isComponentOf hLcomp hY hqs.1
  obtain ⟨g, hgL, hgN, hgr⟩ := eq_ggConjAut_of_mem_ggAutomizer hrA
  have hgC : g ∈ Subgroup.centralizer (ggHyperplane Bs r : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨b, hb, rfl⟩ := hy
    have hb' : r b = b := by simpa [ggHyperplane] using hb
    have hfix : ggConjAut Bs hgN b = b := by rw [← hgr]; exact hb'
    have h1 : g * (b : G) * g⁻¹ = (b : G) := by
      have := congrArg (fun z : ↥Bs => (z : G)) hfix
      simpa [ggConjAut_apply] using this
    calc (b : G) * g = (g * (b : G) * g⁻¹) * g := by rw [h1]
      _ = g * (b : G) := by group
  have hm_ne : orderOf g ≠ 0 := (orderOf_pos g).ne'
  let m := ordCompl[2] (orderOf g)
  have hodd : Odd m := by
    change Odd (ordCompl[2] (orderOf g))
    refine Nat.not_even_iff_odd.mp ?_
    rw [even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hm_ne
  have hproj : 2 ^ (orderOf g).factorization 2 * m = orderOf g :=
    Nat.ordProj_mul_ordCompl_eq_self _ _
  have hpow2 : (g ^ m) ^ (2 ^ (orderOf g).factorization 2) = 1 := by
    rw [← pow_mul, mul_comm m, hproj, pow_orderOf_eq_one]
  have hgY : g ∈ L ⊓ Subgroup.centralizer (ggHyperplane Bs r : Set G) := ⟨hgL, hgC⟩
  have hhOtwo : g ^ m ∈ ggRankOneIn L Bs r :=
    Subgroup.subset_closure ⟨Subgroup.pow_mem _ hgY m, (orderOf g).factorization 2, hpow2⟩
  have hhN : g ^ m ∈ Subgroup.normalizer (Bs : Set G) := Subgroup.pow_mem _ hgN m
  have hrm : r ^ m = r := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul, hr.1, one_pow, one_mul]
  have hhm : ∀ b : ↥Bs, ((r b : ↥Bs) : G) = g ^ m * b * (g ^ m)⁻¹ := by
    intro b
    calc ((r b : ↥Bs) : G) = (((r ^ m) b : ↥Bs) : G) := by rw [hrm]
      _ = (((ggConjAut Bs hgN ^ m) b : ↥Bs) : G) := by rw [hgr]
      _ = g ^ m * b * (g ^ m)⁻¹ := ggConjAut_pow_apply Bs hgN m b
  have hind : r ∈ ggInduced (ggRankOneIn L Bs r) Bs := ⟨g ^ m, hhOtwo, hhN, hhm⟩
  refine ⟨ggRankOneIn L Bs r, hind, ?_, ?_⟩
  · rw [nsRG_ggFixG_eq_ggHyperplane Bs r]
    exact (ggOTwoPrime_le _).trans inf_le_right
  · exact nsRG_isPComponent_subgroupOf hp hcompH hqs.2


namespace NSJoin

@[expose] def NSRankOneLInputOf (T : ∀ {ι : Type}, CoxeterMatrix ι → Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G)
    (𝒦 : Finset (Subgroup G)), NSRegularCfgOf T p B Bs x L D J 𝒦 →
      ∀ r ∈ ggAutomizer L Bs, GGIsReflection p r →
        CFSG.Assembly.IsQuasisimple ↥(ggRankOneIn L Bs r) ∧ p ∣ Nat.card ↥(ggRankOneIn L Bs r)

@[expose] def NSRankOneLInput : Prop :=
  NSRankOneLInputOf NSTypeAD

theorem nsRootGenLInput_of_rankOne {T : ∀ {ι : Type}, CoxeterMatrix ι → Prop}
    (hR : NSRankOneLInputOf T) : NSRootGenLInputOf T := by
  intro G _ _ p B Bs x L D J 𝒦 hcfg r hrA hr
  obtain ⟨hqs, hpd⟩ := hR G p B Bs x L D J 𝒦 hcfg r hrA hr
  exact nsRealized_of_quasisimple_rankOne (ggSecFiveRouteCfg'_of_routeCfg hcfg.1) hrA hr hqs hpd

end NSJoin

end CFSG.StandardType

end
