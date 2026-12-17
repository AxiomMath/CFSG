module

public import CFSG.LocalAnalysis.StandardType.GGTorusGenSCDefs
public import CFSG.LocalAnalysis.StandardType.GGTorusGenRTransfer
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyUSigned
import CFSG.Mathlib.Algebra.Group.Subgroup.Ker

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly TableB

theorem ggTorusGenR_of_torusSC {p : ℕ} {R : Type} [Group R] (hcent : GGTorusCentSC p R)
    (hgen : GGTorusCompGenSC p R) : GGTorusGenR p 3 R := by
  intro E hE h3 hsc x hx hx1 J hJ c hc hcp
  refine ⟨J ⊓ E, Subgroup.normalizer (E : Set R), fun g => ⟨1, ?_⟩, fun s hs => ?_,
    inf_le_left, subset_rfl, hgen E hE h3 hsc x hx hx1 J hJ
      (hcent E hE h3 hsc c (fun e he => (Subgroup.mem_centralizer_iff.mp hc e he).symm) hcp)⟩
  · exact Subtype.ext (by simpa using hE.2 g g.2.2)
  · exact Subgroup.mem_centralizer_iff.mpr fun e he =>
      congrArg Subtype.val (hE.1.is_comm.comm ⟨e, he⟩ ⟨s, hs.2⟩)

theorem ggTorusGenTableB_of_torusSC {p : ℕ} (hp : p.Prime) {R : Type} [Group R]
    {I : Set (MulAut R)}
    (hI : ∀ φ ∈ I, φ ^ p = 1 → φ ∈ Set.range (MulAut.conj : R →* MulAut R))
    (hZ : Subgroup.center R = ⊥) (hcp : GGCenterPrime p R) (hcent : GGTorusCentSC p R)
    (hgen : GGTorusCompGenSC p R) : GGTorusGenTableB p R I := by
  exact ggTorusGenTableB_of_torusGenR hp hI hZ hcp (ggTorusGenR_of_torusSC hcent hgen)

theorem ggTorusCompGenSC_of_signedEltSC {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {R : Type}
    [Group R] (hsg : GGTorusSignedEltSC p R) (hmeet : GGTorusCompMeetSC p R) :
    GGTorusCompGenSC p R := by
  intro E hEab hcard hsc x hx hx1 J hJ
  obtain ⟨k, τ, -, hτE, hsgn, hperm, -⟩ := hsg E hEab hcard hsc
  let C : Subgroup R := Subgroup.closure (⋃ n ∈ Subgroup.normalizer (E : Set R),
    (fun s => n * s * n⁻¹) '' ((J ⊓ E : Subgroup R) : Set R))
  have hC : ∀ n ∈ Subgroup.normalizer (E : Set R), ∀ c ∈ C, n * c * n⁻¹ ∈ C :=
    fun n hn c hc => conj_mem_closure_conj _ _ hn hc
  have hFne : C.comap τ ≠ ⊥ := by
    obtain ⟨w, hwJ, hwE, hw1⟩ := hmeet E hEab hcard hsc x hx hx1 J hJ
    obtain ⟨f, rfl⟩ : w ∈ τ.range := hτE ▸ hwE
    refine fun hbot => hw1 ?_
    have hfC : f ∈ C.comap τ := Subgroup.subset_closure (Set.mem_biUnion
      (Subgroup.one_mem _) ⟨τ f, ⟨hwJ, hwE⟩, by group⟩)
    rw [hbot, Subgroup.mem_bot] at hfC
    rw [hfC, map_one]
  have hFtop : C.comap τ = ⊤ := by
    refine (NbrSp.eq_bot_or_eq_top_of_signed hp hp2 (C.comap τ) (fun i f hf => ?_)
      (fun σ f hf => ?_)).resolve_left hFne
    · obtain ⟨w, hw⟩ := hsgn i
      exact mem_comap_of_conj hτE hC hw hf
    · obtain ⟨w, hw⟩ := hperm σ
      exact mem_comap_of_conj hτE hC hw hf
  intro e he
  obtain ⟨f, rfl⟩ : e ∈ τ.range := hτE ▸ he
  exact Subgroup.mem_comap.mp (hFtop ▸ Subgroup.mem_top f : f ∈ C.comap τ)

end CFSG.StandardType
