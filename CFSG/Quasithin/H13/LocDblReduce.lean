module

public import CFSG.Quasithin.H13.LocDblCriterion
public import CFSG.Quasithin.H13.AssemblyLocal
public import CFSG.SignalizerFunctorTheorem.Nonsolvable.SolComponent.Criteria
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.LocDbl

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

theorem normalizer_le_of_radQuot {Γ : Type} [Group Γ] [Finite Γ] {T A B : Subgroup Γ}
    (hT : IsSylowTwoOf T ⊤) (hA : A ∈ cComp (⊤ : Subgroup Γ))
    (hND : SylowNoDouble (↥A ⧸ CFSG.solvableRadical ↥A)) (hBA : B ≤ A)
    (hB : B ∈ cComp (B ⊔ T)) :
    T ⊓ Subgroup.normalizer (A : Set Γ) ≤ Subgroup.normalizer (B : Set Γ) := by
  set R : Subgroup Γ := CFSG.solvableRadical Γ with hR
  set π : Γ →* Γ ⧸ R := QuotientGroup.mk' R with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective R
  have hker : Group.IsSolvable π.ker := by
    rw [hπ, QuotientGroup.ker_mk']
    exact A3.solvableRadical_isSolvable
  have hAsub : A.IsSubnormal := IsSubnormal.top_iff.mp (subnormal_of_mem_cComp hA)
  obtain ⟨e⟩ := CFSG.SignalizerFunctorTheorem.Nonsolvable.nonempty_quotient_solvableRadical_mulEquiv
    hAsub
  have hAbar : A.map π ∈ cComp (⊤ : Subgroup (Γ ⧸ R)) := by
    have := NQTerm.map_mem_cComp_of_isSolvable_ker π hker hA
    rwa [Subgroup.map_top_of_surjective π hπs] at this
  obtain ⟨hsimple, -⟩ := radQuot_simple hA
  have := hsimple
  have hAbs : IsSimpleGroup ↥(A.map π) := e.symm.isSimpleGroup
  have hAND : SylowNoDouble ↥(A.map π) := SylowNoDouble.of_mulEquiv e hND
  have hTbar : IsSylowTwoOf (T.map π) ⊤ := A312.isSylowTwoOf_top_map π hπs hT
  have hBbar : B.map π ∈ cComp (B.map π ⊔ T.map π) := by
    have := NQTerm.map_mem_cComp_of_isSolvable_ker π hker hB
    rwa [Subgroup.map_sup] at this
  have key := normalizer_le_of_sylowNoDouble hTbar hAbs (subnormal_of_mem_cComp hAbar) hAND
    (Subgroup.map_mono hBA) hBbar
  intro t ht
  have htbar : π t ∈ T.map π ⊓ Subgroup.normalizer (A.map π : Set (Γ ⧸ R)) :=
    ⟨Subgroup.mem_map_of_mem π ht.1,
      Subgroup.le_normalizer_map π (Subgroup.mem_map_of_mem π ht.2)⟩
  have hNB := key htbar
  have htBT : t ∈ Subgroup.normalizer ((B ⊔ T : Subgroup Γ) : Set Γ) :=
    Subgroup.le_normalizer (Subgroup.mem_sup_right ht.1)
  have hBt : B.map (MulAut.conj t).toMonoidHom ∈ cComp (B ⊔ T) := map_conj_mem_cComp hB htBT
  have himg : (B.map (MulAut.conj t).toMonoidHom).map π = B.map π := by
    rw [Subgroup.map_map, ← map_conj_eq_iff.mpr hNB, Subgroup.map_map]
    congr 1
  exact map_conj_eq_iff.mp (map_injOn_cComp π hker (B ⊔ T) hBt hB himg)

@[expose] def SimpleListNoDouble : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
    CFSG.Milestones.SQTKSimpleList S → SylowNoDouble S

theorem sylowNoDouble_radQuot
    (hfam : SimpleListNoDouble) {X : Type} [Group X] [Finite X]
    (hX : CFSG.SectionRank.IsSQTKCat X) {Y K : Subgroup X} (hK : K ∈ cComp Y) :
    SylowNoDouble (↥K ⧸ CFSG.solvableRadical ↥K) := by
  obtain ⟨hsimple, hnonab⟩ := radQuot_simple hK
  have hlist := CFSG.Milestones.cl_lit_sqtk_simple_list_section X hX K
    (CFSG.solvableRadical ↥K) hnonab
  exact hfam _ hsimple hnonab hlist

section Local

variable {G : Type} [Group G]

theorem local_double_embedding_exclusion_of
    (hfam : SimpleListNoDouble) :
    LocalDoubleEmbeddingExclusion := by
  intro G _ _ S L K hs hnab hQ hL hK hLK s hs'
  have : IsSimpleGroup G := hs
  have hloc : LocalSQTK G := (qtkeCore_of_cat hnab hQ).1
  set H : Subgroup G := K ⊔ S with hH
  have hSQTK : CFSG.SectionRank.IsSQTKCat ↥H := hloc H hK.2.2.2
  have hSH : S ≤ H := le_sup_right
  have hKH : K ≤ H := le_sup_left
  have hLH : L ≤ H := hLK.trans hKH
  have hT : IsSylowTwoOf (S.subgroupOf H) ⊤ := isSylowTwoOf_subgroupOf_top'' ⟨hSH, hK.1, hK.2.2.1⟩
  have hA : K.subgroupOf H ∈ cComp (⊤ : Subgroup ↥H) := subgroupOf_mem_cComp hK.2.1
  have hB : L.subgroupOf H ∈ cComp (L.subgroupOf H ⊔ S.subgroupOf H) := by
    have := A312.mem_cComp_subgroupOf (sup_le hLH hSH) hL.2.1
    rwa [Subgroup.subgroupOf_sup hLH hSH] at this
  have hBA : L.subgroupOf H ≤ K.subgroupOf H := Subgroup.comap_mono hLK
  have hsH : s ∈ H := hSH hs'.1
  have hkey := normalizer_le_of_radQuot hT hA (sylowNoDouble_radQuot hfam hSQTK hA) hBA hB
    ⟨show (⟨s, hsH⟩ : ↥H) ∈ S.subgroupOf H from hs'.1, mem_normalizer_subgroupOf' hsH hs'.2⟩
  exact OddStandard.SmallF3.Omega.sec63P_conjugate_eq_iff.mpr (LocalAnalysis.RankThreeUC.S15.two_le_pRank_centralizer_of_pComponent_aux.mem_normalizer_of_subgroupOf hLH hsH hkey)

end Local

end CFSG.Quasithin.H13.LocDbl
