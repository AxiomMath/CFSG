module

public import CFSG.ClassicalInvolution.AschTight.S1911P3b
public import CFSG.ClassicalInvolution.AschTight.S1911SecC

public section

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S1911

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.RankThreeCoreUniqueness CFSG.RankThreeCoreUniqueness.Helpers

section Generic

variable {Y₀ : Type} [Group Y₀]

theorem conjInvariant_conjFamily (L : Subgroup Y₀) : ConjInvariant (conjFamily L) := by
  rintro n _ ⟨g, rfl⟩
  exact ⟨n * g, conjSub_mul _ _ _⟩

theorem conjGen_normal (L : Subgroup Y₀) : (conjGen L).Normal :=
  omegaGen_normal (conjInvariant_conjFamily L)

end Generic

section Img

variable {Y₀ : Type} [Group Y₀] (Y₁ : Subgroup Y₀)

abbrev secImg (M : Subgroup Y₀) : Subgroup (↥Y₁ ⧸ classicalInvolutionOddCore ↥Y₁) :=
  (M.subgroupOf Y₁).map (QuotientGroup.mk' _)

variable [Y₁.Normal]

theorem secAct_secImg (s : Y₀) {M : Subgroup Y₀} (hM : M ≤ Y₁) :
    (secImg Y₁ M).map (secAct Y₁ s).toMonoidHom = secImg Y₁ (conjSub s M) := by
  ext x
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨MulAut.conjNormal s m, Subgroup.mem_subgroupOf.mpr ?_, rfl⟩
    rw [MulAut.conjNormal_apply]
    exact conj_mem_conjSub (Subgroup.mem_subgroupOf.mp hm)
  · rintro ⟨m, hm, rfl⟩
    have hn := mem_conjSub_iff.mp (Subgroup.mem_subgroupOf.mp hm)
    have hnY : s⁻¹ * (m : Y₀) * s ∈ Y₁ := hM hn
    refine ⟨QuotientGroup.mk' _ ⟨s⁻¹ * (m : Y₀) * s, hnY⟩, ⟨⟨_, hnY⟩, hn, rfl⟩, ?_⟩
    change secAct Y₁ s (QuotientGroup.mk _) = QuotientGroup.mk' _ m
    rw [secAct_mk]
    congr 1
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    change s * (s⁻¹ * (m : Y₀) * s) * s⁻¹ = m
    group

end Img

section Members

variable {p f : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {K : Subgroup G} {z : G} {S : Sylow 2 G} {W : Subgroup G}

theorem isUniqueInvolution_conjSub_perfectCoreIn (hd : Sec19Data p f K z S W) {a : G}
    (hzA : z ∈ Subgroup.centralizer ({a} : Set G))
    (hzKa : z ∈ perfectResidualOf (K ⊓ Subgroup.centralizer ({a} : Set G)))
    (c : ↥(Subgroup.centralizer ({a} : Set G))) :
    IsUniqueInvolution (conjSub c (perfectCoreIn K a)) (c * ⟨z, hzA⟩ * c⁻¹) := by
  have hI := (isUniqueInvolution_of_tight hd.tight.toTightBranch).conj (c : G)
  refine ⟨conj_mem_conjSub (Subgroup.mem_subgroupOf.mpr hzKa),
    fun h => hI.ne_one (congrArg Subtype.val h), Subtype.ext hI.sq, fun y hy hy2 => ?_⟩
  rcases hI.unique _ (le_conjSub_of_mem c hy) (congrArg Subtype.val hy2) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

theorem conjSub_eq_of_conj_eq (hd : Sec19Data p f K z S W) {a : G}
    (hzA : z ∈ Subgroup.centralizer ({a} : Set G)) {c₁ c₂ : ↥(Subgroup.centralizer ({a} : Set G))}
    (h : c₁ * ⟨z, hzA⟩ * c₁⁻¹ = c₂ * ⟨z, hzA⟩ * c₂⁻¹) :
    conjSub c₁ (perfectCoreIn K a) = conjSub c₂ (perfectCoreIn K a) := by
  have h' : (c₁ : G) * z * (c₁ : G)⁻¹ = (c₂ : G) * z * (c₂ : G)⁻¹ := congrArg Subtype.val h
  have hK := conjSub_eq_conjSub_of_tight hd.tight.toTightBranch h'
  apply Subgroup.map_injective (Subgroup.centralizer ({a} : Set G)).subtype_injective
  rw [map_conjSub_perfectCore, map_conjSub_perfectCore, conjSub_perfectCore_eq c₁.2 c₂.2 hK]

end Members

end CFSG.ClassicalInvolution.Disconnected.AschTight.S1911
