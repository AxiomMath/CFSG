module

public import CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.Sec5.L511.KRadical
public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.Projection
public import CFSG.SignalizerFunctorTheorem.McBride.Prelim.SemisimpleFactors
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.IsSubnormal

public section

open CFSG.Open CFSG.SignalizerFunctorTheorem.Nonsolvable CFSG.SignalizerFunctorTheorem.McBride

namespace CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511

variable {Γ : Type*} [Group Γ]

@[expose] def orbitSet (A J : Subgroup Γ) : Set (Subgroup Γ) :=
  {K | ∃ b ∈ A, K = J.map (MulAut.conj b).toMonoidHom}

theorem self_mem_orbitSet (A J : Subgroup Γ) : J ∈ orbitSet A J :=
  ⟨1, one_mem A, (map_conj_one' J).symm⟩

theorem map_conj_mem_orbitSet {A J K : Subgroup Γ} (hK : K ∈ orbitSet A J) {a : Γ}
    (ha : a ∈ A) : K.map (MulAut.conj a).toMonoidHom ∈ orbitSet A J := by
  obtain ⟨b, hb, rfl⟩ := hK
  exact ⟨a * b, mul_mem ha hb, szz_map_conj_mul J a b⟩

theorem orbitSet_subset_lcal {A G J : Subgroup Γ} (hAG : A ≤ Subgroup.normalizer (G : Set Γ))
    (hJ : J ∈ lcal G) : orbitSet A J ⊆ lcal G := by
  rintro _ ⟨b, hb, rfl⟩
  exact map_conj_mem_lcal hJ (hAG hb)

theorem normal_subgroupOf_sSup {K : Subgroup Γ} {S : Set (Subgroup Γ)} (hSK : ∀ J ∈ S, J ≤ K)
    (hn : ∀ J ∈ S, K ≤ Subgroup.normalizer (J : Set Γ)) : ((sSup S).subgroupOf K).Normal := by
  have hle : sSup S ≤ K := sSup_le hSK
  rw [Subgroup.normal_subgroupOf_iff hle]
  intro h k hh hk
  have : sSup S ≤ (sSup S).comap (MulAut.conj k).toMonoidHom := by
    refine sSup_le fun J hJ z hz => ?_
    have hz' : k * z * k⁻¹ ∈ J := (Subgroup.mem_normalizer_iff.mp (hn J hJ hk) z).mp hz
    exact le_sSup hJ hz'
  exact this hh

section Diag

variable [Finite Γ] {p : ℕ} {G J : Subgroup Γ} {a : Γ}

theorem zpowers_inf_normalizer_eq_bot (hp : p.Prime) (hap : a ^ p = 1) (ha1 : a ≠ 1)
    (haJ : a ∉ Subgroup.normalizer (J : Set Γ)) :
    Subgroup.zpowers a ⊓ Subgroup.normalizer (J : Set Γ) = ⊥ := by
  rw [eq_bot_iff]
  intro b hb
  obtain ⟨hbE, hbN⟩ := Subgroup.mem_inf.mp hb
  rw [Subgroup.mem_bot]
  by_contra hb1
  have hmem : a ∈ Subgroup.zpowers b :=
    zpowers_eq_of_mem_zpowers hp hap ha1 hbE hb1 ▸ Subgroup.mem_zpowers a
  exact haJ ((Subgroup.zpowers_le.mpr hbN) hmem)

theorem zpowers_inf_zpowers_eq_bot (hp : p.Prime) {b : Γ} (hbp : b ^ p = 1) (hb1 : b ≠ 1)
    (hb : b ∉ Subgroup.zpowers a) :
    Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨hca, hcb⟩ := Subgroup.mem_inf.mp hc
  rw [Subgroup.mem_bot]
  by_contra hc1
  have hmem : b ∈ Subgroup.zpowers c :=
    zpowers_eq_of_mem_zpowers hp hbp hb1 hcb hc1 ▸ Subgroup.mem_zpowers b
  exact hb ((Subgroup.zpowers_le.mpr hca) hmem)

theorem isDirectProduct_orbitSet (haG : a ∈ Subgroup.normalizer (G : Set Γ)) (hJ : J ∈ lcal G) :
    IsDirectProduct (orbitSet (Subgroup.zpowers a) J) (orbitClosure J (Subgroup.zpowers a)) :=
  isDirectProduct_orbit (Subgroup.zpowers_le.mpr haG) hJ

theorem projIn_smear_eq (hp : p.Prime) (haG : a ∈ Subgroup.normalizer (G : Set Γ))
    (hap : a ^ p = 1) (ha1 : a ≠ 1) (hJ : J ∈ lcal G)
    (haJ : a ∉ Subgroup.normalizer (J : Set Γ)) :
    projIn (orbitSet (Subgroup.zpowers a) J) J (smear J (Subgroup.zpowers a)) = J := by
  have hQ := isDirectProduct_orbitSet haG hJ
  have hAS : ∀ b ∈ Subgroup.zpowers a, ∀ K ∈ orbitSet (Subgroup.zpowers a) J,
      K.map (MulAut.conj b).toMonoidHom ∈ orbitSet (Subgroup.zpowers a) J :=
    fun b hb K hK => map_conj_mem_orbitSet hK hb
  have h := projIn_centralizer_eq hQ hAS (self_mem_orbitSet (Subgroup.zpowers a) J)
  rw [zpowers_inf_normalizer_eq_bot hp hap ha1 haJ] at h
  have hbot : Subgroup.centralizer ((⊥ : Subgroup Γ) : Set Γ) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr (by simp)
  rw [hbot, inf_top_eq] at h
  exact h

theorem nonempty_mulEquiv_smear (hp : p.Prime) (haG : a ∈ Subgroup.normalizer (G : Set Γ))
    (hap : a ^ p = 1) (ha1 : a ≠ 1) (hJ : J ∈ lcal G)
    (haJ : a ∉ Subgroup.normalizer (J : Set Γ)) :
    Nonempty (↥(smear J (Subgroup.zpowers a)) ≃* ↥J) := by
  have hQ := isDirectProduct_orbitSet haG hJ
  have hAS : ∀ b ∈ Subgroup.zpowers a, ∀ K ∈ orbitSet (Subgroup.zpowers a) J,
      K.map (MulAut.conj b).toMonoidHom ∈ orbitSet (Subgroup.zpowers a) J :=
    fun b hb K hK => map_conj_mem_orbitSet hK hb
  have hJS := self_mem_orbitSet (Subgroup.zpowers a) J
  let ψ : ↥(smear J (Subgroup.zpowers a)) →* ↥J :=
    (hQ.coord hJS).comp (Subgroup.inclusion (smear_le_orbitClosure J (Subgroup.zpowers a)))
  refine ⟨MulEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    have h1 : (y : Γ) ∈ sSup (orbitSet (Subgroup.zpowers a) J \ {J}) :=
      (hQ.coord_eq_one_iff hJS _).mp hy
    have h2 : (y : Γ) ∈ orbitClosure J (Subgroup.zpowers a) ⊓
        Subgroup.centralizer ((Subgroup.zpowers a : Subgroup Γ) : Set Γ) ⊓
          sSup (orbitSet (Subgroup.zpowers a) J \ {J}) :=
      Subgroup.mem_inf.mpr ⟨y.2, h1⟩
    rw [inf_centralizer_inf_sSup_eq_bot_of_transitive hQ hAS hJS (fun K hK => hK),
      Subgroup.mem_bot] at h2
    exact Subgroup.mem_bot.mpr (Subtype.ext h2)
  · rintro ⟨j, hj⟩
    have hj' : j ∈ projIn (orbitSet (Subgroup.zpowers a) J) J (smear J (Subgroup.zpowers a)) := by
      rw [projIn_smear_eq hp haG hap ha1 hJ haJ]
      exact hj
    obtain ⟨y, hy, hyj⟩ := (hQ.mem_projIn_iff hJS).mp hj'
    exact ⟨⟨y, hy⟩, Subtype.ext hyj⟩

theorem exists_diag_lift (hp : p.Prime) (haG : a ∈ Subgroup.normalizer (G : Set Γ))
    (hap : a ^ p = 1) (ha1 : a ≠ 1) (hJ : J ∈ lcal G)
    (haJ : a ∉ Subgroup.normalizer (J : Set Γ)) {j : Γ} (hj : j ∈ J) :
    ∃ l ∈ sSup (orbitSet (Subgroup.zpowers a) J \ {J}),
      j * l ∈ smear J (Subgroup.zpowers a) := by
  have hQ := isDirectProduct_orbitSet haG hJ
  have hj' : j ∈ projIn (orbitSet (Subgroup.zpowers a) J) J (smear J (Subgroup.zpowers a)) := by
    rw [projIn_smear_eq hp haG hap ha1 hJ haJ]
    exact hj
  obtain ⟨-, l, hl, hjl⟩ :=
    (mem_proj_iff (hQ.commute_sSup_diff (self_mem_orbitSet (Subgroup.zpowers a) J))).mp hj'
  exact ⟨l, hl, hjl⟩

theorem smear_le_kOf (hp : p.Prime) (haG : a ∈ Subgroup.normalizer (G : Set Γ)) (hap : a ^ p = 1)
    (ha1 : a ≠ 1) (hsol : sol G = ⊥) (hJ : J ∈ lcal G)
    (haJ : a ∉ Subgroup.normalizer (J : Set Γ)) :
    smear J (Subgroup.zpowers a) ≤ kOf (G ⊓ Subgroup.centralizer ({a} : Set Γ)) := by
  have hQ := isDirectProduct_orbitSet haG hJ
  have hK := isDirectProduct_lcal_kOf hsol
  have hSsub : orbitSet (Subgroup.zpowers a) J ⊆ lcal G :=
    orbitSet_subset_lcal (Subgroup.zpowers_le.mpr haG) hJ
  have hQK : orbitClosure J (Subgroup.zpowers a) ≤ kOf G := by
    rw [← hQ.sSup_eq]
    exact sSup_le fun K hK' => hK.le (hSsub hK')
  have hQn : ((orbitClosure J (Subgroup.zpowers a)).subgroupOf (kOf G)).Normal := by
    rw [← hQ.sSup_eq]
    exact normal_subgroupOf_sSup (fun K hK' => hK.le (hSsub hK'))
      (fun K hK' => hK.le_normalizer (hSsub hK'))
  have hsm : smear J (Subgroup.zpowers a) =
      orbitClosure J (Subgroup.zpowers a) ⊓ Subgroup.centralizer ({a} : Set Γ) := by
    unfold smear
    rw [centralizer_zpowers_om]
  have hsub := isSubnormal_inf_centralizer hQK (kOf_le G) hQn (normal_kOf_subgroupOf G) {a}
  obtain ⟨e⟩ := nonempty_mulEquiv_smear hp haG hap ha1 hJ haJ
  obtain ⟨-, -, hs, hnc⟩ := mem_lcal_iff.mp hJ
  have : IsSimpleGroup J := hs
  have hD : smear J (Subgroup.zpowers a) ∈ lcal (G ⊓ Subgroup.centralizer ({a} : Set Γ)) := by
    refine mem_lcal_iff.mpr ⟨?_, ?_, e.isSimpleGroup,
      fun h => hnc ((isMulCommutative_congr e).mp h)⟩
    · rw [hsm]
      exact inf_le_inf_right _ (hQK.trans (kOf_le G))
    · rw [hsm]
      exact hsub
  exact Near.Thm52Aux.le_kOf_of_mem_lcal hD

end Diag

end CFSG.SignalizerFunctorTheorem.McBride.Nonsolv.L511
