module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.GroupTheory.ABGLocalTools.CoreLemmas
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
universe u
variable {G : Type u} [Group G]

public theorem exists_mem_normalizer_mul_of_isSylowOf [Finite G] {p : ℕ} [Fact p.Prime]
    {P K : Subgroup G} (hP : IsSylowOf p P K) {x : G}
    (hx : x ∈ Subgroup.normalizer (K : Set G)) :
    ∃ n ∈ Subgroup.normalizer (P : Set G), ∃ k ∈ K, x = n * k := by
  obtain ⟨k, hk, hconj⟩ := hP.exists_mem_conj (isSylowOf_map_conj' hP (inv_mem hx))
  refine ⟨x * k, ?_, k⁻¹, inv_mem hk, by group⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h := hconj (k * y * k⁻¹)
  rw [mem_map_conj_iff', inv_inv, show k⁻¹ * (k * y * k⁻¹) * k = y by group] at h
  rw [show x * k * y * (x * k)⁻¹ = x * (k * y * k⁻¹) * x⁻¹ by group]
  exact h.symm

end CFSG.ABGTheoremB

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
variable {p : ℕ}

public theorem weaklyClosed_map_mk_of_sylow {H : Type*} [Group H] [Finite H] [Fact p.Prime]
    (O : Subgroup H) [O.Normal] {P : Subgroup H} (hP : CFSG.ABGLocalTools.IsSylowOf p P ⊤) {a : H}
    (ha : IsPGroup p (Subgroup.zpowers a))
    (hwc : ∀ g : H, (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom ≤ P →
      (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a)
    (g : H ⧸ O)
    (hg : (Subgroup.zpowers (QuotientGroup.mk' O a)).map (MulAut.conj g).toMonoidHom ≤
      P.map (QuotientGroup.mk' O)) :
    (Subgroup.zpowers (QuotientGroup.mk' O a)).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (QuotientGroup.mk' O a) := by
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective O g
  set π := QuotientGroup.mk' O with hπ
  set K : Subgroup H := (P.map π).comap π with hK
  have hPK : P ≤ K := Subgroup.le_comap_map π P
  set Q : Subgroup H := (Subgroup.zpowers a).map (MulAut.conj g₁).toMonoidHom with hQ
  have hQp : IsPGroup p Q := ha.map _
  have hQK : Q ≤ K := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := hq
    have hy' : π y ∈ Subgroup.zpowers (π a) := by
      rw [← MonoidHom.map_zpowers]
      exact Subgroup.mem_map_of_mem π hy
    have : π ((MulAut.conj g₁).toMonoidHom y) ∈
        (Subgroup.zpowers (π a)).map (MulAut.conj (π g₁)).toMonoidHom :=
      ⟨π y, hy', by simp⟩
    exact hg this
  have hPsyl : CFSG.ABGLocalTools.IsSylowOf p P K := hP.of_le hPK le_top
  obtain ⟨S, hS⟩ := (hQp.comap_subtype (K := K)).exists_le_sylow
  have hSsyl : CFSG.ABGLocalTools.IsSylowOf p ((S : Subgroup K).map K.subtype) K := ⟨S, rfl⟩
  have hQS : Q ≤ (S : Subgroup K).map K.subtype := by
    intro q hq
    exact ⟨⟨q, hQK hq⟩, hS (show (⟨q, hQK hq⟩ : K) ∈ Q.comap K.subtype from hq), rfl⟩
  obtain ⟨k, hkK, hk⟩ := hPsyl.exists_mem_conj hSsyl
  obtain ⟨p₁, hp₁, hp₁k⟩ := hkK
  set r : H := k * p₁⁻¹ with hr
  have hrO : π r = 1 := by simp [hr, hp₁k]
  have h1 : g₁ * a * g₁⁻¹ ∈ (S : Subgroup K).map K.subtype :=
    hQS ⟨a, Subgroup.mem_zpowers a, by simp⟩
  have h2 : k⁻¹ * (g₁ * a * g₁⁻¹) * k ∈ P := (hk _).mp h1
  have h3 : (r⁻¹ * g₁) * a * (r⁻¹ * g₁)⁻¹ ∈ P := by
    have : (r⁻¹ * g₁) * a * (r⁻¹ * g₁)⁻¹ = p₁ * (k⁻¹ * (g₁ * a * g₁⁻¹) * k) * p₁⁻¹ := by
      simp only [hr]; group
    rw [this]
    exact P.mul_mem (P.mul_mem hp₁ h2) (P.inv_mem hp₁)
  have h4 := hwc (r⁻¹ * g₁) (by
    rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact h3)
  have h5 : (r⁻¹ * g₁) * a * (r⁻¹ * g₁)⁻¹ ∈ Subgroup.zpowers a := by
    rw [← h4]
    exact ⟨a, Subgroup.mem_zpowers a, rfl⟩
  have h6 : π g₁ * π a * (π g₁)⁻¹ ∈ Subgroup.zpowers (π a) := by
    have := Subgroup.mem_map_of_mem π h5
    rw [MonoidHom.map_zpowers] at this
    simpa [map_mul, map_inv, hrO] using this
  exact map_conj_zpowers_eq_of_mem (π a) (π g₁) h6

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
