module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import CFSG.Shared.Mathlib.GroupTheory.Sylow_4

public section

namespace CFSG.ClassicalInvolution.GlaubermanAut

open CFSG.ABGLocalTools
open scoped Pointwise

section SylowTools

variable {Ω : Type*} [Group Ω] {p : ℕ}

theorem mem_smul_sylow {H : Type*} [Group H] (Q : Sylow p H) (h x : H) :
    x ∈ (h • Q : Sylow p H) ↔ h⁻¹ * x * h ∈ Q := by
  have : x ∈ ((h • Q : Sylow p H) : Subgroup H) ↔ x ∈ MulAut.conj h • (Q : Subgroup H) := by
    rw [Sylow.coe_subgroup_smul]
  rw [show (x ∈ (h • Q : Sylow p H)) ↔ x ∈ ((h • Q : Sylow p H) : Subgroup H) from Iff.rfl, this,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp
  exact Iff.rfl

variable [Fact p.Prime] [Finite Ω]

omit [Fact p.Prime] [Finite Ω] in
theorem exists_isSylowOf_ge {R H : Subgroup Ω} (hR : IsPGroup p R) (hRH : R ≤ H) :
    ∃ T : Subgroup Ω, R ≤ T ∧ IsSylowOf p T H := by
  obtain ⟨Q, hQ⟩ := (hR.comap_subtype (K := H)).exists_le_sylow
  exact ⟨Q.map H.subtype, fun x hx => ⟨⟨x, hRH hx⟩, hQ hx, rfl⟩, Q, rfl⟩

theorem isSylowOf_exists_conj {T₁ T₂ H : Subgroup Ω} (h₁ : IsSylowOf p T₁ H)
    (h₂ : IsSylowOf p T₂ H) : ∃ x ∈ H, ∀ y : Ω, y ∈ T₂ ↔ x⁻¹ * y * x ∈ T₁ := by
  obtain ⟨Q₁, rfl⟩ := h₁
  obtain ⟨Q₂, rfl⟩ := h₂
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H Q₁ Q₂
  refine ⟨h, h.2, fun y => ?_⟩
  constructor
  · rintro ⟨y', hy', rfl⟩
    rw [← hh] at hy'
    exact ⟨_, (mem_smul_sylow Q₁ h y').1 hy', by simp⟩
  · rintro ⟨y', hy', hy⟩
    have hyH : y ∈ H := by
      have : (h : Ω)⁻¹ * y * h = y' := hy.symm
      have h1 : y = h * y' * (h : Ω)⁻¹ := by rw [← this]; group
      rw [h1]
      exact H.mul_mem (H.mul_mem h.2 y'.2) (H.inv_mem h.2)
    refine ⟨⟨y, hyH⟩, ?_, rfl⟩
    rw [← hh]
    refine (mem_smul_sylow Q₁ h ⟨y, hyH⟩).2 ?_
    have : (h : H)⁻¹ * ⟨y, hyH⟩ * h = y' := Subtype.ext hy.symm
    rw [this]
    exact hy'

theorem isSylowOf_card_le {T R H : Subgroup Ω} (hT : IsSylowOf p T H) (hR : IsPGroup p R)
    (hRH : R ≤ H) : Nat.card R ≤ Nat.card T := by
  obtain ⟨T', hRT', hT'⟩ := exists_isSylowOf_ge hR hRH
  rw [hT.card_eq, ← hT'.card_eq]
  exact Subgroup.card_le_of_le hRT'

omit [Fact p.Prime] [Finite Ω] in
theorem isSylowOf_le_of_le_normalizer {T N H : Subgroup Ω} (hT : IsSylowOf p T H)
    (hNp : IsPGroup p N) (hNH : N ≤ H) (hHN : H ≤ Subgroup.normalizer (N : Set Ω)) : N ≤ T := by
  obtain ⟨Q, rfl⟩ := hT
  have hN' : (Subgroup.comap H.subtype N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).2 hHN
  have h1 : N.subgroupOf H ≤ Q := (hNp.comap_subtype (K := H)).le_sylow_of_normal Q
  intro x hx
  exact ⟨⟨x, hNH hx⟩, h1 hx, rfl⟩

end SylowTools

end CFSG.ClassicalInvolution.GlaubermanAut

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux

open CFSG.ABGLocalTools in
public theorem torA_frattini_ker {Γ Q : Type*} [Group Γ] [Finite Γ] [Group Q] {p : ℕ}
    [Fact p.Prime]
    (ψ : Γ →* Q) (hcop : Nat.Coprime p (Nat.card ψ.ker)) {T : Subgroup Γ} (hT : IsPGroup p T)
    {j : Γ} (hj : ψ j ∈ Subgroup.normalizer ((T.map ψ : Subgroup Q) : Set Q)) :
    ∃ n ∈ Subgroup.normalizer (T : Set Γ), ψ n = ψ j := by
  classical
  set K := ψ.ker with hK
  set H : Subgroup Γ := K ⊔ T with hH
  have hTH : IsSylowOf p T H := by
    rw [isSylowOf_iff]
    refine ⟨le_sup_right, hT, ?_⟩
    rw [hH, relIndex_sup_eq_relIndex_of_normal K T]
    intro hdvd
    exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop)
      (hdvd.trans (Subgroup.index_dvd_card (T.subgroupOf K)))
  set Tj : Subgroup Γ := T.map (MulAut.conj j).toMonoidHom with hTj
  have hmemTj : ∀ y, y ∈ Tj ↔ j⁻¹ * y * j ∈ T := by
    intro y
    rw [hTj, Subgroup.mem_map_equiv]
    simp [MulAut.conj_symm_apply]
  have hTjH : Tj ≤ H := by
    intro y hy
    rw [hmemTj] at hy
    have h1 : ψ y ∈ T.map ψ := by
      have h2 := (Subgroup.mem_normalizer_iff.mp hj (ψ (j⁻¹ * y * j))).mp
        (Subgroup.mem_map_of_mem ψ hy)
      have e : ψ j * ψ (j⁻¹ * y * j) * (ψ j)⁻¹ = ψ y := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        group
      rwa [e] at h2
    obtain ⟨t', ht', hψ⟩ := h1
    have hk : y * t'⁻¹ ∈ K := by
      rw [hK, MonoidHom.mem_ker, map_mul, map_inv, ← hψ, mul_inv_cancel]
    have : y = (y * t'⁻¹) * t' := by group
    rw [this]
    exact Subgroup.mul_mem_sup hk ht'
  have hcardTj : Nat.card Tj = Nat.card T :=
    Subgroup.card_map_of_injective (MulAut.conj j).injective
  have hTjS : IsSylowOf p Tj H := isSylowOf_of_card hTjH (by rw [hcardTj]; exact hTH.card_eq)
  obtain ⟨x, hxH, hx⟩ := CFSG.ClassicalInvolution.GlaubermanAut.isSylowOf_exists_conj hTH hTjS
  obtain ⟨k, hk, t, htT, hkt⟩ := Subgroup.mem_sup_of_normal_left.mp hxH
  subst hkt
  refine ⟨k⁻¹ * j, ?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro y
    have h1 : y ∈ T ↔ j * y * j⁻¹ ∈ Tj := by
      rw [hmemTj]
      have : j⁻¹ * (j * y * j⁻¹) * j = y := by group
      rw [this]
    have h2 : (j * y * j⁻¹ ∈ Tj) ↔ (k * t)⁻¹ * (j * y * j⁻¹) * (k * t) ∈ T := hx _
    have h3 : (k * t)⁻¹ * (j * y * j⁻¹) * (k * t) =
        t⁻¹ * ((k⁻¹ * j) * y * (k⁻¹ * j)⁻¹) * t := by group
    have h4 : t⁻¹ * ((k⁻¹ * j) * y * (k⁻¹ * j)⁻¹) * t ∈ T ↔
        (k⁻¹ * j) * y * (k⁻¹ * j)⁻¹ ∈ T := by
      constructor
      · intro h
        have := T.mul_mem (T.mul_mem htT h) (T.inv_mem htT)
        simpa [mul_assoc] using this
      · intro h
        exact T.mul_mem (T.mul_mem (T.inv_mem htT) h) htT
    rw [h1, h2, h3, h4]
  · rw [map_mul, map_inv, MonoidHom.mem_ker.mp hk, inv_one, one_mul]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
