module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.AppCSplit
public import CFSG.Quasithin.Background.G2A5
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

namespace CFSG.Quasithin.H13.A5

open CFSG.Open CFSG.Blueprint CFSG.QuasithinUnique CFSG.Quasithin CFSG.Quasithin.A5Model
open CFSG.QuasithinUnique.AppC CFSG.QuasithinUnique.A5.Delta5 Equiv
open scoped commutatorElement

section Split

variable {G : Type} [Group G] [Finite G] {L X : Subgroup G}

theorem blockQ_comm_pCoreOf_of (hL : IsShort2 L) (h5 : IsAltType L 5) (hLX : L ≤ X)
    (hXN : X ≤ Subgroup.normalizer (L : Set G)) (hX2 : ∀ g ∈ X, ∃ k : ℕ, g ^ 2 ^ k ∈ L)
    {q n : G} (hq : q ∈ pCoreOf 2 X) (hn : n ∈ blockQ L) : q * n = n * q := by
  have hbb1 : ∀ ℓ ∈ L, q * ℓ * q⁻¹ * ℓ⁻¹ ∈ blockU L := fun ℓ hℓ =>
    C1.commutator_mem_blockU_of_mem_blockQ hL
      (fun l hl => C1.commutator_mem_blockQ_of_mem_pCoreOf hLX hXN hq hl) ℓ hℓ
  have hqC : ∀ u ∈ blockU L, q * u = u * q := by
    intro u hu
    have hqH : q ∈ X ⊓ Subgroup.centralizer (blockU L : Set G) := by
      rw [C1.inf_centralizer_blockU_eq hL hLX hXN hX2]; exact hq
    exact (Subgroup.mem_centralizer_iff.1 hqH.2 u hu).symm
  have hnL : n ∈ L := Setup.Campbell.blockQ_le_self L hn
  set e : G := q * n * q⁻¹ * n⁻¹ with he
  have heU : e ∈ blockU L := hbb1 n hnL
  have hcent : ∀ ℓ ∈ L, ℓ * e * ℓ⁻¹ = e := by
    intro ℓ hℓ
    set c : G := q * ℓ * q⁻¹ * ℓ⁻¹ with hc
    have hcU : c ∈ blockU L := hbb1 ℓ hℓ
    set m : G := ℓ * n * ℓ⁻¹ with hm
    have hmQ : m ∈ blockQ L := conj_mem_blockQ hℓ hn
    set w : G := ℓ * e * ℓ⁻¹ with hw
    have hwU : w ∈ blockU L := conj_mem_blockU hℓ heU
    set u₁ : G := ℓ * n * ℓ⁻¹ * n⁻¹ with hu₁
    have hu₁U : u₁ ∈ blockU L := C1.commutator_mem_blockU' hℓ hn
    have h1 : q * ℓ * q⁻¹ = c * ℓ := by rw [hc]; group
    have h2 : q * n * q⁻¹ = e * n := by rw [he]; group
    have hcw : c * w = w * c := blockU_comm_blockU hL hcU hwU
    have hcm : c * m = m * c := C1.blockU_comm hL c hcU m hmQ
    have h3 : q * m * q⁻¹ = w * m := by
      calc q * m * q⁻¹ = (q * ℓ * q⁻¹) * (q * n * q⁻¹) * (q * ℓ * q⁻¹)⁻¹ := by rw [hm]; group
        _ = (c * ℓ) * (e * n) * (c * ℓ)⁻¹ := by rw [h1, h2]
        _ = c * (ℓ * e * ℓ⁻¹) * (ℓ * n * ℓ⁻¹) * c⁻¹ := by group
        _ = c * w * m * c⁻¹ := rfl
        _ = w * m := by
          rw [hcw, mul_assoc w c m, hcm]; group
    have hmu : m = u₁ * n := by rw [hm, hu₁]; group
    have hq1 : q * u₁ * q⁻¹ = u₁ := by rw [hqC u₁ hu₁U]; group
    have heu : u₁ * e = e * u₁ := blockU_comm_blockU hL hu₁U heU
    have h4 : q * m * q⁻¹ = u₁ * e * n := by
      calc q * m * q⁻¹ = (q * u₁ * q⁻¹) * (q * n * q⁻¹) := by rw [hmu]; group
        _ = u₁ * (e * n) := by rw [hq1, h2]
        _ = u₁ * e * n := by group
    have h5' : w * (u₁ * n) = u₁ * e * n := by rw [← hmu, ← h3, h4]
    have h6 : w * u₁ = u₁ * e := by
      have := h5'
      rw [← mul_assoc] at this
      exact mul_right_cancel this
    have hwu : w * u₁ = u₁ * w := blockU_comm_blockU hL hwU hu₁U
    rw [hwu] at h6
    exact mul_left_cancel h6
  have hZ : e ∈ blockZ L := ⟨heU, Subgroup.mem_centralizer_iff.2 fun ℓ hℓ => by
    have := hcent ℓ hℓ
    calc ℓ * e = (ℓ * e * ℓ⁻¹) * ℓ := by group
      _ = e * ℓ := by rw [this]⟩
  have hZ1 : e = 1 := by
    have := hZ
    rw [blockZ_eq_bot_of_alt5 hL h5] at this
    exact this
  have : q * n * q⁻¹ * n⁻¹ = 1 := hZ1
  calc q * n = (q * n * q⁻¹ * n⁻¹) * (n * q) := by group
    _ = n * q := by rw [this, one_mul]

theorem split_of_A5block (hL : IsShort2 L) (h5 : IsAltType L 5) (hLX : L ≤ X)
    (hXN : X ≤ Subgroup.normalizer (L : Set G)) (hX2 : ∀ g ∈ X, ∃ k : ℕ, g ^ 2 ^ k ∈ L)
    {q : G} (hq : q ∈ pCoreOf 2 X) :
    ∃ u ∈ blockU L, ∃ d ∈ pCoreOf 2 X ⊓ Subgroup.centralizer (L : Set G), q = u * d := by
  classical
  obtain ⟨P⟩ := nonempty_a5pi hL h5
  have hbb1 : ∀ ℓ ∈ L, q * ℓ * q⁻¹ * ℓ⁻¹ ∈ blockU L := fun ℓ hℓ =>
    C1.commutator_mem_blockU_of_mem_blockQ hL
      (fun l hl => C1.commutator_mem_blockQ_of_mem_pCoreOf hLX hXN hq hl) ℓ hℓ
  have hUP : blockU L ≤ pCoreOf 2 X :=
    (Ch4.G2Ru.blockU_le_blockQ hL).trans (C1.le_pCoreOf_of_normalized ((Setup.Campbell.blockQ_le_self L).trans hLX)
      (fun _ hg => C1.mem_normalizer_blockQ (hXN hg)) (C1.blockQ_isPGroup L))
  let cU : ↥L → ↥(blockU L) := fun γ => ⟨q * γ * q⁻¹ * (γ : G)⁻¹, hbb1 γ γ.2⟩
  let ρ : ↥L →* Perm (Fin 5) := (alternatingGroup (Fin 5)).subtype.comp P.α
  let W : ↥L → (Fin 5 → ZMod 2) := fun γ => (Multiplicative.toAdd (P.β (cU γ))).1
  have hcU_mul : ∀ a b : ↥L, cU (a * b) = cU a *
      ⟨(a : G) * (cU b : G) * (a : G)⁻¹, conj_mem_blockU a.2 (cU b).2⟩ := by
    intro a b
    apply Subtype.ext
    show q * ((a : G) * b) * q⁻¹ * ((a : G) * b)⁻¹ =
      (q * a * q⁻¹ * (a : G)⁻¹) * ((a : G) * (q * b * q⁻¹ * (b : G)⁻¹) * (a : G)⁻¹)
    group
  have hπρ : ∀ a : ↥L, P.π ⟨(a : G), Subgroup.le_normalizer a.2⟩ = ρ a := fun a =>
    P.hπα (a : G) a.2
  have hW : ∀ a b : ↥L, W (a * b) = W a + pact (ρ a) (W b) := by
    intro a b
    have h1 : P.β (cU (a * b)) = P.β (cU a) *
        P.β ⟨(a : G) * (cU b : G) * (a : G)⁻¹, conj_mem_blockU a.2 (cU b).2⟩ := by
      rw [hcU_mul, map_mul]
    have h2 := P.hcomp ⟨(a : G), Subgroup.le_normalizer a.2⟩ (cU b)
      ⟨(a : G) * (cU b : G) * (a : G)⁻¹, conj_mem_blockU a.2 (cU b).2⟩ rfl
    rw [hπρ a] at h2
    show (Multiplicative.toAdd (P.β (cU (a * b)))).1 =
      (Multiplicative.toAdd (P.β (cU a))).1 + pact (ρ a) (Multiplicative.toAdd (P.β (cU b))).1
    rw [h1, toAdd_mul, h2]
    rfl
  have hρ : ∀ σ : Perm (Fin 5), Perm.sign σ = 1 → ∃ γ, ρ γ = σ := by
    intro σ hσ
    obtain ⟨γ, hγ⟩ := P.hα (⟨σ, Equiv.Perm.mem_alternatingGroup.2 hσ⟩ : alternatingGroup (Fin 5))
    exact ⟨γ, by simp only [ρ, MonoidHom.comp_apply, hγ]; rfl⟩
  have hρev : ∀ γ, Perm.sign (ρ γ) = 1 := fun γ => Equiv.Perm.mem_alternatingGroup.1 (P.α γ).2
  have hker : ∀ k, ρ k = 1 → W k = 0 := by
    intro k hk
    have hαk : P.α k = 1 := Subtype.ext hk
    have hk' : k ∈ P.α.ker := hαk
    rw [P.hαk] at hk'
    have hkQ : (k : G) ∈ blockQ L := (ModA5.mem_pCore_iff_mem_blockQ' k).1 hk'
    have hcomm := blockQ_comm_pCoreOf_of hL h5 hLX hXN hX2 hq hkQ
    have hc1 : cU k = 1 := by
      apply Subtype.ext
      show q * (k : G) * q⁻¹ * (k : G)⁻¹ = 1
      rw [hcomm]; group
    show (Multiplicative.toAdd (P.β (cU k))).1 = 0
    rw [hc1, map_one]
    rfl
  obtain ⟨w₀, hw₀, hcob⟩ := cocycle_coboundary ρ hρ hρev W hW hker
  have hw₀' : w₀ ∈ evenWeight 5 := (mem_evenWeight_iff w₀).2 hw₀
  set u₀ : ↥(blockU L) := P.β.symm (Multiplicative.ofAdd ⟨w₀, hw₀'⟩) with hu₀
  have hβu₀ : P.β u₀ = Multiplicative.ofAdd ⟨w₀, hw₀'⟩ := by rw [hu₀]; simp
  refine ⟨((u₀⁻¹ : ↥(blockU L)) : G), (u₀⁻¹).2, (u₀ : G) * q, ⟨?_, ?_⟩, ?_⟩
  · exact mul_mem (hUP u₀.2) hq
  · refine Subgroup.mem_centralizer_iff.2 fun γ hγ => ?_
    set g : ↥L := ⟨γ, hγ⟩ with hg
    have hvanish : u₀ * cU g * ⟨(g : G) * (u₀ : G) * (g : G)⁻¹, conj_mem_blockU hγ u₀.2⟩⁻¹ = 1 := by
      apply P.β.injective
      rw [map_mul, map_mul, map_inv, map_one]
      apply Multiplicative.toAdd.injective
      have h2 := P.hcomp ⟨(g : G), Subgroup.le_normalizer g.2⟩ u₀
        ⟨(g : G) * (u₀ : G) * (g : G)⁻¹, conj_mem_blockU hγ u₀.2⟩ rfl
      rw [hπρ g, hβu₀] at h2
      rw [toAdd_mul, toAdd_mul, toAdd_inv, h2, hβu₀]
      apply Subtype.ext
      funext i
      have hc := congrFun (hcob g) i
      simp only [Pi.add_apply] at hc
      show w₀ i + W g i + -(pact (ρ g) w₀ i) = 0
      rw [hc]
      generalize w₀ i = a
      generalize pact (ρ g) w₀ i = b
      revert a b
      decide
    have hX' : (u₀ : G) * (q * (γ : G) * q⁻¹ * (γ : G)⁻¹) *
        ((γ : G) * (u₀ : G) * (γ : G)⁻¹)⁻¹ = 1 := congrArg Subtype.val hvanish
    have h' : (u₀ : G) * q * γ * q⁻¹ * (u₀ : G)⁻¹ * (γ : G)⁻¹ = 1 := by
      rw [← hX']; group
    have h'' : (u₀ : G) * q * γ * q⁻¹ * (u₀ : G)⁻¹ = γ := mul_inv_eq_one.1 h'
    calc (γ : G) * ((u₀ : G) * q) = ((u₀ : G) * q * γ * q⁻¹ * (u₀ : G)⁻¹) * ((u₀ : G) * q) := by
          rw [h'']
      _ = (u₀ : G) * q * γ := by group
  · show q = (u₀⁻¹ : ↥(blockU L)) * ((u₀ : G) * q)
    simp

end Split

end CFSG.Quasithin.H13.A5
