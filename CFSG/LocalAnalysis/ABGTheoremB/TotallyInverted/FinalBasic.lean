module

public import CFSG.LocalAnalysis.ABGTheoremB.TotallyInverted.Statements
public import CFSG.LocalAnalysis.ABGTheoremB.SettingAPI
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.LocalAnalysis.ABGTheoremB.TotallyInverted.Data

public section

namespace CFSG.ABGTheoremB.TotallyInverted.Sec11

open CFSG.ABGLocalTools
open scoped Pointwise

variable {G : Type} [Group G]

theorem conjSub_conjSub (g h : G) (X : Subgroup G) :
    conjSub g (conjSub h X) = conjSub (g * h) X := by
  ext y
  simp only [Omnibus.mem_conjSub]
  rw [show h⁻¹ * (g⁻¹ * y * g) * h = (g * h)⁻¹ * y * (g * h) by group]

theorem conjSub_inv_conjSub (g : G) (X : Subgroup G) : conjSub g⁻¹ (conjSub g X) = X := by
  rw [conjSub_conjSub, inv_mul_cancel, Semidihedral.AllPrime.fi_conjSub_one]

theorem conjSub_conjSub_inv (g : G) (X : Subgroup G) : conjSub g (conjSub g⁻¹ X) = X := by
  rw [conjSub_conjSub, mul_inv_cancel, Semidihedral.AllPrime.fi_conjSub_one]

theorem conjSub_le_iff {g : G} {X Y : Subgroup G} : conjSub g X ≤ Y ↔ X ≤ conjSub g⁻¹ Y := by
  rw [← Sec10.conjSub_le_conjSub_iff (g := g⁻¹), conjSub_inv_conjSub]

theorem conjSub_injective (g : G) : Function.Injective (conjSub g) := fun X Y h => by
  rw [← conjSub_inv_conjSub g X, h, conjSub_inv_conjSub]

theorem conjSub_top (g : G) : conjSub g (⊤ : Subgroup G) = ⊤ := by
  ext y
  simp [Omnibus.mem_conjSub]

theorem conjSub_eq_bot_iff {g : G} {X : Subgroup G} : conjSub g X = ⊥ ↔ X = ⊥ := by
  constructor
  · intro h
    exact conjSub_injective g (h.trans (Conjugacy.conjSub_bot g).symm)
  · rintro rfl
    exact Conjugacy.conjSub_bot g

theorem normalizer_conjSub (g : G) (X : Subgroup G) :
    Subgroup.normalizer (conjSub g X : Set G) = conjSub g (Subgroup.normalizer (X : Set G)) := by
  ext y
  rw [← DataConstruction.conjSub_eq_self_iff, Omnibus.mem_conjSub, ← DataConstruction.conjSub_eq_self_iff, conjSub_conjSub]
  constructor
  · intro h
    rw [show g⁻¹ * y * g = g⁻¹ * (y * g) by group, ← conjSub_conjSub, h, conjSub_inv_conjSub]
  · intro h
    rw [show y * g = g * (g⁻¹ * y * g) by group, ← conjSub_conjSub, h]

theorem le_normalizer_conjSub {g : G} {C X : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) (hC : C ≤ Subgroup.normalizer (X : Set G)) :
    C ≤ Subgroup.normalizer (conjSub g X : Set G) := by
  rw [normalizer_conjSub, ← DataConstruction.conjSub_eq_self_iff.mpr hg]
  exact Conjugacy.conjSub_mono hC

theorem conjSub_centralizer_singleton (g t : G) :
    conjSub g (Subgroup.centralizer ({t} : Set G)) =
      Subgroup.centralizer ({g * t * g⁻¹} : Set G) := by
  ext y
  rw [Omnibus.mem_conjSub, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc y * (g * t * g⁻¹) = g * (g⁻¹ * y * g * t) * g⁻¹ := by group
      _ = g * (t * (g⁻¹ * y * g)) * g⁻¹ := by rw [h]
      _ = g * t * g⁻¹ * y := by group
  · intro h
    calc g⁻¹ * y * g * t = g⁻¹ * (y * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * t * g⁻¹ * y) * g := by rw [h]
      _ = t * (g⁻¹ * y * g) := by group

theorem conjSub_mem_maximals {𝓢 : Set (Subgroup G)} {g : G}
    (h₁ : ∀ U ∈ 𝓢, conjSub g U ∈ 𝓢) (h₂ : ∀ U ∈ 𝓢, conjSub g⁻¹ U ∈ 𝓢) {U : Subgroup G}
    (hU : U ∈ maximals 𝓢) : conjSub g U ∈ maximals 𝓢 := by
  refine ⟨h₁ U hU.1, fun R hR hUR => ?_⟩
  have h := hU.2 (conjSub g⁻¹ R) (h₂ R hR) (by rwa [← conjSub_le_iff])
  rw [← h, conjSub_conjSub_inv]

theorem conjSub_mem_signalizersPerm {H X Y U : Subgroup G} {p : ℕ} {g : G}
    (hX : g ∈ Subgroup.normalizer (X : Set G)) (hY : g ∈ Subgroup.normalizer (Y : Set G))
    (hU : U ∈ signalizersPerm H X Y p) : conjSub g U ∈ signalizersPerm (conjSub g H) X Y p := by
  obtain ⟨⟨hUH, hUp, hXU, hUX⟩, hperm⟩ := hU
  refine ⟨⟨Conjugacy.conjSub_mono hUH, Conjugacy.isPGroup_conjSub hUp g, le_normalizer_conjSub hX hXU, ?_⟩, ?_⟩
  · rw [← DataConstruction.conjSub_eq_self_iff.mpr hX, ← Conjugacy.conjSub_inf, hUX, Conjugacy.conjSub_bot]
  · have hY' : ∀ y : G, y ∈ Y ↔ g⁻¹ * y * g ∈ Y := by
      intro y
      rw [← Omnibus.mem_conjSub, DataConstruction.conjSub_eq_self_iff.mpr hY]
    have key : ∀ {A B : Subgroup G}, (A : Set G) * B = B * A →
        conjSub g B = B → (conjSub g A : Set G) * conjSub g B ⊆ conjSub g B * conjSub g A := by
      intro A B hAB _ z hz
      obtain ⟨u, hu, c, hc, rfl⟩ := hz
      rw [SetLike.mem_coe, Omnibus.mem_conjSub] at hu hc
      have hmem : (g⁻¹ * u * g) * (g⁻¹ * c * g) ∈ (A : Set G) * B := ⟨_, hu, _, hc, rfl⟩
      rw [hAB] at hmem
      obtain ⟨c', hc', u', hu', he⟩ := hmem
      have he : c' * u' = (g⁻¹ * u * g) * (g⁻¹ * c * g) := he
      refine ⟨g * c' * g⁻¹, Omnibus.conj_mem_conjSub hc', g * u' * g⁻¹, Omnibus.conj_mem_conjSub hu', ?_⟩
      calc g * c' * g⁻¹ * (g * u' * g⁻¹) = g * (c' * u') * g⁻¹ := by group
        _ = g * ((g⁻¹ * u * g) * (g⁻¹ * c * g)) * g⁻¹ := by rw [he]
        _ = u * c := by group
    have hYg : conjSub g Y = Y := DataConstruction.conjSub_eq_self_iff.mpr hY
    have h₁ := key hperm hYg
    rw [hYg] at h₁
    refine Set.Subset.antisymm h₁ ?_
    intro z hz
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    rw [SetLike.mem_coe, Omnibus.mem_conjSub] at hu
    have hmem : (g⁻¹ * c * g) * (g⁻¹ * u * g) ∈ (Y : Set G) * U :=
      ⟨_, (hY' c).mp hc, _, hu, rfl⟩
    rw [← hperm] at hmem
    obtain ⟨u', hu', c', hc', he⟩ := hmem
    have he : u' * c' = (g⁻¹ * c * g) * (g⁻¹ * u * g) := he
    refine ⟨g * u' * g⁻¹, Omnibus.conj_mem_conjSub hu', g * c' * g⁻¹, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← hYg]
      exact Omnibus.conj_mem_conjSub hc'
    · calc g * u' * g⁻¹ * (g * c' * g⁻¹) = g * (u' * c') * g⁻¹ := by group
        _ = g * ((g⁻¹ * c * g) * (g⁻¹ * u * g)) * g⁻¹ := by rw [he]
        _ = c * u := by group

theorem conjSub_mem_maximals_signalizersPerm {X Y U : Subgroup G} {p : ℕ} {g : G}
    (hX : g ∈ Subgroup.normalizer (X : Set G)) (hY : g ∈ Subgroup.normalizer (Y : Set G))
    (hU : U ∈ maximals (signalizersPerm ⊤ X Y p)) :
    conjSub g U ∈ maximals (signalizersPerm ⊤ X Y p) := by
  refine conjSub_mem_maximals (fun V hV => ?_) (fun V hV => ?_) hU
  · simpa [conjSub_top] using conjSub_mem_signalizersPerm hX hY hV
  · simpa [conjSub_top] using
      conjSub_mem_signalizersPerm (Subgroup.inv_mem _ hX) (Subgroup.inv_mem _ hY) hV

section Setting

variable {σ : Setting G}

theorem C_le_Ns (i : Fin 3) : σ.C ≤ σ.Ns i := fun _ hc =>
  Subgroup.mem_centralizer_singleton_iff.mpr
    ((Subgroup.mem_centralizer_iff.mp hc) _ (Conjugacy.xs_mem_T i)).symm

theorem C_le_normalizer_Ps (r : ℕ) (i : Fin 3) :
    σ.C ≤ Subgroup.normalizer (σ.Ps r i : Set G) :=
  (C_le_Ns i).trans (Conjugacy.le_normalizer_pCoreIn r _)

theorem inf_T_eq_bot [Finite G] (hσ : σ.IsValid) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {X : Subgroup G} (hX : IsPGroup p X) : X ⊓ σ.T = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  exact disjoint_iff.mp (IsPGroup.disjoint_of_ne p 2 hp2 X σ.T hX (Omnibus.T_isPGroup hσ))

end Setting

section Data

variable [Finite G] {σ : Setting G} {r : ℕ}

theorem a_mem_normalizer_T (Δ : Data σ r) : Δ.a ∈ Subgroup.normalizer (σ.T : Set G) := by
  apply od_mem_normalizer_of_conj_subset
  have key : Subgroup.closure ({σ.x, σ.x₂} : Set G) ≤
      σ.T.comap (MulAut.conj Δ.a).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro t (rfl | rfl)
    · have h := Δ.a_cycle 0
      change Δ.a * σ.x * Δ.a⁻¹ ∈ σ.T
      rw [show Δ.a * σ.x * Δ.a⁻¹ = σ.xs 1 from h]
      exact Conjugacy.xs_mem_T 1
    · have h := Δ.a_cycle 1
      change Δ.a * σ.x₂ * Δ.a⁻¹ ∈ σ.T
      rw [show Δ.a * σ.x₂ * Δ.a⁻¹ = σ.xs 2 from h]
      exact Conjugacy.xs_mem_T 2
  intro t ht
  exact key ht

theorem a_mem_normalizer_C (Δ : Data σ r) : Δ.a ∈ Subgroup.normalizer (σ.C : Set G) :=
  Δ.a_mem

theorem C_le_normalizer_R (Δ : Data σ r) (i : Fin 3) :
    σ.C ≤ Subgroup.normalizer (R Δ i : Set G) :=
  Quasithin.H13.Ch4.CentK.le_normalizer_sup_centKU5 (Δ.Q_C i).1 (C_le_normalizer_Ps r i)

theorem C_le_normalizer_Rs (Δ : Data σ r) (i : Fin 3) :
    σ.C ≤ Subgroup.normalizer (Rs Δ i : Set G) :=
  Quasithin.H13.Ch4.CentK.le_normalizer_sup_centKU5 (Δ.Q_C i).2 (C_le_normalizer_Ps r i)

theorem conjSub_R (Δ : Data σ r) (i : Fin 3) : conjSub Δ.a (R Δ i) = R Δ (i + 1) := by
  rw [R, R, Conjugacy.conjSub_sup, (Δ.Q_conj i).1, Δ.P_conj i]

theorem conjSub_Rs (Δ : Data σ r) (i : Fin 3) : conjSub Δ.a (Rs Δ i) = Rs Δ (i + 1) := by
  rw [Rs, Rs, Conjugacy.conjSub_sup, (Δ.Q_conj i).2, Δ.P_conj i]

theorem R_mem_maximals (Δ : Data σ r) (i : Fin 3) :
    R Δ i ∈ maximals (signalizers (σ.Ns i) σ.C r) := by
  rw [Δ.lemma71 i]
  split_ifs with h
  · exact Or.inl (sup_comm _ _)
  · rw [R, (Δ.Q_trivial h i).1, bot_sup_eq]
    rfl

theorem Rs_mem_maximals (Δ : Data σ r) (i : Fin 3) :
    Rs Δ i ∈ maximals (signalizers (σ.Ns i) σ.C r) := by
  rw [Δ.lemma71 i]
  split_ifs with h
  · exact Or.inr (sup_comm _ _)
  · rw [Rs, (Δ.Q_trivial h i).2, bot_sup_eq]
    rfl

end Data

end CFSG.ABGTheoremB.TotallyInverted.Sec11
