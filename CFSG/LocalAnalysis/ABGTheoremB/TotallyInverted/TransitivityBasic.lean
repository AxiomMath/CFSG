module

public import CFSG.GroupTheory.ABGLocalTools.OddInvolution
public import CFSG.CharacterTheory.Wreathed.InvertedOddCyclingLiftSupport
public import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.Walter.Transitivity.Coprime
public import CFSG.LocalAnalysis.ABGTheoremB.SettingAPI
public import CFSG.LocalAnalysis.ABGTheoremB.TotallyInverted.Statements
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.LocalAnalysis.ABGTheoremB.Setting
import CFSG.Shared.LocalAnalysis.ABGTheoremB.TotallyInverted.Data
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.ABGTheoremB.TotallyInverted.Sec10

open CFSG.QuasiDihedralFusion CFSG.ABGLocalTools
open scoped Pointwise

variable {G : Type} [Group G]

theorem conjSub_mul (g h : G) (X : Subgroup G) :
    conjSub (g * h) X = conjSub g (conjSub h X) := by
  ext x
  simp only [Omnibus.mem_conjSub, mul_inv_rev]
  constructor <;> intro hx <;> simpa [mul_assoc] using hx

theorem conjSub_inv_conjSub (g : G) (X : Subgroup G) : conjSub g⁻¹ (conjSub g X) = X := by
  rw [← conjSub_mul, inv_mul_cancel, Semidihedral.AllPrime.fi_conjSub_one]

theorem conjSub_conjSub_inv (g : G) (X : Subgroup G) : conjSub g (conjSub g⁻¹ X) = X := by
  rw [← conjSub_mul, mul_inv_cancel, Semidihedral.AllPrime.fi_conjSub_one]

theorem conjSub_injective (g : G) : Function.Injective (conjSub g : Subgroup G → Subgroup G) :=
  fun _ _ h => le_antisymm (conjSub_le_conjSub_iff.mp h.le) (conjSub_le_conjSub_iff.mp h.ge)

theorem le_normalizer_iff_conjSub {X : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (X : Set G) ↔ conjSub g X = X := by
  refine ⟨Omnibus.conjSub_eq_self, fun h => ?_⟩
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← h]
    exact Omnibus.conj_mem_conjSub hx
  · intro hx
    rw [← h, Omnibus.mem_conjSub] at hx
    simpa [mul_assoc] using hx

theorem conjSub_top (g : G) : conjSub g (⊤ : Subgroup G) = ⊤ := by
  ext x
  simp [Omnibus.mem_conjSub]

theorem conjSub_eq_bot_iff {g : G} {X : Subgroup G} : conjSub g X = ⊥ ↔ X = ⊥ :=
  ⟨fun h => conjSub_injective g (h.trans (Conjugacy.conjSub_bot g).symm), fun h => h ▸ Conjugacy.conjSub_bot g⟩

theorem conjSub_centralizer_singleton (g y : G) :
    conjSub g (Subgroup.centralizer ({y} : Set G)) =
      Subgroup.centralizer ({g * y * g⁻¹} : Set G) := by
  ext x
  rw [Omnibus.mem_conjSub, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc x * (g * y * g⁻¹) = g * ((g⁻¹ * x * g) * y) * g⁻¹ := by group
      _ = g * (y * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = g * y * g⁻¹ * x := by group
  · intro h
    calc g⁻¹ * x * g * y = g⁻¹ * (x * (g * y * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * y * g⁻¹ * x) * g := by rw [h]
      _ = y * (g⁻¹ * x * g) := by group

theorem conjSub_normalizer (g : G) (X : Subgroup G) :
    conjSub g (Subgroup.normalizer (X : Set G)) =
      Subgroup.normalizer ((conjSub g X : Subgroup G) : Set G) := by
  ext x
  rw [Omnibus.mem_conjSub, le_normalizer_iff_conjSub, le_normalizer_iff_conjSub]
  constructor
  · intro h
    calc conjSub x (conjSub g X) = conjSub g (conjSub (g⁻¹ * x * g) X) := by
          rw [← conjSub_mul, ← conjSub_mul]; congr 1; group
      _ = conjSub g X := by rw [h]
  · intro h
    calc conjSub (g⁻¹ * x * g) X = conjSub g⁻¹ (conjSub x (conjSub g X)) := by
          rw [← conjSub_mul, ← conjSub_mul]
      _ = X := by rw [h, conjSub_inv_conjSub]

theorem conjSub_centralizer (g : G) (X : Subgroup G) :
    conjSub g (Subgroup.centralizer (X : Set G)) =
      Subgroup.centralizer ((conjSub g X : Subgroup G) : Set G) := by
  ext x
  rw [Omnibus.mem_conjSub, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    rw [SetLike.mem_coe, Omnibus.mem_conjSub] at hy
    have := h _ hy
    calc y * x = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by rw [this]
      _ = x * y := by group
  · intro h y hy
    have := h (g * y * g⁻¹) (Omnibus.conj_mem_conjSub hy)
    calc y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [this]
      _ = g⁻¹ * x * g * y := by group

noncomputable def conjSubEquiv (g : G) (X : Subgroup G) : X ≃* conjSub g X :=
  X.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective

theorem subtype_comp_conjSubEquiv (g : G) (X : Subgroup G) :
    (conjSub g X).subtype.comp (conjSubEquiv g X).toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp X.subtype := by
  ext x
  rfl

theorem pCoreIn_conjSub (p : ℕ) (g : G) (X : Subgroup G) :
    pCoreIn p (conjSub g X) = conjSub g (pCoreIn p X) := by
  rw [pCoreIn, ← CFSG.pCore_map_iso p (conjSubEquiv g X), Subgroup.map_map,
    subtype_comp_conjSubEquiv, ← Subgroup.map_map]
  rfl

theorem oddCoreIn_conjSub [Finite G] (g : G) (X : Subgroup G) :
    oddCoreIn (conjSub g X) = conjSub g (oddCoreIn X) := by
  rw [oddCoreIn, ← Setting.oddCore_map_mulEquiv_aux (conjSubEquiv g X), Subgroup.map_map,
    subtype_comp_conjSubEquiv, ← Subgroup.map_map]
  rfl

theorem eq_one_of_eq_inv_of_odd {K : Subgroup G} (hK : Odd (Nat.card K)) {u : G} (hu : u ∈ K)
    (h : u = u⁻¹) : u = 1 := by
  have h2 : u ^ 2 ∈ (⊥ : Subgroup G) := by
    rw [Subgroup.mem_bot, pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel u
  simpa using Sec11.mem_of_sq_mem (odd_orderOf_of_odd_card hK hu) h2

theorem odd_card_of_isPGroup {p : ℕ} [Fact p.Prime] (hp : Odd p) {K : Subgroup G} [Finite K]
    (hK : IsPGroup p K) : Odd (Nat.card K) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  rw [hk]
  exact hp.pow

section Setting

variable {σ : Setting G}

theorem x₃_eq : σ.x₃ = σ.x * σ.x₂ := rfl

theorem x₃_mem_T : σ.x₃ ∈ σ.T := σ.T.mul_mem σ.x_mem_T σ.x₂_mem_T

theorem mem_C_iff_commute_xs {c : G} : c ∈ σ.C ↔ ∀ i : Fin 3, c * σ.xs i = σ.xs i * c := by
  constructor
  · intro hc i
    exact ((Subgroup.mem_centralizer_iff.mp hc) _ (Conjugacy.xs_mem_T i)).symm
  · intro h
    rw [Setting.C, Setting.T, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
    intro y hy
    rcases hy with rfl | rfl
    · exact (h 0).symm
    · exact (h 1).symm

theorem commute_of_mem_C {c : G} (hc : c ∈ σ.C) (i : Fin 3) : c * σ.xs i = σ.xs i * c :=
  mem_C_iff_commute_xs.mp hc i

theorem C_le_Ns (i : Fin 3) : σ.C ≤ σ.Ns i := fun _ hc =>
  Subgroup.mem_centralizer_singleton_iff.mpr (commute_of_mem_C hc i)

theorem Ns_le_normalizer_Ps (r : ℕ) (i : Fin 3) :
    σ.Ns i ≤ Subgroup.normalizer ((σ.Ps r i : Subgroup G) : Set G) :=
  le_normalizer_map_subtype' _ _

theorem C_le_normalizer_Ps (r : ℕ) (i : Fin 3) :
    σ.C ≤ Subgroup.normalizer ((σ.Ps r i : Subgroup G) : Set G) :=
  (C_le_Ns i).trans (Ns_le_normalizer_Ps r i)

theorem conjSub_Ps (r : ℕ) {g : G} {i j : Fin 3} (h : g * σ.xs j * g⁻¹ = σ.xs i) :
    conjSub g (σ.Ps r j) = σ.Ps r i := by
  rw [Setting.Ps, Setting.Ps, ← pCoreIn_conjSub, Setting.Ns, Setting.Ns,
    conjSub_centralizer_singleton, h]

theorem conjSub_Ps_of_mem_C (r : ℕ) {c : G} (hc : c ∈ σ.C) (i : Fin 3) :
    conjSub c (σ.Ps r i) = σ.Ps r i :=
  Omnibus.conjSub_eq_self (C_le_normalizer_Ps r i hc)

theorem normalizer_T_le_M {g : G} (hg : g ∈ Subgroup.normalizer ((σ.T : Subgroup G) : Set G)) :
    g ∈ σ.M := by
  rw [Setting.M, le_normalizer_iff_conjSub, Setting.C, conjSub_centralizer,
    Omnibus.conjSub_eq_self hg]

theorem conjSub_C_of_mem_M {g : G} (hg : g ∈ σ.M) : conjSub g σ.C = σ.C :=
  Omnibus.conjSub_eq_self hg

variable [Finite G]

theorem mem_T_iff (hσ : σ.IsValid) {t : G} :
    t ∈ σ.T ↔ t = 1 ∨ t = σ.x ∨ t = σ.x₂ ∨ t = σ.x₃ := by
  have := Omnibus.T_isKleinFour hσ
  constructor
  · intro ht
    exact kleinFour_mem_cases σ.x_mem_T σ.x₂_mem_T ht (DataConstruction.x_ne_one hσ) (DataConstruction.x₂_ne_one hσ) hσ.x_ne_x₂
  · rintro (rfl | rfl | rfl | rfl)
    · exact σ.T.one_mem
    · exact σ.x_mem_T
    · exact σ.x₂_mem_T
    · exact x₃_mem_T

theorem exists_xs_of_mem_T (hσ : σ.IsValid) {t : G} (ht : t ∈ σ.T) (ht1 : t ≠ 1) :
    ∃ i : Fin 3, t = σ.xs i := by
  rcases (mem_T_iff hσ).mp ht with h | h | h | h
  · exact absurd h ht1
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

end Setting

section Signalizers

theorem mem_signalizersPerm_iff {H X Y U : Subgroup G} {p : ℕ} :
    U ∈ signalizersPerm H X Y p ↔ U ≤ H ∧ IsPGroup p U ∧ X ≤ Subgroup.normalizer (U : Set G) ∧
      U ⊓ X = ⊥ ∧ (U : Set G) * (Y : Set G) = (Y : Set G) * (U : Set G) := by
  simp only [signalizersPerm, signalizers, Set.mem_ofPred_eq, and_assoc]

theorem signalizersPerm_mono {H H' X Y : Subgroup G} {p : ℕ} (hHH' : H ≤ H') {U : Subgroup G}
    (hU : U ∈ signalizersPerm H X Y p) : U ∈ signalizersPerm H' X Y p := by
  rw [mem_signalizersPerm_iff] at hU ⊢
  exact ⟨hU.1.trans hHH', hU.2⟩

theorem mem_maximals_of_le {H X Y U : Subgroup G} {p : ℕ}
    (hU : U ∈ maximals (signalizersPerm ⊤ X Y p)) (hUH : U ≤ H) :
    U ∈ maximals (signalizersPerm H X Y p) := by
  refine ⟨?_, fun R' hR' hUR' => hU.2 R' (signalizersPerm_mono le_top hR') hUR'⟩
  have := hU.1
  rw [mem_signalizersPerm_iff] at this ⊢
  exact ⟨hUH, this.2⟩

theorem conjSub_mem_signalizersPerm {H X Y U : Subgroup G} {p : ℕ} {g : G}
    (hX : conjSub g X = X) (hY : conjSub g Y = Y) (hU : U ∈ signalizersPerm H X Y p) :
    conjSub g U ∈ signalizersPerm (conjSub g H) X Y p := by
  rw [mem_signalizersPerm_iff] at hU ⊢
  obtain ⟨hUH, hp, hXU, hUX, hperm⟩ := hU
  refine ⟨Conjugacy.conjSub_mono hUH, Conjugacy.isPGroup_conjSub hp g, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hX, Omnibus.mem_conjSub] at hx
    rw [le_normalizer_iff_conjSub, ← conjSub_mul, show x * g = g * (g⁻¹ * x * g) by group,
      conjSub_mul, Omnibus.conjSub_eq_self (hXU hx)]
  · rw [← hX, ← Conjugacy.conjSub_inf, hUX, Conjugacy.conjSub_bot]
  · rw [← hY, DataConstruction.coe_conjSub, DataConstruction.coe_conjSub, ← Set.image_mul, hperm, Set.image_mul]

theorem conjSub_mem_maximals {H X Y U : Subgroup G} {p : ℕ} {g : G}
    (hX : conjSub g X = X) (hY : conjSub g Y = Y) (hU : U ∈ maximals (signalizersPerm H X Y p)) :
    conjSub g U ∈ maximals (signalizersPerm (conjSub g H) X Y p) := by
  have hX' : conjSub g⁻¹ X = X := by rw [← hX, conjSub_inv_conjSub, hX]
  have hY' : conjSub g⁻¹ Y = Y := by rw [← hY, conjSub_inv_conjSub, hY]
  refine ⟨conjSub_mem_signalizersPerm hX hY hU.1, fun R' hR' hle => ?_⟩
  have h1 := conjSub_mem_signalizersPerm hX' hY' hR'
  rw [conjSub_inv_conjSub] at h1
  have h2 : U ≤ conjSub g⁻¹ R' := by
    rw [← conjSub_inv_conjSub g U]
    exact Conjugacy.conjSub_mono hle
  have h3 := hU.2 _ h1 h2
  rw [← h3, conjSub_conjSub_inv]

end Signalizers

section Cores

variable [Finite G]

end Cores

section TDecomposition

variable {σ : Setting G}

theorem mem_comp {K : Subgroup G} {i : Fin 3} {u : G} :
    u ∈ comp σ K i ↔ u ∈ K ∧ σ.xs i * u = u * σ.xs i ∧
      σ.xs (i + 1) * u * (σ.xs (i + 1))⁻¹ = u⁻¹ := Iff.rfl

theorem mem_of_mem_comp {K A : Subgroup G} (hK : Odd (Nat.card K))
    (hA : ∀ k ∈ K, ∀ t ∈ σ.T, k * t * k⁻¹ * t⁻¹ ∈ A) {i : Fin 3} {u : G}
    (hu : u ∈ comp σ K i) : u ∈ A := by
  obtain ⟨huK, -, h2⟩ := hu
  have h := hA u huK _ (Conjugacy.xs_mem_T (i + 1))
  have e : u * σ.xs (i + 1) * u⁻¹ * (σ.xs (i + 1))⁻¹ = u ^ 2 := by
    calc u * σ.xs (i + 1) * u⁻¹ * (σ.xs (i + 1))⁻¹ =
          u * (σ.xs (i + 1) * u * (σ.xs (i + 1))⁻¹)⁻¹ := by group
      _ = u ^ 2 := by rw [h2, inv_inv, pow_two]
  rw [e] at h
  exact Sec11.mem_of_sq_mem (odd_orderOf_of_odd_card hK huK) h

variable [Finite G]

theorem subset_mul_comp (hσ : σ.IsValid) {K : Subgroup G} (hK : Odd (Nat.card K))
    (hTK : σ.T ≤ Subgroup.normalizer (K : Set G)) :
    (K : Set G) ⊆ ((K ⊓ σ.C : Subgroup G) : Set G) * comp σ K 0 * comp σ K 1 * comp σ K 2 := by
  have := Omnibus.T_isKleinFour hσ
  have hdec := (four_group_T_decomposition hK hTK σ.x_mem_T σ.x₂_mem_T (DataConstruction.x_ne_one hσ)
    (DataConstruction.x₂_ne_one hσ) hσ.x_ne_x₂).2
  have h0 : fourInverted K σ.x σ.x₂ = comp σ K 0 := by
    ext u
    simp only [fourInverted, Set.mem_ofPred_eq, mem_comp]
    have e : σ.xs 0 = σ.x := rfl
    have e' : σ.xs (0 + 1) = σ.x₂ := rfl
    rw [e, e', mul_inv_eq_iff_eq_mul]
  have h1 : fourInverted K σ.x₂ σ.x = comp σ K 1 := by
    ext u
    simp only [fourInverted, Set.mem_ofPred_eq, mem_comp]
    have e : σ.xs 1 = σ.x₂ := rfl
    have e' : σ.xs (1 + 1) = σ.x * σ.x₂ := rfl
    rw [e, e', mul_inv_eq_iff_eq_mul]
    constructor
    · rintro ⟨hu, h2, h3⟩
      refine ⟨hu, h2, ?_⟩
      calc σ.x * σ.x₂ * u * (σ.x * σ.x₂)⁻¹ = σ.x * (σ.x₂ * u) * σ.x₂⁻¹ * σ.x⁻¹ := by group
        _ = σ.x * u * σ.x⁻¹ := by rw [h2]; group
        _ = u⁻¹ := h3
    · rintro ⟨hu, h2, h3⟩
      refine ⟨hu, h2, ?_⟩
      calc σ.x * u * σ.x⁻¹ = σ.x * (u * σ.x₂) * σ.x₂⁻¹ * σ.x⁻¹ := by group
        _ = σ.x * σ.x₂ * u * (σ.x * σ.x₂)⁻¹ := by rw [← h2]; group
        _ = u⁻¹ := h3
  have h2 : fourInverted K (σ.x * σ.x₂) σ.x = comp σ K 2 := by
    ext u
    simp only [fourInverted, Set.mem_ofPred_eq, mem_comp]
    have e : σ.xs 2 = σ.x * σ.x₂ := rfl
    have e' : σ.xs (2 + 1) = σ.x := rfl
    rw [e, e', mul_inv_eq_iff_eq_mul]
  rw [h0, h1, h2] at hdec
  rw [Setting.C]
  exact hdec.subset

theorem subset_inf_C_mul (hσ : σ.IsValid) {K A : Subgroup G} (hK : Odd (Nat.card K))
    (hTK : σ.T ≤ Subgroup.normalizer (K : Set G)) (hcomp : ∀ i, comp σ K i ⊆ A) :
    (K : Set G) ⊆ ((K ⊓ σ.C : Subgroup G) : Set G) * (A : Set G) := by
  intro k hk
  obtain ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, d, hd, rfl⟩ := subset_mul_comp hσ hK hTK hk
  exact ⟨a, ha, b * c * d, A.mul_mem (A.mul_mem (hcomp 0 hb) (hcomp 1 hc)) (hcomp 2 hd),
    by group⟩

theorem le_sup_of_comp_le (hσ : σ.IsValid) {K A : Subgroup G} (hK : Odd (Nat.card K))
    (hTK : σ.T ≤ Subgroup.normalizer (K : Set G)) (hcomp : ∀ i, comp σ K i ⊆ A) :
    K ≤ (K ⊓ σ.C) ⊔ A := by
  intro k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := subset_inf_C_mul hσ hK hTK hcomp hk
  exact Subgroup.mul_mem_sup ha hb

theorem le_of_comp_le_of_inf_C (hσ : σ.IsValid) {K A : Subgroup G} (hK : Odd (Nat.card K))
    (hTK : σ.T ≤ Subgroup.normalizer (K : Set G)) (hKC : K ⊓ σ.C = ⊥)
    (hcomp : ∀ i, comp σ K i ⊆ A) : K ≤ A := by
  intro k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := subset_inf_C_mul hσ hK hTK hcomp hk
  rw [hKC, SetLike.mem_coe, Subgroup.mem_bot] at ha
  dsimp only
  rw [ha, one_mul]
  exact hb

theorem subset_comp_zero (hσ : σ.IsValid) {K : Subgroup G} (hK : Odd (Nat.card K))
    (hTK : σ.T ≤ Subgroup.normalizer (K : Set G)) (hKN : K ≤ σ.N) (hKC : K ⊓ σ.C = ⊥) :
    (K : Set G) ⊆ comp σ K 0 := by
  intro k hk
  obtain ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩, d, hd, rfl⟩ := subset_mul_comp hσ hK hTK hk
  rw [hKC, SetLike.mem_coe, Subgroup.mem_bot] at ha
  have hxc : ∀ {u : G}, u ∈ K → σ.x * u = u * σ.x := fun hu =>
    ((σ.mem_N_iff _).mp (hKN hu)).symm
  have hc1 : c = 1 := by
    obtain ⟨hcK, hc2, hc3⟩ := hc
    apply eq_one_of_eq_inv_of_odd hK hcK
    have e : σ.xs (1 + 1) = σ.x * σ.x₂ := rfl
    have e1 : σ.xs 1 = σ.x₂ := rfl
    rw [e] at hc3
    rw [e1] at hc2
    rw [← hc3]
    calc c = σ.x * c * σ.x⁻¹ := by rw [hxc hcK]; group
      _ = σ.x * (σ.x₂ * c * σ.x₂⁻¹) * σ.x⁻¹ := by rw [hc2]; group
      _ = σ.x * σ.x₂ * c * (σ.x * σ.x₂)⁻¹ := by group
  have hd1 : d = 1 := by
    obtain ⟨hdK, -, hd3⟩ := hd
    apply eq_one_of_eq_inv_of_odd hK hdK
    have e : σ.xs (2 + 1) = σ.x := rfl
    rw [e] at hd3
    rw [← hd3, hxc hdK]
    group
  dsimp only
  rw [ha, hc1, hd1, one_mul, mul_one, mul_one]
  exact hb

theorem x_conj_of_mem_comp {K : Subgroup G} (hσ : σ.IsValid) {j : Fin 3} (hj : j ≠ 0) {u : G}
    (hu : u ∈ comp σ K j) : σ.x * u * σ.x⁻¹ = u⁻¹ := by
  obtain ⟨-, h2, h3⟩ := hu
  fin_cases j
  · exact absurd rfl hj
  · have e1 : σ.xs 1 = σ.x₂ := rfl
    have e : σ.xs ((1 : Fin 3) + 1) = σ.x * σ.x₂ := rfl
    simp only [Fin.mk_one, Fin.isValue] at h2 h3
    rw [e1] at h2
    rw [e] at h3
    rw [← h3]
    have hx2 := mul_self_eq_one_of_orderOf_eq_two hσ.x₂_order
    calc σ.x * u * σ.x⁻¹ = σ.x * (σ.x₂ * u * σ.x₂⁻¹) * σ.x⁻¹ := by
          rw [h2]; group
      _ = σ.x * σ.x₂ * u * (σ.x * σ.x₂)⁻¹ := by group
  · have e : σ.xs ((2 : Fin 3) + 1) = σ.x := rfl
    simp only [Fin.reduceFinMk, Fin.isValue] at h3
    rw [e] at h3
    exact h3

end TDecomposition

end CFSG.ABGTheoremB.TotallyInverted.Sec10
