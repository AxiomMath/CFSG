module

public import CFSG.Quasithin.Vol2.Ch6Hyperplane
public import CFSG.Quasithin.Vol2.Ch6Sec1ZS
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.QuasithinUnique CFSG.Quasithin.E3
open scoped Matrix commutatorElement

variable {G : Type} [Group G]

theorem exists_eq_commutator_of_free_ch62 [Finite G] {V : Subgroup G} (hV : IsElemAbelian 2 V)
    {d : G} (hdV : d ∈ Subgroup.normalizer (V : Set G))
    (hfree : ∀ w ∈ V, d * w = w * d → w = 1) {v : G} (hv : v ∈ V) :
    ∃ w ∈ V, w * d * w⁻¹ * d⁻¹ = v := by
  have hmem : ∀ w ∈ V, w * d * w⁻¹ * d⁻¹ ∈ V := fun w hw => by
    have : d * w⁻¹ * d⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp hdV _).mp (V.inv_mem hw)
    have h2 := V.mul_mem hw this
    simpa [mul_assoc] using h2
  let f : ↥V →* ↥V :=
    { toFun := fun w => ⟨(w : G) * d * (w : G)⁻¹ * d⁻¹, hmem w w.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        apply Subtype.ext
        show (x : G) * y * d * ((x : G) * y)⁻¹ * d⁻¹ =
          ((x : G) * d * (x : G)⁻¹ * d⁻¹) * ((y : G) * d * (y : G)⁻¹ * d⁻¹)
        have ha : d * (x : G)⁻¹ * d⁻¹ ∈ V :=
          (Subgroup.mem_normalizer_iff.mp hdV _).mp (V.inv_mem x.2)
        have hb : d * (y : G)⁻¹ * d⁻¹ ∈ V :=
          (Subgroup.mem_normalizer_iff.mp hdV _).mp (V.inv_mem y.2)
        have hab := LocalAnalysis.RankThreeTheoremC.parity_comm hV hb ha
        have hya := LocalAnalysis.RankThreeTheoremC.parity_comm hV y.2 ha
        calc (x : G) * y * d * ((x : G) * y)⁻¹ * d⁻¹ =
              (x : G) * y * ((d * (y : G)⁻¹ * d⁻¹) * (d * (x : G)⁻¹ * d⁻¹)) := by group
          _ = (x : G) * y * ((d * (x : G)⁻¹ * d⁻¹) * (d * (y : G)⁻¹ * d⁻¹)) := by rw [hab]
          _ = (x : G) * ((y : G) * (d * (x : G)⁻¹ * d⁻¹)) * (d * (y : G)⁻¹ * d⁻¹) := by group
          _ = (x : G) * ((d * (x : G)⁻¹ * d⁻¹) * y) * (d * (y : G)⁻¹ * d⁻¹) := by rw [hya]
          _ = _ := by group }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro w hw
    have hw' : (w : G) * d * (w : G)⁻¹ * d⁻¹ = 1 := congrArg Subtype.val hw
    have hdw : d * w = w * d := by
      have := congrArg (· * (d * w)) hw'
      simp only [one_mul] at this
      rw [← this]
      group
    exact Subtype.ext (hfree w w.2 hdw)
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨v, hv⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

theorem le_normalizer_of_commutator_le_ch62 [Finite G] {V U UH K D : Subgroup G}
    (hUH : IsElemAbelian 2 UH) (hVUH : V ≤ UH) (hUV : U ≤ V)
    (hKUH : K ≤ Subgroup.normalizer (UH : Set G)) {d : G} (hdD : d ∈ D)
    (hdUH : d ∈ Subgroup.normalizer (UH : Set G)) (hVd : ∀ v ∈ V, ∃ w ∈ V, w * d * w⁻¹ * d⁻¹ = v)
    (hKD : ∀ k ∈ K, ∀ d' ∈ D, k * d' * k⁻¹ * d'⁻¹ ∈
      centralizerMod U (Subgroup.normalizer (U : Set G)) UH)
    (hcomm : ⁅⁅UH, K⁆, D⁆ ≤ U) : K ≤ Subgroup.normalizer (V : Set G) := by
  have key : ∀ k ∈ K, ∀ v ∈ V, k * v * k⁻¹ ∈ V := by
    intro k hk v hv
    obtain ⟨w, hwV, rfl⟩ := hVd v hv
    have hwUH := hVUH hwV
    have hkN := hKUH hk
    have hp : k * w * k⁻¹ ∈ UH := (Subgroup.mem_normalizer_iff.mp hkN w).mp hwUH
    have hq : d * w * d⁻¹ ∈ UH := (Subgroup.mem_normalizer_iff.mp hdUH w).mp hwUH
    have hr : d * (k * w * k⁻¹) * d⁻¹ ∈ UH := (Subgroup.mem_normalizer_iff.mp hdUH _).mp hp
    have hs : k * (d * w * d⁻¹) * k⁻¹ ∈ UH := (Subgroup.mem_normalizer_iff.mp hkN _).mp hq
    set p := k * w * k⁻¹ with hpdef
    set q := d * w * d⁻¹ with hqdef
    set r := d * p * d⁻¹ with hrdef
    set s := k * q * k⁻¹ with hsdef
    have hf : (k * d * k⁻¹ * d⁻¹) * r * (k * d * k⁻¹ * d⁻¹)⁻¹ * r⁻¹ ∈ U :=
      (mem_centralizerMod.mp (hKD k hk d hdD)).2.2 r hr
    have hcr : (k * d * k⁻¹ * d⁻¹) * r * (k * d * k⁻¹ * d⁻¹)⁻¹ = s := by
      rw [hrdef, hpdef, hsdef, hqdef]; group
    rw [hcr] at hf
    have he : ⁅⁅w, k⁆, d⁆ ∈ U :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator hwUH hk) hdD)
    have he' : w * p⁻¹ * r * q⁻¹ ∈ U := by
      have e : ⁅⁅w, k⁆, d⁆ = w * p⁻¹ * r * q⁻¹ := by
        rw [commutatorElement_def, commutatorElement_def, hrdef, hpdef, hqdef]; group
      rwa [e] at he
    have hc1 := LocalAnalysis.RankThreeTheoremC.parity_comm hUH (UH.inv_mem hp) hr
    have hc2 := LocalAnalysis.RankThreeTheoremC.parity_comm hUH hwUH hr
    have hc3 := LocalAnalysis.RankThreeTheoremC.parity_comm hUH (UH.inv_mem hq) hs
    have hc4 := LocalAnalysis.RankThreeTheoremC.parity_comm hUH hwUH hs
    have hc5 := LocalAnalysis.RankThreeTheoremC.parity_comm hUH (UH.inv_mem hq) (UH.inv_mem hp)
    have hfe : (w * d * w⁻¹ * d⁻¹) * k * (w * d * w⁻¹ * d⁻¹)⁻¹ * k⁻¹ =
        (s * r⁻¹) * (w * p⁻¹ * r * q⁻¹) := by
      calc (w * d * w⁻¹ * d⁻¹) * k * (w * d * w⁻¹ * d⁻¹)⁻¹ * k⁻¹ = w * q⁻¹ * s * p⁻¹ := by
            rw [hsdef, hqdef, hpdef]; group
        _ = w * (q⁻¹ * s) * p⁻¹ := by group
        _ = w * (s * q⁻¹) * p⁻¹ := by rw [hc3]
        _ = (w * s) * (q⁻¹ * p⁻¹) := by group
        _ = (s * w) * (p⁻¹ * q⁻¹) := by rw [hc4, hc5]
        _ = s * r⁻¹ * (r * w) * p⁻¹ * q⁻¹ := by group
        _ = s * r⁻¹ * (w * r) * p⁻¹ * q⁻¹ := by rw [hc2]
        _ = s * r⁻¹ * w * (r * p⁻¹) * q⁻¹ := by group
        _ = s * r⁻¹ * w * (p⁻¹ * r) * q⁻¹ := by rw [hc1]
        _ = (s * r⁻¹) * (w * p⁻¹ * r * q⁻¹) := by group
    have hU : (w * d * w⁻¹ * d⁻¹) * k * (w * d * w⁻¹ * d⁻¹)⁻¹ * k⁻¹ ∈ U := by
      rw [hfe]; exact U.mul_mem hf he'
    have hvV : w * d * w⁻¹ * d⁻¹ ∈ V := hv
    have h1 : k * (w * d * w⁻¹ * d⁻¹)⁻¹ * k⁻¹ ∈ V := by
      have := V.mul_mem (V.inv_mem hvV) (hUV hU)
      simpa [mul_assoc] using this
    have h2 := V.inv_mem h1
    simpa [mul_assoc] using h2
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro v
  refine ⟨key k hk v, fun hv => ?_⟩
  have := key k⁻¹ (K.inv_mem hk) _ hv
  simpa [mul_assoc] using this

namespace Hyp611Nat

theorem eq_one_of_commute_of_pow_three_ch62 [Finite G] {T M L V : Subgroup G} {n : ℕ}
    (h : Hyp611Nat G T M L V n) {d : G} (hdL : d ∈ L) (hd3 : d ^ 3 = 1)
    (hdC : d ∉ Subgroup.centralizer (V : Set G)) {w : G} (hwV : w ∈ V) (hdw : d * w = w * d) :
    w = 1 := by
  have : CharP h.data.K 2 := charP_two_of_two_dvd h.two_dvd_card_K
  have h2 : (2 : h.data.K) = 0 := CharTwo.two_eq_zero
  set ℓ : ↥L := ⟨d, hdL⟩ with hℓ
  by_contra hw1
  have hE : Multiplicative.toAdd (h.data.E ⟨w, hwV⟩) ≠ 0 := by
    intro h0
    apply hw1
    have h3 : h.data.E ⟨w, hwV⟩ = h.data.E 1 := by
      rw [map_one]
      exact Multiplicative.toAdd.injective (by rw [h0]; rfl)
    exact congrArg Subtype.val (h.data.E.injective h3)
  have hfix : ((h.data.rho ℓ : Matrix.SpecialLinearGroup (Fin 2) h.data.K) :
      Matrix (Fin 2) (Fin 2) h.data.K) *ᵥ Multiplicative.toAdd (h.data.E ⟨w, hwV⟩) =
      Multiplicative.toAdd (h.data.E ⟨w, hwV⟩) := by
    rw [← h.data.conj_eq_rho, h.data.conj_apply]
    congr 2
    apply Subtype.ext
    rw [Ch4.G2Ru.conjAct_apply_coe]
    show d * w * d⁻¹ = w
    rw [hdw, mul_inv_cancel_right]
  have hρ3 : h.data.rho ℓ ^ 3 ^ 1 = 1 := by
    rw [pow_one, ← map_pow]
    have : ℓ ^ 3 = 1 := Subtype.ext (by simpa [hℓ] using hd3)
    rw [this, map_one]
  have hρ1 := eq_one_of_mulVec_ch6 h2 hρ3 hE hfix
  exact hdC ((h.data.mem_ker_rho_iff ℓ).mp hρ1)

end Hyp611Nat

end CFSG.Quasithin.H13
