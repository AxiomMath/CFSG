module

public import CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwE6Basic
public import CFSG.LieType.SeitzGeneration.ExcOuterLeOne.Generic
import CFSG.Mathlib.Algebra.Field.MinimalAxioms
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Algebra.Group.Defs
import CFSG.Shared.LieType.SeitzGeneration.ExcOuterLeOne.TwE6Basic

open CFSG.LieType.SeitzGeneration
open CFSG.RankThree.PartOne.CTP
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public section

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne



section Close

variable {K : Type} [Field K] [Finite K] {σ η : K ≃+* K} {p : ℕ}

private noncomputable abbrev twE6_w (i : Fin Tag.E6.rank) : ↥(adjointGroup Tag.E6 K) :=
  CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) i (1 : Kˣ)

private abbrev twE6_thetaConjMv (g : ↥(adjointGroup Tag.E6 K)) (β δ : Fin Tag.E6.rank → ℤ) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : K, g * xE6 β u * g⁻¹ = xE6 δ ((ε : K) * u)

omit [Finite K] in
private theorem twE6_thetaConj_comp {g h : ↥(adjointGroup Tag.E6 K)} {β δ γ : Fin Tag.E6.rank → ℤ}
    (hg : twE6_thetaConjMv g β δ) (hh : twE6_thetaConjMv h δ γ) :
    twE6_thetaConjMv (h * g) β γ := by
  obtain ⟨ε, hε, hg'⟩ := hg
  obtain ⟨ε', hε', hh'⟩ := hh
  refine ⟨ε' * ε, ?_, fun u => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · calc h * g * xE6 β u * (h * g)⁻¹ = h * (g * xE6 β u * g⁻¹) * h⁻¹ := by
          simp only [mul_inv_rev, mul_assoc]
      _ = h * xE6 δ ((ε : K) * u) * h⁻¹ := by rw [hg' u]
      _ = xE6 γ ((ε' : K) * ((ε : K) * u)) := hh' _
      _ = xE6 γ (((ε' * ε : ℤ) : K) * u) := by congr 1; push_cast; ring

omit [Finite K] in
private theorem twE6_thetaConj_weyl (i : Fin Tag.E6.rank) {β : Fin Tag.E6.rank → ℤ}
    (hβ : IsRoot Tag.E6 β) :
    twE6_thetaConjMv (twE6_w (K := K) i) β (reflect Tag.E6 i β) := by
  obtain ⟨ε, hε, h⟩ := weylElement_xPar_conj (F := rootOperatorFamily Tag.E6) (K := K) i hβ
  refine ⟨ε, hε, fun u => ?_⟩
  have h1 := h 1 u
  have hrefl : CFSG.LieType.RootSystem.reflection Tag.E6.cartan i β = reflect Tag.E6 i β := by
    rw [CFSG.LieType.RootSystem.reflection_apply]
    rfl
  rw [hrefl] at h1
  simp only [Units.val_one, one_zpow, mul_one] at h1
  exact h1

omit [Finite K] in
private theorem twE6_thetaConj_step (i : Fin Tag.E6.rank) {β β' : Fin Tag.E6.rank → ℤ}
    (hβ : IsRoot Tag.E6 β) (h : reflect Tag.E6 i β = β') :
    twE6_thetaConjMv (twE6_w (K := K) i) β β' ∧ IsRoot Tag.E6 β' := by
  subst h
  exact ⟨twE6_thetaConj_weyl i hβ, IsRoot.reflect i hβ⟩

private abbrev twE6_vec (a0 a1 a2 a3 a4 a5 : ℤ) : Fin Tag.E6.rank → ℤ :=
  ![a0, a1, a2, a3, a4, a5]

private theorem twE6_thetaConj_top {t : Fin Tag.E6.rank → ℤ} (ht : t ∈ rootFinset Tag.E6)
    (hmax : ∀ γ ∈ rootFinset Tag.E6, height (τ := Tag.E6) γ ≤ height (τ := Tag.E6) t) :
    t = twE6_vec 1 2 2 3 2 1 := by
  have hval : ∀ s ∈ rootFinset Tag.E6, 11 ≤ height (τ := Tag.E6) s → s = twE6_vec 1 2 2 3 2 1 := by
    decide +kernel
  have h0 : twE6_vec 1 2 2 3 2 1 ∈ rootFinset Tag.E6 := by
    decide +kernel
  have h11 : height (τ := Tag.E6) (twE6_vec 1 2 2 3 2 1) = 11 := by
    decide +kernel
  have hle : 11 ≤ height t := by
    have := hmax _ h0
    rw [h11] at this
    exact this
  exact hval t ht hle

omit [Finite K] in
private theorem twE6_thetaConj_w_eq (i : Fin Tag.E6.rank) :
    twE6_w (K := K) i =
      xE6 (Pi.single i 1) 1 * xE6 (-Pi.single i 1) (-1) * xE6 (Pi.single i 1) 1 := by
  simp only [twE6_w, CFSG.LieType.Steinberg.weylElement, inv_one, Units.val_one]

omit [Finite K] in
private theorem twE6_thetaConj_orbit (i j : Fin Tag.E6.rank)
    (hr1 : ¬IsRoot Tag.E6 ((Pi.single j 1 : Fin Tag.E6.rank → ℤ) + Pi.single i 1))
    (hn1 : (Pi.single j 1 : Fin Tag.E6.rank → ℤ) + Pi.single i 1 ≠ 0)
    (hr2 : ¬IsRoot Tag.E6 ((Pi.single j 1 : Fin Tag.E6.rank → ℤ) + -Pi.single i 1))
    (hn2 : (Pi.single j 1 : Fin Tag.E6.rank → ℤ) + -Pi.single i 1 ≠ 0)
    (hr3 : ¬IsRoot Tag.E6 ((-Pi.single j 1 : Fin Tag.E6.rank → ℤ) + Pi.single i 1))
    (hn3 : (-Pi.single j 1 : Fin Tag.E6.rank → ℤ) + Pi.single i 1 ≠ 0) :
    twE6_w (K := K) i * twE6_w (K := K) j =
      xE6 (Pi.single i 1) (1 : K) * xE6 (Pi.single j 1) (1 : K) *
        (xE6 (-Pi.single i 1) (-1 : K) * xE6 (-Pi.single j 1) (-1 : K)) *
        (xE6 (Pi.single i 1) (1 : K) * xE6 (Pi.single j 1) (1 : K)) := by
  have hBA : xE6 (Pi.single j 1) (1 : K) * xE6 (Pi.single i 1) (1 : K) =
      xE6 (Pi.single i 1) (1 : K) * xE6 (Pi.single j 1) (1 : K) :=
    (commute_xPar (F := rootOperatorFamily Tag.E6) e6AdjData_valid noG2_E6
      (isRoot_single Tag.E6 j) (isRoot_single Tag.E6 i) hn1 hr1 1 1).eq
  have hBA' : xE6 (Pi.single j 1) (1 : K) * xE6 (-Pi.single i 1) (-1 : K) =
      xE6 (-Pi.single i 1) (-1 : K) * xE6 (Pi.single j 1) (1 : K) :=
    (commute_xPar (F := rootOperatorFamily Tag.E6) e6AdjData_valid noG2_E6
      (isRoot_single Tag.E6 j) (isRoot_neg_single Tag.E6 i) hn2 hr2 1 (-1)).eq
  have hB'A : xE6 (-Pi.single j 1) (-1 : K) * xE6 (Pi.single i 1) (1 : K) =
      xE6 (Pi.single i 1) (1 : K) * xE6 (-Pi.single j 1) (-1 : K) :=
    (commute_xPar (F := rootOperatorFamily Tag.E6) e6AdjData_valid noG2_E6
      (isRoot_neg_single Tag.E6 j) (isRoot_single Tag.E6 i) hn3 hr3 (-1) 1).eq
  rw [twE6_thetaConj_w_eq i, twE6_thetaConj_w_eq j]
  exact (twE6_thetaConj_grp_id _ _ _ _ hBA hBA' hB'A).symm

theorem twE6_theta_conj_simple (hS : TwE6Setup K σ η p) {θ : Fin Tag.E6.rank → ℤ}
    (hθ : IsMaxHeightRoot Tag.E6 θ) :
    ∃ n ∈ twR σ η, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ c : K,
      twIncl σ n * xE6 θ c * (twIncl σ n)⁻¹ = xE6 (Pi.single 3 1) ((ε : K) * c) := by
  obtain ⟨hθr, hθmax⟩ := hθ
  have hθeq : θ = twE6_vec 1 2 2 3 2 1 :=
    twE6_thetaConj_top (mem_rootFinset.2 hθr) (fun γ hγ => hθmax γ (mem_rootFinset.1 hγ))
  subst hθeq
  have hgen : TwGens σ η (twRP σ η) := twR_gens hS
  have hWfix : ∀ i ∈ ({1, 3} : Finset (Fin 6)), twE6_w (K := K) i ∈ twRP σ η := by
    intro i hi
    rw [twE6_thetaConj_w_eq i]
    exact (twRP σ η).mul_mem ((twRP σ η).mul_mem (hgen.fixedX i hi 1 (by simp) (by simp))
      (hgen.fixedY i hi (-1) (by simp) (by simp))) (hgen.fixedX i hi 1 (by simp) (by simp))
  have hW1 : twE6_w (K := K) 1 ∈ twRP σ η := hWfix 1 (by decide)
  have hW3 : twE6_w (K := K) 3 ∈ twRP σ η := hWfix 3 (by decide)
  have hX24 : xE6 (Pi.single 2 1) 1 * xE6 (Pi.single 4 1) 1 ∈ twRP σ η := by
    have h := hgen.orbX (2, 4) (by decide) 1 (map_one η)
    rw [map_one σ] at h
    exact h
  have hY24 : xE6 (-Pi.single 2 1) (-1) * xE6 (-Pi.single 4 1) (-1) ∈ twRP σ η := by
    have h := hgen.orbY (2, 4) (by decide) (-1) (by simp)
    rw [map_neg, map_one] at h
    exact h
  have hX05 : xE6 (Pi.single 0 1) 1 * xE6 (Pi.single 5 1) 1 ∈ twRP σ η := by
    have h := hgen.orbX (0, 5) (by decide) 1 (map_one η)
    rw [map_one σ] at h
    exact h
  have hY05 : xE6 (-Pi.single 0 1) (-1) * xE6 (-Pi.single 5 1) (-1) ∈ twRP σ η := by
    have h := hgen.orbY (0, 5) (by decide) (-1) (by simp)
    rw [map_neg, map_one] at h
    exact h
  have hW24 : twE6_w (K := K) 2 * twE6_w (K := K) 4 ∈ twRP σ η := by
    rw [twE6_thetaConj_orbit 2 4 (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel))
      (by decide +kernel) (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel)) (by decide +kernel)
      (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel)) (by decide +kernel)]
    exact (twRP σ η).mul_mem ((twRP σ η).mul_mem hX24 hY24) hX24
  have hW05 : twE6_w (K := K) 0 * twE6_w (K := K) 5 ∈ twRP σ η := by
    rw [twE6_thetaConj_orbit 0 5 (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel))
      (by decide +kernel) (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel)) (by decide +kernel)
      (TwOvergroup.twE6_not_isRoot_of_not_mem (by decide +kernel)) (by decide +kernel)]
    exact (twRP σ η).mul_mem ((twRP σ η).mul_mem hX05 hY05) hX05
  have hGP : twE6_w (K := K) 1 * (twE6_w (K := K) 2 * twE6_w (K := K) 4 *
      (twE6_w (K := K) 3 * (twE6_w (K := K) 0 * twE6_w (K := K) 5 *
        (twE6_w (K := K) 2 * twE6_w (K := K) 4 * (twE6_w (K := K) 3 * twE6_w (K := K) 1)))))
      ∈ twRP σ η :=
    (twRP σ η).mul_mem hW1 ((twRP σ η).mul_mem hW24 ((twRP σ η).mul_mem hW3
      ((twRP σ η).mul_mem hW05 ((twRP σ η).mul_mem hW24 ((twRP σ η).mul_mem hW3 hW1)))))
  obtain ⟨M1, r1⟩ := twE6_thetaConj_step (K := K) 1 hθr
    (β' := twE6_vec 1 1 2 3 2 1) (by decide +kernel)
  obtain ⟨M2, r2⟩ := twE6_thetaConj_step (K := K) 3 r1
    (β' := twE6_vec 1 1 2 2 2 1) (by decide +kernel)
  obtain ⟨M3a, r3⟩ := twE6_thetaConj_step (K := K) 4 r2
    (β' := twE6_vec 1 1 2 2 1 1) (by decide +kernel)
  obtain ⟨M3b, r4⟩ := twE6_thetaConj_step (K := K) 2 r3
    (β' := twE6_vec 1 1 1 2 1 1) (by decide +kernel)
  obtain ⟨M4a, r5⟩ := twE6_thetaConj_step (K := K) 5 r4
    (β' := twE6_vec 1 1 1 2 1 0) (by decide +kernel)
  obtain ⟨M4b, r6⟩ := twE6_thetaConj_step (K := K) 0 r5
    (β' := twE6_vec 0 1 1 2 1 0) (by decide +kernel)
  obtain ⟨M5, r7⟩ := twE6_thetaConj_step (K := K) 3 r6
    (β' := twE6_vec 0 1 1 1 1 0) (by decide +kernel)
  obtain ⟨M6a, r8⟩ := twE6_thetaConj_step (K := K) 4 r7
    (β' := twE6_vec 0 1 1 1 0 0) (by decide +kernel)
  obtain ⟨M6b, r9⟩ := twE6_thetaConj_step (K := K) 2 r8
    (β' := twE6_vec 0 1 0 1 0 0) (by decide +kernel)
  obtain ⟨M7, -⟩ := twE6_thetaConj_step (K := K) 1 r9
    (β' := Pi.single 3 1) (by decide +kernel)
  have A1 := twE6_thetaConj_comp M3a M3b
  have A2 := twE6_thetaConj_comp M4a M4b
  have A3 := twE6_thetaConj_comp M6a M6b
  have C := twE6_thetaConj_comp (twE6_thetaConj_comp (twE6_thetaConj_comp
    (twE6_thetaConj_comp (twE6_thetaConj_comp (twE6_thetaConj_comp M1 M2) A1) A2) M5) A3) M7
  obtain ⟨ε, hε, hG⟩ := C
  obtain ⟨n, hn, hnG⟩ := Subgroup.mem_map.mp hGP
  refine ⟨n, hn, ε, hε, fun c => ?_⟩
  rw [hnG]
  exact hG c

theorem twE6_long_full (hS : TwE6Setup K σ η p) (H : Subgroup ↥(twistedE6RootGroup K σ))
    (hRH : twR σ η ≤ H) {t : K} (hσt : σ t = t) (hηt : η t ≠ t)
    (hmem : xE6 (Pi.single 3 1) t ∈ H.map (twIncl σ)) :
    ∀ i ∈ ({1, 3} : Finset (Fin 6)), ∀ c : K, σ c = c →
      xE6 (Pi.single i 1) c ∈ H.map (twIncl σ) ∧ xE6 (-Pi.single i 1) c ∈ H.map (twIncl σ) := by
  have hgen : TwGens σ η (twRP σ η) := twR_gens hS
  have hRHP : twRP σ η ≤ H.map (twIncl σ) := Subgroup.map_mono hRH
  have hfixX : ∀ i ∈ ({1, 3} : Finset (Fin 6)), ∀ c : K, σ c = c → η c = c →
      xE6 (Pi.single i 1) c ∈ H.map (twIncl σ) :=
    fun i hi c h1 h2 => hRHP (hgen.fixedX i hi c h1 h2)
  have hfixY : ∀ i ∈ ({1, 3} : Finset (Fin 6)), ∀ c : K, σ c = c → η c = c →
      xE6 (-Pi.single i 1) c ∈ H.map (twIncl σ) :=
    fun i hi c h1 h2 => hRHP (hgen.fixedY i hi c h1 h2)
  have hw : ∀ i ∈ ({1, 3} : Finset (Fin 6)),
      CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) i (1 : Kˣ) ∈
        H.map (twIncl σ) := by
    intro i hi
    unfold CFSG.LieType.Steinberg.weylElement
    simp only [inv_one, Units.val_one]
    exact (H.map (twIncl σ)).mul_mem
      ((H.map (twIncl σ)).mul_mem (hfixX i hi 1 (by simp) (by simp))
        (hfixY i hi (-1) (by simp) (by simp)))
      (hfixX i hi 1 (by simp) (by simp))
  have hw1 : CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6))
      (1 : Fin Tag.E6.rank) (1 : Kˣ) ∈ H.map (twIncl σ) := hw 1 (by decide)
  have hw3 : CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6))
      (3 : Fin Tag.E6.rank) (1 : Kˣ) ∈ H.map (twIncl σ) := hw 3 (by decide)
  have h13 : Tag.E6.cartan 1 3 = -1 := by decide
  have h31 : Tag.E6.cartan 3 1 = -1 := by decide
  obtain ⟨ε, hε, hcomm⟩ := commutator_xPar_neighbour (K := K) (D := e6AdjData)
    e6AdjData_valid noG2_E6 h31 h13
  let A : Subring ↥(fixSubfield σ) :=
    { carrier := {u | xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (u : K) ∈ H.map (twIncl σ)}
      mul_mem' := fun {u v} hu hv => by
        have hu' : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (u : K) ∈ H.map (twIncl σ) := hu
        have hv' : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (v : K) ∈ H.map (twIncl σ) := hv
        have ha := (TwOvergroup.twE6_neighbour_one_three (H.map (twIncl σ)) hw1 hw3 (u : K)).mp hu'
        have hm := xPar_mul_mem_of_commutator (H.map (twIncl σ)) hε hcomm ha hv'
        rw [add_comm] at hm
        exact (TwOvergroup.twE6_mem_e13_iff (H.map (twIncl σ)) hw1 ((u : K) * (v : K))).mpr hm
      one_mem' := by
        show xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) ((1 : ↥(fixSubfield σ)) : K) ∈
          H.map (twIncl σ)
        rw [OneMemClass.coe_one]
        exact hfixX 3 (by decide) 1 (by simp) (by simp)
      add_mem' := fun {u v} hu hv => by
        have hu' : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (u : K) ∈ H.map (twIncl σ) := hu
        have hv' : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (v : K) ∈ H.map (twIncl σ) := hv
        show xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) ((u + v : ↥(fixSubfield σ)) : K) ∈
          H.map (twIncl σ)
        rw [AddMemClass.coe_add, xPar_add]
        exact (H.map (twIncl σ)).mul_mem hu' hv'
      zero_mem' := by
        show xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) ((0 : ↥(fixSubfield σ)) : K) ∈
          H.map (twIncl σ)
        rw [ZeroMemClass.coe_zero, xPar_zero]
        exact (H.map (twIncl σ)).one_mem
      neg_mem' := fun {u} hu => by
        have hu' : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) (u : K) ∈ H.map (twIncl σ) := hu
        show xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) ((-u : ↥(fixSubfield σ)) : K) ∈
          H.map (twIncl σ)
        rw [NegMemClass.coe_neg, ← xPar_neg]
        exact (H.map (twIncl σ)).inv_mem hu' }
  have htF : t ∈ fixSubfield σ := hσt
  have hk : ∀ F' : Subfield ↥(fixSubfield σ), fixSubfield (fixSubfieldRestrict η σ) ≤ F' →
      F' = fixSubfield (fixSubfieldRestrict η σ) ∨ F' = ⊤ :=
    fun F' hF' => subfield_eq_or_top (fixSubfieldRestrict η σ) hS.prime
      (TwE6Setup.orderOf_restrict hS) F' hF'
  have hkS : ∀ c ∈ fixSubfield (fixSubfieldRestrict η σ), c ∈ A := by
    intro c hc
    rw [mem_fixSubfield] at hc
    have hηc : η (c : K) = (c : K) := by
      have h := congrArg Subtype.val hc
      rw [coe_fixSubfieldRestrict] at h
      exact h
    exact hfixX 3 (by decide) (c : K) c.2 hηc
  have ht : (⟨t, htF⟩ : ↥(fixSubfield σ)) ∉ fixSubfield (fixSubfieldRestrict η σ) := by
    intro h
    rw [mem_fixSubfield] at h
    apply hηt
    have h' := congrArg Subtype.val h
    rw [coe_fixSubfieldRestrict] at h'
    exact h'
  have htA : (⟨t, htF⟩ : ↥(fixSubfield σ)) ∈ A := hmem
  have hA : A = ⊤ := eq_top_of_subring (fixSubfield (fixSubfieldRestrict η σ)) hk A hkS ht htA
  intro i hi c hc
  have hcA : (⟨c, (show c ∈ fixSubfield σ from hc)⟩ : ↥(fixSubfield σ)) ∈ A := by
    rw [hA]
    exact Subring.mem_top _
  have h3 : xPar (rootOperatorFamily Tag.E6) (Pi.single 3 1) c ∈ H.map (twIncl σ) := hcA
  have h1 : xPar (rootOperatorFamily Tag.E6) (Pi.single 1 1) c ∈ H.map (twIncl σ) :=
    (TwOvergroup.twE6_neighbour_one_three (H.map (twIncl σ)) hw1 hw3 c).mp h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · refine ⟨h1, ?_⟩
    have h := (TwOvergroup.twE6_mem_reflect_node (H.map (twIncl σ)) hw1 (isRoot_single Tag.E6 1) c).mp h1
    rwa [TwOvergroup.twE6_reflect_self 1] at h
  · refine ⟨h3, ?_⟩
    have h := (TwOvergroup.twE6_mem_reflect_node (H.map (twIncl σ)) hw3 (isRoot_single Tag.E6 3) c).mp h3
    rwa [TwOvergroup.twE6_reflect_self 3] at h

theorem twE6_short_full_one (hS : TwE6Setup K σ η p) (H : Subgroup ↥(twistedE6RootGroup K σ))
    (hRH : twR σ η ≤ H)
    (hlong : ∀ i ∈ ({1, 3} : Finset (Fin 6)), ∀ c : K, σ c = c →
      xE6 (Pi.single i 1) c ∈ H.map (twIncl σ) ∧ xE6 (-Pi.single i 1) c ∈ H.map (twIncl σ)) :
    ∀ c : K, xE6 (Pi.single 2 1) c * xE6 (Pi.single 4 1) (σ c) ∈ H.map (twIncl σ) ∧
      xE6 (-Pi.single 2 1) c * xE6 (-Pi.single 4 1) (σ c) ∈ H.map (twIncl σ) := by
  have hgen : TwGens σ η (twRP σ η) := twR_gens hS
  have hRHP : twRP σ η ≤ H.map (twIncl σ) := Subgroup.map_mono hRH
  have h3 : ∀ c : K, σ c = c → xE6 (Pi.single 3 1) c ∈ H.map (twIncl σ) ∧
      xE6 (-Pi.single 3 1) c ∈ H.map (twIncl σ) := hlong 3 (by decide)
  have hσ2 := TwOvergroup.alp_sigma_invol hS
  obtain ⟨u₀, hηu₀, hσu₀⟩ := hS.exists_fixEta_not_fixSigma
  have hX : ∀ c : K, η c = c → xE6 (Pi.single 2 1) c * xE6 (Pi.single 4 1) (σ c) ∈
      H.map (twIncl σ) :=
    fun c hc => hRHP (hgen.orbX (2, 4) (by decide) c hc)
  have hY : ∀ c : K, η c = c → xE6 (-Pi.single 2 1) c * xE6 (-Pi.single 4 1) (σ c) ∈
      H.map (twIncl σ) :=
    fun c hc => hRHP (hgen.orbY (2, 4) (by decide) c hc)
  have hcX : ∀ a b : K, Commute (xE6 (Pi.single 2 1) a) (xE6 (Pi.single 4 1) b) :=
    fun a b => TwOvergroup.alp_commute (isRoot_single Tag.E6 2) (isRoot_single Tag.E6 4) TwOvergroup.alp_ne_2_4
      TwOvergroup.alp_nr_2_4 a b
  have hcY : ∀ a b : K, Commute (xE6 (-Pi.single 2 1) a) (xE6 (-Pi.single 4 1) b) :=
    fun a b => TwOvergroup.alp_commute TwOvergroup.alp_root_m2 TwOvergroup.alp_root_m4
      TwOvergroup.alp_ne_m2_m4 TwOvergroup.alp_nr_m2_m4 a b
  have hscX : ∀ τ : K, τ ≠ 0 → σ τ = τ → ∀ v : K,
      xE6 (Pi.single 2 1) v * xE6 (Pi.single 4 1) (σ v) ∈ H.map (twIncl σ) →
      xE6 (Pi.single 2 1) (τ⁻¹ * v) * xE6 (Pi.single 4 1) (σ (τ⁻¹ * v)) ∈ H.map (twIncl σ) := by
    intro τ hτ hστ v hv
    have hd : torusElement Tag.E6 K 3 (Units.mk0 τ hτ) ∈ H.map (twIncl σ) :=
      TwOvergroup.alp_torus_mem h3 (Units.mk0 τ hτ) (by rw [Units.val_mk0]; exact hστ)
    have key := (H.map (twIncl σ)).mul_mem ((H.map (twIncl σ)).mul_mem hd hv)
      ((H.map (twIncl σ)).inv_mem hd)
    rw [map_mul, map_inv₀, hστ]
    rw [aux_conj_mul, TwOvergroup.alp_torus_neg τ hτ TwOvergroup.alp_exp_2, TwOvergroup.alp_torus_neg τ hτ TwOvergroup.alp_exp_4] at key
    exact key
  have hscY : ∀ τ : K, τ ≠ 0 → σ τ = τ → ∀ v : K,
      xE6 (-Pi.single 2 1) v * xE6 (-Pi.single 4 1) (σ v) ∈ H.map (twIncl σ) →
      xE6 (-Pi.single 2 1) (τ⁻¹ * v) * xE6 (-Pi.single 4 1) (σ (τ⁻¹ * v)) ∈
        H.map (twIncl σ) := by
    intro τ hτ hστ v hv
    have hτi : τ⁻¹ ≠ 0 := inv_ne_zero hτ
    have hστi : σ (τ⁻¹) = τ⁻¹ := by rw [map_inv₀, hστ]
    have hd : torusElement Tag.E6 K 3 (Units.mk0 (τ⁻¹) hτi) ∈ H.map (twIncl σ) :=
      TwOvergroup.alp_torus_mem h3 (Units.mk0 (τ⁻¹) hτi) (by rw [Units.val_mk0]; exact hστi)
    have key := (H.map (twIncl σ)).mul_mem ((H.map (twIncl σ)).mul_mem hd hv)
      ((H.map (twIncl σ)).inv_mem hd)
    rw [map_mul, map_inv₀, hστ]
    rw [aux_conj_mul, TwOvergroup.alp_torus_pos (τ⁻¹) hτi TwOvergroup.alp_exp_m2, TwOvergroup.alp_torus_pos (τ⁻¹) hτi TwOvergroup.alp_exp_m4]
      at key
    exact key
  intro c
  exact ⟨TwOvergroup.alp_span hcX hσ2 hσu₀ hscX (hX 1 (by simp)) (hX u₀ hηu₀) c,
    TwOvergroup.alp_span hcY hσ2 hσu₀ hscY (hY 1 (by simp)) (hY u₀ hηu₀) c⟩

theorem twE6_short_full_zero (hS : TwE6Setup K σ η p) (H : Subgroup ↥(twistedE6RootGroup K σ))
    (hRH : twR σ η ≤ H)
    (hlong : ∀ i ∈ ({1, 3} : Finset (Fin 6)), ∀ c : K, σ c = c →
      xE6 (Pi.single i 1) c ∈ H.map (twIncl σ) ∧ xE6 (-Pi.single i 1) c ∈ H.map (twIncl σ))
    (hone : ∀ c : K, xE6 (Pi.single 2 1) c * xE6 (Pi.single 4 1) (σ c) ∈ H.map (twIncl σ) ∧
      xE6 (-Pi.single 2 1) c * xE6 (-Pi.single 4 1) (σ c) ∈ H.map (twIncl σ)) :
    ∀ c : K, xE6 (Pi.single 0 1) c * xE6 (Pi.single 5 1) (σ c) ∈ H.map (twIncl σ) ∧
      xE6 (-Pi.single 0 1) c * xE6 (-Pi.single 5 1) (σ c) ∈ H.map (twIncl σ) := by
  have hgen : TwGens σ η (twRP σ η) := twR_gens hS
  have hRHP : twRP σ η ≤ H.map (twIncl σ) := Subgroup.map_mono hRH
  have h3 : ∀ c : K, σ c = c → xE6 (Pi.single 3 1) c ∈ H.map (twIncl σ) ∧
      xE6 (-Pi.single 3 1) c ∈ H.map (twIncl σ) := hlong 3 (by decide)
  have hσ2 := TwOvergroup.alp_sigma_invol hS
  obtain ⟨u₀, hηu₀, hσu₀⟩ := hS.exists_fixEta_not_fixSigma
  have hX : ∀ c : K, η c = c → xE6 (Pi.single 0 1) c * xE6 (Pi.single 5 1) (σ c) ∈
      H.map (twIncl σ) :=
    fun c hc => hRHP (hgen.orbX (0, 5) (by decide) c hc)
  have hY : ∀ c : K, η c = c → xE6 (-Pi.single 0 1) c * xE6 (-Pi.single 5 1) (σ c) ∈
      H.map (twIncl σ) :=
    fun c hc => hRHP (hgen.orbY (0, 5) (by decide) c hc)
  have hcX : ∀ a b : K, Commute (xE6 (Pi.single 0 1) a) (xE6 (Pi.single 5 1) b) :=
    fun a b => TwOvergroup.alp_commute (isRoot_single Tag.E6 0) (isRoot_single Tag.E6 5) TwOvergroup.alp_ne_0_5
      TwOvergroup.alp_nr_0_5 a b
  have hcY : ∀ a b : K, Commute (xE6 (-Pi.single 0 1) a) (xE6 (-Pi.single 5 1) b) :=
    fun a b => TwOvergroup.alp_commute TwOvergroup.alp_root_m0 TwOvergroup.alp_root_m5
      TwOvergroup.alp_ne_m0_m5 TwOvergroup.alp_nr_m0_m5 a b
  have hab : xE6 (Pi.single 2 1) (1 : K) * xE6 (Pi.single 4 1) (1 : K) ∈ H.map (twIncl σ) := by
    have h := (hone 1).1
    rwa [map_one] at h
  have hcd : xE6 (-Pi.single 2 1) (-1 : K) * xE6 (-Pi.single 4 1) (-1 : K) ∈
      H.map (twIncl σ) := by
    have h := (hone (-1)).2
    rwa [map_neg, map_one] at h
  have hN := TwOvergroup.alp_N_mem hab hcd
  obtain ⟨ε₀, hε₀, h0⟩ := TwOvergroup.alp_N_conj (K := K) (isRoot_single Tag.E6 0) TwOvergroup.alp_refl_4_0
    (isRoot_single Tag.E6 0) TwOvergroup.alp_refl_2_0
  obtain ⟨ε₅, hε₅, h5⟩ := TwOvergroup.alp_N_conj (K := K) (isRoot_single Tag.E6 5) TwOvergroup.alp_refl_4_5
    TwOvergroup.alp_root_4_5 TwOvergroup.alp_refl_2_45
  obtain ⟨ε₀', hε₀', h0'⟩ := TwOvergroup.alp_N_conj (K := K) TwOvergroup.alp_root_m0 TwOvergroup.alp_refl_4_m0
    TwOvergroup.alp_root_m0 TwOvergroup.alp_refl_2_m0
  obtain ⟨ε₅', hε₅', h5'⟩ := TwOvergroup.alp_N_conj (K := K) TwOvergroup.alp_root_m5 TwOvergroup.alp_refl_4_m5
    TwOvergroup.alp_root_m4_m5 TwOvergroup.alp_refl_2_m45
  have hscZ : ∀ τ : K, τ ≠ 0 → σ τ = τ → ∀ v : K,
      xE6 (Pi.single 0 1) v * xE6 (Pi.single 5 1) (σ v) ∈ H.map (twIncl σ) →
      xE6 (Pi.single 0 1) (τ⁻¹ * v) * xE6 (Pi.single 5 1) (σ (τ⁻¹ * v)) ∈ H.map (twIncl σ) := by
    intro τ hτ hστ v hv
    have hστi : σ (τ⁻¹) = τ⁻¹ := by rw [map_inv₀, hστ]
    have hd : torusElement Tag.E6 K 3 (Units.mk0 τ hτ) ∈ H.map (twIncl σ) :=
      TwOvergroup.alp_torus_mem h3 (Units.mk0 τ hτ) (by rw [Units.val_mk0]; exact hστ)
    exact TwOvergroup.alp_scale_pair (t := τ⁻¹) (sq_sign hε₀) (sq_sign hε₅) hN hd h0 h5
      (TwOvergroup.alp_torus_neg τ hτ TwOvergroup.alp_exp_02) (TwOvergroup.alp_torus_neg τ hτ TwOvergroup.alp_exp_45) hστi v hv
  have hscZ' : ∀ τ : K, τ ≠ 0 → σ τ = τ → ∀ v : K,
      xE6 (-Pi.single 0 1) v * xE6 (-Pi.single 5 1) (σ v) ∈ H.map (twIncl σ) →
      xE6 (-Pi.single 0 1) (τ⁻¹ * v) * xE6 (-Pi.single 5 1) (σ (τ⁻¹ * v)) ∈
        H.map (twIncl σ) := by
    intro τ hτ hστ v hv
    have hτi : τ⁻¹ ≠ 0 := inv_ne_zero hτ
    have hστi : σ (τ⁻¹) = τ⁻¹ := by rw [map_inv₀, hστ]
    have hd : torusElement Tag.E6 K 3 (Units.mk0 (τ⁻¹) hτi) ∈ H.map (twIncl σ) :=
      TwOvergroup.alp_torus_mem h3 (Units.mk0 (τ⁻¹) hτi) (by rw [Units.val_mk0]; exact hστi)
    exact TwOvergroup.alp_scale_pair (t := τ⁻¹) (sq_sign hε₀') (sq_sign hε₅') hN hd h0' h5'
      (TwOvergroup.alp_torus_pos (τ⁻¹) hτi TwOvergroup.alp_exp_m02) (TwOvergroup.alp_torus_pos (τ⁻¹) hτi TwOvergroup.alp_exp_m45) hστi v hv
  intro c
  exact ⟨TwOvergroup.alp_span hcX hσ2 hσu₀ hscZ (hX 1 (by simp)) (hX u₀ hηu₀) c,
    TwOvergroup.alp_span hcY hσ2 hσu₀ hscZ' (hY 1 (by simp)) (hY u₀ hηu₀) c⟩

theorem twE6_twFull_of_irrational (hS : TwE6Setup K σ η p) (H : Subgroup ↥(twistedE6RootGroup K σ))
    (hRH : twR σ η ≤ H) {t : K} (hσt : σ t = t) (hηt : η t ≠ t)
    (hmem : xE6 (Pi.single 3 1) t ∈ H.map (twIncl σ)) : TwFull σ (H.map (twIncl σ)) := by
  have hlong := twE6_long_full hS H hRH hσt hηt hmem
  have h1 := twE6_short_full_one hS H hRH hlong
  have h0 := twE6_short_full_zero hS H hRH hlong h1
  refine ⟨fun i hi c hc => (hlong i hi c hc).1, fun i hi c hc => (hlong i hi c hc).2, ?_, ?_⟩
  · intro ij hij c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact (h0 c).1
    · exact (h1 c).1
  · intro ij hij c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij
    rcases hij with rfl | rfl
    · exact (h0 c).2
    · exact (h1 c).2

theorem twE6_eq_top_of_irrational (hS : TwE6Setup K σ η p) {θ : Fin Tag.E6.rank → ℤ}
    (hθ : IsMaxHeightRoot Tag.E6 θ) (H : Subgroup ↥(twistedE6RootGroup K σ)) (hRH : twR σ η ≤ H)
    {t : K} (hσt : σ t = t) (hηt : η t ≠ t) (hmem : xE6 θ t ∈ H.map (twIncl σ)) : H = ⊤ := by
  obtain ⟨n, hn, ε, hε, hconj⟩ := twE6_theta_conj_simple hS hθ
  have hnP : twIncl σ n ∈ H.map (twIncl σ) := Subgroup.mem_map_of_mem _ (hRH hn)
  have h1 : xE6 (Pi.single 3 1) ((ε : K) * t) ∈ H.map (twIncl σ) := by
    rw [← hconj t]
    exact (H.map (twIncl σ)).mul_mem ((H.map (twIncl σ)).mul_mem hnP hmem)
      ((H.map (twIncl σ)).inv_mem hnP)
  have h2 : xE6 (Pi.single 3 1) t ∈ H.map (twIncl σ) := by
    rcases hε with rfl | rfl
    · simpa using h1
    · have h3 := (H.map (twIncl σ)).inv_mem h1
      rw [xE6, xPar_neg] at h3
      simpa using h3
  exact twE6_eq_top_of_twFull σ hS.sigma_sq H (twE6_twFull_of_irrational hS H hRH hσt hηt h2)

end Close

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne
