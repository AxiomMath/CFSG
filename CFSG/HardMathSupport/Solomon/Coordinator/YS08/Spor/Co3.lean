module

public import CFSG.HardMathSupport.Solomon.Coordinator.YS08.Spor.Numerics
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co3Three
public import CFSG.RankThree.Native.Co3FiveCentralizers
public import Certificates.Certificate36903
public import Certificates.Certificate214030
public import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Arith
public import CFSG.Sporadic.HNSchreier.Algebra
import CFSG.Mathlib.GroupTheory.PGroup
import Certificates.Kernel.Co3Pump36903.Facts
import CFSG.Shared.Certificates.Certificate36903

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.YS08

open CFSG.Open CFSG.Blueprint CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates
  CFSG.Certificates.Native CFSG.RankThree.Native CFSG.Sporadic.Schreier.Co3
  CFSG.Monster.B.Fischer CFSG.Monster.B.Mathieu CFSG.Sporadic.Schreier.Co3.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Co3T CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.Tables.Census CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier
  CFSG.HardMathSupport.Solomon.Coordinator.Co3Pump CFSG.HardMathSupport.Solomon.Coordinator

namespace Co3Copy

section Fuse


theorem fuse_parts :
    (∀ i < 2, validA 276 (fuseGens ())[i]! = true ∧ inP (levels ()) (fuseGens ())[i]! = true) ∧
    (∀ k < 243, k = 0 ∨ (tPar[k]! = k ∧ (k = kA ∨ k = kB)) ∨
      (tPar[k]! < 243 ∧ tPar[k]! ≠ 0 ∧ tGen[k]! < 2 ∧ tDep[tPar[k]!]! < tDep[k]! ∧
        eqA 276 (dElts ())[k]! (conjA 276 (fuseGens ())[tGen[k]!]! (dElts ())[tPar[k]!]!) =
          true)) := by
  have h := CertificateChecks.KernelCo3Pump36903.fuseCheck_eq
  simp only [fuseCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · have := allLt_spec h1 hi
    simp only [Bool.and_eq_true] at this
    exact this
  · have := allLt_spec h2 hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with (h0 | h1) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e⟩)

noncomputable def xA : Equiv.Perm (Fin 276) := φ (Multiplicative.ofAdd (vec kA))

noncomputable def xB : Equiv.Perm (Fin 276) := φ (Multiplicative.ofAdd (vec kB))

theorem rep_xA : Rep 276 (dElts ())[kA]! xA := rep_dElts (by decide)

theorem rep_xB : Rep 276 (dElts ())[kB]! xB := rep_dElts (by decide)

theorem fuse_sound : ∀ k < 243, k ≠ 0 → ∃ h ∈ co3P,
    h * xA * h⁻¹ = φ (Multiplicative.ofAdd (vec k)) ∨
      h * xB * h⁻¹ = φ (Multiplicative.ofAdd (vec k)) := by
  obtain ⟨hgens, hforest⟩ := fuse_parts
  suffices H : ∀ d, ∀ k < 243, tDep[k]! = d → k ≠ 0 → ∃ h ∈ co3P,
      h * xA * h⁻¹ = φ (Multiplicative.ofAdd (vec k)) ∨
        h * xB * h⁻¹ = φ (Multiplicative.ofAdd (vec k)) from
    fun k hk hk0 => H _ k hk rfl hk0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hk hd hk0
    rcases hforest k hk with h0 | ⟨_, hkAB⟩ | ⟨hp, hp0, hg, hdep, he⟩
    · exact absurd h0 hk0
    · rcases hkAB with rfl | rfl
      · exact ⟨1, co3P.one_mem, Or.inl (by simp [xA])⟩
      · exact ⟨1, co3P.one_mem, Or.inr (by simp [xB])⟩
    · obtain ⟨h, hh, hcase⟩ := ih (tDep[tPar[k]!]!) (hd ▸ hdep) (tPar[k]!) hp rfl hp0
      obtain ⟨hv, hP⟩ := hgens (tGen[k]!) hg
      have hn : permOfArr 276 (fuseGens ())[tGen[k]!]! ∈ co3P :=
        mem_co3P_of_inP (rep_of_validA hv) hP
      have hkD := rep_dElts hk
      have hpD := rep_dElts hp
      have hconj := (eqA_iff hkD (rep_conjA hv hpD)).1 he
      refine ⟨permOfArr 276 (fuseGens ())[tGen[k]!]! * h, co3P.mul_mem hn hh, ?_⟩
      rcases hcase with hcase | hcase
      · left
        rw [hconj, ← hcase]
        group
      · right
        rw [hconj, ← hcase]
        group

end Fuse


section Five

open scoped Pointwise


end Five

section Classes



theorem exists_conj_xA_xB_y {s : Equiv.Perm (Fin 276)} (hs : s ∈ co3P)
    (hs3 : orderOf s = 3) :
    ∃ k ∈ co3P, ∃ c : Equiv.Perm (Fin 276), (c = xA ∨ c = xB ∨ c = yPerm) ∧ ∃ e : ℕ,
      (e = 1 ∨ e = 2) ∧ k * c ^ e * k⁻¹ = s := by
  obtain ⟨h, hh, hcase⟩ := exists_conj_D_or_y hs hs3
  have hhinv : h⁻¹ ∈ co3P := co3P.inv_mem hh
  have hback : h⁻¹ * (h * s * h⁻¹) * h⁻¹⁻¹ = s := by group
  rcases hcase with hD | hy | hy2
  · obtain ⟨a, ha⟩ := hD
    have hk : idx a.toAdd < 243 := idx_lt _
    have hvec : φ (Multiplicative.ofAdd (vec (idx a.toAdd))) = h * s * h⁻¹ := by
      rw [vec_idx]
      exact ha
    have hk0 : idx a.toAdd ≠ 0 := by
      intro h0
      have ha0 : a.toAdd = 0 := (idx_eq_zero_iff _).1 h0
      have : a = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_one]
        exact ha0
      rw [this, map_one] at ha
      have hs1 : s = 1 := by
        have : h * s * h⁻¹ = 1 := ha.symm
        simpa using this
      rw [hs1, orderOf_one] at hs3
      omega
    obtain ⟨h', hh', hfuse⟩ := fuse_sound _ hk hk0
    rw [hvec] at hfuse
    refine ⟨h⁻¹ * h', co3P.mul_mem hhinv hh', ?_⟩
    rcases hfuse with hf | hf
    · refine ⟨xA, Or.inl rfl, 1, Or.inl rfl, ?_⟩
      calc h⁻¹ * h' * xA ^ 1 * (h⁻¹ * h')⁻¹ = h⁻¹ * (h' * xA * h'⁻¹) * h⁻¹⁻¹ := by group
        _ = s := by rw [hf]; exact hback
    · refine ⟨xB, Or.inr (Or.inl rfl), 1, Or.inl rfl, ?_⟩
      calc h⁻¹ * h' * xB ^ 1 * (h⁻¹ * h')⁻¹ = h⁻¹ * (h' * xB * h'⁻¹) * h⁻¹⁻¹ := by group
        _ = s := by rw [hf]; exact hback
  · refine ⟨h⁻¹, hhinv, yPerm, Or.inr (Or.inr rfl), 1, Or.inl rfl, ?_⟩
    rw [pow_one, ← hy]
    exact hback
  · refine ⟨h⁻¹, hhinv, yPerm, Or.inr (Or.inr rfl), 2, Or.inr rfl, ?_⟩
    rw [← hy2]
    exact hback


end Classes

section Main


theorem pair_sound {c : Array ℕ} {C : Equiv.Perm (Fin 276)} (hc : Rep 276 c C)
    {gs : Array (Array ℕ)} {fuel N : ℕ} (h : pairCheck c gs fuel = true)
    (hN : (enumBfs 276 gs keys fuel).pts.size = N) :
    ∃ g₁ g₂ : Equiv.Perm (Fin 276), g₁ ∈ co3P ∧ g₂ ∈ co3P ∧ g₁ * C = C * g₁ ∧
      g₂ * C = C * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 276)))) = N := by
  simp only [pairCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hsz, hall⟩, henum, -⟩ := h
  have hk : ∀ k, k < 2 → validA 276 gs[k]! = true ∧ inP (levels ()) gs[k]! = true ∧
      commA 276 gs[k]! c = true ∧ eqA 276 (powArr 276 gs[k]! 5) (idA 276) = true ∧
      eqA 276 gs[k]! (idA 276) = false := by
    intro k hk
    have := allLt_spec hall hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this
    exact ⟨a, b, c, d, e⟩
  have hspec := enumOK_spec keys_lt henum
  have hcard : Nat.card (Subgroup.closure (permsA 276 gs)) = (enumBfs 276 gs keys fuel).pts.size :=
    hspec.2.1
  have hone : ∀ k, k < 2 → orderOf (permOfArr 276 gs[k]!) = 5 ∧ permOfArr 276 gs[k]! ∈ co3P ∧
      permOfArr 276 gs[k]! * C = C * permOfArr 276 gs[k]! := by
    intro k hkk
    obtain ⟨hv, hP, hcm, hpow, hne⟩ := hk k hkk
    have hrep := rep_of_validA hv
    refine ⟨?_, mem_co3P_of_inP hrep hP, (commA_iff hrep hc).1 hcm⟩
    have h5 : permOfArr 276 gs[k]! ^ 5 = 1 := (eqA_iff (rep_powArr hrep 5) rep_idA).1 hpow
    have h1 : permOfArr 276 gs[k]! ≠ 1 := fun h1 => by
      rw [(eqA_iff hrep rep_idA).2 h1] at hne
      exact absurd hne (by decide)
    exact orderOf_eq_prime h5 h1
  obtain ⟨o0, m0, c0⟩ := hone 0 (by norm_num)
  obtain ⟨o1, m1, c1⟩ := hone 1 (by norm_num)
  refine ⟨_, _, m0, m1, c0, c1, o0, o1, ?_⟩
  have hs : Subgroup.closure (permsA 276 gs) = Subgroup.closure ({permOfArr 276 gs[0]!,
      permOfArr 276 gs[1]!} : Set (Equiv.Perm (Fin 276))) := by rw [permsA_two hsz]
  rw [← hs, hcard]
  exact hN

theorem pair_xA :
    ∃ g₁ g₂ : Equiv.Perm (Fin 276), g₁ ∈ co3P ∧ g₂ ∈ co3P ∧ g₁ * xA = xA * g₁ ∧
      g₂ * xA = xA * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 276)))) = 1215 :=
  pair_sound rep_xA Certificates.certificate36903.2.1 Certificates.certificate214030.1

theorem pair_xB :
    ∃ g₁ g₂ : Equiv.Perm (Fin 276), g₁ ∈ co3P ∧ g₂ ∈ co3P ∧ g₁ * xB = xB * g₁ ∧
      g₂ * xB = xB * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 276)))) = 14580 :=
  pair_sound rep_xB Certificates.certificate36903.2.2.1 Certificates.certificate214030.2

theorem not_dvd_25 {s : Equiv.Perm (Fin 276)} (hs : s ∈ co3P) (hs3 : orderOf s = 3) :
    ¬ 5 ^ 2 ∣ Nat.card ↥(Subgroup.centralizer ({s} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) := by
  intro hd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set C := Subgroup.centralizer ({s} : Set (Equiv.Perm (Fin 276))) ⊓ co3P with hC
  obtain ⟨E, hE⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥C) 5 (n := 2) (by simpa using hd)
  refine no_order25_centralized hs hs3 (E := E.map C.subtype) ?_ ?_ ?_
  · rintro _ ⟨e, -, rfl⟩
    exact (Subgroup.mem_inf.1 e.2).2
  · rw [Subgroup.card_map_of_injective C.subtype_injective, hE]
    norm_num
  · rintro _ ⟨e, -, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 e.2).1

theorem l3Excl_co3 : L3Excl (Nat.card ↥co3P) 5 4 := by
  rw [card_co3P]
  exact l3Excl_495766656000_5_4

theorem xA_mem : xA ∈ co3P := Dg_le ⟨_, rfl⟩

theorem xB_mem : xB ∈ co3P := Dg_le ⟨_, rfl⟩

theorem xA_pow : xA ^ 3 = 1 := Dg_pow_three _ ⟨_, rfl⟩

theorem xB_pow : xB ^ 3 = 1 := Dg_pow_three _ ⟨_, rfl⟩

theorem xA_ne_one : xA ≠ 1 := by
  intro h
  have h1 : φ (Multiplicative.ofAdd (vec kA)) = φ 1 := by rw [map_one]; exact h
  have h3 : vec kA = 0 := φ_injective h1
  have h4 : vec kA 2 ≠ 0 := by decide
  exact h4 (congrFun h3 2)

theorem xB_ne_one : xB ≠ 1 := by
  intro h
  have h1 : φ (Multiplicative.ofAdd (vec kB)) = φ 1 := by rw [map_one]; exact h
  have h3 : vec kB = 0 := φ_injective h1
  have h4 : vec kB 0 ≠ 0 := by decide
  exact h4 (congrFun h3 0)

theorem noL3Comp_of_D_rep {c : Equiv.Perm (Fin 276)} (hc : c ∈ co3P) (hc3 : orderOf c = 3)
    (hpair : ∃ g₁ g₂ : Equiv.Perm (Fin 276), g₁ ∈ co3P ∧ g₂ ∈ co3P ∧ g₁ * c = c * g₁ ∧
      g₂ * c = c * g₂ ∧ orderOf g₁ = 5 ∧ orderOf g₂ = 5 ∧
      3 ^ 4 ∣ Nat.card (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm (Fin 276))))) :
    NoL3Comp (Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) := by
  obtain ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, hcard⟩ := hpair
  refine noL3Comp_of_prime_pair (P := co3P) inf_le_right (q := 5) (k := 4) (by norm_num)
    (by norm_num) l3Excl_co3 (not_dvd_25 hc hc3) ⟨g₁, ?_, g₂, ?_, o₁, o₂, hcard⟩
  · exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 c₁, h₁⟩
  · exact Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 c₂, h₂⟩

theorem noL3Comp_xA :
    NoL3Comp (Subgroup.centralizer ({xA} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) := by
  obtain ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, hcard⟩ := pair_xA
  exact noL3Comp_of_D_rep xA_mem (orderOf_eq_prime xA_pow xA_ne_one)
    ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, by rw [hcard]; norm_num⟩

theorem noL3Comp_xB :
    NoL3Comp (Subgroup.centralizer ({xB} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) := by
  obtain ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, hcard⟩ := pair_xB
  exact noL3Comp_of_D_rep xB_mem (orderOf_eq_prime xB_pow xB_ne_one)
    ⟨g₁, g₂, h₁, h₂, c₁, c₂, o₁, o₂, by rw [hcard]; norm_num⟩

theorem noL3Comp_y :
    NoL3Comp (Subgroup.centralizer ({yPerm} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) := by
  refine noL3Comp_of_noDvd ?_
  have h2 : Nat.card ↥(Subgroup.centralizer ({yPerm} : Set (Equiv.Perm (Fin 276))) ⊓ co3P) = 4536 := by
    rw [← Cy_eq.1]
    exact Cy_eq.2
  rw [h2]
  exact noL3Dvd_4536

end Main

end Co3Copy

theorem sporL3DownInner_Co3
    (hbr : SporadicBridges) :
    SporL3DownInner .Co3 := by
  have : Finite ↥co3P := Nat.finite_of_card_ne_zero (by rw [card_co3P]; norm_num)
  have hM : Nonempty (↥co3P ≃* (TauCeti.CFSGIndex.sporadic .Co3).Group) :=
    ⟨co3PermEquiv.symm.trans (hbr .Co3).some⟩
  refine sporL3DownInner_of_fusion_comp (G := Equiv.Perm (Fin 276)) co3P hM
    (by rw [card_co3P]; exact noL3Eq_495766656000)
    (fun c => c = Co3Copy.xA ∨ c = Co3Copy.xB ∨ c = yPerm) ?_ ?_
  · intro c hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨Co3Copy.xA_pow, Co3Copy.noL3Comp_xA⟩
    · exact ⟨Co3Copy.xB_pow, Co3Copy.noL3Comp_xB⟩
    · exact ⟨yPerm_pow, Co3Copy.noL3Comp_y⟩
  · intro x hx hx3
    obtain ⟨k, hk, c, hc, e, he, hkc⟩ := Co3Copy.exists_conj_xA_xB_y hx hx3
    exact ⟨k, hk, c, hc, e, he, hkc.symm⟩

end CFSG.HardMathSupport.Solomon.Coordinator.YS08
