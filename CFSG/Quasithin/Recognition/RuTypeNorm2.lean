module

public import CFSG.Quasithin.Recognition.RuTypeNorm
public import CFSG.Quasithin.Recognition.RuTypeSigma

public section

namespace CFSG.Quasithin.RuType

open CFSG.Open CFSG.Quasithin CFSG.LieType.BorelTits
open scoped MatrixGroups

variable {G : Type*} [Group G]

@[expose] def sigmaEquiv (g : SigmaL2F4) :
    Multiplicative (Fin 2 → F4) ≃* Multiplicative (Fin 2 → F4) where
  toFun v := Multiplicative.ofAdd (sigmaAct g (Multiplicative.toAdd v))
  invFun v := Multiplicative.ofAdd (sigmaAct g⁻¹ (Multiplicative.toAdd v))
  left_inv v := by
    simp only [toAdd_ofAdd]
    rw [← Sigma.sigmaAct_mul, inv_mul_cancel, Sigma.sigmaAct_one]
    rfl
  right_inv v := by
    simp only [toAdd_ofAdd]
    rw [← Sigma.sigmaAct_mul, mul_inv_cancel, Sigma.sigmaAct_one]
    rfl
  map_mul' v w := by
    simp only [toAdd_mul, Sigma.sigmaAct_add]
    rfl

theorem sigmaEquiv_apply (g : SigmaL2F4) (v : Multiplicative (Fin 2 → F4)) :
    Multiplicative.toAdd (sigmaEquiv g v) = sigmaAct g (Multiplicative.toAdd v) := rfl

namespace RuData

variable (R : RuData G)

@[expose] noncomputable def conjByS (g : SigmaL2F4) : RuData G :=
  { R with
    φ := (MulAut.conj g⁻¹).toMonoidHom.comp R.φ
    φ_surj := (MulAut.conj g⁻¹).surjective.comp R.φ_surj
    φ_ker := by
      rw [← R.φ_ker]
      ext x
      simp [MonoidHom.mem_ker]
    ψU := (sigmaEquiv g⁻¹).toMonoidHom.comp R.ψU
    ψU_surj := (sigmaEquiv g⁻¹).surjective.comp R.ψU_surj
    ψU_ker := by
      rw [← R.ψU_ker]
      ext x
      simp [MonoidHom.mem_ker]
    ψU_equiv := fun h u u' e => by
      have := R.ψU_equiv h u u' e
      apply Multiplicative.toAdd.injective
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        sigmaEquiv_apply, this, toAdd_ofAdd, MulAut.conj_apply, inv_inv]
      rw [Sigma.sigmaAct_mul, Sigma.sigmaAct_mul, ← Sigma.sigmaAct_mul g g⁻¹, mul_inv_cancel,
        Sigma.sigmaAct_one] }

end RuData

structure RuDataM (G : Type*) [Group G] extends RuDataN G where
  hSP0 : ((T : Subgroup G).subgroupOf (ruH T)).map φ = Sigma.SP0

namespace RuDataN

variable (N : RuDataN G)

omit [Group G] in
theorem Q_le_T [Group G] [Finite G] (N : RuDataN G) : ruQ N.T ≤ (N.T : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (pCore 2 (ruH N.T)).Normal := pCore_normal 2
  have hTp : IsPGroup 2 ((N.T : Subgroup G).subgroupOf (ruH N.T)) :=
    N.T.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe N.toRuData.T_le_H).symm
  have hidx : ¬ 2 ∣ ((N.T : Subgroup G).subgroupOf (ruH N.T)).index := by
    intro h
    have h1 := Subgroup.relIndex_mul_index N.toRuData.T_le_H
    have h2 := (N.T).not_dvd_index
    apply h2
    rw [← h1]
    exact dvd_mul_of_dvd_left h _
  let P : Sylow 2 (ruH N.T) := hTp.toSylow hidx
  have hle : pCore 2 (ruH N.T) ≤ (P : Subgroup (ruH N.T)) :=
    (pCore_isPGroup (G := ruH N.T) 2).le_sylow_of_normal P
  have h := Subgroup.map_mono (f := (ruH N.T).subtype) hle
  have e : ((P : Subgroup (ruH N.T))).map (ruH N.T).subtype = (N.T : Subgroup G) :=
    Subgroup.map_subgroupOf_eq_of_le N.toRuData.T_le_H
  rw [e] at h
  exact h

variable [Finite G]

theorem card_φT : Nat.card (((N.T : Subgroup G).subgroupOf (ruH N.T)).map N.φ) = 8 := by
  have h1 := Subgroup.relIndex_ker (K := (N.T : Subgroup G).subgroupOf (ruH N.T)) N.φ
  have h2 := Subgroup.relIndex_mul_card N.φ.ker ((N.T : Subgroup G).subgroupOf (ruH N.T))
  have hker : N.φ.ker ≤ (N.T : Subgroup G).subgroupOf (ruH N.T) := by
    rw [N.φ_ker]
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact N.Q_le_T hx
  have hT : Nat.card (N.T : Subgroup G) = 2 ^ 14 := by
    rw [← N.toRuData.TL_eq, N.toRuData.card_TL]
  rw [inf_eq_left.mpr hker, h1, N.φ_ker, GH74.GLS.TwoThin.card_subgroupOf_eq (pCoreOf_le 2 _),
    N.toRuData.card_Q, GH74.GLS.TwoThin.card_subgroupOf_eq N.toRuData.T_le_H, hT] at h2
  omega

@[expose] noncomputable def normalizeS : RuDataM G :=
  let g := (Sigma.exists_conj_eq_SP0 N.card_φT).choose
  { toRuDataN := { N.toRuData.conjByS g with hP0 := N.hP0 }
    hSP0 := by
      have hg := (Sigma.exists_conj_eq_SP0 N.card_φT).choose_spec
      show (((N.T : Subgroup G).subgroupOf (ruH N.T)).map
        ((MulAut.conj g⁻¹).toMonoidHom.comp N.φ)) = Sigma.SP0
      rw [← Subgroup.map_map, hg, Subgroup.map_map]
      have : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun x => by
          simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, MonoidHom.id_apply]
          group
      rw [this, Subgroup.map_id] }

end RuDataN

theorem nonempty_ruDataM {G : Type*} [Group G] [Finite G] (h : IsTypeRu G) :
    Nonempty (RuDataM G) := by
  obtain ⟨R⟩ := nonempty_ruData h
  exact ⟨R.normalize.normalizeS⟩

end CFSG.Quasithin.RuType

end

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_zq_conj {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {A : Matrix (Fin 3) (Fin 3) (ZMod 2)}
    (hA : ∃ s : ruS M.L, M.χ s = Multiplicative.ofAdd A ∧ (s : G) ^ 2 = 1)
    (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) :
    ∃ s : ruS M.L, M.χ s = Multiplicative.ofAdd (stAct g A) ∧ (s : G) ^ 2 = 1 := by
  obtain ⟨s, hs, hs2⟩ := hA
  obtain ⟨l, rfl⟩ := M.θ_surj g
  have hmem : (l : G) * s * (l : G)⁻¹ ∈ ruS M.L :=
    (Subgroup.mem_normalizer_iff.mp (le_normalizer_pCoreOf 2 M.L l.2) s).mp s.2
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · rw [M.χ_equiv l s ⟨_, hmem⟩ rfl, hs, toAdd_ofAdd]
  · show ((l : G) * s * (l : G)⁻¹) ^ 2 = 1
    rw [conj_pow, hs2]
    group

end CFSG.ASVolI

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_card_CV {G : Type} [Group G] [Finite G] (M : RuDataM G) (x0L : M.L)
    (h4 : Fintype.card {u : Fin 3 → ZMod 2 // natAct3 (M.θ x0L) u = u} = 4) :
    Nat.card {v : ruV M.L // (x0L : G) * v * (x0L : G)⁻¹ = v} = 4 := by
  rw [← h4, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun v => ⟨Multiplicative.toAdd (M.ψV v.1), (M.toRuData.conj_eq_iff x0L v.1).mp v.2⟩
      invFun := fun u => ⟨M.ψV.symm (Multiplicative.ofAdd u.1), (M.toRuData.conj_eq_iff x0L _).mpr (by
          simpa using u.2)⟩
      left_inv := fun v => by simp
      right_inv := fun u => by simp }

end CFSG.ASVolI

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_card_fib_conj {G : Type} [Group G] [Finite G] (M : RuDataM G)
    (A : SigmaL2F4) (h : ruH M.T) :
    Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = M.φ h * A * (M.φ h)⁻¹ ∧ x ^ 2 = 1} =
      Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1} := by
  symm
  have hto : ∀ x : {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1},
      ∃ hx : (h : G) * x.1 * (h : G)⁻¹ ∈ ruH M.T,
        M.φ ⟨(h : G) * x.1 * (h : G)⁻¹, hx⟩ = M.φ h * A * (M.φ h)⁻¹ ∧
          ((h : G) * x.1 * (h : G)⁻¹) ^ 2 = 1 := by
    intro x
    obtain ⟨hx, hφ, hx2⟩ := x.2
    have hmem : (h : G) * x.1 * (h : G)⁻¹ ∈ ruH M.T := mul_mem (mul_mem h.2 hx) (inv_mem h.2)
    refine ⟨hmem, ?_, ?_⟩
    · have e : (⟨(h : G) * x.1 * (h : G)⁻¹, hmem⟩ : ruH M.T) = h * ⟨x.1, hx⟩ * h⁻¹ := rfl
      rw [e, map_mul, map_mul, map_inv, hφ]
    · rw [conj_pow, hx2]
      group
  have hfrom : ∀ y : {x : G // ∃ hx : x ∈ ruH M.T,
        M.φ ⟨x, hx⟩ = M.φ h * A * (M.φ h)⁻¹ ∧ x ^ 2 = 1},
      ∃ hx : (h : G)⁻¹ * y.1 * (h : G) ∈ ruH M.T,
        M.φ ⟨(h : G)⁻¹ * y.1 * (h : G), hx⟩ = A ∧ ((h : G)⁻¹ * y.1 * (h : G)) ^ 2 = 1 := by
    intro y
    obtain ⟨hy, hφ, hy2⟩ := y.2
    have hmem : (h : G)⁻¹ * y.1 * (h : G) ∈ ruH M.T := mul_mem (mul_mem (inv_mem h.2) hy) h.2
    refine ⟨hmem, ?_, ?_⟩
    · have e : (⟨(h : G)⁻¹ * y.1 * (h : G), hmem⟩ : ruH M.T) = h⁻¹ * ⟨y.1, hy⟩ * h := rfl
      rw [e, map_mul, map_mul, map_inv, hφ]
      group
    · have : ((h : G)⁻¹ * y.1 * (h : G)) ^ 2 = (h : G)⁻¹ * y.1 ^ 2 * (h : G) := by
        have := conj_pow (a := (h : G)⁻¹) (b := y.1) (i := 2)
        simpa using this
      rw [this, hy2]
      group
  exact Nat.card_congr
    { toFun := fun x => ⟨(h : G) * x.1 * (h : G)⁻¹, hto x⟩
      invFun := fun y => ⟨(h : G)⁻¹ * y.1 * (h : G), hfrom y⟩
      left_inv := fun x => Subtype.ext (by
        show (h : G)⁻¹ * ((h : G) * x.1 * (h : G)⁻¹) * (h : G) = x.1
        group)
      right_inv := fun y => Subtype.ext (by
        show (h : G) * ((h : G)⁻¹ * y.1 * (h : G)) * (h : G)⁻¹ = y.1
        group) }

end CFSG.ASVolI

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_card_fib_conj' {G : Type} [Group G] [Finite G] (M : RuDataM G)
    (A g : SigmaL2F4) :
    Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = g * A * g⁻¹ ∧ x ^ 2 = 1} =
      Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1} := by
  obtain ⟨h, rfl⟩ := M.φ_surj g
  exact burnsideJ28_card_fib_conj M A h

end CFSG.ASVolI

namespace CFSG.ASVolI

open CFSG.Quasithin.RuType in
open CFSG.LieType.BorelTits in
public theorem burnsideJ28_card_fib_inv {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {A A' : SigmaL2F4} (hA2 : A ^ 2 = 1) (hAr : A.right = 1) (hA1 : A ≠ 1)
    (hA2' : A' ^ 2 = 1) (hAr' : A'.right = 1) (hA1' : A' ≠ 1) :
    Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A' ∧ x ^ 2 = 1} =
      Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1} := by
  obtain ⟨g, hg⟩ := burnsideJ28_sl_inv_conj A A' hA2 hAr hA1 hA2' hAr' hA1'
  rw [← hg]
  exact burnsideJ28_card_fib_conj' M A g

end CFSG.ASVolI
