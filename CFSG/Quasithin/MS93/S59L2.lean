module

public import CFSG.Quasithin.MS93.S59Base
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_7

public noncomputable section

namespace CFSG.Quasithin.MS93

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Pointwise

namespace S59

variable {G : Type} [Group G] [Finite G] {M T L : Subgroup G}

theorem commutator_le_xm_baseA (h : PUHyp M T L) {P : Subgroup (puAmalgam h.le).Universal}
    (hPst : P ≤ stab _ (baseA (puAmalgam h.le)))
    (hPn : puTrans h.le L (baseA _) ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ (baseA (puAmalgam h.le)))
    (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1) (hyQ : y ∉ Qv _ (baseA (puAmalgam h.le)))
    (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ XM _ (baseA (puAmalgam h.le))) :
    ⁅P, puTrans h.le L (baseA _)⁆ ≤ XM _ (baseA (puAmalgam h.le)) :=
  commutator_le_of_elt_baseA h hPst ((xm_le_qv _ _).trans (qv_le_stab _ _)) hPn
    ((puTrans_le_stab h.le L _).trans (stab_le_normalizer_xm _ _)) hy hy2 hyQ
    (stab_le_normalizer_xm _ _ hy) hyP

theorem commutator_le_uSub_of_elt_baseA (h : PUHyp M T L) (h32 : ⁅Xq M, L⁆ ≤ Uq M T L)
    {P : Subgroup (puAmalgam h.le).Universal} (hPst : P ≤ stab _ (baseA (puAmalgam h.le)))
    (hPn : puTrans h.le L (baseA _) ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ (baseA (puAmalgam h.le)))
    (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1) (hyQ : y ∉ Qv _ (baseA (puAmalgam h.le)))
    (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ XM _ (baseA (puAmalgam h.le))) :
    ⁅P, puTrans h.le L (baseA _)⁆ ≤ S5.uSub h.le L (baseA _) := by
  have hXU : ⁅XM _ (baseA (puAmalgam h.le)), puTrans h.le L (baseA _)⁆ ≤
      S5.uSub h.le L (baseA _) := by
    rw [S5.xm_baseA_eq h, S5.puTrans_L_baseA h, S5B.uSub_baseA h]
    exact (S5B.commutator_imM_le_iff h.le (Xq_le M) h.L_le).2 h32
  have hLst := puTrans_le_stab h.le L (baseA (puAmalgam h.le))
  have hUn := S510.stab_le_normalizer_uSub h (L := L) (baseA (puAmalgam h.le))
  have hperf : ⁅puTrans h.le L (baseA (puAmalgam h.le)), puTrans h.le L (baseA _)⁆ =
      puTrans h.le L (baseA _) := by
    rw [S5.puTrans_L_baseA h, ← imM_commutator h.le h.L_le h.L_le, h.perfect]
  exact S5B.commutator_le_of_perfect hperf (hPst.trans hUn) (hLst.trans hUn)
    (commutator_le_xm_baseA h hPst hPn hy hy2 hyQ hyP) hXU

theorem commutator_le_of_elt (h : PUHyp M T L) {δ : Vtx (puAmalgam h.le)} (hδ : IsMVtx _ δ)
    {P Z₀ : Subgroup (puAmalgam h.le).Universal} (hPst : P ≤ stab _ δ) (hZst : Z₀ ≤ stab _ δ)
    (hPn : puTrans h.le L δ ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    (hZn : puTrans h.le L δ ≤ Subgroup.normalizer (Z₀ : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ δ) (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1)
    (hyQ : y ∉ Qv _ δ) (hyZ : y ∈ Subgroup.normalizer (Z₀ : Set (puAmalgam h.le).Universal))
    (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ Z₀) :
    ⁅P, puTrans h.le L δ⁆ ≤ Z₀ := by
  have hLn : (L.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h.L_le).2 h.le_normalizer
  obtain ⟨g, rfl⟩ := exists_eq_smul_baseA _ hδ
  have hLg := puTrans_smul (hTM := h.le) hLn g (baseA _)
  have hQg := qv_smul (puAmalgam h.le) g (baseA _)
  have hSg := PU.stab_smul (puAmalgam h.le) g (baseA _)
  set P' := P.map (MulAut.conj g⁻¹).toMonoidHom with hP'
  set Z' := Z₀.map (MulAut.conj g⁻¹).toMonoidHom with hZ'
  have hPP' : P = P'.map (MulAut.conj g).toMonoidHom := by rw [hP', conj_inv_conj]
  have hZZ' : Z₀ = Z'.map (MulAut.conj g).toMonoidHom := by rw [hZ', conj_inv_conj]
  rw [hPP'] at hPst hPn hyP ⊢
  rw [hZZ'] at hZst hZn hyZ hyP ⊢
  rw [hSg, map_conj_le_map_conj_iff] at hPst hZst
  rw [hLg, burnsideJ4NP_normalizer_map_conj, map_conj_le_map_conj_iff] at hPn hZn
  rw [hSg] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  rw [hQg] at hyQ
  have hyQ' : y' ∉ Qv _ (baseA (puAmalgam h.le)) := fun hm => hyQ ⟨y', hm, rfl⟩
  have hy2' : ∃ e : ℕ, y' ^ 2 ^ e = 1 := by
    obtain ⟨e, he⟩ := hy2
    refine ⟨e, (MulAut.conj g).injective ?_⟩
    rw [map_pow, map_one]
    exact he
  have hyZ' : y' ∈ Subgroup.normalizer (Z' : Set (puAmalgam h.le).Universal) := by
    rw [burnsideJ4NP_normalizer_map_conj] at hyZ
    obtain ⟨z, hz, hze⟩ := hyZ
    have : z = y' := (MulAut.conj g).injective hze
    rw [← this]
    exact hz
  have hyP' : ∀ w ∈ P', y' * w * y'⁻¹ * w⁻¹ ∈ Z' := by
    intro w hw
    have h1 := hyP _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, hxe⟩ := h1
    have : x = y' * w * y'⁻¹ * w⁻¹ := (MulAut.conj g).injective (by
      rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul] at hxe
      simpa using hxe)
    rw [← this]
    exact hx
  have key := commutator_le_of_elt_baseA h hPst hZst hPn hZn hy' hy2' hyQ' hyZ' hyP'
  rw [hLg, ← Subgroup.map_commutator]
  exact Subgroup.map_mono key

theorem commutator_le_uSub_of_elt (h : PUHyp M T L) (h32 : ⁅Xq M, L⁆ ≤ Uq M T L)
    {δ : Vtx (puAmalgam h.le)} (hδ : IsMVtx _ δ) {P : Subgroup (puAmalgam h.le).Universal}
    (hPst : P ≤ stab _ δ)
    (hPn : puTrans h.le L δ ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ δ) (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1)
    (hyQ : y ∉ Qv _ δ) (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ XM _ δ) :
    ⁅P, puTrans h.le L δ⁆ ≤ S5.uSub h.le L δ := by
  have hLn : (L.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h.L_le).2 h.le_normalizer
  obtain ⟨g, rfl⟩ := exists_eq_smul_baseA _ hδ
  have hLg := puTrans_smul (hTM := h.le) hLn g (baseA _)
  have hXg := xm_smul (puAmalgam h.le) g (baseA _)
  have hUg := S5B.uSub_smul h.le hLn g (baseA (puAmalgam h.le))
  have hQg := qv_smul (puAmalgam h.le) g (baseA _)
  have hSg := PU.stab_smul (puAmalgam h.le) g (baseA _)
  set P' := P.map (MulAut.conj g⁻¹).toMonoidHom with hP'
  have hPP' : P = P'.map (MulAut.conj g).toMonoidHom := by rw [hP', conj_inv_conj]
  rw [hPP'] at hPst hPn hyP ⊢
  rw [hSg, map_conj_le_map_conj_iff] at hPst
  rw [hLg, burnsideJ4NP_normalizer_map_conj, map_conj_le_map_conj_iff] at hPn
  rw [hSg] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  rw [hQg] at hyQ
  have hyQ' : y' ∉ Qv _ (baseA (puAmalgam h.le)) := fun hm => hyQ ⟨y', hm, rfl⟩
  have hy2' : ∃ e : ℕ, y' ^ 2 ^ e = 1 := by
    obtain ⟨e, he⟩ := hy2
    refine ⟨e, (MulAut.conj g).injective ?_⟩
    rw [map_pow, map_one]
    exact he
  have hyP' : ∀ w ∈ P', y' * w * y'⁻¹ * w⁻¹ ∈ XM _ (baseA (puAmalgam h.le)) := by
    intro w hw
    have h1 := hyP _ ⟨w, hw, rfl⟩
    rw [hXg] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have : x = y' * w * y'⁻¹ * w⁻¹ := (MulAut.conj g).injective (by
      rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul] at hxe
      simpa using hxe)
    rw [← this]
    exact hx
  have key := commutator_le_uSub_of_elt_baseA h h32 hPst hPn hy' hy2' hyQ' hyP'
  rw [hLg, hUg, ← Subgroup.map_commutator]
  exact Subgroup.map_mono key

theorem inf_le_bSub_of_elt (h : PUHyp M T L) (h32 : ⁅Xq M, L⁆ ≤ Uq M T L)
    {δ : Vtx (puAmalgam h.le)} (hδ : IsMVtx _ δ) {P : Subgroup (puAmalgam h.le).Universal}
    (hPst : P ≤ stab _ δ)
    (hPn : puTrans h.le L δ ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ δ) (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1)
    (hyQ : y ∉ Qv _ δ) (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ XM _ δ) :
    P ⊓ Vv _ δ ≤ S5.bSub h.le L δ := by
  have hc := commutator_le_uSub_of_elt h h32 hδ hPst hPn hy hy2 hyQ hyP
  have hUZ : S5.uSub h.le L δ ≤ ZM _ δ :=
    commutator_le_left_of_le_normalizer ((puTrans_le_stab h.le L δ).trans
      (stab_le_normalizer_zm _ _))
  rintro v ⟨hvP, hvV⟩
  refine Subgroup.subset_closure ⟨hvV, fun l hl => ?_⟩
  exact hUZ (hc (Subgroup.commutator_mem_commutator hvP hl))

end S59

end CFSG.Quasithin.MS93
