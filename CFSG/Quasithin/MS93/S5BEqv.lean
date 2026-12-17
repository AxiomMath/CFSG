module

public import CFSG.Quasithin.MS93.S5Stmt
public import CFSG.Quasithin.MS93.Sec2Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.MS93

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement

namespace S5B

open S5

section RConj

variable {Γ : Type*} [Group Γ]

theorem mem_rconj {g x : Γ} {K : Subgroup Γ} : x ∈ rconj g K ↔ g * x * g⁻¹ ∈ K := by
  rw [rconj, mem_map_conj_iff', inv_inv]

theorem rconj_mul (g h : Γ) (K : Subgroup Γ) : rconj (g * h) K = rconj h (rconj g K) := by
  rw [rconj, rconj, rconj, Subgroup.map_conj_map_conj, mul_inv_rev]

theorem rconj_one (K : Subgroup Γ) : rconj (1 : Γ) K = K := by
  rw [rconj, inv_one, map_conj_one]

theorem rconj_rconj_inv (g : Γ) (K : Subgroup Γ) : rconj g (rconj g⁻¹ K) = K := by
  rw [← rconj_mul, inv_mul_cancel, rconj_one]

theorem rconj_eq_map (g : Γ) (K : Subgroup Γ) :
    rconj g K = K.map (MulAut.conj g⁻¹).toMonoidHom := rfl

theorem rconj_le_rconj_iff {g : Γ} {H K : Subgroup Γ} : rconj g H ≤ rconj g K ↔ H ≤ K :=
  map_conj_le_map_conj_iff _

theorem rconj_sup (g : Γ) (H K : Subgroup Γ) : rconj g (H ⊔ K) = rconj g H ⊔ rconj g K :=
  Subgroup.map_sup _ _ _

theorem rconj_eq_self_of_mem {g : Γ} {K : Subgroup Γ} (hg : g ∈ K) : rconj g K = K := by
  ext x
  rw [mem_rconj]
  constructor
  · intro hx
    have := K.mul_mem (K.mul_mem (inv_mem hg) hx) hg
    simpa [mul_assoc] using this
  · intro hx
    exact K.mul_mem (K.mul_mem hg hx) (inv_mem hg)

end RConj

section Equivariance

universe u v

variable {A B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

theorem nclStab_smul (g : X.Universal) (δ : Vtx X) (K : Subgroup X.Universal) :
    nclStab X (g • δ) (K.map (MulAut.conj g).toMonoidHom) =
      (nclStab X δ K).map (MulAut.conj g).toMonoidHom := by
  rw [nclStab, nclStab, Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup_le fun k => ?_
    have h1 : (k : X.Universal) ∈ (stab X δ).map (MulAut.conj g).toMonoidHom := by
      rw [← PU.stab_smul]
      exact k.2
    have hk : g⁻¹ * (k : X.Universal) * g ∈ stab X δ := mem_map_conj_iff'.1 h1
    refine le_iSup_of_le ⟨_, hk⟩ ?_
    rw [Subgroup.map_conj_map_conj, Subgroup.map_conj_map_conj]
    apply le_of_eq
    congr 2
    simp [mul_assoc]
  · refine iSup_le fun s => ?_
    have hs : g * (s : X.Universal) * g⁻¹ ∈ stab X (g • δ) := by
      rw [PU.stab_smul]
      exact conj_mem_map s.2
    refine le_iSup_of_le ⟨_, hs⟩ ?_
    rw [Subgroup.map_conj_map_conj, Subgroup.map_conj_map_conj]
    apply le_of_eq
    congr 2
    simp [mul_assoc]

theorem centralizer_conj_singleton (g t : X.Universal) :
    Subgroup.centralizer ({g * t * g⁻¹} : Set X.Universal) =
      (Subgroup.centralizer ({t} : Set X.Universal)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [mem_map_conj_iff', Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hx
    calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * t * g⁻¹) * x) * g := by rw [hx]
      _ = t * (g⁻¹ * x * g) := by group
  · intro hx
    calc x * (g * t * g⁻¹) = g * ((g⁻¹ * x * g) * t) * g⁻¹ := by group
      _ = g * (t * (g⁻¹ * x * g)) * g⁻¹ := by rw [hx]
      _ = g * t * g⁻¹ * x := by group

theorem isHatTriple_smul (g : X.Universal) (α α' : Vtx X) (t₁ t₂ t₃ : X.Universal) :
    IsHatTriple X (g • α) (g • α') (g * t₁ * g⁻¹) (g * t₂ * g⁻¹) (g * t₃ * g⁻¹) ↔
      IsHatTriple X α α' t₁ t₂ t₃ := by
  have hmem : ∀ (K : Subgroup X.Universal) (t : X.Universal),
      g * t * g⁻¹ ∈ K.map (MulAut.conj g).toMonoidHom ↔ t ∈ K := fun K t => by
    rw [mem_map_conj_iff']
    simp [mul_assoc]
  have hcl : ∀ s : Set X.Universal, Subgroup.closure ((fun t => g * t * g⁻¹) '' s) =
      (Subgroup.closure s).map (MulAut.conj g).toMonoidHom := fun s => by
    rw [MonoidHom.map_closure]
    rfl
  have hinj : ∀ H K : Subgroup X.Universal,
      H.map (MulAut.conj g).toMonoidHom = K.map (MulAut.conj g).toMonoidHom ↔ H = K :=
    fun H K => (Subgroup.map_injective (MulAut.conj g).injective).eq_iff
  have hri : ∀ (t : X.Universal) (K : Subgroup X.Universal),
      (Subgroup.centralizer ({g * t * g⁻¹} : Set X.Universal)).relIndex
          (K.map (MulAut.conj g).toMonoidHom) =
        (Subgroup.centralizer ({t} : Set X.Universal)).relIndex K := fun t K => by
    rw [centralizer_conj_singleton, Subgroup.relIndex_map_map_of_injective _ _
      (MulAut.conj g).injective]
  have hgeo : geo X (g • α') (g • α) 1 = g • geo X α' α 1 := geo_smul X g α' α 1
  have himg2 : (fun t => g * t * g⁻¹) '' ({t₁, t₂} : Set X.Universal) =
      {g * t₁ * g⁻¹, g * t₂ * g⁻¹} := by
    simp [Set.image_insert_eq, Set.image_singleton]
  have himg3 : (fun t => g * t * g⁻¹) '' ({t₁, t₂, t₃} : Set X.Universal) =
      {g * t₁ * g⁻¹, g * t₂ * g⁻¹, g * t₃ * g⁻¹} := by
    simp [Set.image_insert_eq, Set.image_singleton]
  have hR : critR X (g • α) (g • α') = (critR X α α').map (MulAut.conj g).toMonoidHom := by
    rw [critR, critR, zm_smul, zm_smul, Subgroup.map_commutator]
  rw [IsHatTriple, IsHatTriple, hgeo, qv_smul, zm_smul, zm_smul, qv_smul, ← himg2, ← himg3,
    hcl, hcl, hR, centralizer_map_mulEquiv_toMonoidHom, ← Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
    ← Subgroup.map_sup, ← Subgroup.map_sup, ← Subgroup.map_sup, ← Subgroup.map_sup, hinj, hinj,
    hmem, hmem, hmem, hri, hri, hri]
  have h12 : g * t₁ * g⁻¹ * (g * t₂ * g⁻¹)⁻¹ = g * (t₁ * t₂⁻¹) * g⁻¹ := by group
  rw [h12, hmem]

theorem zHat_smul (g : X.Universal) (α α' : Vtx X) :
    zHat X (g • α) (g • α') = (zHat X α α').map (MulAut.conj g).toMonoidHom := by
  set e : X.Universal × X.Universal × X.Universal ≃ X.Universal × X.Universal × X.Universal :=
    { toFun := fun t => (g * t.1 * g⁻¹, g * t.2.1 * g⁻¹, g * t.2.2 * g⁻¹)
      invFun := fun t => (g⁻¹ * t.1 * g, g⁻¹ * t.2.1 * g, g⁻¹ * t.2.2 * g)
      left_inv := fun t => by ext <;> simp [mul_assoc]
      right_inv := fun t => by ext <;> simp [mul_assoc] } with he
  rw [zHat, zHat, Subgroup.map_inf _ _ _ (MulAut.conj g).injective, zm_smul,
    PU.map_iInf_mulEquiv]
  congr 1
  rw [← e.surjective.iInf_comp]
  refine iInf_congr fun t => ?_
  rw [PU.map_iInf_mulEquiv]
  have h1 : IsHatTriple X (g • α) (g • α') (e t).1 (e t).2.1 (e t).2.2 ↔
      IsHatTriple X α α' t.1 t.2.1 t.2.2 := isHatTriple_smul X g α α' t.1 t.2.1 t.2.2
  refine (iInf_congr_Prop h1 fun _ => ?_)
  rw [PU.map_iInf_mulEquiv]
  have h2 : (e t).2.2 ∉ Subgroup.closure ({(e t).1, (e t).2.1} : Set X.Universal) ⊔
      Qv X (g • α') ↔ t.2.2 ∉ Subgroup.closure ({t.1, t.2.1} : Set X.Universal) ⊔ Qv X α' := by
    refine not_congr ?_
    have hcl : Subgroup.closure ({(e t).1, (e t).2.1} : Set X.Universal) =
        (Subgroup.closure ({t.1, t.2.1} : Set X.Universal)).map (MulAut.conj g).toMonoidHom := by
      rw [MonoidHom.map_closure]
      simp [he, Set.image_insert_eq, Set.image_singleton]
    rw [hcl, qv_smul, ← Subgroup.map_sup, mem_map_conj_iff']
    simp [he, mul_assoc]
  refine iInf_congr_Prop h2 fun _ => ?_
  exact centralizer_conj_singleton X g t.2.2

end Equivariance

section PUEquivariance

variable {G : Type} [Group G] {M T : Subgroup G} (hTM : T ≤ M) {L : Subgroup G}
  (hL : (L.subgroupOf M).Normal)

include hL

theorem uSub_smul (g : (puAmalgam hTM).Universal) (δ : Vtx (puAmalgam hTM)) :
    uSub hTM L (g • δ) = (uSub hTM L δ).map (MulAut.conj g).toMonoidHom := by
  rw [uSub, uSub, zm_smul, puTrans_smul hTM hL, Subgroup.map_commutator]

theorem dSub_smul (g : (puAmalgam hTM).Universal) (δ : Vtx (puAmalgam hTM)) :
    dSub hTM L (g • δ) = (dSub hTM L δ).map (MulAut.conj g).toMonoidHom := by
  rw [dSub, dSub, qv_smul, puTrans_smul hTM hL, centralizer_map_mulEquiv_toMonoidHom,
    Subgroup.map_inf _ _ _ (MulAut.conj g).injective]

theorem voSub_smul (g : (puAmalgam hTM).Universal) (δ : Vtx (puAmalgam hTM)) :
    voSub hTM L (g • δ) = (voSub hTM L δ).map (MulAut.conj g).toMonoidHom := by
  rw [voSub, voSub, Vv, Vv, vi_smul, puTrans_smul hTM hL, Subgroup.map_commutator]

theorem bSub_smul (g : (puAmalgam hTM).Universal) (δ : Vtx (puAmalgam hTM)) :
    bSub hTM L (g • δ) = (bSub hTM L δ).map (MulAut.conj g).toMonoidHom := by
  rw [bSub, bSub, MonoidHom.map_closure]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hv, hvL⟩
    refine ⟨g⁻¹ * v * g, ⟨?_, fun y hy => ?_⟩, by group⟩
    · rw [Vv, vi_smul, mem_map_conj_iff'] at hv
      exact hv
    · have hy' : g * y * g⁻¹ ∈ puTrans hTM L (g • δ) := by
        rw [puTrans_smul hTM hL]
        exact conj_mem_map hy
      have h1 := hvL _ hy'
      rw [zm_smul, mem_map_conj_iff'] at h1
      have h2 : g⁻¹ * ⁅v, g * y * g⁻¹⁆ * g = ⁅g⁻¹ * v * g, y⁆ := by
        simp only [commutatorElement_def]
        group
      rwa [h2] at h1
  · rintro ⟨w, ⟨hw, hwL⟩, rfl⟩
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Vv, vi_smul]
      exact conj_mem_map hw
    · rw [puTrans_smul hTM hL, mem_map_conj_iff'] at hy
      have h1 := hwL _ hy
      rw [zm_smul]
      have h2 : ⁅g * w * g⁻¹, y⁆ = g * ⁅w, g⁻¹ * y * g⁆ * g⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [h2]
      exact conj_mem_map h1

theorem isOffCand_smul (q : ℕ) (g : (puAmalgam hTM).Universal) (γ ε : Vtx (puAmalgam hTM))
    (E : Subgroup (puAmalgam hTM).Universal) :
    IsOffCand hTM L q (g • γ) (g • ε) (E.map (MulAut.conj g).toMonoidHom) ↔
      IsOffCand hTM L q γ ε E := by
  rw [IsOffCand, IsOffCand, qv_smul, qv_smul, uSub_smul hTM hL, centralizer_map_mulEquiv_toMonoidHom,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective,
    map_conj_le_map_conj_iff]

theorem map_mem_offSet_smul (q : ℕ) (g : (puAmalgam hTM).Universal) (γ ε : Vtx (puAmalgam hTM))
    (E : Subgroup (puAmalgam hTM).Universal) :
    E.map (MulAut.conj g).toMonoidHom ∈ offSet hTM L q (g • γ) (g • ε) ↔
      E ∈ offSet hTM L q γ ε := by
  simp only [offSet, Set.mem_ofPred_eq]
  rw [isOffCand_smul hTM hL, S5.card_map_conj]
  refine and_congr_right fun _ => ⟨fun h E' hE' => ?_, fun h E' hE' => ?_⟩
  · have := h (E'.map (MulAut.conj g).toMonoidHom) ((isOffCand_smul hTM hL q g γ ε E').2 hE')
    rwa [S5.card_map_conj] at this
  · have hE'' : E' = (E'.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom :=
      (conj_inv_conj E' g).symm
    rw [hE'', isOffCand_smul hTM hL] at hE'
    have := h _ hE'
    simpa only [S5.card_map_conj] using this

theorem jOff_smul (q : ℕ) (g : (puAmalgam hTM).Universal) (γ ε : Vtx (puAmalgam hTM)) :
    jOff hTM L q (g • γ) (g • ε) = (jOff hTM L q γ ε).map (MulAut.conj g).toMonoidHom := by
  rw [jOff, jOff, Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup₂_le fun E hE => ?_
    have hE' : E.map (MulAut.conj g⁻¹).toMonoidHom ∈ offSet hTM L q γ ε := by
      rw [← map_mem_offSet_smul hTM hL, conj_inv_conj]
      exact hE
    refine le_iSup_of_le (E.map (MulAut.conj g⁻¹).toMonoidHom) ?_
    rw [Subgroup.map_iSup]
    exact le_iSup_of_le hE' (le_of_eq (conj_inv_conj E g).symm)
  · refine iSup_le fun E => ?_
    rw [Subgroup.map_iSup]
    exact iSup_le fun hE => le_iSup₂_of_le _ ((map_mem_offSet_smul hTM hL q g γ ε E).2 hE) le_rfl

end PUEquivariance

section Base

variable {G : Type} [Group G] {M T : Subgroup G} (hTM : T ≤ M)

variable {L : Subgroup G}

theorem uSub_baseA [Finite G] (h : PUHyp M T L) :
    uSub h.le L (baseA (puAmalgam h.le)) = imM h.le (Uq M T L) := by
  rw [uSub, puAmalgam.zm_baseA, S5.puTrans_L_baseA h, Uq,
    imM_commutator h.le (Z0q_le M T) h.L_le]

theorem dSub_baseA [Finite G] (h : PUHyp M T L) :
    dSub h.le L (baseA (puAmalgam h.le)) = imM h.le (Dq M L) := by
  rw [dSub, S5.qv_baseA_eq h, S5.puTrans_L_baseA h, Dq, imM_inf_centralizer h.le _ h.L_le]

end Base

end S5B

end CFSG.Quasithin.MS93

end

namespace CFSG.Quasithin.MS93.S310Q
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G}

public theorem puTrans_perfect (h : PUHyp M T L) {ρ : Vtx (puAmalgam h.le)} (hρ : IsMVtx _ ρ) :
    ⁅puTrans h.le L ρ, puTrans h.le L ρ⁆ = puTrans h.le L ρ := by
  have hLn : (L.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h.L_le).2 h.le_normalizer
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isMVtx _ (PU.isMVtx_baseA _) hρ
  rw [puTrans_smul h.le hLn, ← Subgroup.map_commutator, S5.puTrans_L_baseA h,
    ← imM_commutator h.le h.L_le h.L_le, h.perfect]

end CFSG.Quasithin.MS93.S310Q

namespace CFSG.Quasithin.MS93.S510
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G} {F : Type} [Field F]

public theorem stab_le_normalizer_uSub (h : PUHyp M T L) (δ : Vtx (puAmalgam h.le)) :
    stab _ δ ≤ Subgroup.normalizer (S5.uSub h.le L δ : Set (puAmalgam h.le).Universal) := by
  have hLn : (L.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h.L_le).2 h.le_normalizer
  exact stab_le_normalizer_of_smul _ (F := fun ρ => S5.uSub h.le L ρ)
    (fun g ρ => S5B.uSub_smul h.le hLn g ρ) δ

end CFSG.Quasithin.MS93.S510

namespace CFSG.Quasithin.MS93.S310
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G}

public theorem stab_le_normalizer_bSub (h : PUHyp M T L) (δ : Vtx (puAmalgam h.le)) :
    stab _ δ ≤ Subgroup.normalizer (S5.bSub h.le L δ : Set (puAmalgam h.le).Universal) := by
  have hLn : (L.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer h.L_le).2 h.le_normalizer
  refine AGLEmbedding.le_normalizer_of_forall_map_conj_le fun g hg => ?_
  rw [← S5B.bSub_smul h.le hLn, (mem_stab _).1 hg]

end CFSG.Quasithin.MS93.S310
