module

public import CFSG.Quasithin.MS93.Amalgam
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.Quasithin.MS93.PU

open CFSG.Quasithin CFSG.Quasithin.Fan86.Univ

section Transport

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

theorem omegaOneOf_map {f : G₁ →* G₂} (hf : Function.Injective f) (K : Subgroup G₁) :
    omegaOneOf (K.map f) = (omegaOneOf K).map f := by
  unfold omegaOneOf
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hx⟩
    exact ⟨k, ⟨hk, hf (by rw [map_pow, map_one]; exact hx)⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hk2⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, by rw [← map_pow, hk2, map_one]⟩

theorem range_inf_centralizer_map {f : G₁ →* G₂} (hf : Function.Injective f) (K : Subgroup G₁) :
    f.range ⊓ Subgroup.centralizer (K.map f : Set G₂) =
      (Subgroup.centralizer (K : Set G₁)).map f := by
  ext x
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map,
    Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨y, rfl⟩, hc⟩
    refine ⟨y, fun w hw => hf ?_, rfl⟩
    rw [map_mul, map_mul]
    exact hc (f w) ⟨w, hw, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [← map_mul, ← map_mul, hy w hw]

theorem map_iInf_mulEquiv {ι : Sort*} (e : G₁ ≃* G₂) (H : ι → Subgroup G₁) :
    (⨅ i, H i).map e.toMonoidHom = ⨅ i, (H i).map e.toMonoidHom := by
  simp only [Subgroup.map_equiv_eq_comap_symm', Subgroup.comap_iInf]

end Transport

universe u v

variable {A B : Type u} {C : Type v} [Group A] [Group C] [Group B] (X : GoldAmalgam A C B)

theorem image_smul_setOf_dist (g : X.Universal) (δ : Vtx X) (p : ℕ → Prop) :
    (fun ρ => g • ρ) '' {ρ : Vtx X | p (X.treeGraph.dist δ ρ)} =
      {ρ : Vtx X | p (X.treeGraph.dist (g • δ) ρ)} := by
  ext ρ
  constructor
  · rintro ⟨ρ', hρ', rfl⟩
    show p (X.treeGraph.dist (g • δ) (g • ρ'))
    rw [dist_smul]
    exact hρ'
  · intro hρ
    refine ⟨g⁻¹ • ρ, ?_, smul_inv_smul g ρ⟩
    show p (X.treeGraph.dist δ (g⁻¹ • ρ))
    rw [← dist_smul X g, smul_inv_smul]
    exact hρ

theorem neighborSet_smul (g : X.Universal) (δ : Vtx X) :
    X.treeGraph.neighborSet (g • δ) = (fun ρ => g • ρ) '' X.treeGraph.neighborSet δ := by
  ext ρ
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro h
    refine ⟨g⁻¹ • ρ, ?_, smul_inv_smul g ρ⟩
    exact (adj_smul X g δ (g⁻¹ • ρ)).1 (by rwa [smul_inv_smul])
  · rintro ⟨ρ', h, rfl⟩
    exact (adj_smul X g δ ρ').2 h

theorem isMVtx_iff {δ : Vtx X} : IsMVtx X δ ↔ ∃ g : X.Universal, δ = g • baseA X := by
  constructor
  · intro h
    rcases exists_smul_base X δ with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨g, rfl⟩
    · exact absurd ((isMVtx_smul X g _).1 h) (not_isMVtx_baseB X)
  · rintro ⟨g, rfl⟩
    exact (isMVtx_smul X g _).2 (isMVtx_baseA X)

theorem not_isMVtx_iff {δ : Vtx X} : ¬ IsMVtx X δ ↔ ∃ g : X.Universal, δ = g • baseB X := by
  constructor
  · intro h
    rcases exists_smul_base X δ with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact absurd ((isMVtx_smul X g _).2 (isMVtx_baseA X)) h
    · exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    rw [isMVtx_smul]
    exact not_isMVtx_baseB X

theorem mem_stab_iff {δ : Vtx X} {g : X.Universal} : g ∈ stab X δ ↔ g • δ = δ :=
  MulAction.mem_stabilizer_iff

theorem mem_kerAt_iff {δ : Vtx X} {i : ℕ} {g : X.Universal} :
    g ∈ kerAt X δ i ↔ ∀ ρ, X.treeGraph.dist δ ρ ≤ i → g • ρ = ρ := by
  simp [kerAt, stab, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]

theorem mem_qv_iff {δ : Vtx X} {g : X.Universal} :
    g ∈ Qv X δ ↔ g • δ = δ ∧ ∀ ρ, X.treeGraph.Adj δ ρ → g • ρ = ρ := by
  rw [Qv, mem_kerAt_iff]
  constructor
  · intro h
    exact ⟨h δ (by simp), fun ρ hρ => h ρ (SimpleGraph.dist_eq_one_iff_adj.2 hρ).le⟩
  · rintro ⟨h0, h1⟩ ρ hρ
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hρ with h | h
    · rw [(treeGraph_connected X).dist_eq_zero_iff] at h
      exact h ▸ h0
    · exact h1 ρ (SimpleGraph.dist_eq_one_iff_adj.1 h)

theorem qv_le_stab (δ : Vtx X) : Qv X δ ≤ stab X δ := fun _ hg =>
  (mem_stab_iff X).2 ((mem_qv_iff X).1 hg).1

theorem qv_le_stab_of_adj {δ ρ : Vtx X} (h : X.treeGraph.Adj δ ρ) : Qv X δ ≤ stab X ρ :=
  fun _ hg => (mem_stab_iff X).2 (((mem_qv_iff X).1 hg).2 ρ h)

theorem eq_one_of_forall_smul_eq (hf : X.IsFaithful) {g : X.Universal}
    (hg : ∀ v : Vtx X, g • v = v) : g = 1 := by
  have hf' := (X.universalCompletion.isFaithful_iff_ker_inf_ker_eq_bot).1 hf
  have hmem : g ∈ (MulAction.toPermHom X.Universal
        (X.Universal ⧸ X.universalCompletion.ψA.range)).ker ⊓
      (MulAction.toPermHom X.Universal (X.Universal ⧸ X.universalCompletion.ψB.range)).ker :=
    ⟨MonoidHom.mem_ker.2 (Equiv.ext fun q => Sum.inl_injective (hg (Sum.inl q))),
      MonoidHom.mem_ker.2 (Equiv.ext fun q => Sum.inr_injective (hg (Sum.inr q)))⟩
  rw [hf'] at hmem
  exact Subgroup.mem_bot.1 hmem

theorem eq_bot_of_le_qv (hf : X.IsFaithful) {K : Subgroup X.Universal}
    (hK : ∀ δ : Vtx X, K ≤ Qv X δ) : K = ⊥ := by
  rw [eq_bot_iff]
  intro k hk
  rw [Subgroup.mem_bot]
  exact eq_one_of_forall_smul_eq X hf fun v => (mem_stab_iff X).1 (qv_le_stab X v (hK v hk))

theorem kerAt_smul (g : X.Universal) (δ : Vtx X) (i : ℕ) :
    kerAt X (g • δ) i = (kerAt X δ i).map (MulAut.conj g).toMonoidHom := by
  rw [kerAt, kerAt, ← image_smul_setOf_dist X g δ (· ≤ i), iInf_image]
  simp only [map_iInf_mulEquiv, stab_smul]

theorem qv_smul (g : X.Universal) (δ : Vtx X) :
    Qv X (g • δ) = (Qv X δ).map (MulAut.conj g).toMonoidHom :=
  kerAt_smul X g δ 1

theorem zh_smul (g : X.Universal) (δ : Vtx X) :
    ZH X (g • δ) = (ZH X δ).map (MulAut.conj g).toMonoidHom := by
  rw [ZH, ZH, qv_smul, omegaOneCenterOf_map_of_injective (MulAut.conj g).injective]

theorem zm_smul (g : X.Universal) (δ : Vtx X) :
    ZM X (g • δ) = (ZM X δ).map (MulAut.conj g).toMonoidHom := by
  rw [ZM, ZM, neighborSet_smul, iSup_image]
  simp only [Subgroup.map_iSup, zh_smul]

theorem xm_smul (g : X.Universal) (δ : Vtx X) :
    XM X (g • δ) = (XM X δ).map (MulAut.conj g).toMonoidHom := by
  rw [XM, XM, qv_smul, omegaOneCenterOf_map_of_injective (MulAut.conj g).injective]

theorem stab_le_normalizer_of_smul {F : Vtx X → Subgroup X.Universal}
    (hF : ∀ (g : X.Universal) (δ : Vtx X), F (g • δ) = (F δ).map (MulAut.conj g).toMonoidHom)
    (δ : Vtx X) : stab X δ ≤ Subgroup.normalizer (F δ : Set X.Universal) := by
  intro g hg
  have hgδ : g • δ = δ := (mem_stab_iff X).1 hg
  have hFg : F δ = (F δ).map (MulAut.conj g).toMonoidHom := by
    have := hF g δ
    rwa [hgδ] at this
  rw [Subgroup.mem_normalizer_iff]
  intro h
  conv_rhs => rw [hFg, mem_map_conj_iff']
  constructor <;> intro hh <;> convert hh using 1 <;> group

end CFSG.Quasithin.MS93.PU
