module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15RankTwoPerOffenderG2Chief
import CFSG.Mathlib.Basic.Countable.Defs
import CFSG.Mathlib.Data.Fin.Tuple.Basic
import CFSG.Shared.Mathlib.RepresentationTheory.Subrepresentation

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

open CFSG.Open CFSG.RankThree.FFModules CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF Module
open CFSG.Quasithin.Explicit CFSG.Quasithin.JonesParshall

private theorem g2of_exists_chain_through {K V : Type*} [Group K] [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (ρ : Representation (ZMod 2) K V)
    (S : Subrepresentation ρ) :
    ∀ x : Subrepresentation ρ, x ≤ S →
      ∃ (r : ℕ) (Ws : Fin (r + 1) → Subrepresentation ρ) (a : Fin (r + 1)),
        Ws 0 = x ∧ Ws (Fin.last r) = ⊤ ∧
        (∀ i : Fin r, Ws i.castSucc ⋖ Ws i.succ) ∧ Ws a = S := by
  have : Finite (Subrepresentation ρ) :=
    Finite.of_injective (Subrepresentation.toSubmodule (ρ := ρ))
      Subrepresentation.toSubmodule_injective
  intro x
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    intro hxS
    by_cases hx : x = S
    · obtain ⟨r, Ws, h0, hl, hcov⟩ := exists_chain_to_top ρ x
      exact ⟨r, Ws, 0, h0, hl, hcov, by rw [h0, hx]⟩
    · have hxlt : x < S := lt_of_le_of_ne hxS hx
      obtain ⟨z, hxz, hzS⟩ := exists_covBy_of_lt_of_le hxlt
      obtain ⟨r, Ws, a, h0, hl, hcov, ha⟩ := ih z hxz.1 hzS
      exact ⟨r + 1, Fin.cons x Ws, a.succ, by rw [Fin.cons_zero],
        by rw [show Fin.last (r + 1) = (Fin.last r).succ from rfl, Fin.cons_succ, hl],
        g2of_covBy_cons (by rw [h0]; exact hxz) hcov, by rw [Fin.cons_succ, ha]⟩

private theorem g2of_exists_isCompositionSeries_through {K : Type} [Group K] {V : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [Finite V] (ρ : Representation (ZMod 2) K V)
    (S : Subrepresentation ρ) :
    ∃ (r : ℕ) (Vs : Fin (r + 1) → Subrepresentation ρ) (a : Fin (r + 1)),
      IsCompositionSeries r Vs ∧ Vs a = S := by
  obtain ⟨r, Ws, a, h0, hl, hcov, ha⟩ := g2of_exists_chain_through ρ S ⊥ bot_le
  exact ⟨r, Ws, a, ⟨h0, hl, hcov⟩, ha⟩

theorem exists_series_natural_factor_g2
    {G : Type} [Group G] [Finite G] {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (ρ : Representation (ZMod 2) G W) (L B : Subgroup G) {F : Type} [Field F] [Finite F]
    [CharP F 2] {n : ℕ} (hn : 2 ≤ n) (hF : Nat.card F = 2 ^ n) (e : ↥L ≃* ↥(cayleyGroup F))
    (hperf : commutator ↥L = ⊤) (hsimple : IsSimpleGroup (↥L ⧸ Subgroup.center ↥L))
    (hB2 : ∀ b ∈ B, b * b = 1) (hBc : ∀ b ∈ B, ∀ c ∈ B, b * c = c * b)
    (hinner : ∀ b ∈ B, ∃ l ∈ L, ConjAgree L b l) {U : Submodule (ZMod 2) W}
    (hUL : commOn ρ L ⊤ ≤ U) (hinv : CFSG.HardMathSupport.Meierfrankenfeld.GeneralFF.IsInvariant ρ (L ⊔ B) U)
    (hbest : IsBestOffenderOn ρ B U)
    (hmove : ∀ b ∈ B, b ∉ cenOn ρ B U → ∃ k ∈ L, ∃ u ∈ U, ρ b (ρ k u) ≠ ρ k (ρ b u))
    (hnt : ¬ B ≤ cenOn ρ B U) :
    ∃ (r : ℕ) (Vs : Fin (r + 1) → Subrepresentation (ρ.comp L.subtype)) (i₀ : Fin r)
      (φ : ((Vs i₀.succ).toSubmodule ⧸ factorSub (Vs i₀.castSucc) (Vs i₀.succ)) ≃+ (Ix3 → F)),
      IsCompositionSeries r Vs ∧
      (∀ i : Fin r, i ≠ i₀ → ∀ l : ↥L, factorRep (Vs i.castSucc) (Vs i.succ) l = 1) ∧
      ∀ (g : ↥(cayleyGroup F))
        (x : (Vs i₀.succ).toSubmodule ⧸ factorSub (Vs i₀.castSucc) (Vs i₀.succ)),
        φ (factorRep (Vs i₀.castSucc) (Vs i₀.succ) (e.symm g) x) = g2Act g (φ x) := by
  classical
  have : CharP F 2 :=
    CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_two
      (by omega) hF
  have : Fintype F := Fintype.ofFinite F
  have hFc : Fintype.card F = 2 ^ n := by rw [← Nat.card_eq_fintype_card]; exact hF
  have hcen : Subgroup.center ↥L = ⊥ :=
    g2_center_eq_bot hn hFc
      (e.trans (MulEquiv.subgroupCongr CFSG.Quasithin.G11.P3G2.quasithinG2_eq_cayleyGroup.symm))
  have hZsub : ∀ z ∈ L, (∀ k ∈ L, k * z = z * k) → z ^ 3 = 1 := by
    intro z hz hc
    have hzc : (⟨z, hz⟩ : ↥L) ∈ Subgroup.center ↥L := by
      rw [Subgroup.mem_center_iff]
      intro k
      exact Subtype.ext (hc k k.2)
    rw [hcen, Subgroup.mem_bot] at hzc
    have h1 : z = 1 := congrArg Subtype.val hzc
    rw [h1, one_pow]
  have hZcenter : ∀ z ∈ Subgroup.center ↥L, z ^ 3 = 1 := by
    intro z hz
    rw [hcen, Subgroup.mem_bot] at hz
    rw [hz, one_pow]
  obtain ⟨lB, hlB⟩ := exists_lift_hom hB2 hBc hZsub hinner
  obtain ⟨π, hπ⟩ := exists_split_hom lB hlB
  have hLsub : ∀ l : ↥L, π (l, 1) = (l : G) := fun l => by rw [hπ]; simp
  have hπinl : ∀ l : ↥L, (ρ.comp π) (MonoidHom.inl ↥L ↥B l) = ρ (l : G) := fun l => by
    show ρ (π (l, 1)) = ρ (l : G)
    rw [hLsub]
  have hgr : ∀ b : ↥B, π (lB b, b) = (b : G) := fun b => by rw [hπ]; simp
  have hπmem : ∀ k : ↥L × ↥B, π k ∈ L ⊔ B := by
    rintro ⟨l, b⟩
    rw [hπ]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left l.2)
      (Subgroup.inv_mem _ (Subgroup.mem_sup_left (lB b).2))) (Subgroup.mem_sup_right b.2)
  have hBp : IsPGroup 2 ↥B := fun b => ⟨1, by
    apply Subtype.ext
    show (b : G) ^ 2 ^ 1 = 1
    rw [pow_one, pow_two]
    exact hB2 b b.2⟩
  have hLp : CFSG.pCore 2 ↥L = ⊥ := pCore_two_eq_bot_of_quasisimple hperf hsimple hZcenter
  obtain ⟨e1, he1⟩ := exists_quotientEquiv_fst hBp hLp
  let ψ : (↥L × ↥B) ⧸ CFSG.pCore 2 (↥L × ↥B) ≃* ↥(cayleyGroup F) := e1.trans e
  have hs : IsSimpleGroup ↥(cayleyGroup F) :=
    (MulEquiv.isSimpleGroup_congr ((QuotientGroup.quotientMulEquivOfEq hcen).trans
      (QuotientGroup.quotientBot.trans e))).mp hsimple
  have hAea : CFSG.IsElementaryAbelian 2 (graphSub lB) := graphSub_isElementaryAbelian lB
    (fun b c => Subtype.ext (hBc b b.2 c c.2)) (fun b => Subtype.ext (hB2 b b.2))
  have hex : ∃ b : ↥B, lB b ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnt fun b hb => mem_cenOn_of_lift_eq_one lB hlB hmove ⟨b, hb⟩ (hall ⟨b, hb⟩)
  have hnotle : ¬ graphSub lB ≤ CFSG.pCore 2 (↥L × ↥B) :=
    not_graphSub_le_pCore hBp hLp lB hex
  let SU : Subrepresentation (ρ.comp π) := ⟨U, fun g w hw => hinv (π g) (hπmem g) w hw⟩
  have : Finite ↥SU.toSubmodule := inferInstanceAs (Finite ↥U)
  obtain ⟨r, Ws, a, hWs, hWsa⟩ := g2of_exists_isCompositionSeries_through (ρ.comp π) SU
  have hntL : ∃ l : ↥L, (ρ.comp π) (MonoidHom.inl ↥L ↥B l) ≠ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hbB, hbnot⟩ := Set.not_subset.mp hnt
    obtain ⟨k, hk, u, hu, hne⟩ := hmove b hbB hbnot
    apply hne
    have hfix : ∀ l : ↥L, ρ (l : G) = 1 := fun l => by
      have h1 : ρ (π (l, 1)) = 1 := hcon l
      rwa [hLsub l] at h1
    have h1 : ρ k u = u := by
      simpa using LinearMap.congr_fun (hfix ⟨k, hk⟩) u
    have h2 : ρ k (ρ b u) = ρ b u := by
      simpa using LinearMap.congr_fun (hfix ⟨k, hk⟩) (ρ b u)
    calc ρ b (ρ k u) = ρ b u := by rw [h1]
      _ = ρ k (ρ b u) := h2.symm
  have hker : ∀ b : ↥B, ((1 : ↥L), b) ∈ CFSG.pCore 2 (↥L × ↥B) := fun b => by
    rw [pCore_prod_eq_ker_fst hBp hLp]
    exact MonoidHom.mem_ker.mpr rfl
  have hsurj : ∀ (i : Fin r) (k : ↥L × ↥B), ∃ l : ↥L,
      factorRep (Ws i.castSucc) (Ws i.succ) k =
        factorRep (Ws i.castSucc) (Ws i.succ) (MonoidHom.inl ↥L ↥B l) := by
    rintro i ⟨l, b⟩
    refine ⟨l, ?_⟩
    have hk : ((l, b) : ↥L × ↥B) = MonoidHom.inl ↥L ↥B l * ((1 : ↥L), b) := by
      ext <;> simp
    have h1 : factorRep (Ws i.castSucc) (Ws i.succ) ((1 : ↥L), b) = 1 :=
      LinearMap.ext fun x => factor_trivial_pCore (hWs.covBy i) (hker b) x
    rw [hk, map_mul, h1, mul_one]
  have hWsmono : Monotone Ws := Fin.monotone_iff_le_succ.mpr fun i => (hWs.covBy i).le
  have hUa : (Ws a).toSubmodule = U := by rw [hWsa]
  have hpt : ∀ (i : Fin r), a.val ≤ i.val → ∀ k : ↥L × ↥B,
      factorRep (Ws i.castSucc) (Ws i.succ) k = 1 := by
    intro i hai k
    obtain ⟨l, b⟩ := k
    have hk : ((l, b) : ↥L × ↥B) = MonoidHom.inl ↥L ↥B l * ((1 : ↥L), b) := by
      ext <;> simp
    have hle_i : (Ws a).toSubmodule ≤ (Ws i.castSucc).toSubmodule :=
      hWsmono (Fin.le_def.mpr hai)
    have h1 : factorRep (Ws i.castSucc) (Ws i.succ) (MonoidHom.inl ↥L ↥B l) = 1 := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective
        (factorSub (Ws i.castSucc) (Ws i.succ)) x
      rw [factorRep_mk]
      apply (Submodule.Quotient.eq (factorSub (Ws i.castSucc) (Ws i.succ))).mpr
      have hcoe : (((Ws i.succ).toRepresentation (MonoidHom.inl ↥L ↥B l)) y : W) =
          ρ (l : G) (y : W) := by
        show (ρ.comp π) (MonoidHom.inl ↥L ↥B l) (y : W) = ρ (l : G) (y : W)
        rw [hπinl]
      change ((((Ws i.succ).toRepresentation (MonoidHom.inl ↥L ↥B l)) y : W) -
        (y : W)) ∈ (Ws i.castSucc).toSubmodule
      rw [hcoe]
      exact (hUL.trans (hUa ▸ hle_i))
        (Submodule.subset_span ⟨(l : G), l.2, (y : W), Submodule.mem_top, rfl⟩)
    have h2 : factorRep (Ws i.castSucc) (Ws i.succ) ((1 : ↥L), b) = 1 :=
      LinearMap.ext fun x => factor_trivial_pCore (hWs.covBy i) (hker b) x
    rw [hk, map_mul, h1, h2, mul_one]
  let φB : ↥B →* (↥L × ↥B) ⧸ CFSG.pCore 2 (↥L × ↥B) :=
    (QuotientGroup.mk' (CFSG.pCore 2 (↥L × ↥B))).comp (lB.prod (MonoidHom.id ↥B))
  have hrange : φB.range = (graphSub lB).map
      (QuotientGroup.mk' (CFSG.pCore 2 (↥L × ↥B))) :=
    (MonoidHom.map_range _ _).symm
  have hφ : ∀ b : ↥B, φB b = 1 → (b : G) ∈ cenOn ρ B U := by
    intro b hb
    have h1 : (lB b, b) ∈ CFSG.pCore 2 (↥L × ↥B) := (QuotientGroup.eq_one_iff _).mp hb
    rw [pCore_prod_eq_ker_fst hBp hLp] at h1
    exact mem_cenOn_of_lift_eq_one lB hlB hmove b (MonoidHom.mem_ker.mp h1)
  have hlog := finrank_sub_le_log_card_range hbest φB hφ
  have hfixU : (Ws a).toSubmodule ⊓ fixSub (ρ.comp π) (graphSub lB) = fixOn ρ B U := by
    have hmap : (fixSub SU.toRepresentation (graphSub lB)).map SU.toSubmodule.subtype =
        SU.toSubmodule ⊓ fixSub (ρ.comp π) (graphSub lB) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.2, ?_⟩
        intro a ha
        exact congrArg Subtype.val ((mem_fixSub.mp hx) a ha)
      · rintro ⟨hw, hfix⟩
        exact ⟨⟨w, hw⟩, mem_fixSub.mpr fun a ha => Subtype.ext (hfix a ha), rfl⟩
    have hWsa' : (Ws a).toSubmodule = SU.toSubmodule := by rw [hWsa]
    rw [hWsa', ← hmap]
    exact map_subtype_fixSub_graph lB π hgr SU
  have hsum : ∑ i ∈ nontrivialFactors Ws, factorCodim Ws (graphSub lB) i ≤
      Nat.log 2 (Nat.card ((graphSub lB).map
        (QuotientGroup.mk' (CFSG.pCore 2 (↥L × ↥B))))) := by
    have hsub : nontrivialFactors Ws ⊆
        Finset.univ.filter (fun i : Fin r => i.val < a.val) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := mem_nontrivialFactors.mp hi
      exact hk (hpt i hlt k)
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    refine (sum_factorCodim_lt_le Ws (fun i => (hWs.covBy i).le) hWs.zero a
      (graphSub lB)).trans ?_
    rw [hfixU, hUa, ← hrange]
    exact hlog
  obtain ⟨hcard, hNat⟩ := chief_factors_g2 hn hF hs ψ hWs (graphSub lB) hnotle hsum
  obtain ⟨i₀, l₀, hl₀⟩ := exists_nontriv_series_factor (MonoidHom.inl ↥L ↥B) hperf hWs hntL
  have hi₀ : i₀ ∈ nontrivialFactors Ws :=
    mem_nontrivialFactors.mpr ⟨MonoidHom.inl ↥L ↥B l₀, hl₀⟩
  have hsingle : nontrivialFactors Ws = {i₀} := by
    refine (Finset.eq_singleton_iff_unique_mem).mpr ⟨hi₀, ?_⟩
    intro j hj
    exact ((Finset.card_le_one.mp hcard) i₀ hi₀ j hj).symm
  have htrivK : ∀ i : Fin r, i ≠ i₀ → ∀ k : ↥L × ↥B,
      factorRep (Ws i.castSucc) (Ws i.succ) k = 1 := by
    intro i hi k
    by_contra hk
    have himem : i ∈ nontrivialFactors Ws := mem_nontrivialFactors.mpr ⟨k, hk⟩
    rw [hsingle, Finset.mem_singleton] at himem
    exact hi himem
  let Vs : Fin (r + 1) → Subrepresentation (ρ.comp L.subtype) := fun i =>
    ⟨(Ws i).toSubmodule, fun l w hw => by
      have h1 := (Ws i).apply_mem_toSubmodule (MonoidHom.inl ↥L ↥B l) hw
      rw [hπinl l] at h1
      exact h1⟩
  have hVs0 : Vs 0 = ⊥ := by
    refine Subrepresentation.toSubmodule_injective ?_
    change (Ws 0).toSubmodule = (⊥ : Subrepresentation (ρ.comp L.subtype)).toSubmodule
    rw [hWs.zero]
    rfl
  have hVsLast : Vs (Fin.last r) = ⊤ := by
    refine Subrepresentation.toSubmodule_injective ?_
    change (Ws (Fin.last r)).toSubmodule =
      (⊤ : Subrepresentation (ρ.comp L.subtype)).toSubmodule
    rw [hWs.last]
    rfl
  have hVsCov : ∀ i : Fin r, Vs i.castSucc ⋖ Vs i.succ := fun i =>
    covBy_comp_of_factor_surj (α := MonoidHom.inl ↥L ↥B) (hα := hπinl) (Vs := Vs)
      (h := hWs.covBy i) (hsurj := hsurj i) (hVs := fun _ => rfl)
  have hfactor : ∀ (i : Fin r) (l : ↥L),
      factorRep (Vs i.castSucc) (Vs i.succ) l =
        factorRep (Ws i.castSucc) (Ws i.succ) (MonoidHom.inl ↥L ↥B l) := by
    intro i l
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective
      (factorSub (Vs i.castSucc) (Vs i.succ)) x
    rw [factorRep_mk]
    change Submodule.Quotient.mk (((Vs i.succ).toRepresentation l) y) =
      Submodule.Quotient.mk (((Ws i.succ).toRepresentation (MonoidHom.inl ↥L ↥B l)) y)
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    show ρ (l : G) (y : W) = ρ (π (l, 1)) (y : W)
    rw [hLsub]
  have hcomp : IsCompositionSeries r Vs := ⟨hVs0, hVsLast, hVsCov⟩
  have htriv : ∀ i : Fin r, i ≠ i₀ → ∀ l : ↥L,
      factorRep (Vs i.castSucc) (Vs i.succ) l = 1 := by
    intro i hi l
    rw [hfactor i l]
    exact htrivK i hi (MonoidHom.inl ↥L ↥B l)
  obtain ⟨φ, hφ₀⟩ := hNat i₀ hi₀
  refine ⟨r, Vs, i₀, φ, hcomp, htriv, ?_⟩
  intro g x
  have hpsi : ψ (MonoidHom.inl ↥L ↥B (e.symm g) :
      (↥L × ↥B) ⧸ CFSG.pCore 2 (↥L × ↥B)) = g := by
    show e (e1 (QuotientGroup.mk (MonoidHom.inl ↥L ↥B (e.symm g)))) = g
    rw [he1]
    simp
  rw [hfactor i₀ (e.symm g)]
  have hg := hφ₀ (MonoidHom.inl ↥L ↥B (e.symm g)) x
  rw [hpsi] at hg
  exact hg


end CFSG.LocalAnalysis.RankThreeUC.S15

end
