module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Interface
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerSimple
import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma53
import CFSG.Shared.Open.Defs

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.Coordinator CFSG.Yardstones.Md42047359a2a

theorem map_center_of_surjective {H H' : Type*} [Group H] [Group H']
    (hH : commutator H = ⊤) (ψ : H →* H') (hψ : Function.Surjective ψ)
    (hk : ψ.ker ≤ Subgroup.center H) :
    (Subgroup.center H).map ψ = Subgroup.center H' := by
  rw [← StandardType.u3main_comap_center_of_surjective hH ψ hψ hk, Subgroup.map_comap_eq_self_of_surjective hψ]

theorem card_center_dvd_of_surjective {H H' : Type*} [Group H] [Group H'] [Finite H]
    (hH : commutator H = ⊤) (ψ : H →* H') (hψ : Function.Surjective ψ)
    (hk : ψ.ker ≤ Subgroup.center H) :
    Nat.card (Subgroup.center H') ∣ Nat.card (Subgroup.center H) := by
  rw [← map_center_of_surjective hH ψ hψ hk]
  exact Subgroup.card_map_dvd _ _

structure LieFactorData (q : ℕ) (X : Type) [Group X] : Prop where
  perfect : commutator X = ⊤
  chev : CFSG.Yardstones.Md0ec50421ce4.IsChevSimple q (X ⧸ Subgroup.center X)
  centre : Nonempty ((X ⧸ Subgroup.center X) ≃* alternatingGroup (Fin 6)) →
    ¬ 3 ∣ Nat.card (Subgroup.center X)

theorem LieFactorData.lieCompData {q : ℕ} {X H : Type} [Group X] [Finite X] [Group H]
    (hX : LieFactorData q X) (f : X →* H) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center X) : LieCompData q H := by
  obtain ⟨e⟩ := nonempty_centralQuotient_mulEquiv hX.perfect f hf hk
  refine ⟨LocalAnalysis.GLTheoremA.I141F.isChevSimple_congr' e hX.chev, fun ⟨a⟩ h3 => hX.centre ⟨e.trans a⟩ ?_⟩
  exact h3.trans (card_center_dvd_of_surjective hX.perfect f hf hk)

structure LieCompExport (q : ℕ) {S : Type} [Group S] (β : MulAut S) : Prop where
  layer : PerfectInLayer β
  comps : ∀ K : Subgroup S, IsComponentOf K (fixSubgroup β) →
    ∃ (X : Type) (_ : Group X) (_ : Finite X), LieFactorData q X ∧
      ∃ f : X →* ↥K, Function.Surjective f ∧ f.ker ≤ Subgroup.center X
  a6 : (∃ K : Subgroup S, IsComponentOf K (fixSubgroup β) ∧
      Nonempty ((↥K ⧸ Subgroup.center ↥K) ≃* alternatingGroup (Fin 6))) → NoThreeCover S

@[expose] def NoThreeComponents {S : Type} [Group S] (β : MulAut S) : Prop :=
  ∀ J : Subgroup S, ¬ GLAPComponent 3 (Lemma510Ns.fixSub β) J

private theorem glaPPrimeCore_le_center {S : Type} [Group S] {K : Subgroup S}
    (hK : CFSG.Open.IsQuasisimple ↥K) (hbar : CFSG.Open.IsQuasisimple (barOf 3 K)) :
    GLAPPrimeCore 3 ↥K ≤ Subgroup.center ↥K := by
  rcases MovingAround.Claims139.quasisimple_normal hK (inferInstance : (GLAPPrimeCore 3 ↥K).Normal) with h | h
  · exfalso
    have hsub : Subsingleton (barOf 3 K) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      exact QuotientGroup.eq.2 (h ▸ Subgroup.mem_top _)
    have := hbar.2.toNontrivial
    obtain ⟨a, b, hab⟩ := exists_pair_ne (barOf 3 K ⧸ Subgroup.center (barOf 3 K))
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (congrArg _ (Subsingleton.elim a b))
  · exact h

theorem LieCompExport.lieCompData {q : ℕ} {S : Type} [Group S] [Finite S] {β : MulAut S}
    (h : LieCompExport q β) {J : Subgroup S} (hJ : GLAPComponent 3 (Lemma510Ns.fixSub β) J) :
    LieCompData q (barOf 3 J) ∧
      (Nonempty ((barOf 3 J ⧸ Subgroup.center (barOf 3 J)) ≃* alternatingGroup (Fin 6)) →
        NoThreeCover S) := by
  have hJ' : GLAPComponent 3 (fixSubgroup β) J := hJ
  have hperf : ⁅J, J⁆ = J := glaPComponent_perfect hJ'
  have hle : J ≤ GLALayer (fixSubgroup β) := h.layer J hJ'.1 hperf
  obtain ⟨hcomp, -⟩ := glaPComponent_isComponent_of_le_layer hJ' hle
  have hbar : CFSG.Open.IsQuasisimple (barOf 3 J) :=
    isQuasisimple_quotient_of_glaPComponent hJ'
  have hO : GLAPPrimeCore 3 ↥J ≤ Subgroup.center ↥J := glaPPrimeCore_le_center hcomp.2.2 hbar
  let π : ↥J →* barOf 3 J := QuotientGroup.mk' (GLAPPrimeCore 3 ↥J)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hπk : π.ker ≤ Subgroup.center ↥J := by
    rw [QuotientGroup.ker_mk']
    exact hO
  refine ⟨?_, fun ⟨a⟩ => ?_⟩
  · obtain ⟨X, _, _, hX, f, hf, hfk⟩ := h.comps J hcomp
    have hk : (π.comp f).ker ≤ Subgroup.center X := by
      intro x hx
      have h1 : f x ∈ Subgroup.center ↥J := hπk hx
      have h2 : x ∈ (Subgroup.center ↥J).comap f := h1
      rwa [StandardType.u3main_comap_center_of_surjective hX.perfect f hf hfk] at h2
    exact hX.lieCompData (π.comp f) (hπ.comp hf) hk
  · obtain ⟨e⟩ := nonempty_centralQuotient_mulEquiv hcomp.2.2.1 π hπ hπk
    exact h.a6 ⟨J, hcomp, ⟨e.trans a⟩⟩

theorem NoThreeCover.of_mulEquiv {S G : Type} [Group S] [Group G] (e : S ≃* G)
    (h : NoThreeCover G) : NoThreeCover S :=
  fun Y _ _ hY ⟨f⟩ => h Y hY ⟨f.trans e⟩

theorem LieCompExport.of_congr {q : ℕ} {S G : Type} [Group S] [Group G] (e : S ≃* G)
    {β : MulAut S} (h : LieCompExport q (MulAut.congr e β)) : LieCompExport q β := by
  have hfix : fixSubgroup (MulAut.congr e β) = (fixSubgroup β).map (e : S →* G) := by
    ext x
    rw [mem_fixSubgroup]
    refine Iff.trans ?_ (Subgroup.mem_map_equiv (f := e)).symm
    rw [mem_fixSubgroup]
    show e (β (e.symm x)) = x ↔ β (e.symm x) = e.symm x
    exact e.eq_symm_apply.symm
  have hmapc : ∀ {K : Subgroup S}, IsComponentOf K (fixSubgroup β) →
      IsComponentOf (K.map (e : S →* G)) (fixSubgroup (MulAut.congr e β)) := fun hK => by
    rw [hfix]
    exact CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map e hK
  refine ⟨LieSemisimple.perfectInLayer_of_congr e β h.layer, fun K hK => ?_, fun ⟨K, hK, ⟨a⟩⟩ => ?_⟩
  · obtain ⟨X, _, _, hX, f, hf, hfk⟩ := h.comps _ (hmapc hK)
    let g : ↥(K.map (e : S →* G)) ≃* ↥K :=
      (K.equivMapOfInjective (e : S →* G) e.injective).symm
    refine ⟨X, inferInstance, inferInstance, hX, (g : _ →* ↥K).comp f, g.surjective.comp hf, ?_⟩
    intro x hx
    apply hfk
    rw [MonoidHom.mem_ker] at hx ⊢
    apply g.injective
    rw [map_one]
    exact hx
  · let g : ↥K ≃* ↥(K.map (e : S →* G)) := K.equivMapOfInjective (e : S →* G) e.injective
    have hZ : (Subgroup.center ↥K).map (g : ↥K →* _) = Subgroup.center ↥(K.map (e : S →* G)) :=
      Subgroup.map_center_eq g
    let g' : (↥K ⧸ Subgroup.center ↥K) ≃*
        (↥(K.map (e : S →* G)) ⧸ Subgroup.center ↥(K.map (e : S →* G))) :=
      QuotientGroup.congr _ _ g hZ
    exact NoThreeCover.of_mulEquiv e (h.a6 ⟨_, hmapc hK, ⟨g'.symm.trans a⟩⟩)

theorem lieCompExport_one {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hna : ∃ a b : S, a * b ≠ b * a) (idx : TauCeti.ValidLieTypeIndex)
    (he : Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group))
    (hS6 : IsEmpty (S ≃* alternatingGroup (Fin 6))) :
    LieCompExport (lieIndexChar idx.1) (1 : MulAut S) := by
  obtain ⟨e⟩ := he
  have hfix : fixSubgroup (1 : MulAut S) = ⊤ := by
    ext x
    simp [mem_fixSubgroup]
  have hZ : Subgroup.center S = ⊥ := b3Lie_center_eq_bot hna
  have hq := b3Lie_isQuasisimple_of_simple hna
  let eZ : S ⧸ Subgroup.center S ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have hK : ∀ K : Subgroup S, IsComponentOf K (fixSubgroup (1 : MulAut S)) → K = ⊤ := by
    intro K hK
    rw [hfix] at hK
    rcases IsSubnormal.eq_bot_or_top hK.2.1 with h | h
    · exfalso
      subst h
      have := hK.2.2.2.toNontrivial
      obtain ⟨a, b, hab⟩ := exists_pair_ne (↥(⊥ : Subgroup S) ⧸ Subgroup.center ↥(⊥ : Subgroup S))
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact hab (congrArg _ (Subsingleton.elim a b))
    · exact h
  refine ⟨?_, fun K hKc => ?_, fun ⟨K, hKc, ⟨a⟩⟩ => ?_⟩
  · intro P _ hP
    rw [hfix]
    refine le_trans le_top (le_sSup ?_)
    exact ⟨le_rfl, IsSubnormal.refl _,
      LocalAnalysis.GLTheoremA.T263.DX.open_of_native
        (Quasithin.H13.S126T2.isQuasisimple_of_simple_nc
          ((Subgroup.topEquiv : ↥(⊤ : Subgroup S) ≃* S).isSimpleGroup_congr.2 inferInstance)
          (by
            obtain ⟨a, b, hab⟩ := hna
            exact ⟨⟨a, Subgroup.mem_top a⟩, ⟨b, Subgroup.mem_top b⟩,
              fun h => hab (congrArg Subtype.val h)⟩))⟩
  · obtain rfl := hK K hKc
    refine ⟨S, inferInstance, inferInstance, ⟨hq.1, ?_, ?_⟩,
      (Subgroup.topEquiv : ↥(⊤ : Subgroup S) ≃* S).symm.toMonoidHom,
      (Subgroup.topEquiv : ↥(⊤ : Subgroup S) ≃* S).symm.surjective, ?_⟩
    · refine Or.inl ⟨TauCeti.CFSGIndex.lie idx, ?_, ⟨eZ.trans e⟩⟩
      show idx.1.characteristic = lieIndexChar idx.1
      cases idx.1 <;> simp [lieIndexChar]
    · intro _
      rw [hZ, Subgroup.card_bot]
      norm_num
    · intro x hx
      rw [MonoidHom.mem_ker] at hx
      have : x = 1 := (Subgroup.topEquiv : ↥(⊤ : Subgroup S) ≃* S).symm.injective (by
        rw [map_one]
        exact hx)
      rw [this]
      exact one_mem _
  · exfalso
    obtain rfl := hK K hKc
    let g : ↥(⊤ : Subgroup S) ⧸ Subgroup.center ↥(⊤ : Subgroup S) ≃* S ⧸ Subgroup.center S :=
      QuotientGroup.congr _ _ (Subgroup.topEquiv : ↥(⊤ : Subgroup S) ≃* S)
        (Subgroup.map_center_eq _)
    exact hS6.false ((eZ.symm.trans g.symm).trans a)

theorem lieCompOn_of_exports {F : LieFamily}
    (h : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      ∀ idx : TauCeti.ValidLieTypeIndex, lieFamily idx.1 = F →
      Nonempty (S ≃* (TauCeti.CFSGIndex.lie idx).Group) → ∀ β : MulAut S, β ^ 3 = 1 →
        LieCompExport (lieIndexChar idx.1) β ∨ NoThreeComponents β) :
    LieCompOn F := by
  intro S _ _ hs hna idx hF he β hβ J hJ
  rcases h S hs hna idx hF he β hβ with hE | hN
  · exact hE.lieCompData hJ
  · exact (hN J hJ).elim

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
