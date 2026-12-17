module

public import CFSG.RankThree.PartOne.S12.PushingUp
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.CampbellBaumannTools
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.RankThree.PartOne.S12.PushingUp

public section

namespace CFSG.RankThree.PartOne

open scoped commutatorElement

namespace Sec15Final

open CFSG CFSG.Quasithin CFSG.QuasithinUnique.Setup.Campbell

section General

variable {G : Type*} [Group G]

theorem exists_isMaximalTwoLocal_ge [Finite G] {L : Subgroup G} (hL : IsPLocal 2 L) :
    ∃ M : Subgroup G, L ≤ M ∧ IsMaximalTwoLocal M := by
  obtain ⟨M, ⟨hM, hLM⟩, hmax⟩ := Set.exists_max_image
    {K : Subgroup G | IsPLocal 2 K ∧ L ≤ K} (fun K => Nat.card K) (Set.toFinite _)
    ⟨L, hL, le_rfl⟩
  refine ⟨M, hLM, hM, fun H hMH hH => ?_⟩
  exact hMH.ne (Subgroup.eq_of_le_of_card_ge hMH.le (hmax H ⟨hH, hLM.trans hMH.le⟩))

theorem normalizer_le_of_forall_maximal [Finite G] {N Z X : Subgroup G} (hZ1 : Z ≠ ⊥)
    (hZ2 : IsPGroup 2 Z) (hX : X ≤ Subgroup.normalizer (Z : Set G))
    (hMX : ∀ M ∈ maximalTwoLocalsContaining (X : Set G), M ≤ N) :
    Subgroup.normalizer (Z : Set G) ≤ N := by
  obtain ⟨M, hle, hmax⟩ := exists_isMaximalTwoLocal_ge (L := Subgroup.normalizer (Z : Set G))
    ⟨Z, hZ1, hZ2, rfl⟩
  exact hle.trans (hMX M ⟨hmax, fun x hx => hle (hX hx)⟩)

end General

section PushingUpS

variable {G : Type} [Group G] [Finite G]

private theorem elemCenterIn_pushingUpS (P : Subgroup G) :
    elemCenterIn 2 (pushingUpS P) = elemCenterIn 2 P := by
  have hle : pushingUpS P ≤ P := CGT.PushingUp.pushingUpS_le P
  have h1 := BlueprintB2.elemThompsonCenterTorsion_map_subtype (p := 2) (R := ↥P)
    (Y := (pushingUpS P).subgroupOf P) (elemThompson_le_pushingUpS P)
  have h2 := elemCenterIn_map_subtype (S := G) 2 (A := P) ((pushingUpS P).subgroupOf P)
  rw [Subgroup.map_subgroupOf_eq_of_le hle] at h2
  rw [← h2]
  exact congrArg (Subgroup.map P.subtype) h1

private theorem conj_mem_elemCenterIn {P : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (P : Set G)) {z : G} (hz : z ∈ elemCenterIn 2 P) :
    g * z * g⁻¹ ∈ elemCenterIn 2 P := by
  obtain ⟨e, he, rfl⟩ := hz
  let φ : MulAut P := Subgroup.normalizerMonoidHom P ⟨g, hg⟩
  have hφ : φ e ∈ elemThompsonCenterTorsion P 2 :=
    Subgroup.characteristic_iff_le_comap.mp
      (BlueprintB2.elemThompsonCenterTorsion_characteristic P 2) φ he
  exact ⟨φ e, hφ, rfl⟩

theorem conj_mem_pushingUpS {P : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (P : Set G))
    {h : G} (hh : h ∈ pushingUpS P) : g * h * g⁻¹ ∈ pushingUpS P := by
  obtain ⟨hhP, hhc⟩ := CGT.PushingUp.mem_pushingUpS_iff.mp hh
  refine CGT.PushingUp.mem_pushingUpS_iff.mpr ⟨(Subgroup.mem_normalizer_iff.mp hg h).mp hhP, fun z hz => ?_⟩
  have hz' : g⁻¹ * z * g⁻¹⁻¹ ∈ elemCenterIn 2 P := conj_mem_elemCenterIn (inv_mem hg) hz
  have hcomm := hhc _ hz'
  calc z * (g * h * g⁻¹) = g * ((g⁻¹ * z * g⁻¹⁻¹) * h) * g⁻¹ := by group
    _ = g * (h * (g⁻¹ * z * g⁻¹⁻¹)) * g⁻¹ := by rw [hcomm]
    _ = g * h * g⁻¹ * z := by group

theorem normalizer_le_normalizer_pushingUpS (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (pushingUpS P : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨conj_mem_pushingUpS hg, fun hh => ?_⟩
  have := conj_mem_pushingUpS (inv_mem hg) hh
  have e : g⁻¹ * (g * h * g⁻¹) * g⁻¹⁻¹ = h := by group
  rwa [e] at this

omit [Finite G] in
theorem omegaOneCenterIn_le (P : Subgroup G) : omegaOneCenterIn P ≤ P :=
  fun _ h => (CGT.PushingUp.mem_omegaOneCenterIn_iff.mp h).1

theorem omegaOneCenterIn_ne_bot {P : Subgroup G} (hP : IsPGroup 2 P) (hP1 : P ≠ ⊥) :
    omegaOneCenterIn P ≠ ⊥ := by
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hP1
  obtain ⟨x, hxc, hx2⟩ := exists_mem_center_orderOf_two hP
  have hxsq : x ^ 2 = 1 := by rw [← hx2]; exact pow_orderOf_eq_one x
  have hgmem : (x : G) ∈ omegaOneCenterIn P :=
    CGT.PushingUp.mem_omegaOneCenterIn_iff.mpr ⟨x.2, fun k hk =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hxc ⟨k, hk⟩), by
        simpa using congrArg Subtype.val hxsq⟩
  intro h
  rw [h, Subgroup.mem_bot] at hgmem
  have hx1 : x = 1 := Subtype.ext hgmem
  rw [hx1, orderOf_one] at hx2
  omega

omit [Finite G] in
theorem omegaOneCenterIn_le_pushingUpS (P : Subgroup G) : omegaOneCenterIn P ≤ pushingUpS P := by
  intro z hz
  obtain ⟨hzP, hzc, -⟩ := CGT.PushingUp.mem_omegaOneCenterIn_iff.mp hz
  refine CGT.PushingUp.mem_pushingUpS_iff.mpr ⟨hzP, fun w hw => ?_⟩
  have hwP : w ∈ P := by
    obtain ⟨e, -, rfl⟩ := hw
    exact e.2
  exact hzc w hwP

theorem pushingUpS_ne_bot {P : Subgroup G} (hP : IsPGroup 2 P) (hP1 : P ≠ ⊥) :
    pushingUpS P ≠ ⊥ := fun h =>
  omegaOneCenterIn_ne_bot hP hP1
    (le_bot_iff.mp ((omegaOneCenterIn_le_pushingUpS P).trans h.le))

end PushingUpS

end Sec15Final

open Sec15Final
open CFSG.Assembly.RankThreeEven (projSL projSU projSp)

theorem exists_sylow_eq_of_isSylowOf {G : Type} [Group G] [Finite G] {N T X : Subgroup G}
    (hT : IsSylowOf 2 T N) (hT1 : T ≠ ⊥) (hX : X ≤ Subgroup.normalizer (pushingUpS T : Set G))
    (hMX : ∀ M ∈ CFSG.maximalTwoLocalsContaining (X : Set G), M ≤ N) :
    ∃ T' : Sylow 2 G, (T' : Subgroup G) = T := by
  have hT2 : IsPGroup 2 T := hT.2.1
  obtain ⟨T', hTT'⟩ := hT2.exists_le_sylow
  refine ⟨T', le_antisymm ?_ hTT'⟩
  by_contra hle
  have hnil : Group.IsNilpotent ↥(T' : Subgroup G) := T'.isPGroup.isNilpotent
  have hproper : T.subgroupOf (T' : Subgroup G) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hle ?_
    intro x hx
    have : (⟨x, hx⟩ : ↥(T' : Subgroup G)) ∈ T.subgroupOf (T' : Subgroup G) := by
      rw [h]
      trivial
    exact this
  obtain ⟨x, hx_norm, hx_not⟩ := exists_mem_notMem_of_lt
    (Group.normalizerCondition_of_isNilpotent (G := ↥(T' : Subgroup G)) _ hproper)
  have hxN : (x : G) ∈ Subgroup.normalizer (T : Set G) := by
    have : x ∈ (Subgroup.normalizer (T : Set G)).subgroupOf (T' : Subgroup G) := by
      rw [Subgroup.subgroupOf_normalizer_eq hTT']
      exact hx_norm
    exact this
  have hP₁T' : T ⊔ Subgroup.zpowers (x : G) ≤ T' := sup_le hTT' (Subgroup.zpowers_le.mpr x.2)
  have hP₁2 : IsPGroup 2 (T ⊔ Subgroup.zpowers (x : G) : Subgroup G) :=
    T'.isPGroup.to_le hP₁T'
  have hP₁N : T ⊔ Subgroup.zpowers (x : G) ≤ Subgroup.normalizer (T : Set G) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hxN)
  have hSN := normalizer_le_of_forall_maximal (Z := pushingUpS T) (pushingUpS_ne_bot hT2 hT1)
    (hT2.to_le (CGT.PushingUp.pushingUpS_le T)) hX hMX
  have hxT := CGT.PushingUpLit.BHS.Glauberman.le_of_isSylowOf_of_le hT hP₁2 le_sup_left
    ((hP₁N.trans (normalizer_le_normalizer_pushingUpS T)).trans hSN)
  exact hx_not (hxT (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))

@[expose] def PushingUpCorollary : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    CFSG.Assembly.KProper CFSG.Assembly.InCatalog G → CFSG.Assembly.IsCharTwoType G →
    ∀ (T : Sylow 2 G) (N : Subgroup G), N ≠ ⊤ →
      (∀ T₁ : Subgroup G, T₁ ≠ ⊥ → T₁ ≤ pushingUpS (T : Subgroup G) →
        (T₁.subgroupOf (pushingUpS (T : Subgroup G))).Characteristic →
          Subgroup.normalizer (T₁ : Set G) ≤ N) →
      (∀ T₂ : Subgroup G, T₂ ≠ ⊥ → T₂ ≤ omegaOneCenterIn (T : Subgroup G) →
          Subgroup.centralizer (T₂ : Set G) ≤ N) →
      (∃ n : ℕ, 1 ≤ n ∧ (Nonempty (G ≃* projSL 2 (GaloisField 2 n)) ∨
        Nonempty (G ≃* projSU 3 2 n) ∨ Nonempty (G ≃* projSL 3 (GaloisField 2 n)) ∨
        Nonempty (G ≃* projSp 2 (GaloisField 2 n)))) ∨
      (∃ (m : ℕ) (hm : (TauCeti.LieTypeIndex.suzuki m).Valid),
        Nonempty (G ≃* (TauCeti.CFSGIndex.lie ⟨.suzuki m, hm⟩).Group)) ∨
      ∀ P : Subgroup G, IsPGroup 2 P →
        ∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = P

theorem pushing_up_contradiction (hPU : PushingUpCorollary) (hlist : KFCGTList)
    (hsect : ∀ (G : Type) [Group G] [Finite G], CFSG.Assembly.IsCharTwoType G →
      (∀ P : Subgroup G, IsPGroup 2 P →
        ∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = P) →
      CFSG.Assembly.evenRank G ≤ 2)
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hK : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G)
    (hchar : CFSG.Assembly.IsCharTwoType G)
    (he : CFSG.Assembly.evenRank G = 3) {N T X Y : Subgroup G} (hN : N ≠ ⊤)
    (hT : IsSylowOf 2 T N) (hT1 : T ≠ ⊥)
    (hX : X ≤ Subgroup.normalizer (pushingUpS T : Set G))
    (hY : Y ≤ Subgroup.centralizer (omegaOneCenterIn T : Set G))
    (hMX : ∀ M ∈ CFSG.maximalTwoLocalsContaining (X : Set G), M ≤ N)
    (hMY : ∀ M ∈ CFSG.maximalTwoLocalsContaining (Y : Set G), M ≤ N) : False := by
  obtain ⟨T', rfl⟩ := exists_sylow_eq_of_isSylowOf hT hT1 hX hMX
  have hP2 : IsPGroup 2 (T' : Subgroup G) := T'.isPGroup
  have hT₁ : ∀ T₁ : Subgroup G, T₁ ≠ ⊥ → T₁ ≤ pushingUpS (T' : Subgroup G) →
      (T₁.subgroupOf (pushingUpS (T' : Subgroup G))).Characteristic →
        Subgroup.normalizer (T₁ : Set G) ≤ N := by
    intro T₁ hT₁1 hT₁S hT₁char
    have hT₁2 : IsPGroup 2 T₁ := (hP2.to_le (CGT.PushingUp.pushingUpS_le _)).to_le hT₁S
    have hXT₁ : X ≤ Subgroup.normalizer (T₁ : Set G) :=
      hX.trans (normalizer_le_normalizer_of_characteristic_subgroupOf hT₁S hT₁char)
    exact normalizer_le_of_forall_maximal hT₁1 hT₁2 hXT₁ hMX
  have hT₂ : ∀ T₂ : Subgroup G, T₂ ≠ ⊥ → T₂ ≤ omegaOneCenterIn (T' : Subgroup G) →
      Subgroup.centralizer (T₂ : Set G) ≤ N := by
    intro T₂ hT₂1 hT₂le
    have hT₂2 : IsPGroup 2 T₂ := hP2.to_le (hT₂le.trans (omegaOneCenterIn_le _))
    have hYT₂ : Y ≤ Subgroup.normalizer (T₂ : Set G) :=
      hY.trans ((Subgroup.centralizer_le (fun x hx => hT₂le hx)).trans
        (Subgroup.centralizer_le_normalizer _))
    exact (Subgroup.centralizer_le_normalizer _).trans
      (normalizer_le_of_forall_maximal hT₂1 hT₂2 hYT₂ hMY)
  rcases hPU G hK hchar T' N hN hT₁ hT₂ with h | h | h
  · exact absurd (hlist G hchar (Or.inl h)) (by omega)
  · exact absurd (hlist G hchar (Or.inr h)) (by omega)
  · exact absurd (hsect G hchar h) (by omega)

@[expose] def PushingUpCorollaryΩ : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
    CFSG.Assembly.KProper CFSG.Assembly.InCatalog G → CFSG.Assembly.IsCharTwoType G →
    ∀ (T : Sylow 2 G) (N : Subgroup G), N ≠ ⊤ →
      (∀ T₁ : Subgroup G, T₁ ≠ ⊥ → T₁ ≤ pushingUpS (T : Subgroup G) →
        (T₁.subgroupOf (pushingUpS (T : Subgroup G))).Characteristic →
          Subgroup.normalizer (T₁ : Set G) ≤ N) →
      Subgroup.centralizer (omegaOneCenterIn (T : Subgroup G) : Set G) ≤ N →
      (∃ n : ℕ, 1 ≤ n ∧ (Nonempty (G ≃* projSL 2 (GaloisField 2 n)) ∨
        Nonempty (G ≃* projSU 3 2 n) ∨ Nonempty (G ≃* projSL 3 (GaloisField 2 n)) ∨
        Nonempty (G ≃* projSp 2 (GaloisField 2 n)))) ∨
      (∃ (m : ℕ) (hm : (TauCeti.LieTypeIndex.suzuki m).Valid),
        Nonempty (G ≃* (TauCeti.CFSGIndex.lie ⟨.suzuki m, hm⟩).Group)) ∨
      ∀ P : Subgroup G, IsPGroup 2 P →
        ∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = P

theorem pushingUpCorollary_of_omega (h : PushingUpCorollaryΩ) : PushingUpCorollary := by
  intro G _ _ _ hK hchar T N hN hT₁ hT₂
  by_cases hT : (T : Subgroup G) = ⊥
  · have hT' : Nat.card (T : Subgroup G) = 1 := by
      rw [hT]
      exact Subgroup.card_bot
    refine Or.inr (Or.inr fun P hP => ⟨∅, by simp, ?_⟩)
    obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
    have h1 : Nat.card (Q : Subgroup G) = Nat.card (T : Subgroup G) := by
      rw [Sylow.card_eq_multiplicity Q, Sylow.card_eq_multiplicity T]
    have hQbot : (Q : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp (h1.trans hT')
    have hPbot : P = ⊥ := le_bot_iff.mp (hQ.trans hQbot.le)
    simp [hPbot]
  · exact h G hK hchar T N hN hT₁
      (hT₂ _ (omegaOneCenterIn_ne_bot T.isPGroup hT) le_rfl)

theorem pushing_up_contradiction_omega (hPU : PushingUpCorollaryΩ) (hlist : KFCGTList)
    (hsect : ∀ (G : Type) [Group G] [Finite G], CFSG.Assembly.IsCharTwoType G →
      (∀ P : Subgroup G, IsPGroup 2 P →
        ∃ s : Finset G, s.card ≤ 4 ∧ Subgroup.closure (s : Set G) = P) →
      CFSG.Assembly.evenRank G ≤ 2)
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hK : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G)
    (hchar : CFSG.Assembly.IsCharTwoType G)
    (he : CFSG.Assembly.evenRank G = 3) {N T X : Subgroup G} (hN : N ≠ ⊤)
    (hT : IsSylowOf 2 T N) (hT1 : T ≠ ⊥)
    (hX : X ≤ Subgroup.normalizer (pushingUpS T : Set G))
    (hΩ : Subgroup.centralizer (omegaOneCenterIn T : Set G) ≤ N)
    (hMX : ∀ M ∈ CFSG.maximalTwoLocalsContaining (X : Set G), M ≤ N) : False := by
  obtain ⟨T', rfl⟩ := exists_sylow_eq_of_isSylowOf hT hT1 hX hMX
  have hP2 : IsPGroup 2 (T' : Subgroup G) := T'.isPGroup
  have hT₁ : ∀ T₁ : Subgroup G, T₁ ≠ ⊥ → T₁ ≤ pushingUpS (T' : Subgroup G) →
      (T₁.subgroupOf (pushingUpS (T' : Subgroup G))).Characteristic →
        Subgroup.normalizer (T₁ : Set G) ≤ N := by
    intro T₁ hT₁1 hT₁S hT₁char
    have hT₁2 : IsPGroup 2 T₁ := (hP2.to_le (CGT.PushingUp.pushingUpS_le _)).to_le hT₁S
    have hXT₁ : X ≤ Subgroup.normalizer (T₁ : Set G) :=
      hX.trans (normalizer_le_normalizer_of_characteristic_subgroupOf hT₁S hT₁char)
    exact normalizer_le_of_forall_maximal hT₁1 hT₁2 hXT₁ hMX
  rcases hPU G hK hchar T' N hN hT₁ hΩ with h | h | h
  · exact absurd (hlist G hchar (Or.inl h)) (by omega)
  · exact absurd (hlist G hchar (Or.inr h)) (by omega)
  · exact absurd (hsect G hchar h) (by omega)

end CFSG.RankThree.PartOne

end

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem omegaOneCenterIn_characteristic (T : Subgroup G) :
    ((CFSG.RankThree.PartOne.omegaOneCenterIn T).subgroupOf T).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  obtain ⟨-, hc, hsq⟩ := CGT.PushingUp.mem_omegaOneCenterIn_iff.mp
    (Subgroup.mem_subgroupOf.mp hx)
  refine Subgroup.mem_subgroupOf.mpr (CGT.PushingUp.mem_omegaOneCenterIn_iff.mpr
    ⟨(φ x).2, fun k hk => ?_, ?_⟩)
  · have h := hc (φ.symm ⟨k, hk⟩ : T) (φ.symm ⟨k, hk⟩).2
    have h' : (⟨k, hk⟩ : T) * φ x = φ x * ⟨k, hk⟩ := by
      have := congrArg φ (Subtype.ext h : (φ.symm ⟨k, hk⟩ : T) * x = x * φ.symm ⟨k, hk⟩)
      simpa using this
    exact congrArg Subtype.val h'
  · have hx2 : x ^ 2 = 1 := Subtype.ext (by simpa using hsq)
    have h2 : (φ x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
    simpa using congrArg Subtype.val h2

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
