module

public import CFSG.Quasithin.MS93.S32Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Open.LocalVocabulary_7

public section

namespace CFSG.Quasithin.MS93

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Pointwise

variable {G : Type} [Group G] {M T L : Subgroup G}

section CentIn

@[expose] def S5B.centIn (L W Z : Subgroup G) (hZn : L ≤ Subgroup.normalizer (Z : Set G)) :
    Subgroup G where
  carrier := {l | l ∈ L ∧ ∀ w ∈ W, l * w * l⁻¹ * w⁻¹ ∈ Z}
  one_mem' := ⟨L.one_mem, fun w _ => by simp [Z.one_mem]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨L.mul_mem ha hb, fun w hw => ?_⟩
    have e : a * b * w * (a * b)⁻¹ * w⁻¹ =
        a * (b * w * b⁻¹ * w⁻¹) * a⁻¹ * (a * w * a⁻¹ * w⁻¹) := by group
    rw [e]
    exact Z.mul_mem ((Subgroup.mem_normalizer_iff.mp (hZn ha) _).mp (hb' w hw)) (ha' w hw)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨L.inv_mem ha, fun w hw => ?_⟩
    have e : a⁻¹ * w * a⁻¹⁻¹ * w⁻¹ = a⁻¹ * (a * w * a⁻¹ * w⁻¹)⁻¹ * a := by group
    rw [e]
    have := (Subgroup.mem_normalizer_iff.mp (hZn (L.inv_mem ha)) _).mp (Z.inv_mem (ha' w hw))
    simpa using this

theorem S5B.le_normalizer_centIn {W Z : Subgroup G} (hWn : L ≤ Subgroup.normalizer (W : Set G))
    (hZn : L ≤ Subgroup.normalizer (Z : Set G)) :
    L ≤ Subgroup.normalizer (S5B.centIn L W Z hZn : Set G) := by
  have key : ∀ g ∈ L, ∀ x ∈ S5B.centIn L W Z hZn, g * x * g⁻¹ ∈ S5B.centIn L W Z hZn := by
    rintro g hg x ⟨hx, hx'⟩
    refine ⟨L.mul_mem (L.mul_mem hg hx) (L.inv_mem hg), fun w hw => ?_⟩
    have hw' : g⁻¹ * w * g ∈ W := by
      have := (Subgroup.mem_normalizer_iff.mp (hWn (L.inv_mem hg)) w).mp hw
      simpa using this
    have e : g * x * g⁻¹ * w * (g * x * g⁻¹)⁻¹ * w⁻¹ =
        g * (x * (g⁻¹ * w * g) * x⁻¹ * (g⁻¹ * w * g)⁻¹) * g⁻¹ := by group
    rw [e]
    exact (Subgroup.mem_normalizer_iff.mp (hZn hg) _).mp (hx' _ hw')
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (L.inv_mem hg) _ hx
  simpa [mul_assoc] using this

end CentIn

section NormalL

variable [Finite G]

theorem S5B.commutator_le_pCoreOf_of_normal (h : PUHyp M T L) {K : Subgroup G} (hKL : K ≤ L)
    (hKn : L ≤ Subgroup.normalizer (K : Set G)) (hLK : ¬ L ≤ K) : ⁅K, L⁆ ≤ pCoreOf 2 L := by
  have hNn : L ≤ Subgroup.normalizer (K : Set G) := hKn
  set D : Subgroup ↥L := K.subgroupOf L with hD
  have hDn : D.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [hD, Subgroup.mem_subgroupOf] at hn ⊢
    have := (Subgroup.mem_normalizer_iff.mp (hNn g.2) n).mp hn
    simpa using this
  set π := QuotientGroup.mk' (CFSG.pCore 2 ↥L) with hπ
  have hHn : (D.map π).Normal := hDn.map π (QuotientGroup.mk'_surjective _)
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy h.quasisimple (D.map π)
    with hc | htop
  · rw [Subgroup.commutator_le]
    intro x hx l hl
    have hxD : (⟨x, hKL hx⟩ : ↥L) ∈ D := by
      rw [hD, Subgroup.mem_subgroupOf]
      exact hx
    have hcen := hc (Subgroup.mem_map_of_mem π hxD)
    have hk : π ⁅(⟨x, hKL hx⟩ : ↥L), (⟨l, hl⟩ : ↥L)⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hcen _).symm
    rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hk
    exact H13.Ch4.CentK.mem_pCoreOf_of_mem_pCore_lemma27 hk
  · exfalso
    apply hLK
    have hperf : Group.IsPerfect ↥L := Subgroup.isPerfect_iff.mpr h.perfect
    have htopD : D = ⊤ := by
      refine eq_top_of_perfect_of_two D fun l => ?_
      have hl : π l ∈ D.map π := by rw [htop]; exact Subgroup.mem_top _
      obtain ⟨d, hd, hdl⟩ := hl
      refine ⟨d, hd, ?_⟩
      have hmem : d⁻¹ * l ∈ CFSG.pCore 2 ↥L := by
        rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hdl
        exact hdl
      obtain ⟨e, he⟩ := isPGroup_pCore_two L ⟨d⁻¹ * l, hmem⟩
      exact ⟨e, congrArg Subtype.val he⟩
    intro x hx
    have : (⟨x, hx⟩ : ↥L) ∈ D := by rw [htopD]; exact Subgroup.mem_top _
    rw [hD, Subgroup.mem_subgroupOf] at this
    exact this

theorem S5B.not_L_le_pCoreOf (h : PUHyp M T L) : ¬ L ≤ pCoreOf 2 M := by
  intro hL
  have hperf : Group.IsPerfect ↥L := Subgroup.isPerfect_iff.mpr h.perfect
  have hp : IsPGroup 2 ↥L :=
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 M).to_le hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial ↥L := (Subgroup.nontrivial_iff_ne_bot L).2 h.L_ne_bot
  exact Group.IsPerfect.not_isNilpotent ↥L hp.isNilpotent

theorem S5B.commutator_le_of_two_elt (h : PUHyp M T L) {W Z : Subgroup G}
    (hWn : L ≤ Subgroup.normalizer (W : Set G)) (hZn : L ≤ Subgroup.normalizer (Z : Set G))
    {y : G} (hyM : y ∈ M) (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1) (hyO : y ∉ pCoreOf 2 M)
    (hyZ : y ∈ Subgroup.normalizer (Z : Set G)) (hyW : ∀ w ∈ W, y * w * y⁻¹ * w⁻¹ ∈ Z) :
    ⁅W, L⁆ ≤ Z := by
  set K := S5B.centIn L W Z hZn
  by_cases hLK : L ≤ K
  · rw [Subgroup.commutator_le]
    intro w hw l hl
    have := Z.inv_mem ((hLK hl).2 w hw)
    have e : ⁅w, l⁆ = (l * w * l⁻¹ * w⁻¹)⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact this
  exfalso
  have hKK : ⁅K, L⁆ ≤ pCoreOf 2 L :=
    S5B.commutator_le_pCoreOf_of_normal h (fun _ hx => hx.1) (S5B.le_normalizer_centIn hWn hZn) hLK
  have hQn : M ≤ Subgroup.normalizer (pCoreOf 2 M : Set G) := AGLEmbeddingD2.le_normalizer_twoCore M
  have hKR : ∀ k ∈ K, k ∈ relCent M L (pCoreOf 2 M) hQn h.le_normalizer := by
    intro k hk
    refine ⟨h.L_le hk.1, fun l hl => ?_⟩
    exact pCoreOf_le_pCoreOf_of_le_normalizer h.L_le h.le_normalizer
      (hKK (Subgroup.commutator_mem_commutator hk hl))
  apply hyO
  refine h.mem_pCoreOf_of_rel le_normalizer_relCent
    (not_le_relCent h.perfect (S5B.not_L_le_pCoreOf h)) hyM hy2
    fun l hl => hKR _ ⟨?_, fun w hw => ?_⟩
  ·
    have hlM := h.L_le hl
    have hyl : y * l * y⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.mp (h.le_normalizer hyM) l).mp hl
    rw [commutatorElement_def]
    exact L.mul_mem hyl (L.inv_mem hl)
  ·
    have hw₁ : l⁻¹ * w * l ∈ W := by
      have := (Subgroup.mem_normalizer_iff.mp (hWn (L.inv_mem hl)) w).mp hw
      simpa using this
    set w₁ := l⁻¹ * w * l
    have hz₁ : y⁻¹ * w₁ * y * w₁⁻¹ ∈ Z := by
      have e : y⁻¹ * w₁ * y * w₁⁻¹ = y⁻¹ * (y * w₁ * y⁻¹ * w₁⁻¹)⁻¹ * y := by group
      rw [e]
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hyZ) _).mp
        (Z.inv_mem (hyW w₁ hw₁))
      simpa using this
    set z₁ := y⁻¹ * w₁ * y * w₁⁻¹
    have hz₂ : l * z₁ * l⁻¹ ∈ Z := (Subgroup.mem_normalizer_iff.mp (hZn hl) _).mp hz₁
    have e : ⁅y, l⁆ * w * ⁅y, l⁆⁻¹ * w⁻¹ = (y * (l * z₁ * l⁻¹) * y⁻¹) * (y * w * y⁻¹ * w⁻¹) := by
      simp only [commutatorElement_def, z₁, w₁]
      group
    rw [e]
    exact Z.mul_mem ((Subgroup.mem_normalizer_iff.mp hyZ _).mp hz₂) (hyW w hw)

end NormalL

namespace S5B

section PreM

variable (hTM : T ≤ M)

@[expose] def preM (W : Subgroup (puAmalgam hTM).Universal) : Subgroup G :=
  (W.comap (puAmalgam hTM).ofA).map M.subtype

theorem preM_le (W : Subgroup (puAmalgam hTM).Universal) : preM hTM W ≤ M :=
  Subgroup.map_subtype_le _

theorem mem_preM {W : Subgroup (puAmalgam hTM).Universal} (m : ↥M) :
    (m : G) ∈ preM hTM W ↔ (puAmalgam hTM).ofA m ∈ W := by
  constructor
  · rintro ⟨m', hm', he⟩
    rw [Subtype.ext he] at hm'
    exact hm'
  · intro hm
    exact ⟨m, hm, rfl⟩

theorem imM_preM {W : Subgroup (puAmalgam hTM).Universal}
    (hW : W ≤ stab (puAmalgam hTM) (baseA _)) : imM hTM (preM hTM W) = W := by
  rw [puAmalgam.stab_baseA, imM, Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map] at hW
  rw [imM, preM, map_subtype_subgroupOf_eq, Subgroup.map_comap_eq, inf_eq_right.2 hW]

theorem le_normalizer_preM {K : Subgroup G} (hKM : K ≤ M) {W : Subgroup (puAmalgam hTM).Universal}
    (hKW : imM hTM K ≤ Subgroup.normalizer (W : Set (puAmalgam hTM).Universal)) :
    K ≤ Subgroup.normalizer (preM hTM W : Set G) := by
  have key : ∀ k ∈ K, ∀ x ∈ preM hTM W, k * x * k⁻¹ ∈ preM hTM W := by
    rintro k hk _ ⟨m, hm, rfl⟩
    have hkW := hKW ⟨⟨k, hKM hk⟩, Subgroup.mem_subgroupOf.2 hk, rfl⟩
    have := (Subgroup.mem_normalizer_iff.1 hkW _).1 hm
    refine (mem_preM hTM (⟨k, hKM hk⟩ * m * (⟨k, hKM hk⟩)⁻¹)).2 ?_
    simpa [map_mul, map_inv] using this
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key k hk x, fun hx => ?_⟩
  have := key k⁻¹ (K.inv_mem hk) _ hx
  simpa [mul_assoc] using this

theorem commutator_imM_le_iff {A B C : Subgroup G} (hA : A ≤ M) (hB : B ≤ M) :
    ⁅imM hTM A, imM hTM B⁆ ≤ imM hTM C ↔ ⁅A, B⁆ ≤ C := by
  rw [← imM_commutator hTM hA hB, imM_le_imM_iff hTM (commutator_le_M hA hB)]

end PreM

section L2

variable [Finite G]

theorem finite_imM (hTM : T ≤ M) (K : Subgroup G) : Finite ↥(imM hTM K) :=
  Finite.of_surjective (fun x : ↥(K.subgroupOf M) =>
    (⟨_, Subgroup.mem_map_of_mem (puAmalgam hTM).ofA x.2⟩ : ↥(imM hTM K)))
    (by rintro ⟨_, ⟨m, hm, rfl⟩⟩; exact ⟨⟨m, hm⟩, rfl⟩)

theorem card_qv_eq (h : PUHyp M T L) {δ : Vtx (puAmalgam h.le)} (hδ : IsMVtx _ δ) :
    Nat.card (Qv (puAmalgam h.le) δ) = Nat.card (Qv (puAmalgam h.le) (baseA _)) := by
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isMVtx _ (PU.isMVtx_baseA _) hδ
  rw [qv_smul, Subgroup.card_map_of_injective (MulAut.conj g).injective]

end L2

end S5B

end CFSG.Quasithin.MS93

end

namespace CFSG.Quasithin.MS93.S59
open CFSG.Quasithin
open CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G}

public theorem commutator_le_of_elt_baseA (h : PUHyp M T L) {P Z₀ : Subgroup (puAmalgam h.le).Universal}
    (hPst : P ≤ stab _ (baseA (puAmalgam h.le))) (hZst : Z₀ ≤ stab _ (baseA (puAmalgam h.le)))
    (hPn : puTrans h.le L (baseA _) ≤ Subgroup.normalizer (P : Set (puAmalgam h.le).Universal))
    (hZn : puTrans h.le L (baseA _) ≤ Subgroup.normalizer (Z₀ : Set (puAmalgam h.le).Universal))
    {y : (puAmalgam h.le).Universal} (hy : y ∈ stab _ (baseA (puAmalgam h.le)))
    (hy2 : ∃ e : ℕ, y ^ 2 ^ e = 1) (hyQ : y ∉ Qv _ (baseA (puAmalgam h.le)))
    (hyZ : y ∈ Subgroup.normalizer (Z₀ : Set (puAmalgam h.le).Universal))
    (hyP : ∀ w ∈ P, y * w * y⁻¹ * w⁻¹ ∈ Z₀) :
    ⁅P, puTrans h.le L (baseA _)⁆ ≤ Z₀ := by
  have hLα : puTrans h.le L (baseA _) = imM h.le L := S5.puTrans_L_baseA h
  have hQα : Qv _ (baseA (puAmalgam h.le)) = imM h.le (pCoreOf 2 M) :=
    puAmalgam.qv_baseA_eq_pCoreOf h.le h.isPGroup h.pCore_le
  have hstM : stab _ (baseA (puAmalgam h.le)) = (puAmalgam h.le).ofA.range := by
    rw [puAmalgam.stab_baseA, imM, Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map]
  have hPP := S5B.imM_preM h.le hPst
  have hZZ := S5B.imM_preM h.le hZst
  have hPn₀ : L ≤ Subgroup.normalizer (S5B.preM h.le P : Set G) :=
    S5B.le_normalizer_preM h.le h.L_le (hLα ▸ hPn)
  have hZn₀ : L ≤ Subgroup.normalizer (S5B.preM h.le Z₀ : Set G) :=
    S5B.le_normalizer_preM h.le h.L_le (hLα ▸ hZn)
  have hyst := hy
  rw [hstM] at hy
  obtain ⟨y₀, rfl⟩ := hy
  have hyZ₀ : (y₀ : G) ∈ Subgroup.normalizer (S5B.preM h.le Z₀ : Set G) := by
    have hle : imM h.le (Subgroup.zpowers (y₀ : G)) ≤
        Subgroup.normalizer (Z₀ : Set (puAmalgam h.le).Universal) := by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_subgroupOf.1 hm)
      have : m = y₀ ^ n := Subtype.ext (by simpa using hn.symm)
      rw [this, map_zpow]
      exact zpow_mem hyZ n
    have hzM : Subgroup.zpowers (y₀ : G) ≤ M := (Subgroup.zpowers_le).2 y₀.2
    exact S5B.le_normalizer_preM h.le hzM hle (Subgroup.mem_zpowers _)
  have hcore := S5B.commutator_le_of_two_elt h (W := S5B.preM h.le P)
    (Z := S5B.preM h.le Z₀) hPn₀ hZn₀ y₀.2 ?_ ?_ hyZ₀ ?_
  · have := (S5B.commutator_imM_le_iff h.le (S5B.preM_le h.le _) h.L_le).2 hcore
    rwa [hPP, ← hLα, hZZ] at this
  · obtain ⟨e, he⟩ := hy2
    refine ⟨e, ?_⟩
    have he' : (puAmalgam h.le).ofA (y₀ ^ 2 ^ e) = (puAmalgam h.le).ofA 1 := by
      rw [map_pow, map_one, he]
    have := (puAmalgam h.le).ofA_injective he'
    simpa using congrArg Subtype.val this
  · intro hO
    apply hyQ
    rw [hQα]
    exact ⟨y₀, Subgroup.mem_subgroupOf.2 hO, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    have h2 : (puAmalgam h.le).ofA (y₀ * m * y₀⁻¹ * m⁻¹) ∈ Z₀ := by
      simpa [map_mul, map_inv] using hyP _ hm
    have hgoal := (S5B.mem_preM h.le (y₀ * m * y₀⁻¹ * m⁻¹)).2 h2
    simpa using hgoal

end CFSG.Quasithin.MS93.S59
