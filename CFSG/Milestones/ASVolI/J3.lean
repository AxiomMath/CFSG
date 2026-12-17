module

public import Mathlib
public import CFSG.Foundations.Basic
public import CFSG.Open.Defs
public import CFSG.Open.LocalVocabulary
public import CFSG.Blueprint.NativeSporadic
public import CFSG.Milestones.ASVolI.J1
public import CFSG.Milestones.ASVolI.J2
public import CFSG.Quasithin.Background.ASVolIRu.Bridge
public import CFSG.Quasithin.Background.ASVolIRu.StUnique
public import CFSG.Quasithin.Recognition.RuTypeJ31c
public import CFSG.Quasithin.Recognition.RuTypeJ36f
public import CFSG.Quasithin.Recognition.RuTypeJ31b
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.FieldTheory.Finite.Basic.BurnsideJ27J28StabLeComm
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card_2
import CFSG.Shared.Milestones.ASVolI.J2
import CFSG.Shared.Quasithin.Recognition.RuTypeDefs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.ASVolI.ChIJK

open CFSG.Open

@[expose] def IsPOnePlusTwoGroup (p : ℕ) (X : Type) [Group X] : Prop :=
  Nat.card X = p ^ 3 ∧ Monoid.exponent X = p ∧ ∃ a b : X, a * b ≠ b * a

end CFSG.ASVolI.ChIJK

namespace CFSG.ASVolI

open CFSG.Open CFSG.ASVolI.ChIJK

@[expose] def J_3_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    Nat.card G = 2 ^ 14 * 3 ^ 3 * 5 ^ 3 * 7 * 13 * 29

section BurnsideJ5

private theorem burnsideJ5_isConj_conj_iff {G : Type} [Group G] (z u l : G) :
    IsConj z (l⁻¹ * u * l) ↔ IsConj z u :=
  ⟨fun h => h.trans (isConj_iff.mpr ⟨l, by group⟩),
    fun h => h.trans (isConj_iff.mpr ⟨l⁻¹, by group⟩)⟩

private theorem burnsideJ5_conj_sq_eq_one_iff {G : Type} [Group G] (l u : G) :
    (l⁻¹ * u * l) ^ 2 = 1 ↔ u ^ 2 = 1 := by
  have h : (l⁻¹ * u * l) ^ 2 = l⁻¹ * u ^ 2 * l := by
    rw [pow_two, pow_two]
    group
  rw [h]
  constructor
  · intro h1
    calc u ^ 2 = l * (l⁻¹ * u ^ 2 * l) * l⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · intro h1
    rw [h1]
    group

private theorem burnsideJ5_conj_eq_one_iff {G : Type} [Group G] (l u : G) :
    l⁻¹ * u * l = 1 ↔ u = 1 := by
  constructor
  · intro h1
    calc u = l * (l⁻¹ * u * l) * l⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · intro h1
    rw [h1]
    group

private theorem burnsideJ5_pResidualOf_two_eq {G : Type} [Group G] [Finite G] (X : Subgroup G) :
    CFSG.GorensteinWalter.pResidualOf X 2 = CFSG.Quasithin.oTwoUpper X := by
  apply le_antisymm
  · have hN : ((CFSG.Quasithin.oTwoUpper X).subgroupOf X).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer (CFSG.Quasithin.le_normalizer_oTwoUpper X)
    have hQ : IsPGroup 2 (X ⧸ (CFSG.Quasithin.oTwoUpper X).subgroupOf X) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := CFSG.Quasithin.exists_pow_mem_oTwoUpper X x.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hk
    exact CFSG.GorensteinWalter.pResidualOf_le_of_quotient_isPGroup X _ 2 Nat.prime_two
      (CFSG.Quasithin.oTwoUpper_le X) hN hQ
  · refine (Subgroup.closure_le _).mpr fun x hx => ?_
    exact CFSG.GorensteinWalter.mem_pResidualOf_of_order_coprime X 2 Nat.prime_two hx.1
      (Nat.coprime_two_left.mpr hx.2)

private theorem burnsideJ5_centralizer_map_conj {G : Type} [Group G] (l s : G) :
    (Subgroup.centralizer ({s} : Set G)).map (MulAut.conj l⁻¹).toMonoidHom =
      Subgroup.centralizer ({l⁻¹ * s * l} : Set G) := by
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, Subgroup.mem_centralizer_singleton_iff, inv_inv]
  have h := mul_comm_conj_iff l (l * x * l⁻¹) s
  have e : l⁻¹ * (l * x * l⁻¹) * l = x := by group
  rw [e] at h
  exact h.symm

private theorem burnsideJ5_mem_Ls_iff {G : Type} [Group G] [Finite G] (l s u : G) :
    u ∈ CFSG.Quasithin.RuType.Ls s ↔ l⁻¹ * u * l ∈ CFSG.Quasithin.RuType.Ls (l⁻¹ * s * l) := by
  show u ∈ CFSG.GorensteinWalter.pResidualOf (Subgroup.centralizer ({s} : Set G)) 2 ↔
    l⁻¹ * u * l ∈ CFSG.GorensteinWalter.pResidualOf (Subgroup.centralizer ({l⁻¹ * s * l} : Set G)) 2
  rw [← burnsideJ5_centralizer_map_conj l s, burnsideJ5_pResidualOf_two_eq,
    burnsideJ5_pResidualOf_two_eq, CFSG.Quasithin.oTwoUpper_map]
  have h := (Subgroup.mem_map_iff_mem (f := (MulAut.conj l⁻¹).toMonoidHom)
    (MulAut.conj l⁻¹).injective (K := CFSG.Quasithin.oTwoUpper (Subgroup.centralizer ({s} : Set G)))
    (x := u)).symm
  simp

private theorem burnsideJ5_exists_conj_of_card_seven {G : Type} [Group G] [Finite G] {L A B :
    Subgroup G}
    (hL : Nat.card L = 2 ^ 11 * 168) (hA : A ≤ L) (hB : B ≤ L)
    (hAc : Nat.card A = 7) (hBc : Nat.card B = 7) :
    ∃ l ∈ L, ∀ x : G, x ∈ A ↔ l⁻¹ * x * l ∈ B := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hsyl : ∀ C : Subgroup G, C ≤ L → Nat.card C = 7 →
      ∃ P : Sylow 7 L, (P : Subgroup L) = C.subgroupOf L := by
    intro C hC hCc
    have hcard : Nat.card (C.subgroupOf L) = 7 := by
      rw [GH74.GLS.TwoThin.card_subgroupOf_eq hC, hCc]
    have hp : IsPGroup 7 (C.subgroupOf L) := IsPGroup.of_card (n := 1) (by rw [hcard]; norm_num)
    refine ⟨IsPGroup.toSylow hp ?_, rfl⟩
    have h := Subgroup.index_mul_card (C.subgroupOf L)
    rw [hcard, hL] at h
    omega
  obtain ⟨PA, hPA⟩ := hsyl A hA hAc
  obtain ⟨PB, hPB⟩ := hsyl B hB hBc
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq L PB PA
  have key : ∀ x' : L, (x' : G) ∈ A ↔ (g : G)⁻¹ * (x' : G) * (g : G) ∈ B := by
    intro x'
    have h1 : (x' : G) ∈ A ↔ x' ∈ (PA : Subgroup L) := by
      rw [hPA]
      exact Iff.rfl
    have h2 : x' ∈ (PA : Subgroup L) ↔ g⁻¹ * x' * g ∈ (PB : Subgroup L) := by
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp [MulAut.smul_def, MulAut.inv_def, MulAut.conj_symm_apply]
    have h3 : g⁻¹ * x' * g ∈ (PB : Subgroup L) ↔ (g : G)⁻¹ * (x' : G) * (g : G) ∈ B := by
      rw [hPB]
      exact Iff.rfl
    exact h1.trans (h2.trans h3)
  refine ⟨(g : G), g.2, fun x => ?_⟩
  by_cases hxL : x ∈ L
  · exact key ⟨x, hxL⟩
  · refine ⟨fun hx => absurd (hA hx) hxL, fun hx => absurd ?_ hxL⟩
    have h1 : (g : G)⁻¹ * x * g ∈ L := hB hx
    have h2 : (g : G) * ((g : G)⁻¹ * x * g) * (g : G)⁻¹ ∈ L :=
      L.mul_mem (L.mul_mem g.2 h1) (L.inv_mem g.2)
    have e : (g : G) * ((g : G)⁻¹ * x * g) * (g : G)⁻¹ = x := by group
    rwa [e] at h2

end BurnsideJ5

section

private theorem burnsideJ5_J_3_1_of_st (hSt : CFSG.Quasithin.RuType.StUniqueStatement) : J_3_1 := by
  intro G _ _ L V T h
  obtain ⟨M, -, -⟩ := CFSG.ASVolI.ChIJK.RuType.exists_ruDataM hSt h
  exact M.card_eq

theorem as_J_3_1 : J_3_1 :=
  burnsideJ5_J_3_1_of_st CFSG.Quasithin.RuType.stUnique

end

@[expose] def J_3_2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    ∀ z : G, Subgroup.zpowers z = ZRu T →
      ∀ u ∈ conjClass z, ∀ v ∈ conjClass z, u * v = v * u → u * v ≠ 1 → u * v ∈ conjClass z

section

private theorem burnsideJ5_J_3_2_of_st (hSt : CFSG.Quasithin.RuType.StUniqueStatement) : J_3_2 := by
  intro G _ _ L V T h z hz u hu v hv huv h1
  obtain ⟨M, -, hMT⟩ := CFSG.ASVolI.ChIJK.RuType.exists_ruDataM hSt h
  have hzM : z = M.z := by
    refine burnsideJ1_eq_z M ?_
    rw [hMT, ← CFSG.ASVolI.ChIJK.RuType.ZRu_eq_ruZ h]
    exact hz
  subst hzM
  obtain ⟨s, hs, hs1⟩ := M.exists_S0_ne_one
  rw [burnsideJ1_mem_conjClass_iff] at hu hv ⊢
  exact M.lemma_J32 hs hs1 hu hv huv h1

theorem as_J_3_2 : J_3_2 :=
  burnsideJ5_J_3_2_of_st CFSG.Quasithin.RuType.stUnique

end

@[expose] def J_3_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    ∀ B7 : Subgroup G, B7 ≤ L → Nat.card ↥B7 = 7 →
    ∀ z s : G, Subgroup.zpowers z = ZRu T → s ∈ S0Ru L B7 → s ≠ 1 →
      (conjClass z ∩ (Subgroup.centralizer ({s} : Set G) : Set G)).ncard =
          (involutionsOf (LsRu s)).ncard ∧
        (involutionsOf (LsRu s)).ncard = 5 * 7 * 13 ∧ 5 * 7 * 13 = 455

section

private theorem burnsideJ5_J_3_3_of_st (hSt : CFSG.Quasithin.RuType.StUniqueStatement) : J_3_3 := by
  intro G _ _ L V T h B7 hB7L hB7c z s hz hs hs1
  obtain ⟨M, hML, hMT⟩ := CFSG.ASVolI.ChIJK.RuType.exists_ruDataM hSt h
  subst hML
  have hzM : z = M.z := by
    refine burnsideJ1_eq_z M ?_
    rw [hMT, ← CFSG.ASVolI.ChIJK.RuType.ZRu_eq_ruZ h]
    exact hz
  subst hzM
  obtain ⟨l, hlL, hl⟩ := burnsideJ5_exists_conj_of_card_seven M.toRuData.card_L hB7L
    (Subgroup.zpowers_le.mpr M.cel.2) hB7c M.card_B7
  have hsS : s ∈ CFSG.Quasithin.RuType.ruS M.L := (Subgroup.mem_inf.mp hs).1
  have hsC : s ∈ Subgroup.centralizer (B7 : Set G) := (Subgroup.mem_inf.mp hs).2
  have hs₀S : l⁻¹ * s * l ∈ CFSG.Quasithin.RuType.ruS M.L := by
    have := (Subgroup.mem_normalizer_iff.mp
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 M.L (M.L.inv_mem hlL)) s).mp hsS
    simpa using this
  have hs₀C : (M.cel : G) * (l⁻¹ * s * l) = (l⁻¹ * s * l) * M.cel := by
    have hmem : l * (M.cel : G) * l⁻¹ ∈ B7 := by
      rw [hl]
      have e : l⁻¹ * (l * (M.cel : G) * l⁻¹) * l = M.cel := by group
      rw [e]
      exact Subgroup.mem_zpowers _
    have hc := Subgroup.mem_centralizer_iff.mp hsC _ hmem
    calc (M.cel : G) * (l⁻¹ * s * l) = l⁻¹ * ((l * M.cel * l⁻¹) * s) * l := by group
      _ = l⁻¹ * (s * (l * M.cel * l⁻¹)) * l := by rw [hc]
      _ = (l⁻¹ * s * l) * M.cel := by group
  have hs₀ : l⁻¹ * s * l ∈ M.S0 := M.mem_S0.mpr ⟨hs₀S, hs₀C⟩
  have hs₀1 : l⁻¹ * s * l ≠ 1 := fun h1 => hs1 ((burnsideJ5_conj_eq_one_iff l s).mp h1)
  obtain ⟨c1, c2⟩ := M.lemma_J33 hs₀ hs₀1
  let e : G ≃ G := ⟨fun u => l⁻¹ * u * l, fun u => l * u * l⁻¹, fun u => by group,
    fun u => by group⟩
  have e1 : (CFSG.ASVolI.ChIJK.conjClass M.z ∩
      (Subgroup.centralizer ({s} : Set G) : Set G)).ncard = 455 := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.subtypeEquiv e fun u => ?_)).trans c1
    show (u ∈ CFSG.ASVolI.ChIJK.conjClass M.z ∧ u ∈ (Subgroup.centralizer ({s} : Set G) : Set G)) ↔
      IsConj M.z (l⁻¹ * u * l) ∧
        (l⁻¹ * u * l) * (l⁻¹ * s * l) = (l⁻¹ * s * l) * (l⁻¹ * u * l)
    rw [burnsideJ1_mem_conjClass_iff, burnsideJ5_isConj_conj_iff, mul_comm_conj_iff,
      SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  have e2 : (CFSG.ASVolI.ChIJK.involutionsOf (CFSG.ASVolI.ChIJK.LsRu s)).ncard = 455 := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.subtypeEquiv e fun u => ?_)).trans c2
    show (u ∈ CFSG.ASVolI.ChIJK.LsRu s ∧ u ^ 2 = 1 ∧ u ≠ 1) ↔
      (l⁻¹ * u * l ∈ CFSG.Quasithin.RuType.Ls (l⁻¹ * s * l) ∧ (l⁻¹ * u * l) ^ 2 = 1 ∧
        l⁻¹ * u * l ≠ 1)
    rw [burnsideJ5_conj_sq_eq_one_iff, ne_eq, ne_eq, burnsideJ5_conj_eq_one_iff]
    exact and_congr_left' (burnsideJ5_mem_Ls_iff l s u)
  exact ⟨e1.trans e2.symm, by rw [e2], by norm_num⟩

theorem as_J_3_3 : J_3_3 :=
  burnsideJ5_J_3_3_of_st CFSG.Quasithin.RuType.stUnique

end

@[expose] def J_3_4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    ∀ z : G, Subgroup.zpowers z = ZRu T →
      (conjClass z ∩ (HRu T : Set G)).ncard = 1391

section BurnsideJ34




section BurnsideJ28Cnt

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_Z_eq (Z : Set (Matrix (Fin 3) (Fin 3) (ZMod 2)))
    (hE : ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), A.trace = 0 →
      (A * A = 0 ∨ A * A * A + A + 1 = 0) → A ∈ Z)
    (hZtr : ∀ A ∈ Z, A.trace = 0)
    (hconj : ∀ (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) (A : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      A ∈ Z → stAct g A ∈ Z)
    (hcard : Nat.card Z ≤ 58) :
    ∀ A ∈ Z, A * A = 0 ∨ A * A * A + A + 1 = 0 := by
  classical
  intro A hA
  by_contra hnot
  let Es : Set (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    {B | B.trace = 0 ∧ (B * B = 0 ∨ B * B * B + B + 1 = 0)}
  let D : Set (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    {B | B ∈ Z ∧ ¬ (B * B = 0 ∨ B * B * B + B + 1 = 0)}
  have hEs : Nat.card Es = 46 := by
    have := burnsideJ27_j28_card_E
    rw [← Nat.card_eq_fintype_card] at this
    exact this
  have hEsZ : Es ⊆ Z := fun B hB => hE B hB.1 hB.2
  have hDZ : D ⊆ Z := fun B hB => hB.1
  have hdisj : Disjoint Es D := Set.disjoint_left.mpr fun B hB hD => hD.2 hB.2
  have hsum : Nat.card Es + Nat.card D ≤ Nat.card Z := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hEsZ hDZ) (Set.toFinite _)
  have hAD : A ∈ D := ⟨hA, hnot⟩
  have hf : ∀ g : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2), stAct g A ∈ D := by
    intro g
    refine ⟨hconj g A hA, fun h => hnot ?_⟩
    have := burnsideJ28_E_conj g⁻¹ _ h
    rwa [← SL3.stAct_mul, inv_mul_cancel, SL3.stAct_one] at this
  let f : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) → D := fun g => ⟨stAct g A, hf g⟩
  have hfib : ∀ B : D, Nat.card {g // f g = B} ≤ 6 := by
    intro B
    by_cases hne : Nonempty {g // f g = B}
    · obtain ⟨⟨g0, hg0⟩⟩ := hne
      have hB : stAct g0 A = (B : Matrix (Fin 3) (Fin 3) (ZMod 2)) := congrArg Subtype.val hg0
      have hstab : Fintype.card {h : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) // stAct h A = A}
          ≤ 6 := burnsideJ28_stab_le A (hZtr A hA) hnot
      calc Nat.card {g // f g = B}
          ≤ Nat.card {h : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) // stAct h A = A} := by
            refine Nat.card_le_card_of_injective (fun g => ⟨g0⁻¹ * g.1, ?_⟩) ?_
            · have h1 : stAct g.1 A = (B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
                congrArg Subtype.val g.2
              rw [SL3.stAct_mul, h1, ← hB, ← SL3.stAct_mul, inv_mul_cancel, SL3.stAct_one]
            · intro a b hab
              have h1 : g0⁻¹ * a.1 = g0⁻¹ * b.1 := congrArg Subtype.val hab
              exact Subtype.ext (mul_left_cancel h1)
        _ = Fintype.card {h : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) // stAct h A = A} :=
            Nat.card_eq_fintype_card
        _ ≤ 6 := hstab
    · rw [not_nonempty_iff] at hne
      rw [Nat.card_of_isEmpty]
      omega
  have hD := card_le_mul_of_fiber f 6 hfib
  rw [Quasithin.E9P2.FinL3.card_sl3] at hD
  omega

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_inv_R1_L {G : Type} [Group G] [Finite G] (M : RuDataM G) {x1 : G}
    (hx1L : x1 ∈ M.L) (hx12 : x1 ^ 2 = 1) (hr0 : M.θ ⟨x1, hx1L⟩ ∈ SL3.R0)
    (hr1 : M.θ ⟨x1, hx1L⟩ ≠ 1) :
    Nat.card {x : G // x ∈ M.R1 ∧ x ^ 2 = 1} =
      Nat.card {s : ruS M.L // (s : G) ^ 2 = 1} + 3 * 64 := by
  classical
  have hR1L : M.R1 ≤ M.L := Subgroup.map_subtype_le _
  let P := {x : G // x ∈ M.R1 ∧ x ^ 2 = 1}
  let f : P → Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) := fun x => M.θ ⟨x.1, hR1L x.2.1⟩
  have hsum : Nat.card P = ∑ r : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2),
      Nat.card {x : P // f x = r} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hfR0 : ∀ x : P, f x ∈ SL3.R0 := by
    intro x
    obtain ⟨h, hh⟩ := mem_pullL.mp x.2.1
    exact hh
  have hmemR1 : ∀ (z : G) (hz : z ∈ M.L), M.θ ⟨z, hz⟩ ∈ SL3.R0 → z ∈ M.R1 := fun z hz h =>
    mem_pullL.mpr ⟨hz, h⟩
  have hfib : ∀ r : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2), Nat.card {x : P // f x = r} =
      if r ∈ SL3.R0 then (if r = 1 then Nat.card {s : ruS M.L // (s : G) ^ 2 = 1} else 64)
        else 0 := by
    intro r
    by_cases hr : r ∈ SL3.R0
    · rw [ite_eq_left hr]
      have hcset : Nat.card {x : P // f x = r} =
          Nat.card {x : G // ∃ hx : x ∈ M.L, M.θ ⟨x, hx⟩ = r ∧ x ^ 2 = 1} := by
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, hR1L x.1.2.1, x.2, x.1.2.2⟩
            invFun := fun z => ⟨⟨z.1, hmemR1 z.1 z.2.choose (by rw [z.2.choose_spec.1]; exact hr),
              z.2.choose_spec.2⟩, z.2.choose_spec.1⟩
            left_inv := fun x => rfl
            right_inv := fun z => rfl }
      rw [hcset]
      by_cases hr1' : r = 1
      · rw [ite_eq_left hr1']
        subst hr1'
        have hθS : ∀ s : ruS M.L, M.θ ⟨(s : G), M.toRuData.S_le_L s.2⟩ = 1 := by
          intro s
          have : (⟨(s : G), M.toRuData.S_le_L s.2⟩ : M.L) ∈ M.θ.ker := by
            rw [M.θ_ker, Subgroup.mem_subgroupOf]
            exact s.2
          exact this
        refine Nat.card_congr
          { toFun := fun z => ⟨⟨z.1, ?_⟩, z.2.choose_spec.2⟩
            invFun := fun s => ⟨(s.1 : G), M.toRuData.S_le_L s.1.2, hθS s.1, s.2⟩
            left_inv := fun z => rfl
            right_inv := fun s => rfl }
        have hk : (⟨z.1, z.2.choose⟩ : M.L) ∈ M.θ.ker := by
          rw [MonoidHom.mem_ker]
          exact z.2.choose_spec.1
        rw [M.θ_ker, Subgroup.mem_subgroupOf] at hk
        exact hk
      · rw [ite_eq_right hr1']
        exact burnsideJ28_card_Cset M hx1L hx12 hr0 hr1 hr hr1'
    · rw [ite_eq_right hr]
      have : IsEmpty {x : P // f x = r} := ⟨fun x => hr (x.2 ▸ hfR0 x.1)⟩
      exact Nat.card_of_isEmpty
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  set F := Finset.univ.filter
    (fun r : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2) => r ∈ SL3.R0) with hF
  have h1F : (1 : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) ∈ F := by
    simp [hF]
  have hcardF : F.card = 4 := by
    have := SL3.card_R0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  rw [← Finset.add_sum_erase F _ h1F, ite_eq_left rfl]
  have h64 : ∑ x ∈ F.erase 1, (if x = 1 then Nat.card {s : ruS M.L // (s : G) ^ 2 = 1} else 64) =
      ∑ x ∈ F.erase 1, 64 :=
    Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
  rw [h64, Finset.sum_const, Finset.card_erase_of_mem h1F, hcardF, smul_eq_mul]

end BurnsideJ28Cnt

section BurnsideJ28Hside

set_option linter.constructorNameAsVariable false in
open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_inv_R1_H {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {u : SigmaL2F4} (hu2 : u ^ 2 = 1) (hur : u.right = 1) (hu1 : u ≠ 1) :
    Nat.card {x : G // x ∈ M.R1 ∧ x ^ 2 = 1} =
      Nat.card {x : G // x ∈ ruQ M.T ∧ x ^ 2 = 1} +
        3 * Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = u ∧ x ^ 2 = 1} := by
  classical
  have hR1H := burnsideJ28_R1_le_H M
  let P := {x : G // x ∈ M.R1 ∧ x ^ 2 = 1}
  let f : P → SigmaL2F4 := fun x => M.φ ⟨x.1, hR1H x.2.1⟩
  have hsum : Nat.card P = ∑ A : SigmaL2F4, Nat.card {x : P // f x = A} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hfib : ∀ A : SigmaL2F4, Nat.card {x : P // f x = A} =
      if A ∈ Sigma.U0 then
        Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1} else 0 := by
    intro A
    by_cases hA : A ∈ Sigma.U0
    · rw [ite_eq_left hA]
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, hR1H x.1.2.1, x.2, x.1.2.2⟩
          invFun := fun z => ⟨⟨z.1, burnsideJ28_mem_R1_of_φ M z.2.choose
              (by rw [z.2.choose_spec.1]; exact hA), z.2.choose_spec.2⟩, z.2.choose_spec.1⟩
          left_inv := fun x => rfl
          right_inv := fun z => rfl }
    · rw [ite_eq_right hA]
      have : IsEmpty {x : P // f x = A} :=
        ⟨fun x => hA (x.2 ▸ burnsideJ28_φ_R1 M x.1.2.1)⟩
      exact Nat.card_of_isEmpty
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← Finset.add_sum_erase (Finset.univ.filter (fun A : SigmaL2F4 => A ∈ Sigma.U0)) _
    (a := 1) (by simp)]
  have hcardF : ((Finset.univ.filter (fun A : SigmaL2F4 => A ∈ Sigma.U0)).erase 1).card = 3 := by
    rw [Finset.card_erase_of_mem (by simp)]
    have := Sigma.card_U0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [this]
  have h1 : Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = 1 ∧ x ^ 2 = 1} =
      Nat.card {x : G // x ∈ ruQ M.T ∧ x ^ 2 = 1} := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1, ?_, x.2.choose_spec.2⟩
        invFun := fun y => ⟨y.1, pCoreOf_le 2 _ y.2.1, ?_, y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · have hk : (⟨x.1, x.2.choose⟩ : ruH M.T) ∈ M.φ.ker := by
        rw [MonoidHom.mem_ker]
        exact x.2.choose_spec.1
      rw [M.φ_ker, Subgroup.mem_subgroupOf] at hk
      exact hk
    · have hk : (⟨y.1, pCoreOf_le 2 _ y.2.1⟩ : ruH M.T) ∈ M.φ.ker := by
        rw [M.φ_ker, Subgroup.mem_subgroupOf]
        exact y.2.1
      exact MonoidHom.mem_ker.mp hk
  have h3 : ∑ A ∈ (Finset.univ.filter (fun A : SigmaL2F4 => A ∈ Sigma.U0)).erase 1,
      Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A ∧ x ^ 2 = 1} =
      ∑ A ∈ (Finset.univ.filter (fun A : SigmaL2F4 => A ∈ Sigma.U0)).erase 1,
        Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = u ∧ x ^ 2 = 1} := by
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨hA1, hAU⟩ := hA
    exact burnsideJ28_card_fib_inv M hu2 hur hu1 (burnsideJ28_U0_sq A hAU) hAU.2 hA1
  rw [h3, Finset.sum_const, hcardF, smul_eq_mul, h1]

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_inv_K {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {u : SigmaL2F4} (hu2 : u ^ 2 = 1) (hur : u.right = 1) (hu1 : u ≠ 1) :
    Nat.card {x : G // x ∈ M.K ∧ x ∉ ruQ M.T ∧ x ^ 2 = 1} =
      15 * Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = u ∧ x ^ 2 = 1} := by
  classical
  have hKH := M.K_le_H
  let g : {x : G // x ∈ M.K ∧ x ∉ ruQ M.T ∧ x ^ 2 = 1} →
      {A : SigmaL2F4 // A ^ 2 = 1 ∧ A.right = 1 ∧ A ≠ 1} := fun x =>
    ⟨M.φ ⟨x.1, hKH x.2.1⟩, by
      rw [← map_pow]
      have : (⟨x.1, hKH x.2.1⟩ : ruH M.T) ^ 2 = 1 := Subtype.ext (by simpa using x.2.2.2)
      rw [this, map_one], by
      obtain ⟨hk, h1⟩ := M.mem_K_iff.mp x.2.1
      exact h1, M.φ_ne_one (hKH x.2.1) x.2.2.1⟩
  have hsum : Nat.card {x : G // x ∈ M.K ∧ x ∉ ruQ M.T ∧ x ^ 2 = 1} =
      ∑ A : {A : SigmaL2F4 // A ^ 2 = 1 ∧ A.right = 1 ∧ A ≠ 1}, Nat.card {x // g x = A} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  have hfib : ∀ A : {A : SigmaL2F4 // A ^ 2 = 1 ∧ A.right = 1 ∧ A ≠ 1},
      Nat.card {x // g x = A} =
        Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = u ∧ x ^ 2 = 1} := by
    intro A
    rw [← burnsideJ28_card_fib_inv M hu2 hur hu1 A.2.1 A.2.2.1 A.2.2.2]
    have hfrom : ∀ y : {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = A.1 ∧ x ^ 2 = 1},
        y.1 ∈ M.K ∧ y.1 ∉ ruQ M.T ∧ y.1 ^ 2 = 1 := by
      intro y
      obtain ⟨hy, hφ, hy2⟩ := y.2
      refine ⟨M.mem_K_iff.mpr ⟨hy, by rw [hφ]; exact A.2.2.1⟩, fun hq => A.2.2.2 ?_, hy2⟩
      rw [← hφ]
      have hk : (⟨y.1, hy⟩ : ruH M.T) ∈ M.φ.ker := by
        rw [M.φ_ker, Subgroup.mem_subgroupOf]
        exact hq
      exact MonoidHom.mem_ker.mp hk
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, hKH x.1.2.1, congrArg Subtype.val x.2, x.1.2.2.2⟩
        invFun := fun y => ⟨⟨y.1, hfrom y⟩, Subtype.ext y.2.choose_spec.1⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [hsum, Finset.sum_congr rfl (fun A _ => hfib A), Finset.sum_const, Finset.card_univ,
    Sigma.card_inv_sl, smul_eq_mul]

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_N {G : Type} [Group G] [Finite G] (M : RuDataM G)
    {u : SigmaL2F4} (hu2 : u ^ 2 = 1) (hur : u.right = 1) (hu1 : u ≠ 1) :
    Nat.card {x : G // ∃ hx : x ∈ ruH M.T, M.φ ⟨x, hx⟩ = u ∧ x ^ 2 = 1} = 96 := by
  classical
  obtain ⟨x1, hx1L, hx12, hr0, hr1⟩ := burnsideJ28_exists_x1 M
  have hS := burnsideJ28_card_inv_S M
  have hL := burnsideJ28_card_inv_R1_L M hx1L hx12 hr0 hr1
  have hH := burnsideJ28_card_inv_R1_H M hu2 hur hu1
  have hQ := burnsideJ28_card_inv_Q M
  have hNle := burnsideJ28_card_fib_le M hu1
  have hz58 : Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) //
      A.trace = 0 ∧ ∃ s : ruS M.L, M.χ s = Multiplicative.ofAdd A ∧ (s : G) ^ 2 = 1} ≤ 58 := by
    omega
  let Z : Set (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    {A | A.trace = 0 ∧ ∃ s : ruS M.L, M.χ s = Multiplicative.ofAdd A ∧ (s : G) ^ 2 = 1}
  have hZe : ∀ A ∈ Z, A * A = 0 ∨ A * A * A + A + 1 = 0 :=
    burnsideJ28_Z_eq Z (fun A htr hA => ⟨htr, burnsideJ28_E_sub_Z M htr hA⟩) (fun A hA => hA.1)
      (fun g A hA => ⟨by rw [SL3.trace_stAct]; exact hA.1, burnsideJ28_zq_conj M hA.2 g⟩) hz58
  have hZeq : Z = {B : Matrix (Fin 3) (Fin 3) (ZMod 2) |
      B.trace = 0 ∧ (B * B = 0 ∨ B * B * B + B + 1 = 0)} := by
    ext A
    exact ⟨fun hA => ⟨hA.1, hZe A hA⟩, fun hA => ⟨hA.1, burnsideJ28_E_sub_Z M hA.1 hA.2⟩⟩
  have hZ46 : Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 2) //
      A.trace = 0 ∧ ∃ s : ruS M.L, M.χ s = Multiplicative.ofAdd A ∧ (s : G) ^ 2 = 1} = 46 := by
    have h1 : Nat.card Z = 46 := by
      rw [hZeq]
      have := burnsideJ27_j28_card_E
      rw [← Nat.card_eq_fintype_card] at this
      exact this
    exact h1
  omega

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_inv_K_eq {G : Type} [Group G] [Finite G] (M : RuDataM G) :
    Nat.card {x : G // x ∈ M.K ∧ x ∉ ruQ M.T ∧ x ^ 2 = 1} = 1440 := by
  obtain ⟨⟨u, hu2, hur, hu1⟩⟩ : Nonempty {g : SigmaL2F4 // g ^ 2 = 1 ∧ g.right = 1 ∧ g ≠ 1} := by
    rw [← Fintype.card_pos_iff, Sigma.card_inv_sl]
    norm_num
  rw [burnsideJ28_card_inv_K M hu2 hur hu1, burnsideJ28_card_N M hu2 hur hu1]

end BurnsideJ28Hside

section BurnsideJ28Three4

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_zG_H {G : Type} [Group G] [Finite G] (M : RuDataM G) {w : G}
    (hwQ : w ∈ ruQ M.T) (hwC : w ∉ M.HC) (hw2 : w ^ 2 = 1)
    (h480 : Nat.card {x : G // IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T} = 480) :
    Nat.card {x : G // IsConj M.z x ∧ x ∈ ruH M.T} = 1391 := by
  classical
  have := Fintype.ofFinite G
  have hI := burnsideJ28_card_I M hwQ hwC hw2
  have hHK := M.card_inv_H_K
  have hUc := M.toRuData.card_U
  rw [natCard_subtype_eq] at hI hHK h480
  have hUc' : (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T).card = 32 := by
    rw [← natCard_subtype_eq]
    exact hUc
  have hDF : (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T ∧ x ≠ 1).card = 31 := by
    have e : (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T ∧ x ≠ 1) =
        (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T).erase 1 := by
      ext x
      simp [and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), hUc']
  rw [natCard_subtype_eq]
  have hsplit : (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ ruH M.T) =
      (((Finset.univ.filter fun x : G => x ∈ ruH M.T ∧ x ∉ M.K ∧ x ^ 2 = 1) ∪
        (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T)) ∪
        (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ∉ ruU M.L M.T ∧ x ^ 2 = 1)) ∪
        (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T ∧ x ≠ 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hz, hxH⟩
      have hx2 : x ^ 2 = 1 := by
        obtain ⟨g, rfl⟩ := isConj_iff.mp hz
        calc (g * M.z * g⁻¹) ^ 2 = g * M.z ^ 2 * g⁻¹ := by rw [conj_pow]
          _ = 1 := by rw [M.z_sq]; group
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact M.z_ne_one (isConj_one_left.mp hz)
      by_cases hK : x ∈ M.K
      · by_cases hQ : x ∈ ruQ M.T
        · by_cases hU : x ∈ ruU M.L M.T
          · exact Or.inr ⟨hU, hx1⟩
          · exact Or.inl (Or.inr ⟨hQ, hU, hx2⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hz, hK, hQ⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hxH, hK, hx2⟩))
    · rintro (((⟨hxH, hK, hx2⟩ | ⟨hz, hK, hQ⟩) | ⟨hQ, hU, hx2⟩) | ⟨hU, hx1⟩)
      · exact ⟨M.lemma_J26.2.2.1 x hxH hK hx2, hxH⟩
      · exact ⟨hz, M.K_le_H hK⟩
      · have hx1 : x ≠ 1 := by
          rintro rfl
          exact hU (one_mem _)
        exact ⟨M.lemma_J26.2.2.2.2.1 x hQ hx2 hx1, pCoreOf_le 2 _ hQ⟩
      · exact ⟨M.isConj_z_of_U hU hx1, M.U_le_H hU⟩
  rw [hsplit]
  have hUQ : ∀ x : G, x ∈ ruU M.L M.T → x ∈ ruQ M.T := fun x hx => M.U_le_Q hx
  have hQK : ∀ x : G, x ∈ ruQ M.T → x ∈ M.K := fun x hx => M.Q_le_K hx
  have dAB : Disjoint (Finset.univ.filter fun x : G => x ∈ ruH M.T ∧ x ∉ M.K ∧ x ^ 2 = 1)
      (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.1 h2.2.1
  have dABC : Disjoint ((Finset.univ.filter fun x : G => x ∈ ruH M.T ∧ x ∉ M.K ∧ x ^ 2 = 1) ∪
      (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T))
      (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ∉ ruU M.L M.T ∧ x ^ 2 = 1) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.1 (hQK x h2.1)
    · exact Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.2 h2.1
  have dABCD : Disjoint (((Finset.univ.filter fun x : G => x ∈ ruH M.T ∧ x ∉ M.K ∧ x ^ 2 = 1) ∪
      (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T)) ∪
      (Finset.univ.filter fun x : G => x ∈ ruQ M.T ∧ x ∉ ruU M.L M.T ∧ x ^ 2 = 1))
      (Finset.univ.filter fun x : G => x ∈ ruU M.L M.T ∧ x ≠ 1) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.1 (hQK x (hUQ x h2.1))
    · exact Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.2 (hUQ x h2.1)
    · exact Finset.disjoint_filter.mpr fun x _ h1 h2 => h1.2.1 h2.1
  rw [Finset.card_union_of_disjoint dABCD, Finset.card_union_of_disjoint dABC,
    Finset.card_union_of_disjoint dAB, hHK, h480, hI, hDF]

end BurnsideJ28Three4

private theorem burnsideJ28_J_3_4_of_KQ
    (h480 : ∀ (G : Type) [Group G] [Finite G] (M : CFSG.Quasithin.RuType.RuDataM G),
      Nat.card {x : G // IsConj M.z x ∧ x ∈ M.K ∧ x ∉ CFSG.Quasithin.RuType.ruQ M.T} = 480) :
    J_3_4 := by
  intro G _ _ L V T h z hz
  obtain ⟨M, hML, hMT, hV, hZ, hH, hQ, hU⟩ :=
    burnsideJ1_exists_M CFSG.Quasithin.RuType.stUnique h
  subst hML
  subst hMT
  subst hV
  have hzz : z = M.z := burnsideJ1_eq_z M (hz.trans hZ)
  subst hzz
  obtain ⟨l, hl, hne, w, hwl, hwQ, hwC, hw2⟩ := burnsideJ28_exists_w M
  rw [hH]
  have hcard := burnsideJ28_card_zG_H M hwQ hwC hw2 (h480 G M)
  have hset : CFSG.ASVolI.ChIJK.conjClass M.z ∩ (CFSG.Quasithin.RuType.ruH M.T : Set G) =
      {x | IsConj M.z x ∧ x ∈ CFSG.Quasithin.RuType.ruH M.T} := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      exact ⟨(burnsideJ1_mem_conjClass_iff _ _).mp hx, hxH⟩
    · rintro ⟨hx, hxH⟩
      exact ⟨(burnsideJ1_mem_conjClass_iff _ _).mpr hx, hxH⟩
  rw [hset, ← Nat.card_coe_set_eq]
  exact hcard

end BurnsideJ34

section

open CFSG.Quasithin.RuType CFSG.LieType.BorelTits in
private theorem burnsideJ28_card_zG_KQ {G : Type} [Group G] [Finite G] (M : RuDataM G) :
    Nat.card {x : G // IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T} = 480 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨s, hs, hs1⟩ := M.exists_S0_ne_one
  have hs2 : s ^ 2 = 1 := M.S0_elem.2 s hs
  obtain ⟨hzs, hall⟩ := M.lemma_J27_4 hs hs1
  have hI := burnsideJ28_card_inv_K_eq M
  have hB := burnsideJ28_card_sH M hs hs1
  rw [natCard_subtype_eq] at hI hB ⊢
  have hsplit : (Finset.univ.filter fun x : G => x ∈ M.K ∧ x ∉ ruQ M.T ∧ x ^ 2 = 1) =
      (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T) ∪
        (Finset.univ.filter fun x : G => IsConj s x ∧ x ∈ ruH M.T) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hK, hQ, hx2⟩
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hQ (one_mem _)
      rcases hall x hx2 hx1 with hz | hsx
      · exact Or.inl ⟨hz, hK, hQ⟩
      · exact Or.inr ⟨hsx, M.K_le_H hK⟩
    · rintro (⟨hz, hK, hQ⟩ | ⟨hsx, hH⟩)
      · refine ⟨hK, hQ, ?_⟩
        obtain ⟨g, rfl⟩ := isConj_iff.mp hz
        rw [conj_pow, M.z_sq]
        group
      · obtain ⟨-, hK, hQ⟩ := M.lemma_J27_8 hs hs1 hH hsx
        refine ⟨hK, hQ, ?_⟩
        obtain ⟨g, rfl⟩ := isConj_iff.mp hsx
        rw [conj_pow, hs2]
        group
  have hdisj : Disjoint (Finset.univ.filter fun x : G => IsConj M.z x ∧ x ∈ M.K ∧ x ∉ ruQ M.T)
      (Finset.univ.filter fun x : G => IsConj s x ∧ x ∈ ruH M.T) :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 => hzs (h1.1.trans h2.1.symm)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hB] at hI
  omega


theorem as_J_3_4 : J_3_4 := by
  exact burnsideJ28_J_3_4_of_KQ fun G _ _ M => burnsideJ28_card_zG_KQ M

end

@[expose] def J_3_5 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    (HRu T).index ≤ 5 * 7 * 13 * 1846 ∧ 5 * 7 * 13 * 1846 < (3 ^ 2 * 5 ^ 2 * 7 * 13) * 42

section

private theorem burnsideJ5_J_3_5_of_st (hSt : CFSG.Quasithin.RuType.StUniqueStatement) : J_3_5 := by
  intro G _ _ L V T h
  obtain ⟨M, -, hMT⟩ := CFSG.ASVolI.ChIJK.RuType.exists_ruDataM hSt h
  have hG := M.card_eq
  have hH : Nat.card (CFSG.ASVolI.ChIJK.HRu T) = 2 ^ 11 * 120 := by
    rw [h.HRu_eq_ruH, ← hMT]
    exact M.toRuData.card_H
  have hidx := Subgroup.card_mul_index (CFSG.ASVolI.ChIJK.HRu T)
  rw [hH, hG] at hidx
  refine ⟨?_, by norm_num⟩
  norm_num at hidx ⊢
  omega

theorem as_J_3_5 : J_3_5 :=
  burnsideJ5_J_3_5_of_st CFSG.Quasithin.RuType.stUnique

end

@[expose] def J_3_6 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L V T : Subgroup G), RuType G L V T →
    ∀ z : G, Subgroup.zpowers z = ZRu T →
    ∀ B5 : Subgroup G, IsSylowIn 5 B5 (HRu T) →
      ∃ R : Subgroup G,
        Subgroup.normalizer (B5 : Set G) =
          (CFSG.generalizedFitting ↥(Subgroup.normalizer (B5 : Set G))).map
            (Subgroup.normalizer (B5 : Set G)).subtype ⊔ R ∧
        IsPOnePlusTwoGroup 5
          ↥((CFSG.generalizedFitting ↥(Subgroup.normalizer (B5 : Set G))).map
            (Subgroup.normalizer (B5 : Set G)).subtype) ∧
        IsSylowIn 5 ((CFSG.generalizedFitting ↥(Subgroup.normalizer (B5 : Set G))).map
            (Subgroup.normalizer (B5 : Set G)).subtype) ⊤ ∧
        Nonempty (↥R ≃* WreathedTwoGroup 2) ∧
        z ∈ R ∧ ∀ r ∈ R, r * z = z * r

section BurnsideJ6b

public theorem burnsideJ6b_exists_gen {G : Type} [Group G] [Finite G] {H B : Subgroup G}
    (hH : Nat.card H = 2 ^ 11 * 120) (hB : CFSG.ASVolI.ChIJK.IsSylowIn 5 B H) :
    ∃ b : G, orderOf b = 5 ∧ Subgroup.zpowers b = B := by
  obtain ⟨hBH, hBp, hidx⟩ := hB
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨n, hn⟩ := hBp.exists_card_eq
  have h := Subgroup.index_mul_card (B.subgroupOf H)
  rw [GH74.GLS.TwoThin.card_subgroupOf_eq hBH, hn, hH] at h
  have hn1 : n = 1 := by
    rcases n with _ | _ | n
    · exfalso
      rw [pow_zero, mul_one] at h
      apply hidx
      rw [h]
      norm_num
    · rfl
    · exfalso
      have h25 : 25 ∣ (B.subgroupOf H).index * 5 ^ (n + 2) :=
        Dvd.dvd.mul_left (by
          rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
          exact pow_dvd_pow 5 (by omega)) _
      rw [h] at h25
      norm_num at h25
  rw [hn1, pow_one] at hn
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := B) 5 (by rw [hn])
  refine ⟨(x : G), by rw [Subgroup.orderOf_coe, hx], ?_⟩
  refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.2) ?_
  rw [hn, Nat.card_zpowers, Subgroup.orderOf_coe, hx]

end BurnsideJ6b

section

theorem as_J_3_6 : J_3_6 := by
  intro G _ _ L V T h z hz B5 hB5
  obtain ⟨M, -, hMT⟩ := h.exists_ruDataM CFSG.Quasithin.RuType.stUnique
  have hH : Nat.card (CFSG.ASVolI.ChIJK.HRu T) = 2 ^ 11 * 120 := by
    rw [h.HRu_eq_ruH, ← hMT]
    exact M.toRuData.card_H
  have hzM : z = M.z := by
    refine burnsideJ1_eq_z M ?_
    rw [hMT, ← CFSG.ASVolI.ChIJK.RuType.ZRu_eq_ruZ h]
    exact hz
  obtain ⟨b, hb5, rfl⟩ := burnsideJ6b_exists_gen hH hB5
  have hbH : b ∈ CFSG.Quasithin.RuType.ruH M.T := by
    rw [hMT, ← CFSG.ASVolI.ChIJK.RuType.HRu_eq_ruH h]
    exact hB5.1 (Subgroup.mem_zpowers b)
  obtain ⟨hF, ⟨hcard, hexp, hnc⟩, ⟨S, hS⟩, R, -, hPR, -, ⟨eR⟩, hzR, hzc⟩ :=
    CFSG.Quasithin.RuType.RuDataM.lemma_J36 (M := M) hbH hb5
  subst hzM
  refine ⟨R, ?_, ?_, ?_, ⟨eR⟩, hzR, hzc⟩
  · rw [hF]
    exact hPR.symm
  · rw [hF]
    refine ⟨hcard, ?_, ?_⟩
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      have hne : Nontrivial ↥(CFSG.Quasithin.RuType.P5 b) :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
      refine (Monoid.exponent_eq_prime_iff (by norm_num)).mpr fun g hg => orderOf_eq_prime ?_ hg
      exact Subtype.ext (by simpa using hexp g g.2)
    · by_contra hcon
      refine hnc fun x hx y hy => ?_
      by_contra hxy
      exact hcon ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  · rw [hF, ← hS]
    refine ⟨le_top, S.isPGroup, ?_⟩
    rw [show ((S : Subgroup G).subgroupOf ⊤).index = (S : Subgroup G).index from
      Subgroup.relIndex_top_right (S : Subgroup G)]
    exact S.not_dvd_index

end

end CFSG.ASVolI
