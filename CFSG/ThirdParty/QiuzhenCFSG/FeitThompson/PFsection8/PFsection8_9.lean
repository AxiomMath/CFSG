module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.Basic
import CFSG.Mathlib.GroupTheory.QuotientGroup.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

namespace CFSG
end CFSG
open CFSG

noncomputable section

namespace CFSG.Section8

universe v
universe w
universe u

@[expose] public def theorem_8_9_statement
    {G : Type u} [Group G] [Finite G]
    (W W1 W2 S T SF TF U W2S : Subgroup G) : Prop :=
  theorem_8_8_source_case_b_data W W1 W2 S T SF TF →
    typePDefinitionData S SF U W1 W2S →
      W2 = W2S

private theorem caseB_W2_le_ambientDerived_S
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 S : Subgroup G}
    (hprod : section12InternalDirectProduct W1 W2 W)
    (hcyc : IsCyclic W)
    (hW_le_S : W ≤ S)
    (hcompS : section12ComplementIn S (ambientDerivedSubgroup S) W1) :
    W2 ≤ ambientDerivedSubgroup S := by
  classical
  let D : Subgroup G := ambientDerivedSubgroup S
  have hW2_le_S : W2 ≤ S := hprod.2.1.trans hW_le_S
  have hDnorm : (D.subgroupOf S).Normal := by
    simpa [D] using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := S)).2
  let : (D.subgroupOf S).Normal := hDnorm
  let q : S →* S ⧸ D.subgroupOf S := QuotientGroup.mk' (D.subgroupOf S)
  let W2sub : Subgroup S := W2.subgroupOf S
  have hcompLocal : (W1.subgroupOf S).IsComplement' (D.subgroupOf S) :=
    section8ComplementIn_isComplement'_subgroupOf
      (M := S) (K := D) (L := W1) (by simpa [D] using hcompS)
  have hquot_card : Nat.card (S ⧸ D.subgroupOf S) = Nat.card W1 := by
    calc
      Nat.card (S ⧸ D.subgroupOf S) = (D.subgroupOf S).index := by
        simpa using (Subgroup.index_eq_card (D.subgroupOf S)).symm
      _ = Nat.card (W1.subgroupOf S) := hcompLocal.index_eq_card
      _ = Nat.card W1 := rankThree_card_subgroupOf_eq W1 S hcompS.2.1
  have hmap_dvd_quot : Nat.card (W2sub.map q) ∣ Nat.card W1 := by
    have h : Nat.card (W2sub.map q) ∣ Nat.card (S ⧸ D.subgroupOf S) :=
      Subgroup.card_subgroup_dvd_card (W2sub.map q)
    simpa [hquot_card] using h
  have hmap_dvd_W2 : Nat.card (W2sub.map q) ∣ Nat.card W2 := by
    have h : Nat.card (W2sub.map q) ∣ Nat.card W2sub :=
      Subgroup.card_map_dvd W2sub q
    simpa [W2sub, rankThree_card_subgroupOf_eq W2 S hW2_le_S] using h
  have hcop : Nat.Coprime (Nat.card W1) (Nat.card W2) :=
    CFSG.Section8.section8_natCard_coprime_of_section12InternalDirectProduct_cyclic hprod hcyc
  have hmap_card_one : Nat.card (W2sub.map q) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hmap_dvd_quot hmap_dvd_W2
  have hmap_bot : W2sub.map q = ⊥ :=
    (Subgroup.card_eq_one (H := W2sub.map q)).1 hmap_card_one
  exact section12_subgroup_le_of_subgroupOf_quotient_map_eq_bot_pre
    (N := D) (L := S) (C := W2) hW2_le_S hmap_bot

private theorem caseB_W2_le_typeP_W2
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 S SF U W2S : Subgroup G}
    (hprod : section12InternalDirectProduct W1 W2 W)
    (hW1ne : W1 ≠ ⊥)
    (hW2_le_D : W2 ≤ ambientDerivedSubgroup S)
    (hP : typePDefinitionData S SF U W1 W2S) :
    W2 ≤ W2S := by
  rcases hprod with ⟨_hW1le, _hW2le, _hW, _hdisj, hcent⟩
  rcases hP with
    ⟨_hSF, _hW1cyc, _hW1neP, _hW1hall, _hcompSW1, _hUleD, _hUnil, _hW1normU,
      _hcompDU, _hSFnotcyc, _hM2le, _hFitEq, _hFitLeD, _hW2Sle, _hW2Scyc,
      _hW2Sne, hcentW1, _hnormX⟩
  obtain ⟨a, haW1, ha1⟩ : ∃ a : G, a ∈ W1 ∧ a ≠ 1 := by
    by_contra hnone
    apply hW1ne
    apply le_antisymm
    · intro x hx
      have hx1 : x = 1 := by
        by_contra hxne
        exact hnone ⟨x, hx, hxne⟩
      simp [hx1]
    · exact bot_le
  intro y hyW2
  have hyCentSingleton : y ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subgroup.mem_centralizer_iff.mp (hcent haW1) y hyW2
  have hyCent : y ∈ elementCentralizerIn (ambientDerivedSubgroup S) a :=
    ⟨hW2_le_D hyW2, hyCentSingleton⟩
  simpa [hcentW1 a haW1 ha1] using hyCent

private theorem caseB_W2S_le_W2
    {G : Type u} [Group G] [Finite G]
    {W W1 W2 S SF U W2S : Subgroup G}
    (hprod : section12InternalDirectProduct W1 W2 W)
    (hcyc : IsCyclic W)
    (hW1ne : W1 ≠ ⊥) (hW2ne : W2 ≠ ⊥)
    (hnormW : ∀ W0 : Set G, W0.Nonempty →
      W0 ⊆ (W : Set G) \ ((W1 : Set G) ∪ (W2 : Set G)) →
        Subgroup.normalizer W0 = W)
    (hcompS : section12ComplementIn S (ambientDerivedSubgroup S) W1)
    (hW2_le_D : W2 ≤ ambientDerivedSubgroup S)
    (hW2_le_W2S : W2 ≤ W2S)
    (hP : typePDefinitionData S SF U W1 W2S) :
    W2S ≤ W2 := by
  classical
  rcases hprod with ⟨hW1leW, hW2leW, hW, hdisj, _hcent⟩
  have hW2S_le_D : W2S ≤ ambientDerivedSubgroup S :=
    typeP_W2_le_ambientDerived_89 hP
  have hW2S_cent_W1 : W2S ≤ Subgroup.centralizer (W1 : Set G) :=
    typeP_W2_le_centralizer_W1_89 hP
  rcases hP with
    ⟨_hSF, _hW1cyc, _hW1neP, _hW1hall, _hcompSW1, _hUleD, _hUnil, _hW1normU,
      _hcompDU, _hSFnotcyc, _hM2le, _hFitEq, _hFitLeD, _hW2Sle, hW2Scyc,
      _hW2Sne, _hcentW1, _hnormX⟩
  obtain ⟨a, haW1, ha1⟩ : ∃ a : G, a ∈ W1 ∧ a ≠ 1 := by
    by_contra hnone
    apply hW1ne
    apply le_antisymm
    · intro x hx
      have hx1 : x = 1 := by
        by_contra hxne
        exact hnone ⟨x, hx, hxne⟩
      simp [hx1]
    · exact bot_le
  obtain ⟨b, hbW2, hb1⟩ : ∃ b : G, b ∈ W2 ∧ b ≠ 1 := by
    by_contra hnone
    apply hW2ne
    apply le_antisymm
    · intro x hx
      have hx1 : x = 1 := by
        by_contra hxne
        exact hnone ⟨x, hx, hxne⟩
      simp [hx1]
    · exact bot_le
  let v : G := a * b
  have hvV : v ∈ (W : Set G) \ ((W1 : Set G) ∪ (W2 : Set G)) := by
    constructor
    · rw [hW]
      exact Subgroup.mul_mem_sup haW1 hbW2
    · intro hvbad
      rcases hvbad with hvW1 | hvW2
      · have hbW1 : b ∈ W1 := by
          have h : a⁻¹ * v ∈ W1 := W1.mul_mem (W1.inv_mem haW1) hvW1
          simpa [v, mul_assoc] using h
        have hbBot : b ∈ (⊥ : Subgroup G) := hdisj.le_bot ⟨hbW1, hbW2⟩
        exact hb1 (by simpa using hbBot)
      · have haW2 : a ∈ W2 := by
          have h : v * b⁻¹ ∈ W2 := W2.mul_mem hvW2 (W2.inv_mem hbW2)
          simpa [v, mul_assoc] using h
        have haBot : a ∈ (⊥ : Subgroup G) := hdisj.le_bot ⟨haW1, haW2⟩
        exact ha1 (by simpa using haBot)
  have hnormSingleton : Subgroup.normalizer ({v} : Set G) = W :=
    hnormW ({v} : Set G) ⟨v, rfl⟩ (by
      intro y hy
      have hy_eq : y = v := by simpa using hy
      simpa [hy_eq] using hvV)
  intro y hyW2S
  have hyCentV : y ∈ Subgroup.centralizer ({v} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hya : y * a = a * y :=
      (Subgroup.mem_centralizer_iff.mp (hW2S_cent_W1 hyW2S) a haW1).symm
    have hyb : y * b = b * y := by
      let : IsCyclic W2S := hW2Scyc
      exact setLike_mul_comm
        (s := W2S) hyW2S (hW2_le_W2S hbW2)
    calc
      y * v = y * (a * b) := rfl
      _ = (y * a) * b := by simp [mul_assoc]
      _ = (a * y) * b := by rw [hya]
      _ = a * (y * b) := by simp [mul_assoc]
      _ = a * (b * y) := by rw [hyb]
      _ = (a * b) * y := by simp [mul_assoc]
      _ = v * y := rfl
  have hyNorm : y ∈ Subgroup.normalizer ({v} : Set G) :=
    typeP_mem_normalizer_singleton_of_mem_centralizer_singleton hyCentV
  have hyW : y ∈ W := by
    simpa [hnormSingleton] using hyNorm
  let W1W : Subgroup W := W1.subgroupOf W
  let W2W : Subgroup W := W2.subgroupOf W
  let yW : W := ⟨y, hyW⟩
  let : IsCyclic W := hcyc
  let : CommGroup W := IsCyclic.commGroup
  have hsupTop : W1W ⊔ W2W = ⊤ := by
    calc
      W1W ⊔ W2W = (W1 ⊔ W2).subgroupOf W := by
        symm
        exact Subgroup.subgroupOf_sup (A := W1) (A' := W2) (B := W) hW1leW hW2leW
      _ = W.subgroupOf W := by rw [← hW]
      _ = ⊤ := by simp
  have hyTop : yW ∈ W1W ⊔ W2W := by
    rw [hsupTop]
    trivial
  rcases Subgroup.mem_sup.mp hyTop with ⟨aW, haW1W, bW, hbW2W, hab⟩
  let a0 : G := aW
  let b0 : G := bW
  have ha0W1 : a0 ∈ W1 := by
    simpa [a0, W1W, Subgroup.mem_subgroupOf] using haW1W
  have hb0W2 : b0 ∈ W2 := by
    simpa [b0, W2W, Subgroup.mem_subgroupOf] using hbW2W
  have hy_eq : y = a0 * b0 := by
    have hval := congrArg (fun z : W => (z : G)) hab
    simpa [a0, b0, yW] using hval.symm
  have hb0D : b0 ∈ ambientDerivedSubgroup S := hW2_le_D hb0W2
  have ha0D : a0 ∈ ambientDerivedSubgroup S := by
    have h : y * b0⁻¹ ∈ ambientDerivedSubgroup S :=
      (ambientDerivedSubgroup S).mul_mem (hW2S_le_D hyW2S)
        ((ambientDerivedSubgroup S).inv_mem hb0D)
    have ha_eq : a0 = y * b0⁻¹ := by
      calc
        a0 = (a0 * b0) * b0⁻¹ := by simp [mul_assoc]
        _ = y * b0⁻¹ := by rw [← hy_eq]
    simpa [ha_eq] using h
  have ha0Bot : a0 ∈ (⊥ : Subgroup G) :=
    hcompS.2.2.2.le_bot ⟨ha0D, ha0W1⟩
  have ha0_one : a0 = 1 := by simpa using ha0Bot
  have hy_eq_b0 : y = b0 := by
    rw [hy_eq, ha0_one]
    simp
  simpa [hy_eq_b0] using hb0W2

public theorem theorem_8_9
    {G : Type u} [Group G] [Finite G]
    (W W1 W2 S T SF TF U W2S : Subgroup G) :
    theorem_8_9_statement W W1 W2 S T SF TF U W2S := by
  dsimp [theorem_8_9_statement]
  intro hcase hP
  rcases hcase with
    ⟨hprod, hWcyc, hW1ne, hW2ne, hnormW, _hSmax, _hTmax, _hSF, _hTF,
      hSeq, _hTeq, hSdisj, _hTdisj, hST, _hTypeII, _hSType, _hTType, _hcover⟩
  have hW_le_S : W ≤ S := by
    intro x hxW
    have hxST : x ∈ S ⊓ T := by
      simpa [hST] using hxW
    exact hxST.1
  have hcompS : section12ComplementIn S (ambientDerivedSubgroup S) W1 :=
    ⟨section15_ambientDerived_le,
      hprod.1.trans hW_le_S, hSeq, hSdisj⟩
  have hW2_le_D : W2 ≤ ambientDerivedSubgroup S :=
    caseB_W2_le_ambientDerived_S
      (W := W) (W1 := W1) (W2 := W2) (S := S)
      hprod hWcyc hW_le_S hcompS
  have hW2_le_W2S : W2 ≤ W2S :=
    caseB_W2_le_typeP_W2
      (W := W) (W1 := W1) (W2 := W2) (S := S) (SF := SF) (U := U)
      (W2S := W2S) hprod hW1ne hW2_le_D hP
  have hW2S_le_W2 : W2S ≤ W2 :=
    caseB_W2S_le_W2
      (W := W) (W1 := W1) (W2 := W2) (S := S) (SF := SF) (U := U)
      (W2S := W2S) hprod hWcyc hW1ne hW2ne hnormW hcompS hW2_le_D
      hW2_le_W2S hP
  exact le_antisymm hW2_le_W2S hW2S_le_W2

end CFSG.Section8
