module

public import CFSG.HardMathSupport.Solomon.Proving.GLBCoreNormalizer
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma31Proof
public import CFSG.CGT.PushingUpLit.Transport
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15K37Split
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Vol2.Ch10SecKGA318

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K37H

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC.S15.K37 CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Solomon.Proving

variable {X : Type} [Group X] [Finite X]

theorem k37b_exists_scp {K E S : Subgroup X} (h : K37Setting X K E S) :
    ∃ B : Subgroup X, IsSCp 3 ⊤ B ∧ E ≤ B ∧ B ≤ Subgroup.normalizer (S : Set X) := by
  obtain ⟨B, hB, hEB⟩ := MovingAround.exists_isSCp_top_above h.elem
  refine ⟨B, hB, hEB, fun b hb => h.le_normalizer ?_⟩
  have hE1 : 1 ≤ CFSG.Open.pRank 3 E :=
    (RankThreeTheoremC.final62x_le_pRank (k := 2) (by norm_num) le_rfl h.elem (by rw [h.card]; norm_num)).trans'
      (by norm_num)
  exact MovingAround.Lemma1210.normalizer_le_GLBCore' (k := 1) le_rfl hE1 (GLTheoremA.S10.lemma103_le_normalizer_of_comm hB.2.1 hEB hb)

theorem k37b_card_le_autOrderIn {Y : Type} [Group Y] [Finite Y] {B K : Subgroup Y}
    (hBN : B ≤ Subgroup.normalizer (K : Set Y)) {A : Type} (f : A → Y) (hf : ∀ a, f a ∈ B)
    (hinj : ∀ a b, (f a)⁻¹ * f b ∈ Subgroup.centralizer (K : Set Y) → a = b) :
    Nat.card A ≤ autOrderIn B K := by
  have hB : B ⊓ Subgroup.normalizer (K : Set Y) = B := inf_of_le_left hBN
  have hinj' : Function.Injective fun a : A =>
      (QuotientGroup.mk (⟨f a, hf a⟩ : B) :
        B ⧸ (Subgroup.centralizer (K : Set Y)).subgroupOf B) := by
    intro a b hab
    exact hinj a b (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hab))
  have h4 := Nat.card_le_card_of_injective _ hinj'
  unfold autOrderIn
  rw [hB]
  exact h4

theorem k37b_coprime_card {K E S : Subgroup X} (h : K37Setting X K E S) :
    Nat.Coprime 3 (Nat.card S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := h.two.exists_card_eq
  rw [hn]
  exact Nat.Coprime.pow_right n (by norm_num)

theorem k37b_isKGroup {K E S : Subgroup X} (h : K37Setting X K E S) : CFSG.Open.IsKGroup X :=
  CFSG.AGLEmbedding.catalogSimpleSections_iff_isKGroup.1 h.catalog

theorem k37b_isComponentOf_top {K E S : Subgroup X} (h : K37Setting X K E S) :
    IsComponentOf K ⊤ :=
  haveI := h.normal
  ⟨le_top, IsSubnormal.step le_top (Subgroup.Normal.subgroupOf h.normal ⊤) (IsSubnormal.refl ⊤),
    k37b_isQuasisimple h⟩

theorem k37b_le_normalizer {K E S : Subgroup X} (h : K37Setting X K E S) (B : Subgroup X) :
    B ≤ Subgroup.normalizer (K : Set X) := by
  rw [Subgroup.normalizer_eq_top_iff.2 h.normal]
  exact le_top

theorem k37b_centralizes {K E S : Subgroup X} (h : K37Setting X K E S) {B : Subgroup X}
    (hBS : B ≤ Subgroup.normalizer (S : Set X)) (hB : IsStronglyBalancedIn 3 B K) :
    S ≤ Subgroup.centralizer (K : Set X) :=
  hB S (k37b_le_normalizer h S) (k37b_coprime_card h) (inf_le_left.trans hBS)

end CFSG.LocalAnalysis.RankThreeUC.S15.K37H

end
