module

public import CFSG.LocalAnalysis.StandardType.GGQ2S08RoNPerm
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection6.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Gorenstein.Chapter8_2
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.NormalizerLeNormalizerCentralizer
public import CFSG.GroupTheory.CoprimeActionSupport.NormalSubgroupSylowJoin
public import CFSG.LocalAnalysis.StandardType.GGQ2S08RoNFullDiagonal
public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.StandardType.E6QTwo

open CFSG.Assembly CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.RankThree.PartOne.KCUnitaryModel (idGram)
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {K : Type} [Field K] [Finite K] {n : ℕ}
variable {Bs L : Subgroup G} {x : G}

@[expose] noncomputable def e6QTwoNNormAction
    (θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1))) :
    ↥(Subgroup.normalizer (L : Set G)) →*
      MulAut (LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1))) :=
  (MulAut.congr θ).toMonoidHom.comp
    ((e6QTwoQuotCenterAutHom L).comp (Subgroup.normalizerMonoidHom L))

omit [Finite G] [Finite K] in
theorem e6QTwoNNormAction_apply
    (θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1)))
    (g : ↥(Subgroup.normalizer (L : Set G))) :
    e6QTwoNNormAction θ g =
      (MulAut.congr θ) (e6QTwoQuotCenterAutHom L
        (Subgroup.normalizerMonoidHom L g)) := rfl

omit [Finite G] [Finite K] in
private theorem e6QTwoNNormAction_mk
    (θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1)))
    (g : ↥(Subgroup.normalizer (L : Set G))) (l : L) :
    e6QTwoNNormAction θ g (θ (QuotientGroup.mk' (Subgroup.center L) l)) =
      θ (QuotientGroup.mk' (Subgroup.center L)
        (Subgroup.normalizerMonoidHom L g l)) := by
  rw [e6QTwoNNormAction_apply, CFSG.mulAut_congr_apply_apply, e6QTwoQuotCenterAutHom_mk]

omit [Finite G] [Finite K] in
theorem e6QTwoNNormAction_of_mem_L
    (θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1)))
    (g : ↥L) :
    e6QTwoNNormAction θ ⟨g, Subgroup.le_normalizer g.2⟩ =
      e6QTwoNConjOnQuot θ g := by
  ext q
  obtain ⟨q', rfl⟩ := θ.surjective q
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) q'
  rw [e6QTwoNNormAction_mk, e6QTwoNConjOnQuot_mk]
  have h : (Subgroup.normalizerMonoidHom L ⟨g, Subgroup.le_normalizer g.2⟩) l =
      g * l * g⁻¹ := by
    apply Subtype.ext
    simp [Subgroup.normalizerMonoidHom_apply_apply_coe]
  rw [h]

omit [Finite G] in
omit [Finite G] [Finite K] in
theorem e6QTwoNNormAction_of_mem_Bs
    (θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1)))
    (hNL : Bs ≤ Subgroup.normalizer (L : Set G)) (b : Bs) :
    e6QTwoNNormAction θ ⟨b, hNL b.2⟩ = e6QTwoNFrameAction hNL θ b := by
  ext q
  obtain ⟨q', rfl⟩ := θ.surjective q
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) q'
  rw [e6QTwoNNormAction_mk, e6QTwoNFrameAction_apply]
  have h : (Subgroup.normalizerMonoidHom L ⟨b, hNL b.2⟩) l =
      ⟨(b : G) * (l : G) * (b : G)⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hNL b.2) (l : G)).mp l.2⟩ := by
    apply Subtype.ext
    simp [Subgroup.normalizerMonoidHom_apply_apply_coe]
  rw [h]


omit [Finite G] in
private theorem e6QTwoN_pow_three_mem
    (hZcop : Nat.Coprime 3 (Nat.card (Subgroup.center ↥L)))
    {z : G} (hzL : z ∈ L)
    (hzc : z ∈ Subgroup.centralizer (L : Set G)) {k : ℕ} (hz : z ^ 3 ^ k = 1) :
    z ∈ Bs := by
  have hzc' : (⟨z, hzL⟩ : ↥L) ∈ Subgroup.center ↥L := by
    rw [Subgroup.mem_center_iff]
    intro l
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp hzc l l.2
  have hdvd3 : orderOf z ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one hz
  have hdvdZ : orderOf z ∣ Nat.card (Subgroup.center ↥L) := by
    rw [Subgroup.orderOf_coe (⟨z, hzL⟩ : ↥L)]
    rw [Subgroup.orderOf_coe (⟨⟨z, hzL⟩, hzc'⟩ : Subgroup.center ↥L)]
    exact orderOf_dvd_natCard _
  have hcop : Nat.Coprime (3 ^ k) (Nat.card (Subgroup.center ↥L)) := hZcop.pow_left k
  have h1 : orderOf z = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd3 hdvdZ
  have hz1 : z = 1 := orderOf_eq_one_iff.mp h1
  rw [hz1]
  exact Subgroup.one_mem _

omit [Finite K] in
theorem e6QTwoNSylowIndex
    (hZcop : Nat.Coprime 3 (Nat.card (Subgroup.center ↥L)))
    (_hK : Nat.card K = 4) {x : G}
    (_θ : L ⧸ Subgroup.center L ≃* LargeEvenProj (LargeEvenSUGroup (Fin (n + 1)) K (2 ^ 1)))
    (_hperf : commutator ↥L = ⊤) (_hBs : IsElemAbelian 3 Bs) (_hx : x ∈ Bs)
    (_hBL : Bs ⊓ Subgroup.centralizer (L : Set G) = Subgroup.zpowers x)
    (_hstar : ∀ g ∈ Subgroup.centralizer (Bs : Set G), g ^ 3 = 1 → g ∈ Bs)
    (hNL : Bs ≤ Subgroup.normalizer (L : Set G)) :
    ¬ 3 ∣ (Bs.subgroupOf (Bs ⊔ (L ⊓ Subgroup.centralizer (L : Set G)))).index := by
  classical
  set Z : Subgroup G := L ⊓ Subgroup.centralizer (L : Set G)
  rw [e6QTwoN_index_eq (e6QTwoNNormalizesCenter hNL)]
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := ↥Z)
  have hPle : (P : Subgroup ↥Z) ≤ (Bs ⊓ Z).subgroupOf Z := by
    intro z hz
    rw [Subgroup.mem_subgroupOf]
    obtain ⟨k, hk⟩ := (P.isPGroup.exists_orderOf_dvd_pow (⟨z, hz⟩ : ↥P))
    have hzk : (z : G) ^ 3 ^ k = 1 := by
      have h1 : orderOf (z : ↥Z) ∣ 3 ^ k := by
        rw [← Subgroup.orderOf_mk (H := (P : Subgroup ↥Z)) z hz]
        exact hk
      have h2 : (z : ↥Z) ^ 3 ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp h1
      simpa using congrArg (fun w : ↥Z => (w : G)) h2
    refine ⟨e6QTwoN_pow_three_mem hZcop z.2.1 z.2.2 hzk, z.2⟩
  have hdvd : ((Bs ⊓ Z).subgroupOf Z).index ∣ (P : Subgroup ↥Z).index :=
    Subgroup.index_dvd_of_le hPle
  have h3 : ¬ 3 ∣ (P : Subgroup ↥Z).index := Sylow.not_dvd_index P
  exact fun h => h3 (h.trans hdvd)
