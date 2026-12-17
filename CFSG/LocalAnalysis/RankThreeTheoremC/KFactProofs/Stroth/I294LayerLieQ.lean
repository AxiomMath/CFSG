module

public import CFSG.HardMathSupport.Solomon.Coordinator.I25_3Defs
import CFSG.HardMathSupport.Solomon.Coordinator.B3FamPC
import CFSG.HardMathSupport.Timmesfeld.Proving.GLAPPrimeCoreBasics
import CFSG.HardMathSupport.Timmesfeld.Proving.GLAPrimeCoreCentralizer
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.HardMathSupport.Solomon.LocalBalance.Components
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Vol2.Ch10SecKGA318

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3

open CFSG CFSG.Open Subgroup

theorem isChevOfChar_of_characteristic {L : Type} [Group L] {d : TauCeti.ValidLieTypeIndex}
    {p : ℕ} (hd : d.1.characteristic = p) (e : L ≃* (TauCeti.CFSGIndex.lie d).Group) :
    CFSG.HardMathSupport.Solomon.Coordinator.IsChevOfChar p L :=
  ⟨d, isChevIndexOfChar_of_lieIndexChar' (by rw [HardMathSupport.Solomon.Coordinator.YS08.LieQ.lieIndexChar_eq_characteristic, hd]), ⟨e⟩⟩

section Constrained

variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
private theorem pow_eq_one_of_mem_pCoreOf {p : ℕ} {N : Subgroup Y} {x : Y}
    (hx : x ∈ CFSG.Open.pCoreOf p N) : ∃ k : ℕ, x ^ p ^ k = 1 := by
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
  obtain ⟨k, hk⟩ := CFSG.pCore_isPGroup (p := p) (G := ↥N) ⟨y, hy⟩
  refine ⟨k, ?_⟩
  have h2 : y ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
  simpa using congrArg N.subtype h2

theorem glaPPrimeCoreOf_eq_bot_of_constrained {p : ℕ} (hp : p.Prime) {N : Subgroup Y}
    (hc : ∀ x ∈ N, (∀ r ∈ CFSG.Open.pCoreOf p N, x * r = r * x) → x ∈ CFSG.Open.pCoreOf p N) :
    GLAPPrimeCoreOf p N = ⊥ := by
  have hPN : CFSG.Open.pCoreOf p N ≤ N := Subgroup.map_subtype_le _
  have hcomm : ∀ m ∈ GLAPPrimeCoreOf p N, ∀ x ∈ CFSG.Open.pCoreOf p N, m * x = x * m := by
    intro m hm x hx
    have hmN : m ∈ N := CFSG.HardMathSupport.Timmesfeld.Proving.GLAPPrimeCoreOf_le N hm
    have hxN : x ∈ N := hPN hx
    have hc1 : m * x * m⁻¹ * x⁻¹ ∈ GLAPPrimeCoreOf p N := by
      have h1 : x * m⁻¹ * x⁻¹ ∈ GLAPPrimeCoreOf p N :=
        CFSG.HardMathSupport.Timmesfeld.Proving.GLAPPrimeCoreOf_conj_mem x hxN _
          ((GLAPPrimeCoreOf p N).inv_mem hm)
      have h2 := (GLAPPrimeCoreOf p N).mul_mem hm h1
      simpa only [mul_assoc] using h2
    have hc2 : m * x * m⁻¹ * x⁻¹ ∈ CFSG.Open.pCoreOf p N :=
      (CFSG.Open.pCoreOf p N).mul_mem (ASVolI.burnsideF48_pCoreOf_conj hmN hx)
        ((CFSG.Open.pCoreOf p N).inv_mem hx)
    obtain ⟨k, hk⟩ := pow_eq_one_of_mem_pCoreOf hc2
    have hcop :=
      CFSG.HardMathSupport.Timmesfeld.Proving.orderOf_coprime_of_mem_GLAPPrimeCoreOf hp hc1
    have hone : orderOf (m * x * m⁻¹ * x⁻¹) = 1 :=
      Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hcop) (orderOf_dvd_of_pow_eq_one hk)
    have key : m * x * m⁻¹ * x⁻¹ = 1 := orderOf_eq_one_iff.1 hone
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 key)
  have hMP : GLAPPrimeCoreOf p N ≤ CFSG.Open.pCoreOf p N := fun m hm =>
    hc m (CFSG.HardMathSupport.Timmesfeld.Proving.GLAPPrimeCoreOf_le N hm)
      (fun r hr => hcomm m hm r hr)
  rw [eq_bot_iff]
  intro m hm
  obtain ⟨k, hk⟩ := pow_eq_one_of_mem_pCoreOf (hMP hm)
  have hcop :=
    CFSG.HardMathSupport.Timmesfeld.Proving.orderOf_coprime_of_mem_GLAPPrimeCoreOf hp hm
  have hone : orderOf m = 1 :=
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k hcop) (orderOf_dvd_of_pow_eq_one hk)
  exact Subgroup.mem_bot.2 (orderOf_eq_one_iff.1 hone)

theorem glaPLayer_eq_bot_of_constrained {p : ℕ} (hp : p.Prime) {N H : Subgroup Y}
    (hHN : H ≤ N) (hn : (H.subgroupOf N).Normal)
    (hc : ∀ x ∈ N, (∀ r ∈ CFSG.Open.pCoreOf p N, x * r = r * x) → x ∈ CFSG.Open.pCoreOf p N) :
    GLAPLayer p H = ⊥ := by
  have hON : GLAPPrimeCoreOf p N = ⊥ := glaPPrimeCoreOf_eq_bot_of_constrained hp hc
  have hOH : GLAPPrimeCoreOf p H = ⊥ := by
    have h1 := CFSG.HardMathSupport.Solomon.LocalBalance.glaPPrimeCoreOf_le_of_normal_aux p hHN hn
    rw [hON] at h1
    exact le_bot_iff.1 h1
  have hPN : CFSG.Open.pCoreOf p N ≤ N := Subgroup.map_subtype_le _
  have hPnorm : ((CFSG.Open.pCoreOf p N).subgroupOf N).Normal :=
    ⟨fun x hx g => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      simpa using ASVolI.burnsideF48_pCoreOf_conj g.2 hx⟩
  have hNP : N ≤ Subgroup.normalizer (CFSG.Open.pCoreOf p N : Set Y) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hPN).1 hPnorm
  refine eq_bot_iff.2 (sSup_le fun J hJ => ?_)
  have hJ' : GLAPComponent p H J := hJ
  exfalso
  have hJH : J ≤ H := hJ'.1
  have hsnJH : CFSG.Open.IsSubnormal J H := hJ'.2.1
  have hJq : CFSG.Open.IsQuasisimple ↥J :=
    CFSG.HardMathSupport.Solomon.Coordinator.isQuasisimple_of_glaPComponent_of_comm hp hJ'
      (fun g _ o ho => by
        rw [hOH, Subgroup.mem_bot] at ho
        rw [ho, one_mul, mul_one])
  have hsnHN : CFSG.Open.IsSubnormal H N :=
    CFSG.Open.IsSubnormal.step hHN hn (CFSG.Open.IsSubnormal.refl N)
  have hJN : J ≤ N := hJH.trans hHN
  have hcompN : CFSG.Assembly.IsComponentOf J N :=
    CFSG.Assembly.isComponentOf_iff_open.2
      ⟨hJN, CFSG.Open.IsSubnormal.trans hsnJH hsnHN, hJq⟩
  have hJP : J ≤ CFSG.Open.pCoreOf p N := by
    rcases comp_le_or_commute_aux hcompN hPN hNP with h | h
    · exact h
    · intro j hj
      have hjc : j ∈ Subgroup.centralizer (CFSG.Open.pCoreOf p N : Set Y) :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer.1 h) hj
      exact hc j (hJN hj) (fun r hr => ((Subgroup.mem_centralizer_iff.1 hjc) r hr).symm)
  have hJp : IsPGroup p ↥J := by
    intro g
    obtain ⟨k, hk⟩ := pow_eq_one_of_mem_pCoreOf (hJP g.2)
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent ↥J := hJp.isNilpotent
  have : Group.IsPerfect ↥J := ⟨hJq.1⟩
  have : Nontrivial ↥J := CFSG.ComponentClassification.Quasisimple.nontrivial hJq
  exact Group.IsPerfect.not_isSolvable (↥J) inferInstance

end Constrained

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.Bal3
