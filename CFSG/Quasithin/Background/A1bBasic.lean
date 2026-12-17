module

public import CFSG.Quasithin.Background.TwoReduced
public import CFSG.Assembly.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits

variable {G : Type*} [Group G]

@[expose] def IsSylowIn (p : ℕ) (P H : Subgroup G) : Prop :=
  P ≤ H ∧ IsPGroup p P ∧ ¬ p ∣ P.relIndex H

namespace IsSylowIn

variable {p : ℕ} {P H : Subgroup G}

theorem le (h : IsSylowIn p P H) : P ≤ H := h.1

theorem isPGroup (h : IsSylowIn p P H) : IsPGroup p P := h.2.1

theorem not_dvd_relIndex (h : IsSylowIn p P H) : ¬ p ∣ P.relIndex H := h.2.2

@[expose] noncomputable def toSylow [Fact p.Prime] (h : IsSylowIn p P H) : Sylow p H :=
  (h.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe h.le).symm).toSylow h.not_dvd_relIndex

@[simp] theorem coe_toSylow [Fact p.Prime] (h : IsSylowIn p P H) :
    (h.toSylow : Subgroup H) = P.subgroupOf H := rfl

theorem le_of_normal [Fact p.Prime] (h : IsSylowIn p P H) {N : Subgroup G} (hNH : N ≤ H)
    (hN : (N.subgroupOf H).Normal) (hp : IsPGroup p N) : N ≤ P := by
  have hp' : IsPGroup p (N.subgroupOf H) :=
    hp.of_equiv (Subgroup.subgroupOfEquivOfLe hNH).symm
  have := hp'.le_sylow_of_normal h.toSylow
  intro x hx
  have hxH : x ∈ H := hNH hx
  have h1 : (⟨x, hxH⟩ : H) ∈ N.subgroupOf H := hx
  exact this h1

end IsSylowIn

theorem exists_isSylowIn_ge [Finite G] (p : ℕ) [Fact p.Prime] {H P : Subgroup G} (hPH : P ≤ H)
    (hP : IsPGroup p P) : ∃ S : Subgroup G, IsSylowIn p S H ∧ P ≤ S := by
  have hP' : IsPGroup p (P.subgroupOf H) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  obtain ⟨Q, hQ⟩ := hP'.exists_le_sylow
  have hQS : (Q : Subgroup H).map H.subtype ⊓ H = (Q : Subgroup H).map H.subtype :=
    inf_eq_left.2 (Subgroup.map_subtype_le _)
  have hsub : ((Q : Subgroup H).map H.subtype).subgroupOf H = (Q : Subgroup H) := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.subtype_apply]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  refine ⟨(Q : Subgroup H).map H.subtype, ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, ?_⟩, ?_⟩
  · change ¬ p ∣ (((Q : Subgroup H).map H.subtype).subgroupOf H).index
    rw [hsub]
    exact Sylow.not_dvd_index Q
  · intro x hx
    refine ⟨⟨x, hPH hx⟩, hQ ?_, rfl⟩
    exact hx

@[expose] def opResidual (p : ℕ) (A : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ A ∧ (orderOf x).Coprime p}

theorem opResidual_le (p : ℕ) (A : Subgroup G) : opResidual p A ≤ A := by
  rw [opResidual, Subgroup.closure_le]
  exact fun x hx => hx.1

theorem mem_opResidual_of_coprime {p : ℕ} {A : Subgroup G} {x : G} (hx : x ∈ A)
    (hc : (orderOf x).Coprime p) : x ∈ opResidual p A :=
  Subgroup.subset_closure ⟨hx, hc⟩

theorem opResidual_normal (p : ℕ) (A : Subgroup G) : ((opResidual p A).subgroupOf A).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  have key : ∀ y ∈ opResidual p A, (g : G) * y * (g : G)⁻¹ ∈ opResidual p A := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      refine mem_opResidual_of_coprime (A.mul_mem (A.mul_mem g.2 hy.1) (A.inv_mem g.2)) ?_
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
      exact hy.2
    | one => simp
    | mul y z _ _ ihy ihz =>
      simpa [mul_assoc] using (opResidual p A).mul_mem ihy ihz
    | inv y _ ih =>
      simpa [mul_assoc] using (opResidual p A).inv_mem ih
  simpa [mul_assoc] using key _ hx

theorem exists_pow_mem_opResidual [Finite G] {p : ℕ} [hp : Fact p.Prime] {A : Subgroup G} {x : G}
    (hx : x ∈ A) : ∃ k : ℕ, x ^ p ^ k ∈ opResidual p A := by
  obtain ⟨k, m, hm, hdecomp⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.out.ne_one
  refine ⟨k, mem_opResidual_of_coprime (A.pow_mem hx _) ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero k hp.out.ne_zero) ⟨m, hdecomp⟩, hdecomp,
    Nat.mul_div_cancel_left _ (pow_pos hp.out.pos k)]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm).symm

theorem opResidual_le_of_pow_mem {p : ℕ} {A N : Subgroup G}
    (h : ∀ x ∈ A, ∃ k : ℕ, x ^ p ^ k ∈ N) : opResidual p A ≤ N := by
  rw [opResidual, Subgroup.closure_le]
  rintro x ⟨hxA, hxc⟩
  obtain ⟨k, hk⟩ := h x hxA
  have hcop : (p ^ k).Coprime (orderOf x) := (Nat.Coprime.pow_right k hxc).symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hm]
  exact N.pow_mem hk m

theorem IsSylowIn.card_eq [Finite G] {p : ℕ} [Fact p.Prime] {P H : Subgroup G}
    (h : IsSylowIn p P H) : Nat.card P = p ^ (Nat.card H).factorization p := by
  have h1 := Sylow.card_eq_multiplicity h.toSylow
  rw [IsSylowIn.coe_toSylow] at h1
  rw [← h1]
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv).symm

theorem isSylowIn_of_card_eq [Finite G] {p : ℕ} [hp : Fact p.Prime] {P H : Subgroup G}
    (hPH : P ≤ H) (hc : Nat.card P = p ^ (Nat.card H).factorization p) : IsSylowIn p P H := by
  refine ⟨hPH, IsPGroup.of_card hc, ?_⟩
  intro hdvd
  have h1 := Subgroup.relIndex_mul_card (H := P) (K := H)
  rw [inf_eq_left.2 hPH, hc] at h1
  have hHpos : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have h2 : p ^ ((Nat.card H).factorization p + 1) ∣ Nat.card H := by
    have h3 : p ^ ((Nat.card H).factorization p + 1) ∣
        P.relIndex H * p ^ (Nat.card H).factorization p := by
      rw [pow_succ']
      exact mul_dvd_mul hdvd dvd_rfl
    exact h3.trans (dvd_of_eq h1)
  have := (hp.out.pow_dvd_iff_le_factorization hHpos).1 h2
  omega

theorem card_inf_normal_of_sylow {H : Type*} [Group H] [Finite H] {p : ℕ} [hp : Fact p.Prime]
    (Q N : Subgroup H) [N.Normal] (hQ : Nat.card Q = p ^ (Nat.card H).factorization p) :
    Nat.card (N ⊓ Q : Subgroup H) = p ^ (Nat.card N).factorization p := by
  set m := (Nat.card H).factorization p with hm
  set v := (Nat.card N).factorization p with hv
  have hr1 := Subgroup.relIndex_mul_card (H := N) (K := Q)
  have hr2 : N.relIndex (Q ⊔ N) = N.relIndex Q := Subgroup.relIndex_sup_right Q N
  have hr3 := Subgroup.relIndex_mul_card (H := N) (K := Q ⊔ N)
  rw [inf_eq_left.2 le_sup_right, hr2] at hr3
  rw [hQ] at hr1
  have hbp : IsPGroup p (N ⊓ Q : Subgroup H) :=
    (IsPGroup.of_card hQ).to_le (inf_le_right : N ⊓ Q ≤ Q)
  obtain ⟨e, he⟩ := (IsPGroup.iff_card).1 hbp
  have hrd : N.relIndex Q ∣ p ^ m := ⟨Nat.card (N ⊓ Q : Subgroup H), hr1.symm⟩
  obtain ⟨j, hj, hrj⟩ := (Nat.dvd_prime_pow hp.out).1 hrd
  rw [hrj, he, ← pow_add] at hr1
  have hje : j + e = m := Nat.pow_right_injective hp.out.two_le hr1
  have hdvdH : Nat.card (Q ⊔ N : Subgroup H) ∣ Nat.card H := Subgroup.card_subgroup_dvd_card _
  have hpv : p ^ v ∣ Nat.card N := (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').2 le_rfl
  have hA : p ^ (j + v) ∣ Nat.card (Q ⊔ N : Subgroup H) := by
    rw [← hr3, hrj, pow_add]
    exact mul_dvd_mul_left _ hpv
  have h1' : j + v ≤ m :=
    (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 (hA.trans hdvdH)
  have hbN : p ^ e ∣ Nat.card N := by
    rw [← he]
    exact Subgroup.card_dvd_of_le inf_le_left
  have h2' : e ≤ v := (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hbN
  have : e = v := by omega
  rw [he, this]

theorem IsSylowIn.inf_normal [Finite G] {p : ℕ} [hp : Fact p.Prime] {P H : Subgroup G}
    (h : IsSylowIn p P H) {N : Subgroup G} (hNH : N ≤ H) (hN : (N.subgroupOf H).Normal) :
    IsSylowIn p (P ⊓ N) N := by
  have hcard := h.card_eq
  have hQ : Nat.card (P.subgroupOf H) = p ^ (Nat.card H).factorization p := by
    rw [← hcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv
  have key := card_inf_normal_of_sylow (p := p) (P.subgroupOf H) (N.subgroupOf H) hQ
  refine isSylowIn_of_card_eq inf_le_right ?_
  have e1 : Nat.card (P ⊓ N : Subgroup G) =
      Nat.card ((N.subgroupOf H) ⊓ (P.subgroupOf H) : Subgroup H) := by
    have e0 : ((P ⊓ N).subgroupOf H) = (N.subgroupOf H) ⊓ (P.subgroupOf H) := by
      ext x
      simp [Subgroup.mem_subgroupOf, and_comm]
    rw [← e0]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans h.le)).toEquiv).symm
  have e2 : Nat.card (N.subgroupOf H) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv
  rw [e1, key, e2]

theorem exists_mul_eq_of_pow_mem [Finite G] {p : ℕ} [Fact p.Prime] {D N S : Subgroup G}
    (hN : (N.subgroupOf D).Normal) (hq : ∀ x ∈ D, ∃ k : ℕ, x ^ p ^ k ∈ N)
    (hS : IsSylowIn p S D) : ∀ x ∈ D, ∃ s ∈ S, ∃ n ∈ N, x = s * n := by
  intro x hx
  let π : D →* D ⧸ N.subgroupOf D := QuotientGroup.mk' (N.subgroupOf D)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let P' : Sylow p (D ⧸ N.subgroupOf D) := hS.toSylow.mapSurjective hπ
  have htop : IsPGroup p (⊤ : Subgroup (D ⧸ N.subgroupOf D)) := by
    intro y
    obtain ⟨z, hz⟩ := hπ y.1
    obtain ⟨k, hk⟩ := hq z z.2
    refine ⟨k, ?_⟩
    apply Subtype.ext
    change (y.1) ^ p ^ k = 1
    rw [← hz, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (by simpa [Subgroup.mem_subgroupOf] using hk)
  have hle : (P'.toSubgroup : Subgroup (D ⧸ N.subgroupOf D)) = ⊤ :=
    P'.maximal_isPGroup.eq_of_le htop le_top
  have hmem : π ⟨x, hx⟩ ∈ P'.toSubgroup := by
    rw [hle]
    exact Subgroup.mem_top _
  have hmem' : π ⟨x, hx⟩ ∈ (hS.toSylow : Subgroup D).map π := hmem
  obtain ⟨s, hs, hsx⟩ := Subgroup.mem_map.1 hmem'
  have hsx' : s⁻¹ * ⟨x, hx⟩ ∈ N.subgroupOf D := QuotientGroup.eq.1 hsx
  have hs' : (s : G) ∈ S := by
    have := hs
    rw [IsSylowIn.coe_toSylow, Subgroup.mem_subgroupOf] at this
    exact this
  refine ⟨(s : G), hs', (s : G)⁻¹ * x, ?_, by group⟩
  simpa [Subgroup.mem_subgroupOf] using hsx'

theorem pCoreOf_le_of_isSylowIn [Finite G] {p : ℕ} [Fact p.Prime] {K T : Subgroup G}
    (hT : IsSylowIn p T K) : pCoreOf p K ≤ T := by
  have : (pCore p K).Normal := CFSG.pCore_normal (p := p)
  have hle : pCore p K ≤ (hT.toSylow : Subgroup K) :=
    (CFSG.pCore_isPGroup (p := p)).le_sylow_of_normal hT.toSylow
  rintro _ ⟨y, hy, rfl⟩
  have hy' := hle hy
  rw [IsSylowIn.coe_toSylow, Subgroup.mem_subgroupOf] at hy'
  exact hy'

namespace A1b

@[expose] def conjSub (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem mem_conjSub_iff {g x : G} {H : Subgroup G} : x ∈ conjSub g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

theorem mem_conjSub_of_mem {g x : G} {H : Subgroup G} (hx : x ∈ H) : g * x * g⁻¹ ∈ conjSub g H :=
  ⟨x, hx, by simp [MulAut.conj_apply]⟩

theorem conjSub_mul (a b : G) (H : Subgroup G) : conjSub (a * b) H = conjSub a (conjSub b H) := by
  ext x
  simp only [mem_conjSub_iff, mul_inv_rev]
  simp [mul_assoc]

theorem conjSub_one (H : Subgroup G) : conjSub 1 H = H := by
  ext x
  simp [mem_conjSub_iff]

theorem conjSub_mono (g : G) {H K : Subgroup G} (h : H ≤ K) : conjSub g H ≤ conjSub g K :=
  Subgroup.map_mono h

theorem conjSub_le_conjSub_iff (g : G) {H K : Subgroup G} : conjSub g H ≤ conjSub g K ↔ H ≤ K := by
  refine ⟨fun h x hx => ?_, conjSub_mono g⟩
  have := h (mem_conjSub_of_mem (g := g) hx)
  rw [mem_conjSub_iff] at this
  simpa [mul_assoc] using this

theorem conjSub_inj (g : G) {H K : Subgroup G} : conjSub g H = conjSub g K ↔ H = K := by
  rw [le_antisymm_iff, le_antisymm_iff, conjSub_le_conjSub_iff, conjSub_le_conjSub_iff]

theorem conjSub_normalizer (g : G) (H : Subgroup G) :
    conjSub g (Subgroup.normalizer (H : Set G)) = Subgroup.normalizer (conjSub g H : Set G) :=
  Subgroup.map_equiv_normalizer_eq H (MulAut.conj g)

end A1b

@[expose] def twoReducedProduct (H : Subgroup G) : Subgroup G :=
  ⨆ (V : Subgroup G) (_ : IsTwoReducedIn H V), V

theorem le_twoReducedProduct {H V : Subgroup G} (hV : IsTwoReducedIn H V) :
    V ≤ twoReducedProduct H :=
  le_iSup₂_of_le V hV le_rfl

end CFSG.Quasithin

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem isSylowIn_sup_of_le_of_isSylowIn {T Y : Subgroup (MulAut W)} (hsyl : IsSylowIn 2 T Y)
    {K : Subgroup (MulAut W)} (hKY : K ≤ Y) : IsSylowIn 2 T (K ⊔ T) := by
  refine ⟨le_sup_right, hsyl.2.1, fun h => hsyl.2.2 ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex T (K ⊔ T) Y le_sup_right (sup_le hKY hsyl.1)]
  exact Dvd.dvd.mul_right h _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public lemma c8k_pCore_le_sylow {Γ : Type} [Group Γ] {S : Subgroup Γ}
    (hS : IsSylowIn 2 S ⊤) : CFSG.pCore 2 Γ ≤ S :=
  IsSylowIn.le_of_normal hS le_top ((CFSG.pCore_normal (p := 2) (G := Γ)).subgroupOf ⊤)
    (CFSG.pCore_isPGroup (p := 2) (G := Γ))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.E2.E22N.E111L.KMI
variable {G : Type} [Group G]

public theorem _root_.CFSG.CGT.PushingUpLit.BHS7.conjSub_inv_conjSub_self (g : G) (Z : Subgroup G) :
    A1b.conjSub g⁻¹ (A1b.conjSub g Z) = Z := by
  rw [← A1b.conjSub_mul, inv_mul_cancel, A1b.conjSub_one]

end CFSG.Quasithin.E2.E22N.E111L.KMI

namespace CFSG.Quasithin.Vol2.Ch11.SecE3
open CFSG.Quasithin
open CFSG.Quasithin.A1b
open scoped Pointwise
variable {X : Type*} [Group X]

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.conjSub_top' (g : X) : A1b.conjSub g (⊤ : Subgroup X) = ⊤ :=
  Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

end CFSG.Quasithin.Vol2.Ch11.SecE3

namespace CFSG.LocalAnalysis.UniquenessCase.UC6S846
open Subgroup
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.UniquenessCase.UC6S846

namespace CFSG.Quasithin.RonanE114
open CFSG.Open
open CFSG.Quasithin

public theorem quasithinIsSylowTwo_of_isSylowIn {G : Type} [Group G] {T : Subgroup G}
    (h : IsSylowIn 2 T ⊤) : quasithinIsSylowTwo T :=
  ⟨h.2.1, by
    have h2 : ¬ 2 ∣ T.relIndex ⊤ := h.2.2
    rwa [Subgroup.relIndex_top_right] at h2⟩

end CFSG.Quasithin.RonanE114

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin.A1b
variable {Γ : Type} [Group Γ]

public theorem _root_.CFSG.Quasithin.E2.E22N.plumb_conj_inf (g : Γ) (H K : Subgroup Γ) :
    conjSub g (H ⊓ K) = conjSub g H ⊓ conjSub g K :=
  Subgroup.map_inf _ _ _ (MulAut.conj g).injective

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin.A1b
variable {Γ : Type} [Group Γ]

public theorem _root_.CFSG.Quasithin.RonanE111.wr_conjSub_sup (g : Γ) (H K : Subgroup Γ) :
    conjSub g (H ⊔ K) = conjSub g H ⊔ conjSub g K :=
  Subgroup.map_sup _ _ _

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.Quasithin.E2.E22N
open scoped Pointwise commutatorElement
variable {Γ : Type} [Group Γ]

public theorem plumb_conj_le {H S : Subgroup Γ} {g : Γ} (hg : g ∈ H) (hS : S ≤ H) :
    A1b.conjSub g S ≤ H := by
  intro x hx
  have h1 := hS (A1b.mem_conjSub_iff.mp hx)
  have h2 : g * (g⁻¹ * x * g) * g⁻¹ ∈ H := H.mul_mem (H.mul_mem hg h1) (H.inv_mem hg)
  simpa [mul_assoc] using h2

end CFSG.Quasithin.E2.E22N

namespace CFSG.Quasithin.RonanE111
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem e2_sylow_subgroupOf_top {P S' : Subgroup G} (h : IsSylowIn 2 S' P) :
    IsSylowIn 2 (S'.subgroupOf P) ⊤ := by
  refine ⟨le_top, h.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe h.le).symm, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact h.not_dvd_relIndex

end CFSG.Quasithin.RonanE111

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.W19Aux.exists_conj_of_isSylowIn' {p : ℕ} [Fact p.Prime] {S S' H : Subgroup G}
    (hS : IsSylowIn p S H) (hS' : IsSylowIn p S' H) :
    ∃ h ∈ H, ∀ x : G, x ∈ S' ↔ h⁻¹ * x * h ∈ S := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (↥H) hS.toSylow hS'.toSylow
  have hg' : MulAut.conj g • (hS.toSylow : Subgroup H) = (hS'.toSylow : Subgroup H) := by
    rw [← Sylow.coe_subgroup_smul (g := g), hg]
  refine ⟨g, g.2, fun x => ?_⟩
  constructor
  · intro hx
    have hxH : x ∈ H := hS'.le hx
    have : (⟨x, hxH⟩ : H) ∈ (hS'.toSylow : Subgroup H) := hx
    rw [← hg', Subgroup.mem_smul_pointwise_iff_exists] at this
    obtain ⟨s, hs, hsx⟩ := this
    have : (g : G)⁻¹ * x * g = (s : G) := by
      have h2 : ((MulAut.conj g • s : H) : G) = x := congrArg Subtype.val hsx
      simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h2
      rw [← h2]; group
    rw [this]
    exact hs
  · intro hx
    have hxH : (g : G)⁻¹ * x * g ∈ H := hS.le hx
    have hxH' : x ∈ H := by
      have := H.mul_mem (H.mul_mem g.2 hxH) (H.inv_mem g.2)
      simpa [mul_assoc] using this
    have : (⟨x, hxH'⟩ : H) ∈ (hS'.toSylow : Subgroup H) := by
      rw [← hg', Subgroup.mem_smul_pointwise_iff_exists]
      refine ⟨⟨(g : G)⁻¹ * x * g, hxH⟩, hx, ?_⟩
      apply Subtype.ext
      simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    exact this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.E22S.UK1
open CFSG.Quasithin
open scoped MatrixGroups Matrix
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ASVolI.AppH.isSylowIn_of_le_aux {T M H : Subgroup G} (hT : IsSylowIn 2 T H) (hTM : T ≤ M) (hMH : M ≤ H) :
    IsSylowIn 2 T M := by
  refine ⟨hTM, hT.isPGroup, fun hdvd => hT.not_dvd_relIndex ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex T M H hTM hMH]
  exact Dvd.dvd.mul_right hdvd _

end CFSG.Quasithin.E22S.UK1

namespace CFSG.Quasithin.RonanE42.Gen
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.ASInputs.isSylowIn_of_le_top {T H : Subgroup G} (hT : IsSylowIn 2 T ⊤) (hTH : T ≤ H) : IsSylowIn 2 T H := by
  have hdiv : T.relIndex H ∣ T.relIndex ⊤ :=
    ⟨_, (Subgroup.relIndex_mul_relIndex T H ⊤ hTH le_top).symm⟩
  exact ⟨hTH, hT.isPGroup, fun h => hT.not_dvd_relIndex (h.trans hdiv)⟩

end CFSG.Quasithin.RonanE42.Gen

namespace CFSG.Quasithin.E1
open CFSG.Quasithin.A1b
variable {G : Type*} [Group G]

public theorem conjSub_inv_left_cancel (g : G) (X : Subgroup G) :
    conjSub g⁻¹ (conjSub g X) = X := by
  rw [← conjSub_mul, inv_mul_cancel, conjSub_one]

end CFSG.Quasithin.E1

namespace CFSG.Quasithin.E1
open CFSG.Quasithin.A1b
variable {G : Type*} [Group G]

public theorem conjSub_inv_right_cancel (g : G) (X : Subgroup G) :
    conjSub g (conjSub g⁻¹ X) = X := by
  rw [← conjSub_mul, mul_inv_cancel, conjSub_one]

end CFSG.Quasithin.E1

namespace CFSG.Quasithin.H13.L34Br
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.wc819sa_isSylowIn_two_of_le {P Q H : Subgroup G} (hP : IsSylowIn 2 P H) (hPQ : P ≤ Q)
    (hQH : Q ≤ H) (hQ : IsPGroup 2 Q) : IsSylowIn 2 Q H :=
  ⟨hQH, hQ, fun h2 => hP.2.2 (h2.trans (Subgroup.relIndex_dvd_of_le_left H hPQ))⟩

end CFSG.Quasithin.H13.L34Br

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isSylowIn_restrict {p : ℕ} {P A B : Subgroup G} (hP : IsSylowIn p P B)
    (hPA : P ≤ A) (hAB : A ≤ B) : IsSylowIn p P A := by
  refine ⟨hPA, hP.isPGroup, fun hdvd => hP.not_dvd_relIndex ?_⟩
  rw [← Subgroup.relIndex_mul_relIndex P A B hPA hAB]
  exact hdvd.mul_right _

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup

public theorem exists_sylow_eq_of_isSylowIn_top {M : Type} [Group M] [Finite M] {S : Subgroup M}
    (hS : IsSylowIn 2 S (⊤ : Subgroup M)) : ∃ P : Sylow 2 M, (P : Subgroup M) = S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hS.isPGroup.toSylow ?_, IsPGroup.toSylow_coe _ _⟩
  have := hS.not_dvd_relIndex
  rwa [Subgroup.relIndex_top_right] at this

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.A1b
open CFSG.Quasithin.A1b
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.conjSub_sup' (g : G) (H K : Subgroup G) :
    conjSub g (H ⊔ K) = conjSub g H ⊔ conjSub g K := Subgroup.map_sup _ _ _

end CFSG.Quasithin.A1b

namespace CFSG.GroupTheory
open CFSG.Quasithin
open scoped Pointwise

public theorem exists_mem_map_conj_eq_of_isSylowIn {G : Type*} [Group G] [Finite G]
    {L T₁ T : Subgroup G} (h₁ : IsSylowIn 2 T₁ L) (h : IsSylowIn 2 T L) :
    ∃ l ∈ L, T = T₁.map (MulAut.conj l).toMonoidHom := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (↥L) h₁.toSylow h.toSylow
  refine ⟨g, g.2, ?_⟩
  have e : ∀ {P : Subgroup G}, P ≤ L → (P.subgroupOf L).map L.subtype = P := fun hP => by
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hP]
  have hsm : ((g • h₁.toSylow : Sylow 2 ↥L) : Subgroup ↥L) =
      (h₁.toSylow : Subgroup ↥L).map (MulAut.conj g).toMonoidHom := by
    ext x
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
    rfl
  rw [← e h.le, ← IsSylowIn.coe_toSylow h, ← hg, hsm, IsSylowIn.coe_toSylow, Subgroup.map_map,
    ← e h₁.le, Subgroup.map_map]
  congr 1
  ext x
  simp

end CFSG.GroupTheory

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem le_of_isSylowIn_of_le {H S T : Subgroup G} (hS : IsSylowIn 2 S H) (hST : S ≤ T)
    (hTH : T ≤ H) (hT : IsPGroup 2 T) : T ≤ S := by
  have h1 : S.relIndex T * T.relIndex H = S.relIndex H :=
    Subgroup.relIndex_mul_relIndex S T H hST hTH
  have hodd : ¬ 2 ∣ S.relIndex T := fun hd =>
    hS.not_dvd_relIndex (h1 ▸ Dvd.dvd.mul_right hd _)
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 hT
  have hdvd : S.relIndex T ∣ 2 ^ n := hn ▸ Subgroup.relIndex_dvd_card (H := S) (K := T)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hk0 : k = 0 := by
    by_contra hk0
    exact hodd (hk ▸ dvd_pow_self 2 hk0)
  exact Subgroup.relIndex_eq_one.1 (by rw [hk, hk0, pow_zero])

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.CGT.PushingUpLit.BHS.FourTwoTools
open CFSG.Quasithin
open CFSG.Quasithin.A1b
variable {Γ : Type*} [Group Γ]

public theorem mem_normalizer_of_conjSub_le {a : Γ} {H : Subgroup Γ} (h₁ : conjSub a H ≤ H)
    (h₂ : conjSub a⁻¹ H ≤ H) : a ∈ Subgroup.normalizer (H : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => h₁ (mem_conjSub_of_mem hx), fun hx => ?_⟩
  have := h₂ (mem_conjSub_of_mem (g := a⁻¹) hx)
  simpa [mul_assoc] using this

end CFSG.CGT.PushingUpLit.BHS.FourTwoTools

namespace CFSG.CGT.PushingUpLit.BHS.FourOneTools
open CFSG.Quasithin
open CFSG.Quasithin.A1b
open scoped Pointwise
variable {Γ : Type*} [Group Γ]

public theorem mem_normalizer_of_conjSub_eq {g : Γ} {H : Subgroup Γ} (h : conjSub g H = H) :
    g ∈ Subgroup.normalizer (H : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have := mem_conjSub_of_mem (g := g) hx
    rwa [h] at this
  · intro hx
    have h1 : g * x * g⁻¹ ∈ conjSub g H := by rw [h]; exact hx
    rw [mem_conjSub_iff] at h1
    simpa [mul_assoc] using h1

end CFSG.CGT.PushingUpLit.BHS.FourOneTools

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin
open CFSG.Quasithin.A1b
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem conjSub_eq_of_mem_normalizer {m : Γ} {S : Subgroup Γ}
    (hm : m ∈ Subgroup.normalizer (S : Set Γ)) : conjSub m S = S := by
  ext x
  rw [mem_conjSub_iff]
  have := (Subgroup.mem_normalizer_iff.mp hm (m⁻¹ * x * m))
  simpa [mul_assoc] using this

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.Quasithin.H13.NQCore
open Subgroup
open CFSG.Quasithin
variable {B : Type*} {G : Type*} [Group B] [Group G] {φ : B →* G}

public theorem isSylowIn_map (hφ : Function.Injective φ) {p : ℕ} {P Q : Subgroup B}
    (h : IsSylowIn p P Q) : IsSylowIn p (P.map φ) (Q.map φ) := by
  refine ⟨map_mono h.1, h.2.1.of_equiv (P.equivMapOfInjective φ hφ), ?_⟩
  rw [relIndex_map_map_of_injective P Q hφ]
  exact h.2.2

end CFSG.Quasithin.H13.NQCore

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin.A1b
variable {Γ : Type} [Group Γ]

public theorem _root_.CFSG.CGT.PushingUpLit.BHS7.OMS.card_conjSub_eq (g : Γ) (H : Subgroup Γ) : Nat.card (conjSub g H) = Nat.card H :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.Quasithin.Vol2.Ch11.SecU1
open CFSG.Open
open CFSG.Quasithin
open CFSG.Quasithin.A1b
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_conjSub {A : Subgroup G} (hA : IsElemAbelian 2 A) (g : G) :
    IsElemAbelian 2 (A1b.conjSub g A) := by
  refine ⟨⟨⟨fun x y => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a, ha, hax⟩ := x.2
    obtain ⟨b, hb, hby⟩ := y.2
    have h := congrArg Subtype.val (hA.1.is_comm.comm (⟨a, ha⟩ : A) ⟨b, hb⟩)
    simp only [Subgroup.coe_mul] at h ⊢
    rw [← hax, ← hby, ← map_mul, h, map_mul]
  · obtain ⟨a, ha, rfl⟩ := hx
    rw [← map_pow, hA.2 a ha, map_one]

end CFSG.Quasithin.Vol2.Ch11.SecU1
