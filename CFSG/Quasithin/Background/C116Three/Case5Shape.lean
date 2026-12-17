module

public import CFSG.Quasithin.Background.C116Three.L3Pair

import CFSG.Quasithin.Vol2.KGFactC31E8
import CFSG.Quasithin.H13.NQRigidWMGroups
import CFSG.Quasithin.Background.G64RealizeSec
public import CFSG.Quasithin.Background.B4ModelsIso
public import CFSG.Quasithin.EmptyFaithful.R3c23PairAFac
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
import CFSG.Shared.Quasithin.Background.Module_3

public section

namespace CFSG.Quasithin.C116Three

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin CFSG.Quasithin.R3c23 CFSG.Assembly.LowTwoRank

variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
private theorem fixer_of_inter {K K' : Subgroup (MulAut V)}
    (hcomm : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) (hint : commV K ⊓ commV K' = ⊥) :
    ∀ b ∈ K', ∀ w ∈ commV K, b w = w := by
  intro b hb w hw
  have h1 : b w * w⁻¹ ∈ commV K' := Subgroup.subset_closure ⟨b, hb, w, rfl⟩
  have h2 : b w * w⁻¹ ∈ commV K := mul_mem (commV_map_mem hcomm hb hw) (inv_mem hw)
  have h3 : b w * w⁻¹ ∈ commV K ⊓ commV K' := ⟨h2, h1⟩
  rw [hint, Subgroup.mem_bot] at h3
  exact mul_inv_eq_one.1 h3

private theorem false_of_comm_of_card {G : Type*} [Group G] [IsSimpleGroup G] [Finite G]
    (hG : Nat.card G = 168) (hcomm : ∀ g h : G, g * h = h * g) : False := by
  have : Fintype G := Fintype.ofFinite G
  have hdvd : 2 ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hG]; norm_num
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 hdvd
  have : (Subgroup.zpowers x).Normal :=
    ⟨fun n hn g => by
      have e : g * n * g⁻¹ = n := by rw [hcomm g n, mul_inv_cancel_right]
      rw [e]; exact hn⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top (Subgroup.zpowers x) with h | h
  · have hx1 : x = 1 := by
      have hmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
      rw [h] at hmem
      exact Subgroup.mem_bot.1 hmem
    rw [hx1, orderOf_one] at hx
    norm_num at hx
  · have h2 : Nat.card (Subgroup.zpowers x) = Nat.card G := by rw [h, Subgroup.card_top]
    rw [Nat.card_zpowers, hx, hG] at h2
    norm_num at h2

private def fixFreeSet (K : Subgroup (MulAut V)) (w : V) : Set V :=
  {x | x ∈ commV K ∧ x ≠ 1 ∧ x ≠ w}

private theorem fixFreeSet_ncard {K : Subgroup (MulAut V)} {w : V}
    (hcard : Nat.card ↥(commV K) = 2 ^ 3) (hw : w ∈ commV K) (hw1 : w ≠ 1) :
    Nat.card ↥(fixFreeSet K w) = 6 := by
  have h1 : fixFreeSet K w = (commV K : Set V) \ {1, w} := by
    ext x; simp [fixFreeSet]
  have h2 : ({1, w} : Set V) ⊆ (commV K : Set V) :=
    Set.insert_subset_iff.2 ⟨(commV K).one_mem, Set.singleton_subset_iff.2 hw⟩
  have h3 : (commV K : Set V).ncard = 8 := by
    rw [← Nat.card_coe_set_eq]; simpa using hcard
  rw [Nat.card_coe_set_eq, h1, Set.ncard_sdiff h2, h3, Set.ncard_pair (Ne.symm hw1)]

private theorem act_trivial_of_fixed {K : Subgroup (MulAut V)} [IsSimpleGroup ↥K]
    (hKc : Nat.card ↥K = 168) (hcard : Nat.card ↥(commV K) = 2 ^ 3) {w : V} (hw : w ∈ commV K)
    (hw1 : w ≠ 1) (hfix : ∀ g ∈ K, g w = w) : ∀ g ∈ K, ∀ y ∈ commV K, g y = y := by
  have hact : ∀ g ∈ K, ∀ x ∈ fixFreeSet K w, (g : MulAut V) x ∈ fixFreeSet K w := by
    intro g hg x hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    refine ⟨CGT.PushingUpLit.CGT6.commV_invariant_norm
      (fun y hy => K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg)) hx1, ?_, ?_⟩
    · intro h
      apply hx2
      exact (g : MulAut V).injective (by rw [h, map_one])
    · intro h
      apply hx3
      apply (g : MulAut V).injective
      rw [h, hfix g hg]
  let : MulAction K ↥(fixFreeSet K w) :=
    { smul := fun g x => ⟨(g : MulAut V) x.1, hact g g.2 x.1 x.2⟩
      one_smul := fun x => Subtype.ext rfl
      mul_smul := fun g h x => Subtype.ext rfl }
  have hfin : Nat.card ↥(fixFreeSet K w) = 6 := fixFreeSet_ncard hcard hw hw1
  rcases Subgroup.Normal.eq_bot_or_eq_top
    (MulAction.toPermHom K ↥(fixFreeSet K w)).ker with h | h
  · exfalso
    have hinj := (MonoidHom.ker_eq_bot_iff _).1 h
    have hdvd := Subgroup.card_dvd_of_injective _ hinj
    rw [hKc, Nat.card_perm, hfin] at hdvd
    norm_num [Nat.factorial] at hdvd
  · intro g hg y hy
    have hk : (⟨g, hg⟩ : K) ∈ (MulAction.toPermHom K ↥(fixFreeSet K w)).ker := by
      rw [h]; exact Subgroup.mem_top _
    have hperm := MonoidHom.mem_ker.1 hk
    have hact1 : ∀ x : ↥(fixFreeSet K w), (⟨g, hg⟩ : K) • x = x := fun x => by
      have := congrArg (fun σ : Equiv.Perm ↥(fixFreeSet K w) => σ x) hperm
      exact this
    by_cases h1 : y = 1
    · subst h1; exact map_one (g : MulAut V)
    by_cases h2 : y = w
    · subst h2; exact hfix g hg
    have hy' : y ∈ fixFreeSet K w := ⟨hy, h1, h2⟩
    have := congrArg Subtype.val (hact1 ⟨y, hy'⟩)
    exact this

private theorem no_fixed_of_SL3 {K : Subgroup (MulAut V)}
    (hK : Nonempty (↥K ≃* ↥(StatedSL 3 (ZMod 2)))) (hcard : Nat.card ↥(commV K) = 2 ^ 3)
    {w : V} (hw : w ∈ commV K) (hfix : ∀ g ∈ K, g w = w) : w = 1 := by
  by_contra hw1
  obtain ⟨e⟩ := hK
  have : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) :=
    CFSG.Quasithin.KGC31.E8.isSimpleGroup_statedSL3
  have : IsSimpleGroup ↥K := e.isSimpleGroup
  have : Finite ↥K := Finite.of_equiv _ e.toEquiv.symm
  have hKc : Nat.card ↥K = 168 := by
    rw [Nat.card_congr e.toEquiv, CFSG.Open.StatedAPI.card_statedSL_three_zmod_two]
  have htriv := act_trivial_of_fixed hKc hcard hw hw1 hfix
  exact false_of_comm_of_card hKc
    (fun g h => Subtype.ext (comm_of_act_trivial htriv g.1 g.2 h.1 h.2))

omit [Finite V] in
private theorem eq_of_le_simple {K L : Subgroup (MulAut V)} [IsSimpleGroup ↥K] (hLK : L ≤ K)
    (hLn : ∀ x ∈ K, ∀ l ∈ L, x * l * x⁻¹ ∈ L) (hL : L ≠ ⊥) : L = K := by
  have : (L.subgroupOf K).Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact hLn _ g.2 _ hn⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top (L.subgroupOf K) with h | h
  · exfalso
    apply hL
    rw [eq_bot_iff]
    intro x hx
    have hxK : x ∈ K := hLK hx
    have hm : (⟨x, hxK⟩ : ↥K) ∈ L.subgroupOf K := Subgroup.mem_subgroupOf.2 hx
    rw [h, Subgroup.mem_bot] at hm
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val hm
  · exact le_antisymm hLK (Subgroup.subgroupOf_eq_top.1 h)

omit [Finite V] in
private theorem c5_sub {A₂ L : Subgroup (MulAut V)} (hLA : L ≤ A₂)
    (hn : ∀ x ∈ A₂, ∀ k ∈ L, x * k * x⁻¹ ∈ L) (hq : CFSG.IsQuasisimple ↥L)
    (hA₂ : (Nonempty (↥A₂ ≃* ↥(StatedSL 3 (ZMod 2))) ∧ ∃ k : ℕ, k ≤ 2 ∧
        DirectSumOfCopies A₂ (commV A₂) ⊥ (FFModel.nat (StatedSL 3 (ZMod 2))) k) ∨
      ∃ n, BinaryNaturalSL A₂ (commV A₂) (fixV A₂ ⊓ commV A₂) 2 n) : L = A₂ := by
  rcases hA₂ with ⟨⟨e⟩, -⟩ | ⟨n, K, hF, hFin, hK, π, hπ⟩
  · have : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) :=
      CFSG.Quasithin.KGC31.E8.isSimpleGroup_statedSL3
    have : IsSimpleGroup ↥A₂ := e.isSimpleGroup
    exact eq_of_le_simple hLA hn (case3_ne_bot_of_qs hq)
  · have hinj : Function.Injective π :=
      FFModel.RealizesVia.injective_of_faithful_on (FFModel.nat_faithful _) hπ
    let e : ↥A₂ ≃* ↥(StatedSL 2 K) := (MulEquiv.ofBijective π ⟨hinj, hπ.1⟩).symm
    have hn2 : 2 ≤ n := by
      by_contra hlt
      push Not at hlt
      interval_cases n
      · exfalso
        have := Finite.one_lt_card (α := K)
        rw [pow_zero] at hK
        omega
      · have h6 : Nat.card ↥A₂ = 6 := by
          rw [Nat.card_congr e.toEquiv, GH74.GLS.Stage4.Rest.ng_card_statedSL, hK]
          norm_num
        exact (c5_false_of_card_six h6 hLA hq).elim
    have := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hK
    have h4 : 4 ≤ Nat.card K := by
      rw [hK]
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    have := H13.Ch4.CentK.isSimpleGroup_statedSL2_S3 h4
    have : IsSimpleGroup ↥A₂ := e.isSimpleGroup
    exact eq_of_le_simple hLA hn (case3_ne_bot_of_qs hq)

theorem case5_shape (_hV : ∀ v : V, v ^ 2 = 1) {X L₁ L₂ : Subgroup (MulAut V)} {τ : MulAut V}
    (P : JPair X L₁ L₂ τ) (h5 : B56Case5 (ffJ X)) : Case5Out X L₁ L₂ := by
  obtain ⟨A₁, A₂, hsup, hdisj, hcomm, ⟨hsumC, hintC⟩, ⟨e₁⟩, hcard₁, -, hA₂⟩ := h5
  have : IsSimpleGroup ↥(StatedSL 3 (ZMod 2)) :=
    CFSG.Quasithin.KGC31.E8.isSimpleGroup_statedSL3
  have : IsSimpleGroup ↥A₁ := e₁.isSimpleGroup
  have hτN : τ ∈ Subgroup.normalizer (ffJ X : Set (MulAut V)) :=
    CFSG.Quasithin.B6.le_normalizer_ffJ X P.τ_mem
  have hn₁ : ∀ x ∈ ffJ X, ∀ k ∈ L₁, x * k * x⁻¹ ∈ L₁ :=
    fun x hx k hk => (Subgroup.mem_normalizer_iff.mp (P.Jn x hx) k).mp hk
  obtain ⟨hL₂J, hn₂⟩ := c5_conj_part P.conj hτN P.L₁J hn₁
  have hA₁J : A₁ ≤ ffJ X := by rw [← hsup]; exact le_sup_left
  have hA₂J : A₂ ≤ ffJ X := by rw [← hsup]; exact le_sup_right
  have hLa : L₁ ≤ A₁ ∨ L₁ ≤ A₂ :=
    CFSG.Quasithin.InternalSec.le_or_le_of_sup_eq hsup hcomm P.L₁J hn₁ P.q₁
  have hLb : L₂ ≤ A₁ ∨ L₂ ≤ A₂ :=
    CFSG.Quasithin.InternalSec.le_or_le_of_sup_eq hsup hcomm hL₂J hn₂ P.q₂
  have hcommV : Nat.card ↥(commV L₂) = Nat.card ↥(commV L₁) := by
    rw [← S146zU.UC1.commV_map P.conj]
    exact Subgroup.card_map_of_injective τ.injective
  let ec : ↥L₁ ≃* ↥L₂ :=
    (Subgroup.equivMapOfInjective L₁ (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective).trans
      (MulEquiv.subgroupCongr P.conj.symm)
  have hn₁A₁ : ∀ x ∈ A₁, ∀ k ∈ L₁, x * k * x⁻¹ ∈ L₁ := fun x hx k hk => hn₁ x (hA₁J hx) k hk
  have hn₂A₁ : ∀ x ∈ A₁, ∀ k ∈ L₂, x * k * x⁻¹ ∈ L₂ := fun x hx k hk => hn₂ x (hA₁J hx) k hk
  have hn₁A₂ : ∀ x ∈ A₂, ∀ k ∈ L₁, x * k * x⁻¹ ∈ L₁ := fun x hx k hk => hn₁ x (hA₂J hx) k hk
  have hn₂A₂ : ∀ x ∈ A₂, ∀ k ∈ L₂, x * k * x⁻¹ ∈ L₂ := fun x hx k hk => hn₂ x (hA₂J hx) k hk
  have hcontra : L₁ = L₂ → False := fun h =>
    not_commute_of_isQuasisimple1527d P.q₁
      (fun a ha b hb => P.comm a ha b (h ▸ hb))
  rcases hLa with h1 | h1
  ·
    have hL₁eq : L₁ = A₁ := eq_of_le_simple h1 hn₁A₁ (case3_ne_bot_of_qs P.q₁)
    rcases hLb with h2 | h2
    · exact (hcontra (hL₁eq.trans (eq_of_le_simple h2 hn₂A₁ (case3_ne_bot_of_qs P.q₂)).symm)).elim
    · have hL₂eq : L₂ = A₂ := c5_sub h2 hn₂A₂ P.q₂ hA₂
      exact ⟨A₁, A₂, hsup.symm, hdisj, hcomm, hL₁eq, hL₂eq,
        ⟨ZMod 2, inferInstance, inferInstance, Nat.card_zmod 2,
          ⟨(MulEquiv.subgroupCongr hL₁eq).trans e₁⟩⟩,
        hintC, fixer_of_inter hcomm hintC, hcard₁,
        fun w hw hfix => no_fixed_of_SL3 ⟨e₁⟩ hcard₁ hw hfix⟩
  ·
    have hL₁eq : L₁ = A₂ := c5_sub h1 hn₁A₂ P.q₁ hA₂
    rcases hLb with h2 | h2
    ·
      have hL₂eq : L₂ = A₁ := eq_of_le_simple h2 hn₂A₁ (case3_ne_bot_of_qs P.q₂)
      have hSL₁ : Nonempty (↥L₁ ≃* ↥(StatedSL 3 (ZMod 2))) :=
        ⟨ec.trans ((MulEquiv.subgroupCongr hL₂eq).trans e₁)⟩
      have hSL₂ : Nonempty (↥A₂ ≃* ↥(StatedSL 3 (ZMod 2))) :=
        ⟨(MulEquiv.subgroupCongr hL₁eq).symm.trans hSL₁.some⟩
      have hc₂ : Nat.card ↥(commV A₂) = 2 ^ 3 := by
        rw [← hL₁eq, ← hcommV, hL₂eq]
        exact hcard₁
      have hcomm' : ∀ a ∈ A₂, ∀ b ∈ A₁, a * b = b * a := fun a ha b hb => (hcomm b hb a ha).symm
      have hint' : commV A₂ ⊓ commV A₁ = ⊥ := by rw [inf_comm]; exact hintC
      exact ⟨A₂, A₁, by rw [sup_comm]; exact hsup.symm, by rw [inf_comm]; exact hdisj, hcomm',
        hL₁eq, hL₂eq, ⟨ZMod 2, inferInstance, inferInstance, Nat.card_zmod 2, hSL₁⟩, hint',
        fixer_of_inter hcomm' hint', hc₂,
        fun w hw hfix => no_fixed_of_SL3 hSL₂ hc₂ hw hfix⟩
    · exact (hcontra (hL₁eq.trans (c5_sub h2 hn₂A₂ P.q₂ hA₂).symm)).elim

end CFSG.Quasithin.C116Three
