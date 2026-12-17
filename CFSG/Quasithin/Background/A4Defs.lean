module

public import CFSG.Quasithin.Background.Basic
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Assembly.Subnormal
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique

variable {G : Type*} [Group G]

@[expose] def oTwoUpper (X : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ X ∧ Odd (orderOf x)}

theorem oTwoUpper_le (X : Subgroup G) : oTwoUpper X ≤ X :=
  (Subgroup.closure_le X).mpr fun _ hx => hx.1

theorem oTwoUpper_mono {X Y : Subgroup G} (h : X ≤ Y) : oTwoUpper X ≤ oTwoUpper Y :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

theorem mem_oTwoUpper_of_odd {X : Subgroup G} {x : G} (hx : x ∈ X) (ho : Odd (orderOf x)) :
    x ∈ oTwoUpper X :=
  Subgroup.subset_closure ⟨hx, ho⟩

namespace A4

end A4

theorem conj_mem_oTwoUpper {X : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (X : Set G))
    {y : G} (hy : y ∈ oTwoUpper X) : g * y * g⁻¹ ∈ oTwoUpper X := by
  induction hy using Subgroup.closure_induction with
  | mem x hx =>
    refine mem_oTwoUpper_of_odd ((Subgroup.mem_normalizer_iff.mp hg x).mp hx.1) ?_
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact hx.2
  | one => simp
  | mul x y _ _ ihx ihy =>
    simpa [mul_assoc] using (oTwoUpper X).mul_mem ihx ihy
  | inv x _ ih =>
    simpa [mul_assoc] using (oTwoUpper X).inv_mem ih

theorem normalizer_le_normalizer_oTwoUpper (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤ Subgroup.normalizer (oTwoUpper X : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => conj_mem_oTwoUpper hg hx, fun hx => ?_⟩
  have := conj_mem_oTwoUpper (Subgroup.inv_mem _ hg) hx
  simpa [mul_assoc] using this

theorem le_normalizer_oTwoUpper (X : Subgroup G) :
    X ≤ Subgroup.normalizer (oTwoUpper X : Set G) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_oTwoUpper X)

theorem oTwoUpper_le_of_pow_mem {X N : Subgroup G} (h : ∀ x ∈ X, ∃ k : ℕ, x ^ 2 ^ k ∈ N) :
    oTwoUpper X ≤ N := by
  refine (Subgroup.closure_le N).mpr fun x hx => ?_
  obtain ⟨k, hk⟩ := h x hx.1
  have hcop : Nat.Coprime (2 ^ k) (orderOf x) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hx.2)
  exact (Subgroup.zpowers_le.mpr hk) (A4.mem_zpowers_pow_of_coprime hcop)

theorem exists_pow_mem_oTwoUpper [Finite G] (X : Subgroup G) {x : G} (hx : x ∈ X) :
    ∃ k : ℕ, x ^ 2 ^ k ∈ oTwoUpper X := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  refine ⟨k, mem_oTwoUpper_of_odd (X.pow_mem hx _) ?_⟩
  have h2k : (2 ^ k : ℕ) ≠ 0 := by positivity
  rw [orderOf_pow' _ h2k, hkm, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  exact hm

theorem eq_oTwoUpper_of_pow_mem {H X : Subgroup G} (hHX : H ≤ X)
    (h : ∀ x ∈ X, ∃ k : ℕ, x ^ 2 ^ k ∈ H) (hH : H = oTwoUpper H) : H = oTwoUpper X :=
  le_antisymm (hH ▸ oTwoUpper_mono hHX) (oTwoUpper_le_of_pow_mem h)

theorem oTwoUpper_map [Finite G] {G' : Type*} [Group G'] (f : G →* G') (X : Subgroup G) :
    oTwoUpper (X.map f) = (oTwoUpper X).map f := by
  apply le_antisymm
  · refine oTwoUpper_le_of_pow_mem fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper X hx
    exact ⟨k, ⟨_, hk, by rw [map_pow]⟩⟩
  · rw [oTwoUpper, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, ⟨hx, ho⟩, rfl⟩
    exact mem_oTwoUpper_of_odd (Subgroup.mem_map_of_mem f hx) (ho.of_dvd_nat (orderOf_map_dvd f x))

namespace A4

end A4

namespace A4

theorem pCoreOf_le_of_subnormal (p : ℕ) [Fact p.Prime] [Finite G] {H K : Subgroup G}
    (h : IsSubnormal H K) : pCoreOf p H ≤ pCoreOf p K := by
  induction h with
  | refl => exact le_rfl
  | @step H M K hle hN _ ih =>
    refine le_trans ?_ ih
    refine le_pCoreOf_of_le_normalizer p ((pCoreOf_le p H).trans hle) ?_ (pCoreOf_isPGroup p H)
    intro m hm
    have hmH : m ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hN hm
    exact normalizer_le_normalizer_pCoreOf p H hmH


theorem isPGroup_subgroupOf_of_le {S H : Subgroup G} (hSH : S ≤ H) (hS : IsPGroup 2 S) :
    IsPGroup 2 (S.subgroupOf H) :=
  hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSH).symm

@[expose] noncomputable def toSylow {S H : Subgroup G} (h : IsSylowTwoOf S H) : Sylow 2 H :=
  IsPGroup.toSylow (P := S.subgroupOf H) (isPGroup_subgroupOf_of_le h.1 h.2.1) h.2.2

theorem toSylow_coe {S H : Subgroup G} (h : IsSylowTwoOf S H) :
    ((toSylow h : Sylow 2 H) : Subgroup H) = S.subgroupOf H := rfl

section Finite

variable [Finite G]

theorem isSylowTwoOf_map (H : Subgroup G) (Q : Sylow 2 H) :
    IsSylowTwoOf ((Q : Subgroup H).map H.subtype) H := by
  refine ⟨Subgroup.map_subtype_le _, Q.isPGroup.map H.subtype, ?_⟩
  rw [subgroupOf_subtype_map]
  exact Q.not_dvd_index

theorem isSylowTwoOf_iff_maximal {S H : Subgroup G} :
    IsSylowTwoOf S H ↔ S ≤ H ∧ IsPGroup 2 S ∧
      ∀ P : Subgroup G, P ≤ H → IsPGroup 2 P → S ≤ P → P ≤ S := by
  constructor
  · rintro ⟨hSH, hS, hidx⟩
    refine ⟨hSH, hS, fun P hPH hP hSP => ?_⟩
    have h1 : S.relIndex P * P.relIndex H = S.relIndex H :=
      Subgroup.relIndex_mul_relIndex S P H hSP hPH
    obtain ⟨n, hn⟩ := hP.index (S.subgroupOf P)
    have hdvd : S.relIndex P ∣ S.relIndex H := ⟨_, h1.symm⟩
    have hn0 : n = 0 := by
      by_contra hne
      refine hidx (dvd_trans ?_ hdvd)
      rw [Subgroup.relIndex, hn]
      exact dvd_pow_self 2 hne
    rw [hn0, pow_zero] at hn
    exact (Subgroup.relIndex_eq_one.mp hn)
  · rintro ⟨hSH, hS, hmax⟩
    refine ⟨hSH, hS, ?_⟩
    let Q : Sylow 2 H :=
      { toSubgroup := S.subgroupOf H
        maximal_isPGroup := ⟨isPGroup_subgroupOf_of_le hSH hS, fun {P'} hP' hle p hp => by
          have hP'G : IsPGroup 2 (P'.map H.subtype) := hP'.map H.subtype
          have hSP : S ≤ P'.map H.subtype := by
            intro s hs
            exact ⟨⟨s, hSH hs⟩, hle hs, rfl⟩
          exact hmax _ (Subgroup.map_subtype_le _) hP'G hSP ⟨p, hp, rfl⟩⟩ }
    exact Q.not_dvd_index

theorem isSylowTwoOf_mono {S H K : Subgroup G} (hS : IsSylowTwoOf S H) (hSK : S ≤ K)
    (hKH : K ≤ H) : IsSylowTwoOf S K := by
  rw [isSylowTwoOf_iff_maximal] at hS ⊢
  exact ⟨hSK, hS.2.1, fun P hPK hP hSP => hS.2.2 P (hPK.trans hKH) hP hSP⟩

theorem exists_isSylowTwoOf_le_of_odd {K H : Subgroup G} (hKH : K ≤ H)
    (hodd : Odd (K.relIndex H)) : ∃ S, IsSylowTwoOf S H ∧ S ≤ K := by
  obtain ⟨S, hS, -⟩ := Loc442Q.exists_sylowTwo_ge (P := ⊥) (H := K) bot_le
    (IsPGroup.of_card (n := 0) (by simp))
  refine ⟨S, ⟨hS.1.trans hKH, hS.2.1, ?_⟩, hS.1⟩
  have h : S.relIndex H = S.relIndex K * K.relIndex H :=
    (Subgroup.relIndex_mul_relIndex S K H hS.1 hKH).symm
  have h1 : Odd (S.relIndex K) :=
    Nat.not_even_iff_odd.mp fun he => hS.2.2 (even_iff_two_dvd.mp he)
  show ¬ 2 ∣ S.relIndex H
  rw [h]
  have : Odd (S.relIndex K * K.relIndex H) := h1.mul hodd
  intro hd
  exact (Nat.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr hd)

end Finite

theorem le_of_normal_of_isSylowTwoOf {S H N : Subgroup G} (hS : IsSylowTwoOf S H) (hNH : N ≤ H)
    (hN : (N.subgroupOf H).Normal) (hp : IsPGroup 2 N) : N ≤ S := by
  have := (isPGroup_subgroupOf_of_le hNH hp).le_sylow_of_normal (toSylow hS)
  intro n hn
  exact this (show (⟨n, hNH hn⟩ : H) ∈ N.subgroupOf H from hn)

variable [Finite G]

theorem isSylowTwoOf_inf_normal {S H N : Subgroup G} (hS : IsSylowTwoOf S H) (hNH : N ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (N : Set G)) : IsSylowTwoOf (S ⊓ N) N := by
  refine ⟨inf_le_right, hS.2.1.to_inf_left, ?_⟩
  have hSN : S ≤ Subgroup.normalizer (N : Set G) := hS.1.trans hnorm
  have h1 : N.relIndex (S ⊔ N) = N.relIndex S := relIndex_sup_of_le_normalizer_ctl hSN
  have h2 : N.relIndex (S ⊔ N) * Nat.card ↥(N ⊓ (S ⊔ N)) = Nat.card ↥(S ⊔ N) :=
    Subgroup.relIndex_mul_card _ _
  have h3 : N.relIndex S * Nat.card ↥(N ⊓ S) = Nat.card ↥S := Subgroup.relIndex_mul_card _ _
  have h4 : (S ⊓ N).relIndex N * Nat.card ↥(S ⊓ N ⊓ N) = Nat.card ↥N :=
    Subgroup.relIndex_mul_card _ _
  have h5 : S.relIndex H * Nat.card ↥(S ⊓ H) = Nat.card ↥H := Subgroup.relIndex_mul_card _ _
  rw [inf_eq_left.mpr (le_sup_right : N ≤ S ⊔ N)] at h2
  rw [inf_comm N S] at h3
  rw [inf_eq_left.mpr (inf_le_right : S ⊓ N ≤ N)] at h4
  rw [inf_eq_left.mpr hS.1] at h5
  have hb : 0 < Nat.card ↥S := Nat.card_pos
  have hdvd : Nat.card ↥(S ⊔ N) ∣ Nat.card ↥H :=
    Subgroup.card_dvd_of_le (sup_le hS.1 hNH)
  have h6 : Nat.card ↥(S ⊔ N) = (S ⊓ N).relIndex N * Nat.card ↥S := by
    rw [← h2, h1, ← h3]
    calc N.relIndex S * Nat.card ↥N
        = N.relIndex S * ((S ⊓ N).relIndex N * Nat.card ↥(S ⊓ N)) := by rw [h4]
      _ = (S ⊓ N).relIndex N * (N.relIndex S * Nat.card ↥(S ⊓ N)) := by ring
  rw [h6, ← h5] at hdvd
  have h7 : (S ⊓ N).relIndex N ∣ S.relIndex H :=
    Nat.dvd_of_mul_dvd_mul_right hb (by simpa [mul_comm] using hdvd)
  intro h2dvd
  exact hS.2.2 (dvd_trans h2dvd h7)

open scoped Pointwise in
theorem exists_conj_of_isSylowTwoOf {S S' H : Subgroup G} (hS : IsSylowTwoOf S H)
    (hS' : IsSylowTwoOf S' H) : ∃ h ∈ H, ∀ x : G, x ∈ S' ↔ h⁻¹ * x * h ∈ S := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (↥H) (toSylow hS) (toSylow hS')
  have hg' : MulAut.conj g • ((toSylow hS : Sylow 2 H) : Subgroup H) =
      ((toSylow hS' : Sylow 2 H) : Subgroup H) := by
    rw [← Sylow.coe_subgroup_smul (g := g), hg]
  refine ⟨g, g.2, fun x => ?_⟩
  constructor
  · intro hx
    have hxH : x ∈ H := hS'.1 hx
    have : (⟨x, hxH⟩ : H) ∈ ((toSylow hS' : Sylow 2 H) : Subgroup H) := hx
    rw [← hg', Subgroup.mem_smul_pointwise_iff_exists] at this
    obtain ⟨s, hs, hsx⟩ := this
    have : (g : G)⁻¹ * x * g = (s : G) := by
      have h2 : ((MulAut.conj g • s : H) : G) = x := congrArg Subtype.val hsx
      simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h2
      rw [← h2]; group
    rw [this]
    exact hs
  · intro hx
    have hxH : (g : G)⁻¹ * x * g ∈ H := hS.1 hx
    have hxH' : x ∈ H := by
      have := H.mul_mem (H.mul_mem g.2 hxH) (H.inv_mem g.2)
      simpa [mul_assoc] using this
    have : (⟨x, hxH'⟩ : H) ∈ ((toSylow hS' : Sylow 2 H) : Subgroup H) := by
      rw [← hg', Subgroup.mem_smul_pointwise_iff_exists]
      refine ⟨⟨(g : G)⁻¹ * x * g, hxH⟩, hx, ?_⟩
      apply Subtype.ext
      simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    exact this

omit [Finite G] in
theorem subnormal_comap {G' : Type*} [Group G'] (f : G' →* G) {H K : Subgroup G}
    (h : IsSubnormal H K) : IsSubnormal (H.comap f) (K.comap f) :=
  h.comap f

omit [Finite G] in
theorem subnormal_subgroupOf (L : Subgroup G) {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (H.subgroupOf L) (K.subgroupOf L) :=
  subnormal_comap L.subtype h

end A4

@[expose] def centralizerSection (M X Z : Subgroup G) : Subgroup G where
  carrier := {m | m ∈ M ∧ m ∈ Subgroup.normalizer (X : Set G) ∧
    m ∈ Subgroup.normalizer (Z : Set G) ∧ ∀ x ∈ X, x * m * x⁻¹ * m⁻¹ ∈ Z}
  one_mem' := ⟨M.one_mem, Subgroup.one_mem _, Subgroup.one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨haM, haX, haZ, ha⟩ ⟨hbM, hbX, hbZ, hb⟩
    refine ⟨M.mul_mem haM hbM, Subgroup.mul_mem _ haX hbX, Subgroup.mul_mem _ haZ hbZ, fun x hx => ?_⟩
    have h1 := ha x hx
    have h2 := (Subgroup.mem_normalizer_iff.mp haZ _).mp (hb x hx)
    have : x * (a * b) * x⁻¹ * (a * b)⁻¹ =
        (x * a * x⁻¹ * a⁻¹) * (a * (x * b * x⁻¹ * b⁻¹) * a⁻¹) := by group
    rw [this]
    exact Z.mul_mem h1 h2
  inv_mem' := by
    rintro a ⟨haM, haX, haZ, ha⟩
    refine ⟨M.inv_mem haM, Subgroup.inv_mem _ haX, Subgroup.inv_mem _ haZ, fun x hx => ?_⟩
    have h1 := Z.inv_mem (ha x hx)
    have h2 := (Subgroup.mem_normalizer_iff''.mp haZ _).mp h1
    have : x * a⁻¹ * x⁻¹ * (a⁻¹)⁻¹ = a⁻¹ * (x * a * x⁻¹ * a⁻¹)⁻¹ * a := by group
    rw [this]
    exact h2

theorem mem_centralizerSection {M X Z : Subgroup G} {m : G} :
    m ∈ centralizerSection M X Z ↔ m ∈ M ∧ m ∈ Subgroup.normalizer (X : Set G) ∧
      m ∈ Subgroup.normalizer (Z : Set G) ∧ ∀ x ∈ X, x * m * x⁻¹ * m⁻¹ ∈ Z := Iff.rfl

theorem centralizerSection_le_left (M X Z : Subgroup G) : centralizerSection M X Z ≤ M :=
  fun _ h => h.1

theorem centralizerSection_le_normalizer_left (M X Z : Subgroup G) :
    centralizerSection M X Z ≤ Subgroup.normalizer (X : Set G) := fun _ h => h.2.1

theorem centralizerSection_le_normalizer_right (M X Z : Subgroup G) :
    centralizerSection M X Z ≤ Subgroup.normalizer (Z : Set G) := fun _ h => h.2.2.1

theorem centralizerSection_mono {M M' : Subgroup G} (h : M ≤ M') (X Z : Subgroup G) :
    centralizerSection M X Z ≤ centralizerSection M' X Z :=
  fun _ hm => ⟨h hm.1, hm.2⟩

namespace A4

theorem mem_normalizer_of_conj_mem [Finite G] {K : Subgroup G} {m : G}
    (h : ∀ k ∈ K, m * k * m⁻¹ ∈ K) : m ∈ Subgroup.normalizer (K : Set G) := by
  have hinj : Function.Injective (fun k : K => (⟨m * k * m⁻¹, h k k.2⟩ : K)) := by
    intro a b hab
    have := congrArg Subtype.val hab
    simp only [mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  have hsurj := Finite.injective_iff_surjective.mp hinj
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  obtain ⟨k, hk⟩ := hsurj ⟨m * x * m⁻¹, hx⟩
  have := congrArg Subtype.val hk
  simp only [mul_left_inj, mul_right_inj] at this
  rw [← this]
  exact k.2

end A4

theorem mem_centralizerSection_iff_of_le [Finite G] {M X Z : Subgroup G} (hZX : Z ≤ X) {m : G} :
    m ∈ centralizerSection M X Z ↔ m ∈ M ∧ ∀ x ∈ X, x * m * x⁻¹ * m⁻¹ ∈ Z := by
  refine ⟨fun h => ⟨h.1, h.2.2.2⟩, fun ⟨hM, h⟩ => ⟨hM, ?_, ?_, h⟩⟩
  · refine A4.mem_normalizer_of_conj_mem fun x hx => ?_
    have h1 := h x⁻¹ (X.inv_mem hx)
    have : m * x * m⁻¹ = x * (x⁻¹ * m * x⁻¹⁻¹ * m⁻¹) := by group
    rw [this]
    exact X.mul_mem hx (hZX h1)
  · refine A4.mem_normalizer_of_conj_mem fun z hz => ?_
    have h1 := h z⁻¹ (hZX (Z.inv_mem hz))
    have : m * z * m⁻¹ = z * (z⁻¹ * m * z⁻¹⁻¹ * m⁻¹) := by group
    rw [this]
    exact Z.mul_mem hz h1

theorem le_centralizerSection_iff [Finite G] {M X Z S : Subgroup G} (hZX : Z ≤ X) :
    S ≤ centralizerSection M X Z ↔ S ≤ M ∧ ⁅X, S⁆ ≤ Z := by
  constructor
  · intro h
    refine ⟨fun s hs => (h hs).1, (Subgroup.commutator_le).mpr fun x hx s hs => ?_⟩
    exact (h hs).2.2.2 x hx
  · rintro ⟨hSM, hc⟩ s hs
    rw [mem_centralizerSection_iff_of_le hZX]
    exact ⟨hSM hs, fun x hx => (Subgroup.commutator_le.mp hc) x hx s hs⟩

theorem conj_mem_centralizerSection {M X Z : Subgroup G} {g m : G}
    (hgM : g ∈ Subgroup.normalizer (M : Set G)) (hgX : g ∈ Subgroup.normalizer (X : Set G))
    (hgZ : g ∈ Subgroup.normalizer (Z : Set G)) (hm : m ∈ centralizerSection M X Z) :
    g * m * g⁻¹ ∈ centralizerSection M X Z := by
  obtain ⟨hmM, hmX, hmZ, hc⟩ := hm
  refine ⟨(Subgroup.mem_normalizer_iff.mp hgM m).mp hmM, ?_, ?_, fun x hx => ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hgX hmX) (Subgroup.inv_mem _ hgX)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hgZ hmZ) (Subgroup.inv_mem _ hgZ)
  · have hx' : g⁻¹ * x * g ∈ X := by
      have := (Subgroup.mem_normalizer_iff''.mp hgX x).mp hx
      exact this
    have h1 := (Subgroup.mem_normalizer_iff.mp hgZ _).mp (hc _ hx')
    have : x * (g * m * g⁻¹) * x⁻¹ * (g * m * g⁻¹)⁻¹ =
        g * ((g⁻¹ * x * g) * m * (g⁻¹ * x * g)⁻¹ * m⁻¹) * g⁻¹ := by group
    rw [this]
    exact h1

@[expose] def IsSignalizer (M X R : Subgroup G) : Prop :=
  R ≤ M ∧ IsPGroup 2 R ∧ X ≤ Subgroup.normalizer (R : Set G)

@[expose] def IsMaxSignalizer (M X R : Subgroup G) : Prop := Maximal (IsSignalizer M X) R

theorem IsMaxSignalizer.isSignalizer {M X R : Subgroup G} (h : IsMaxSignalizer M X R) :
    IsSignalizer M X R := h.1

theorem IsMaxSignalizer.eq_of_le {M X R S : Subgroup G} (h : IsMaxSignalizer M X R)
    (hS : IsSignalizer M X S) (hRS : R ≤ S) : S = R :=
  le_antisymm (h.2 hS hRS) hRS

theorem isMaxSignalizer_iff {M X R : Subgroup G} :
    IsMaxSignalizer M X R ↔
      IsSignalizer M X R ∧ ∀ S, IsSignalizer M X S → R ≤ S → S = R :=
  ⟨fun h => ⟨h.1, fun _ hS hRS => h.eq_of_le hS hRS⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun _ hS hRS => (h2 _ hS hRS).le⟩⟩

theorem exists_isMaxSignalizer_ge [Finite G] {M X P : Subgroup G} (hP : IsSignalizer M X P) :
    ∃ R, IsMaxSignalizer M X R ∧ P ≤ R := by
  obtain ⟨R, hPR, hR⟩ := Finite.exists_le_maximal hP
  exact ⟨R, hR, hPR⟩

theorem isSignalizer_iff_commutator_le {M X R : Subgroup G} (hRM : R ≤ M) (hR : IsPGroup 2 R) :
    IsSignalizer M X R ↔ ⁅X, R⁆ ≤ R := by
  constructor
  · rintro ⟨-, -, hX⟩
    refine Subgroup.commutator_le.mpr fun x hx r hr => ?_
    have := (Subgroup.mem_normalizer_iff.mp (hX hx) r).mp hr
    exact R.mul_mem this (R.inv_mem hr)
  · intro h
    refine ⟨hRM, hR, fun x hx => ?_⟩
    have hmem : ∀ x ∈ X, ∀ r ∈ R, x * r * x⁻¹ ∈ R := fun x hx r hr => by
      have h1 : x * r * x⁻¹ * r⁻¹ ∈ R := Subgroup.commutator_le.mp h x hx r hr
      have := R.mul_mem h1 hr
      simpa [mul_assoc] using this
    rw [Subgroup.mem_normalizer_iff]
    intro r
    refine ⟨hmem x hx r, fun hr => ?_⟩
    have := hmem x⁻¹ (X.inv_mem hx) _ hr
    simpa [mul_assoc] using this

@[expose] def IsXClass (Y : Subgroup G) : Prop := Y ≠ ⊥ ∧ Y = oTwoUpper Y ∧ CharTwo Y

@[expose] def VYR (Y R : Subgroup G) : Subgroup G := ⁅omegaOneCenterOf R, Y⁆

@[expose] def VY (Y : Subgroup G) : Subgroup G := VYR Y (pCoreOf 2 Y)

@[expose] def IsXf (Y : Subgroup G) : Prop := IsXClass Y ∧ VY Y ≠ ⊥

@[expose] def IsTwoChiefFactorOutsideO2 (X A B : Subgroup G) : Prop :=
  pCoreOf 2 X ≤ B ∧ B < A ∧ A ≤ X ∧ X ≤ Subgroup.normalizer (A : Set G) ∧
    X ≤ Subgroup.normalizer (B : Set G) ∧
    (∀ C : Subgroup G, B < C → C < A → ¬ X ≤ Subgroup.normalizer (C : Set G)) ∧
    ∀ a ∈ A, ∃ k : ℕ, a ^ 2 ^ k ∈ B

@[expose] def NoncentralTwoChiefFactorsInO2 (X : Subgroup G) : Prop :=
  ∀ A B : Subgroup G, IsTwoChiefFactorOutsideO2 X A B → ⁅A, X⁆ ≤ B

@[expose] def TwoChiefFactorsInO2 (X : Subgroup G) : Prop :=
  ∀ A B : Subgroup G, ¬ IsTwoChiefFactorOutsideO2 X A B

@[expose] def twoReducedJoin (M : Subgroup G) : Subgroup G :=
  ⨆ (V : Subgroup G) (_ : IsTwoReducedIn M V), V


namespace A4

theorem normalizerMonoidHom_eq_one_iff {V : Subgroup G} {g : Subgroup.normalizer (V : Set G)} :
    V.normalizerMonoidHom g = 1 ↔ (g : G) ∈ Subgroup.centralizer (V : Set G) := by
  rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf]

end A4

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13.L32A.C
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem oTwoUpper_sup_of_sylow {X S : Subgroup G} (hS : IsSylowTwoOf S X) :
    oTwoUpper X ⊔ S = X := by
  have hKX : oTwoUpper X ≤ X := oTwoUpper_le X
  refine le_antisymm (sup_le hKX hS.1) ?_
  have h1 : (oTwoUpper X ⊔ S).relIndex X ∣ S.relIndex X :=
    Subgroup.relIndex_dvd_of_le_left X le_sup_right
  have h2 : (oTwoUpper X ⊔ S).relIndex X ∣ (oTwoUpper X).relIndex X :=
    Subgroup.relIndex_dvd_of_le_left X le_sup_left
  have h3 : ∃ m : ℕ, (oTwoUpper X).relIndex X = 2 ^ m := by
    have hn : ((oTwoUpper X).subgroupOf X).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hKX).mpr (le_normalizer_oTwoUpper X)
    have hp : IsPGroup 2 (↥X ⧸ (oTwoUpper X).subgroupOf X) := by
      intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper X h.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_subgroupOf.mpr hk
    obtain ⟨m, hm⟩ := hp.exists_card_eq
    exact ⟨m, by rw [Subgroup.relIndex, Subgroup.index_eq_card, hm]⟩
  obtain ⟨m, hm⟩ := h3
  rw [hm] at h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have hj0 : j = 0 := by
    by_contra hne
    apply hS.2.2
    have h2d : 2 ∣ (oTwoUpper X ⊔ S).relIndex X := by
      rw [hj]
      exact dvd_pow_self 2 hne
    exact h2d.trans h1
  rw [hj0, pow_zero] at hj
  exact Subgroup.relIndex_eq_one.mp hj

end CFSG.Quasithin.H13.L32A.C

namespace CFSG.Quasithin.EmptyFaithfulMultiple
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oTwoUpper_sup_eq_of_le_normalizer {X R : Subgroup G} (hX : X = oTwoUpper X)
    (hR : IsPGroup 2 R) (hRX : R ≤ Subgroup.normalizer (X : Set G)) : oTwoUpper (X ⊔ R) = X := by
  refine le_antisymm (oTwoUpper_le_of_pow_mem fun g hg => ?_)
    (hX.le.trans (oTwoUpper_mono le_sup_left))
  have hg' : g ∈ (↑(X ⊔ R) : Set G) := hg
  rw [Subgroup.coe_mul_of_right_le_normalizer_left X R hRX] at hg'
  obtain ⟨x, hx, r, hr, rfl⟩ := hg'
  obtain ⟨k, hk⟩ := hR ⟨r, hr⟩
  have hk' : r ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  obtain ⟨x', hx', he⟩ := GroupTheory.CoprimeActionSupport.exists_pow_eq_mul_pow hx (hRX hr) (2 ^ k)
  exact ⟨k, by rw [he, hk', mul_one]; exact hx'⟩

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.Quasithin.Gold14610
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.H13.A5.oTwoUpper_eq_of_perfect' {K : Subgroup G} (hK : ⁅K, K⁆ = K) : oTwoUpper K = K := by
  refine le_antisymm (oTwoUpper_le K) ?_
  let N : Subgroup ↥K := (oTwoUpper K).subgroupOf K
  have hN : N.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have := conj_mem_oTwoUpper (X := K) (g := (g : G)) (Subgroup.le_normalizer g.2) hn
    simpa using this⟩
  have : Group.IsPerfect ↥K := Subgroup.isPerfect_iff.2 hK
  have hP : IsPGroup 2 (↥K ⧸ N) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper K g.2
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hk
  have : Group.IsNilpotent (↥K ⧸ N) := hP.isNilpotent
  have : Subsingleton (↥K ⧸ N) := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact Group.IsPerfect.not_isNilpotent (↥K ⧸ N) ‹_›
  intro g hg
  have : (QuotientGroup.mk ⟨g, hg⟩ : ↥K ⧸ N) = 1 := Subsingleton.elim _ _
  rw [QuotientGroup.eq_one_iff] at this
  exact this

end CFSG.Quasithin.Gold14610

namespace CFSG.Quasithin.A312
open CFSG.Open
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.QuasithinUnique.L246C127.isSylowTwoOf_inf_of_isSubnormal' {T H L : Subgroup G} (h : IsSubnormal L H) :
    IsSylowTwoOf T H → IsSylowTwoOf (T ⊓ L) L := by
  induction h with
  | refl K =>
    intro hT
    rwa [inf_eq_left.mpr hT.1]
  | @step L M K hLM hN _ ih =>
    intro hT
    have h1 := ih hT
    have hnorm : M ≤ Subgroup.normalizer (L : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hLM).mp hN
    have h2 := A4.isSylowTwoOf_inf_normal h1 hLM hnorm
    rwa [inf_assoc, inf_eq_right.mpr hLM] at h2

end CFSG.Quasithin.A312

namespace CFSG.Quasithin.Vol2.Ch10.SecA
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem inf_pCoreOf_eq_of_normal {K X : Subgroup G} (hKX : K ≤ X)
    (hn : X ≤ Subgroup.normalizer (K : Set G)) : K ⊓ pCoreOf 2 X = pCoreOf 2 K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm ?_ (le_inf (Subgroup.map_subtype_le _) ?_)
  · refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left
      (fun x hx => Subgroup.inf_normalizer_le_normalizer_inf
        ⟨Subgroup.le_normalizer hx, CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 X (hKX hx)⟩)
      ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 X).to_le inf_le_right)
  · refine A4.pCoreOf_le_of_subnormal 2 (CFSG.Open.IsSubnormal.step hKX ?_
      (CFSG.Open.IsSubnormal.refl _))
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKX).mpr hn

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.Quasithin.SBc
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem le_of_le_normalizer_isSylowTwoOf {S I Q : Subgroup G} (hS : IsSylowTwoOf S I) (hQI : Q ≤ I)
    (hQ : IsPGroup 2 Q) (hSQ : S ≤ Subgroup.normalizer (Q : Set G)) : Q ≤ S := by
  have hS' : IsSylowTwoOf S (S ⊔ Q) := A4.isSylowTwoOf_mono hS le_sup_left (sup_le hS.1 hQI)
  have hnorm : (Q.subgroupOf (S ⊔ Q)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).mpr
      (sup_le hSQ Subgroup.le_normalizer)
  exact A4.le_of_normal_of_isSylowTwoOf hS' le_sup_right hnorm hQ

end CFSG.Quasithin.SBc

namespace CFSG.Quasithin.H13.S127.Mod
open CFSG.Quasithin
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.A6.L32HatStep.oTwoUpper_mono_gen {K K' : Subgroup G} (h : K ≤ K') : oTwoUpper K ≤ oTwoUpper K' :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.Quasithin.H13.S127.Mod

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

end CFSG.Quasithin.H13.Ch4

namespace CFSG.Quasithin.H13.KGRu
variable {G : Type} [Group G]

public theorem oTwoUpper_normal (X : Subgroup G) : ((oTwoUpper X).subgroupOf X).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (oTwoUpper_le X)).mpr (le_normalizer_oTwoUpper X)

end CFSG.Quasithin.H13.KGRu

namespace CFSG.Quasithin.H13.S127
open CFSG.Quasithin
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.Quasithin.H13.L34Br.oTwoUpper_top_normal' : (oTwoUpper (⊤ : Subgroup Y)).Normal :=
  ⟨fun _ hn g => conj_mem_oTwoUpper (Subgroup.le_normalizer (Subgroup.mem_top g)) hn⟩

end CFSG.Quasithin.H13.S127

namespace CFSG.QuasithinUnique.Bridge
open CFSG.Quasithin
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.Quasithin.B69K.odd_card_center_comp {V : Type} [CommGroup V] [Finite V]
    {G L : Subgroup (MulAut V)} (hO2 : pCoreOf 2 G = ⊥) (hL : CFSG.Open.IsComponentOf L G) :
    Odd (Nat.card ↥(Subgroup.center ↥L)) := by
  by_contra hodd
  have h2 : 2 ∣ Nat.card ↥(Subgroup.center ↥L) := by
    rwa [Nat.not_odd_iff_even, even_iff_two_dvd] at hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2
  set zz : MulAut V := ((z : ↥L) : MulAut V) with hzz
  have hzo : orderOf zz = 2 := by
    rw [hzz, Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    exact hz
  have hzL : zz ∈ L := (z : ↥L).2
  have hzc : ∀ l ∈ L, Commute zz l := fun l hl => by
    have := Subgroup.mem_center_iff.1 z.2 ⟨l, hl⟩
    exact congrArg Subtype.val this.symm
  set N : Subgroup (MulAut V) := Subgroup.zpowers zz with hN
  have hNL : N ≤ L := (Subgroup.zpowers_le).2 hzL
  have hNp : IsPGroup 2 ↥N := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [hN, Nat.card_zpowers, hzo]
    norm_num
  have hLn : L ≤ Subgroup.normalizer (N : Set (MulAut V)) := fun l hl => by
    refine Subgroup.centralizer_le_normalizer (N : Set (MulAut V))
      (Subgroup.mem_centralizer_iff.2 fun n hn => ?_)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    exact ((hzc l hl).zpow_left k).symm.eq.symm
  have h1 : N ≤ pCoreOf 2 L := CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 hNL hLn hNp
  have h3 : pCoreOf 2 L ≤ pCoreOf 2 G := A4.pCoreOf_le_of_subnormal 2 hL.2.1
  have h4 : zz ∈ pCoreOf 2 G := h3 (h1 (Subgroup.mem_zpowers zz))
  rw [hO2, Subgroup.mem_bot] at h4
  rw [h4, orderOf_one] at hzo
  exact absurd hzo (by norm_num)

end CFSG.QuasithinUnique.Bridge

namespace CFSG.Quasithin.S1421
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

public theorem relIndex_oTwoUpper_two_pow (H : Subgroup G) :
    ∃ k : ℕ, (oTwoUpper H).relIndex H = 2 ^ k := by
  have hN : ((oTwoUpper H).subgroupOf H).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (oTwoUpper_le H)).mpr
      (le_normalizer_oTwoUpper H)
  have hp : IsPGroup 2 (↥H ⧸ (oTwoUpper H).subgroupOf H) := by
    intro x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper H h.2
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hk
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  exact ⟨k, hk⟩

end CFSG.Quasithin.S1421

namespace CFSG.Quasithin.A10
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.oTwoUpper_oTwoUpper' (X : Subgroup G) : oTwoUpper (oTwoUpper X) = oTwoUpper X := by
  refine le_antisymm (oTwoUpper_le _) ?_
  refine (Subgroup.closure_le _).2 fun x hx => ?_
  exact mem_oTwoUpper_of_odd (mem_oTwoUpper_of_odd hx.1 hx.2) hx.2

end CFSG.Quasithin.A10

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L15422
open CFSG.Quasithin
variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
public theorem _root_.CFSG.Quasithin.H13.L32A.normal_oTwoUpper_top : (oTwoUpper (⊤ : Subgroup H)).Normal :=
  Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (le_normalizer_oTwoUpper ⊤))

end CFSG.Quasithin.EmptyFaithfulMultiple.L15422

namespace CFSG.QuasithinUnique.A5.S2
open CFSG.Quasithin
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem isSylow_sup_of_inf {R K : Subgroup G} (hR : IsPGroup 2 R)
    (hRK : R ≤ Subgroup.normalizer (K : Set G)) (h : IsSylowTwoOf (R ⊓ K) K) :
    IsSylowTwoOf R (K ⊔ R) := by
  rw [A4.isSylowTwoOf_iff_maximal]
  refine ⟨le_sup_right, hR, fun P hPH hP hRP => ?_⟩
  intro t ht
  have htH : t ∈ R ⊔ K := by rw [sup_comm]; exact hPH ht
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right R K hRK] at htH
  obtain ⟨r, hr, k, hk, rfl⟩ := htH
  have hkP : k ∈ P := by
    have := P.mul_mem (P.inv_mem (hRP hr)) ht
    simpa using this
  have hmax := ((A4.isSylowTwoOf_iff_maximal).mp h).2.2 (P ⊓ K) inf_le_right (hP.to_inf_left)
    (le_inf (inf_le_left.trans hRP) inf_le_right)
  have hkR : k ∈ R := (hmax ⟨hkP, hk⟩).1
  exact R.mul_mem hr hkR

end CFSG.QuasithinUnique.A5.S2

namespace CFSG.Quasithin.S153E58
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.Quasithin.oTwoUpper_eq_of_perfect_F9 [Finite Γ] {K : Subgroup Γ} (hK : ⁅K, K⁆ = K) : oTwoUpper K = K := by
  refine le_antisymm (oTwoUpper_le K) ?_
  let N : Subgroup ↥K := (oTwoUpper K).subgroupOf K
  have hN : N.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have := conj_mem_oTwoUpper (X := K) (g := (g : Γ)) (Subgroup.le_normalizer g.2) hn
    simpa using this⟩
  have : Group.IsPerfect ↥K := Subgroup.isPerfect_iff.2 hK
  have hP : IsPGroup 2 (↥K ⧸ N) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper K g.2
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hk
  have : Finite (↥K ⧸ N) := inferInstance
  have : Group.IsNilpotent (↥K ⧸ N) := hP.isNilpotent
  have : Subsingleton (↥K ⧸ N) := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    exact Group.IsPerfect.not_isNilpotent (↥K ⧸ N) ‹_›
  intro g hg
  have : (QuotientGroup.mk ⟨g, hg⟩ : ↥K ⧸ N) = 1 := Subsingleton.elim _ _
  rw [QuotientGroup.eq_one_iff] at this
  exact this

end CFSG.Quasithin.S153E58

namespace CFSG.Quasithin.Background.Harris.KFact2d
open CFSG.QuasithinUnique
open CFSG.Quasithin
open scoped MatrixGroups

public theorem _root_.CFSG.Quasithin.Background.Harris.KFact2d.isSylowTwoOf_map_top' {X : Type} [Group X] {K S : Subgroup X} {L' : Type} [Group L']
    (e : ↥K ≃* L') (hS : IsSylowTwoOf S K) :
    IsSylowTwoOf ((S.subgroupOf K).map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, (A4.isPGroup_subgroupOf_of_le hS.1 hS.2.1).map _, ?_⟩
  have h1 : (((S.subgroupOf K).map e.toMonoidHom).subgroupOf ⊤).index =
      ((S.subgroupOf K).map e.toMonoidHom).index := Subgroup.relIndex_top_right _
  rw [h1]
  have h2 := Subgroup.index_map_equiv (S.subgroupOf K) e
  exact fun hd => hS.2.2 (h2 ▸ hd)

end CFSG.Quasithin.Background.Harris.KFact2d

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L15412

public theorem oTwoUpper_eq_self {K : Type*} [Group K] {D : Subgroup K}
    (hD : ∀ x ∈ D, Odd (orderOf x)) : oTwoUpper D = D :=
  le_antisymm (oTwoUpper_le D) fun x hx => mem_oTwoUpper_of_odd hx (hD x hx)

end CFSG.Quasithin.EmptyFaithfulMultiple.L15412

namespace CFSG.Quasithin.H13.L32A

public theorem _root_.CFSG.exists_odd_map_eq {A B : Type*} [Group A] [Finite A] [Group B] (f : A →* B)
    (a : A) (hodd : Odd (orderOf (f a))) : ∃ b : A, Odd (orderOf b) ∧ f b = f a := by
  obtain ⟨k, r, hr, hk⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos a).ne'
  have h2k : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hord : orderOf (a ^ 2 ^ k) = r := by
    rw [orderOf_pow' _ h2k, hk, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hcop : Nat.Coprime (2 ^ k) (orderOf (f a)) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  obtain ⟨j, hj⟩ := A4.mem_zpowers_pow_of_coprime hcop
  refine ⟨(a ^ 2 ^ k) ^ j, ?_, by rw [map_zpow, map_pow]; exact hj⟩
  refine (hord ▸ hr).of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin.R3c5
open CFSG.Quasithin
variable {A : Type} {B : Type} [Group A] [Group B]

public theorem map_oTwoUpper_of_injective (f : A →* B) (hf : Function.Injective f) (X : Subgroup A) :
    (oTwoUpper X).map f = oTwoUpper (X.map f) := by
  unfold oTwoUpper
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hodd⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rwa [orderOf_injective f hf x]⟩
  · rintro ⟨⟨x, hx, rfl⟩, hodd⟩
    exact ⟨x, ⟨hx, by rwa [← orderOf_injective f hf x]⟩, rfl⟩

end CFSG.Quasithin.R3c5

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oTwoUpper_eq_bot_of_isPGroup {P : Subgroup G} (hP : IsPGroup 2 P) : oTwoUpper P = ⊥ := by
  refine le_bot_iff.mp ((Subgroup.closure_le (⊥ : Subgroup G)).mpr fun x hx => ?_)
  obtain ⟨k, hk⟩ := hP ⟨x, hx.1⟩
  have hk' : x ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have hdvd : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk'
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hodd := hx.2
  rw [hj] at hodd
  have hj0 : j = 0 := by
    by_contra hne
    exact Nat.not_even_iff_odd.mpr hodd (Nat.even_pow.mpr ⟨even_two, hne⟩)
  rw [hj0, pow_zero, orderOf_eq_one_iff] at hj
  exact (Subgroup.mem_bot).mpr hj

end CFSG.Quasithin.H13.Ch4

namespace CFSG.Quasithin.C2Push
open CFSG.QuasithinUnique
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.H13.Ch4.isSylowTwoOf_map_conj' {S A : Subgroup G} (h : IsSylowTwoOf S A) (g : G) :
    IsSylowTwoOf (S.map (MulAut.conj g).toMonoidHom) (A.map (MulAut.conj g).toMonoidHom) := by
  rw [A4.isSylowTwoOf_iff_maximal] at h ⊢
  obtain ⟨hSA, hS2, hmax⟩ := h
  set e : G ≃* G := MulAut.conj g with he
  refine ⟨Subgroup.map_mono hSA, hS2.map _, fun P hPA hP2 hSP => ?_⟩
  have hP1 : P.comap e.toMonoidHom ≤ A := by
    have := Subgroup.comap_mono (f := e.toMonoidHom) hPA
    rwa [Subgroup.comap_map_eq_self_of_injective e.injective] at this
  have hP3 : IsPGroup 2 (P.comap e.toMonoidHom) := hP2.comap_of_injective _ e.injective
  have hP4 : S ≤ P.comap e.toMonoidHom := Subgroup.map_le_iff_le_comap.mp hSP
  have := Subgroup.map_mono (f := e.toMonoidHom) (hmax _ hP1 hP3 hP4)
  rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective] at this

end CFSG.Quasithin.C2Push

namespace CFSG.Quasithin.H13.L1295
open CFSG.Quasithin
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.oTwoUpper_le_of_normal_sup_ch6 {H N S : Subgroup G} (hNH : N ≤ H)
    (hN : (N.subgroupOf H).Normal) (hS : IsPGroup 2 S) (hSH : S ≤ H) (hH : H ≤ N ⊔ S) :
    oTwoUpper H ≤ N := by
  refine oTwoUpper_le_of_pow_mem fun x hx => ?_
  have hsup : N.subgroupOf H ⊔ S.subgroupOf H = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hNH hSH]
    exact Subgroup.subgroupOf_eq_top.mpr hH
  have hx' : (⟨x, hx⟩ : ↥H) ∈ N.subgroupOf H ⊔ S.subgroupOf H := by
    rw [hsup]
    exact Subgroup.mem_top _
  obtain ⟨n, hn, s, hs, hns⟩ := Subgroup.mem_sup_of_normal_left.mp hx'
  have hS' : IsPGroup 2 (S.subgroupOf H) := hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSH).symm
  obtain ⟨k, hk⟩ := hS' ⟨s, hs⟩
  refine ⟨k, ?_⟩
  have hs1 : s ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h1 : (QuotientGroup.mk (⟨x, hx⟩ : ↥H) : ↥H ⧸ N.subgroupOf H) = QuotientGroup.mk s := by
    rw [← hns, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
  have h2 : (QuotientGroup.mk ((⟨x, hx⟩ : ↥H) ^ 2 ^ k) : ↥H ⧸ N.subgroupOf H) = 1 := by
    rw [QuotientGroup.mk_pow, h1, ← QuotientGroup.mk_pow, hs1, QuotientGroup.mk_one]
  rw [QuotientGroup.eq_one_iff] at h2
  simpa using Subgroup.mem_subgroupOf.mp h2

end CFSG.Quasithin.H13.L1295

namespace CFSG.Quasithin.H13.L319
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ASVolI.burnsideC56_pCoreOf_oTwoUpper (H : Subgroup G) :
    pCoreOf 2 (oTwoUpper H) = oTwoUpper H ⊓ pCoreOf 2 H := by
  have hXH : oTwoUpper H ≤ H := oTwoUpper_le H
  have hXn : H ≤ Subgroup.normalizer (oTwoUpper H : Set G) := le_normalizer_oTwoUpper H
  apply le_antisymm
  · refine le_inf (CFSG.LieType.BorelTits.pCoreOf_le 2 _) ?_
    exact CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
      ((CFSG.LieType.BorelTits.pCoreOf_le 2 _).trans hXH)
      (hXn.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 _))
      (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 _)
  · refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left ?_
      ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H).to_le inf_le_right)
    intro x hx
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨Subgroup.le_normalizer hx, CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H (hXH hx)⟩

end CFSG.Quasithin.H13.L319

namespace CFSG.Quasithin.S15221
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oTwoUpper_idem_eq (X : Subgroup G) : oTwoUpper (oTwoUpper X) = oTwoUpper X := by
  apply le_antisymm (oTwoUpper_le _)
  refine (Subgroup.closure_le _).mpr fun x hx => ?_
  exact mem_oTwoUpper_of_odd (mem_oTwoUpper_of_odd hx.1 hx.2) hx.2

end CFSG.Quasithin.S15221

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.EmptyFaithfulMultiple.oTwoUpper_sup_eq_of_isPGroup' {R Y : Subgroup G} (hR : IsPGroup 2 R)
    (hRY : R ≤ Subgroup.normalizer (Y : Set G)) (hY : Y = oTwoUpper Y) :
    oTwoUpper (Y ⊔ R) = Y := by
  refine (eq_oTwoUpper_of_pow_mem le_sup_left (fun x hx => ?_) hY).symm
  have hx' : x ∈ ((Y ⊔ R : Subgroup G) : Set G) := hx
  rw [Subgroup.coe_mul_of_right_le_normalizer_left Y R hRY] at hx'
  obtain ⟨y, hy, t, ht, rfl⟩ := Set.mem_mul.mp hx'
  obtain ⟨j, hj⟩ := hR ⟨t, ht⟩
  have hj' : t ^ 2 ^ j = 1 := congrArg Subtype.val hj
  obtain ⟨y', hy', hpow⟩ := GroupTheory.CoprimeActionSupport.exists_pow_eq_mul_pow hy (hRY ht) (2 ^ j)
  exact ⟨j, by rw [hpow, hj', mul_one]; exact hy'⟩

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.Quasithin.S1567
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oTwoUpper_le_oTwoUpper_of_le {X H : Subgroup G} (h : oTwoUpper X ≤ H) :
    oTwoUpper X ≤ oTwoUpper H :=
  (Subgroup.closure_le (oTwoUpper H)).mpr fun _ hx =>
    mem_oTwoUpper_of_odd (h (mem_oTwoUpper_of_odd hx.1 hx.2)) hx.2

end CFSG.Quasithin.S1567

namespace CFSG.Quasithin.H13.Ch4.C57
open CFSG.Quasithin
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.C1Pack12.oTwoUpper_sup_eq_of_sylow [Finite G] {T H : Subgroup G} (hT : IsSylowTwoOf T H) :
    oTwoUpper H ⊔ T = H := by
  classical
  have hKH : oTwoUpper H ≤ H := oTwoUpper_le H
  refine le_antisymm (sup_le hKH hT.1) ?_
  have h1 : (oTwoUpper H ⊔ T).relIndex H ∣ T.relIndex H :=
    Subgroup.relIndex_dvd_of_le_left H le_sup_right
  have h2 : (oTwoUpper H ⊔ T).relIndex H ∣ (oTwoUpper H).relIndex H :=
    Subgroup.relIndex_dvd_of_le_left H le_sup_left
  have h3 : ∃ m : ℕ, (oTwoUpper H).relIndex H = 2 ^ m := by
    have hn : ((oTwoUpper H).subgroupOf H).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hKH).mpr (le_normalizer_oTwoUpper H)
    have hp : IsPGroup 2 (↥H ⧸ (oTwoUpper H).subgroupOf H) := by
      intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper H h.2
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_subgroupOf.mpr hk
    obtain ⟨m, hm⟩ := hp.exists_card_eq
    exact ⟨m, by rw [Subgroup.relIndex, Subgroup.index_eq_card, hm]⟩
  obtain ⟨m, hm⟩ := h3
  rw [hm] at h2
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have hj0 : j = 0 := by
    by_contra hne
    apply hT.2.2
    have h2d : 2 ∣ (oTwoUpper H ⊔ T).relIndex H := by
      rw [hj]
      exact dvd_pow_self 2 hne
    exact h2d.trans h1
  rw [hj0, pow_zero] at hj
  exact Subgroup.relIndex_eq_one.mp hj

end CFSG.Quasithin.H13.Ch4.C57

namespace CFSG.Quasithin.H13
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ASVolI.burnsideC56_oTwoUpper_subgroupOf (X : Subgroup G) :
    (oTwoUpper X).subgroupOf X = oTwoUpper (⊤ : Subgroup ↥X) := by
  have h := oTwoUpper_map X.subtype (⊤ : Subgroup ↥X)
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  rw [h]
  exact Subgroup.comap_map_eq_self_of_injective X.subtype_injective _

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.S146zU.UA
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem mul_mem_of_two_power {K : Subgroup G} {k r : G} (hk : k ∈ K)
    (hr : r ∈ Subgroup.normalizer (K : Set G)) {e : ℕ} (hre : r ^ 2 ^ e = 1)
    (hodd : Odd (orderOf (k * r))) : k * r ∈ K := by
  obtain ⟨k', hk', h⟩ := GroupTheory.CoprimeActionSupport.exists_pow_eq_mul_pow hk hr (2 ^ e)
  rw [hre, mul_one] at h
  have hcop : Nat.Coprime (2 ^ e) (orderOf (k * r)) :=
    Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hodd)
  have h2 := A4.mem_zpowers_pow_of_coprime hcop
  rw [h] at h2
  exact (Subgroup.zpowers_le.mpr hk') h2

end CFSG.Quasithin.S146zU.UA

namespace CFSG.Quasithin.B1Red
open scoped commutatorElement
variable {Ω : Type*} [Group Ω]

public theorem perfect_le_oTwoUpper' [Finite Ω] {K X : Subgroup Ω} (hKX : K ≤ X)
    (hK : Group.IsPerfect ↥K) : K ≤ oTwoUpper X := by
  set M := oTwoUpper X with hM
  have hMn : (M.subgroupOf K).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact (Subgroup.mem_normalizer_iff.mp (le_normalizer_oTwoUpper X (hKX g.2)) n).mp hn⟩
  have hQ : IsPGroup 2 (↥K ⧸ M.subgroupOf K) := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := exists_pow_mem_oTwoUpper X (hKX y.2)
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact hk
  have hperf : Group.IsPerfect (↥K ⧸ M.subgroupOf K) :=
    Group.IsPerfect.ofSurjective (G := K) (G' := ↥K ⧸ M.subgroupOf K)
      (f := QuotientGroup.mk' (M.subgroupOf K)) (QuotientGroup.mk'_surjective _)
  have hnil : Group.IsNilpotent (↥K ⧸ M.subgroupOf K) := hQ.isNilpotent
  have hsub : Subsingleton (↥K ⧸ M.subgroupOf K) := by
    by_contra h
    have : Nontrivial (↥K ⧸ M.subgroupOf K) := not_subsingleton_iff_nontrivial.1 h
    exact Group.IsPerfect.not_isNilpotent _ hnil
  intro k hk
  have h1 : (⟨k, hk⟩ : K) ∈ M.subgroupOf K := by
    have := Subsingleton.elim (QuotientGroup.mk (⟨k, hk⟩ : K) : ↥K ⧸ M.subgroupOf K) 1
    rwa [QuotientGroup.eq_one_iff] at this
  exact h1

end CFSG.Quasithin.B1Red

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {Y : Subgroup G}

public theorem s15_Three_pCoreOf_eq_inf {K : Subgroup G} (hK : IsSubnormal K Y) :
    pCoreOf 2 K = K ⊓ pCoreOf 2 Y := by
  refine le_antisymm (le_inf (CFSG.LieType.BorelTits.pCoreOf_le 2 K)
    (A4.pCoreOf_le_of_subnormal 2 hK)) ?_
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 inf_le_left ?_
    ((CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 Y).to_le inf_le_right)
  refine (le_inf Subgroup.le_normalizer ?_).trans Subgroup.inf_normalizer_le_normalizer_inf
  exact hK.le.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 Y)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13.L32A
open scoped MatrixGroups commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem eq_bot_of_perfect_of_le {K R : Subgroup G} (hKR : K ≤ R) (hR : IsPGroup 2 R)
    (hK : ⁅K, K⁆ = K) : K = ⊥ := by
  have h1 := B1Red.perfect_le_oTwoUpper' (le_refl K) (Subgroup.isPerfect_iff.mpr hK)
  refine eq_bot_iff.mpr (h1.trans ((Subgroup.closure_le _).mpr ?_))
  rintro x ⟨hxK, hodd⟩
  obtain ⟨n, hn⟩ := hR ⟨x, hKR hxK⟩
  have hx2 : x ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have h2 : orderOf x = 1 := Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)) (orderOf_dvd_of_pow_eq_one hx2)
  rw [orderOf_eq_one_iff] at h2
  rw [h2]
  exact (⊥ : Subgroup G).one_mem

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin.F53Push
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem pCoreOf_le_of_sylow [Finite G] {S X : Subgroup G} (hS : IsSylowTwoOf S X) :
    pCoreOf 2 X ≤ S := by
  have hS' : IsPGroup 2 (S.subgroupOf X) :=
    hS.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS.1).symm
  let P : Sylow 2 X := hS'.toSylow hS.2.2
  have : (CFSG.Open.pCore 2 X).Normal := CFSG.LieType.BorelTits.pCore_normal 2
  have h1 : CFSG.Open.pCore 2 X ≤ (P : Subgroup X) :=
    IsPGroup.le_sylow_of_normal (CFSG.LieType.BorelTits.pCore_isPGroup 2) P
  have h2 := Subgroup.map_mono (f := X.subtype) h1
  have h3 : (P : Subgroup X).map X.subtype = S := by
    change (S.subgroupOf X).map X.subtype = S
    rw [Subgroup.map_subgroupOf_eq_of_le hS.1]
  change Subgroup.map X.subtype (CFSG.Open.pCore 2 X) ≤ S
  rw [← h3]
  exact h2

end CFSG.Quasithin.F53Push

namespace CFSG.Quasithin.S1567
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oTwoUpper_sup_le {N P : Subgroup G} (hP : P ≤ Subgroup.normalizer (N : Set G))
    (hp : IsPGroup 2 P) : oTwoUpper (N ⊔ P) ≤ N := by
  refine oTwoUpper_le_of_pow_mem fun x hx => ?_
  have hmulN := Subgroup.coe_mul_of_right_le_normalizer_left N P hP
  have hx' : x ∈ (N : Set G) * (P : Set G) := by rw [← hmulN]; exact hx
  obtain ⟨n, hn, p, hp', rfl⟩ := Set.mem_mul.mp hx'
  obtain ⟨j, hj⟩ := hp ⟨p, hp'⟩
  obtain ⟨n', hn', hnp⟩ := GroupTheory.CoprimeActionSupport.exists_pow_eq_mul_pow hn (hP hp') (2 ^ j)
  refine ⟨j, ?_⟩
  have hp1 : p ^ 2 ^ j = 1 := by simpa using congrArg Subtype.val hj
  rw [hnp, hp1, mul_one]
  exact hn'

end CFSG.Quasithin.S1567

namespace CFSG.Quasithin.H13.A7

public theorem oTwoUpper_subgroupOf {G : Type*} [Group G] [Finite G] {X L : Subgroup G} (hXL : X ≤ L) :
    (oTwoUpper X).subgroupOf L = oTwoUpper (X.subgroupOf L) := by
  have h1 := oTwoUpper_map L.subtype (X.subgroupOf L)
  rw [Subgroup.map_subgroupOf_eq_of_le hXL] at h1
  rw [h1]
  exact Subgroup.comap_map_eq_self_of_injective L.subtype_injective _

end CFSG.Quasithin.H13.A7

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem isSylowTwoOf_of_quasithinIsSylowTwo {T H : Subgroup G} (hT : quasithinIsSylowTwo T)
    (hTH : T ≤ H) : IsSylowTwoOf T H :=
  ⟨hTH, hT.1, fun h => hT.2 (h.trans (by
    simpa [Subgroup.relIndex] using Subgroup.relIndex_dvd_index_of_le hTH))⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.SBc2
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_sup {y : G} {L L' : Subgroup G} (h1 : y ∈ Subgroup.normalizer (L : Set G))
    (h2 : y ∈ Subgroup.normalizer (L' : Set G)) :
    y ∈ Subgroup.normalizer ((L ⊔ L' : Subgroup G) : Set G) := by
  refine A4.mem_normalizer_of_conj_mem fun x hx => ?_
  have hle : L ⊔ L' ≤ (L ⊔ L').comap (MulAut.conj y).toMonoidHom := by
    refine sup_le (fun l hl => ?_) (fun l hl => ?_)
    · exact Subgroup.mem_sup_left ((Subgroup.mem_normalizer_iff.mp h1 l).mp hl)
    · exact Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp h2 l).mp hl)
  exact hle hx

end CFSG.Quasithin.SBc2

namespace CFSG.Quasithin.FixR
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

public theorem pCoreOf_oTwoUpper_le (H : Subgroup G) : pCoreOf 2 (oTwoUpper H) ≤ pCoreOf 2 H := by
  rw [S152Y.pCoreOf_eq_inf_of_normalizer (oTwoUpper_le H) (le_normalizer_oTwoUpper H)]
  exact inf_le_right

end CFSG.Quasithin.FixR

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TwelveNotLe.Tower
open CFSG.Open
open CFSG.QuasithinUnique
open Subgroup
open scoped commutatorElement
variable {A : Type} [Group A] [Finite A]

public theorem pCoreOf_le_of_isSylowTwoOf {T H : Subgroup A} (h : IsSylowTwoOf T H) :
    pCoreOf 2 H ≤ T :=
  CFSG.Quasithin.A4.le_of_normal_of_isSylowTwoOf h (CFSG.LieType.BorelTits.pCoreOf_le 2 H)
    (normal_subgroupOf_pCoreOf_two H) (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H)

end CFSG.LocalAnalysis.RankThreeTheoremC.TwelveNotLe.Tower

namespace CFSG.Quasithin.H13.Sec1215
open CFSG.QuasithinUnique
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

public theorem isSylowTwoOf_of_normalizer_le {K S M : Subgroup G} (hSK : S ≤ K)
    (hNM : Subgroup.normalizer (S : Set G) ≤ M) (hSyl : IsSylowTwoOf S (K ⊓ M)) :
    IsSylowTwoOf S K := by
  rw [A4.isSylowTwoOf_iff_maximal] at hSyl ⊢
  refine ⟨hSK, hSyl.2.1, fun P hPK hP hSP => ?_⟩
  have h1 : P ⊓ Subgroup.normalizer (S : Set G) ≤ S :=
    hSyl.2.2 _ (le_inf (inf_le_left.trans hPK) (inf_le_right.trans hNM)) (hP.to_le inf_le_left)
      (le_inf hSP Subgroup.le_normalizer)
  by_contra hne
  have hlt : S.subgroupOf P < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hne ?_
    intro x hx
    have : (⟨x, hx⟩ : P) ∈ S.subgroupOf P := by rw [htop]; trivial
    exact Subgroup.mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hnc : NormalizerCondition P := Group.normalizerCondition_of_isNilpotent (G := P)
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt (hnc _ hlt)
  have hxNorm : (x : G) ∈ Subgroup.normalizer (S : Set G) := by
    have hxsub : x ∈ (Subgroup.normalizer (S : Set G)).subgroupOf P := by
      rw [Subgroup.subgroupOf_normalizer_eq hSP]
      exact hxN
    exact Subgroup.mem_subgroupOf.mp hxsub
  exact hxnot (Subgroup.mem_subgroupOf.mpr (h1 ⟨x.2, hxNorm⟩))

end CFSG.Quasithin.H13.Sec1215

namespace CFSG.Quasithin.C24Pf
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem isSylowTwoOf_sup {L T : Subgroup G} (hT : IsPGroup 2 ↥T)
    (hTL : T ≤ Subgroup.normalizer (L : Set G)) (h : IsSylowTwoOf (T ⊓ L) L) :
    IsSylowTwoOf T (L ⊔ T) := by
  rw [A4.isSylowTwoOf_iff_maximal]
  refine ⟨le_sup_right, hT, fun P hPH hP hTP => ?_⟩
  intro t ht
  have htH : t ∈ T ⊔ L := by rw [sup_comm]; exact hPH ht
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right T L hTL] at htH
  obtain ⟨r, hr, k, hk, rfl⟩ := htH
  have hkP : k ∈ P := by
    have := P.mul_mem (P.inv_mem (hTP hr)) ht
    simpa using this
  have hmax := ((A4.isSylowTwoOf_iff_maximal).mp h).2.2 (P ⊓ L) inf_le_right hP.to_inf_left
    (le_inf (inf_le_left.trans hTP) inf_le_right)
  exact T.mul_mem hr (hmax ⟨hkP, hk⟩).1

end CFSG.Quasithin.C24Pf

namespace CFSG.Quasithin.B1Red
open scoped commutatorElement
variable {Ω : Type*} [Group Ω]

public theorem mem_of_odd_orderOf_of_mem_sup {N T : Subgroup Ω} (hT : IsPGroup 2 T)
    (hn : T ≤ Subgroup.normalizer (N : Set Ω)) {x : Ω} (hx : x ∈ N ⊔ T)
    (ho : Odd (orderOf x)) : x ∈ N := by
  obtain ⟨n, hnN, t, htT, rfl⟩ := (SignalizerFunctorTheorem.McBride.Near.mem_sup_iff_mul_of_le_normalizer' hn).1 hx
  obtain ⟨j, hj⟩ := hT ⟨t, htT⟩
  exact S146zU.UA.mul_mem_of_two_power hnN (hn htT) (e := j) (congrArg Subtype.val hj) ho

end CFSG.Quasithin.B1Red
