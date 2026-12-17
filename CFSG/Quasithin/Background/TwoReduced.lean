module

public import CFSG.Quasithin.Background.Ordering
public import CFSG.LieType.BorelTits.Basic
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits

variable {G : Type*} [Group G]

@[expose] def IsTwoReducedIn (H V : Subgroup G) : Prop :=
  V ≤ H ∧ H ≤ Subgroup.normalizer (V : Set G) ∧ IsElemAbelian 2 V ∧
    ∀ D : Subgroup G, D ≤ H → H ≤ Subgroup.normalizer (D : Set G) →
      (∀ d ∈ D, ∃ k : ℕ, d ^ (2 ^ k) ∈ Subgroup.centralizer (V : Set G)) →
      D ≤ Subgroup.centralizer (V : Set G)

@[expose] def centerOf (X : Subgroup G) : Subgroup G := X ⊓ Subgroup.centralizer (X : Set G)

private theorem conj_mem_centerOf {O : Subgroup G} {g c : G}
    (hg : g ∈ Subgroup.normalizer (O : Set G)) (hc : c ∈ centerOf O) :
    g * c * g⁻¹ ∈ centerOf O :=
  ⟨(Subgroup.mem_normalizer_iff.mp hg c).mp hc.1, Glauberman.conj_mem_centralizer_of_normalizer hg hc.2⟩

private theorem normalizer_le_normalizer_centralizer (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (S : Set G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro c
  refine ⟨fun hc => Glauberman.conj_mem_centralizer_of_normalizer hg hc, fun hc => ?_⟩
  simpa [mul_assoc] using Glauberman.conj_mem_centralizer_of_normalizer (inv_mem hg) hc

variable [Finite G]

theorem pCoreOf_two_le_sylow (H : Subgroup G) (T : Sylow 2 G) (hTH : (T : Subgroup G) ≤ H) :
    pCoreOf 2 H ≤ T := by
  have : (pCore 2 H).Normal := pCore_normal 2
  have hle : pCore 2 H ≤ (T.subtype hTH : Subgroup H) :=
    (pCore_isPGroup 2).le_sylow_of_normal (T.subtype hTH)
  rintro _ ⟨y, hy, rfl⟩
  have hy' := hle hy
  rw [Sylow.coe_subtype, Subgroup.mem_subgroupOf] at hy'
  exact hy'

theorem omegaOneCenter_le_centerOf_pCoreOf (H : Subgroup G) (T : Sylow 2 G)
    (hTH : (T : Subgroup G) ≤ H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H) :
    quasithinOmegaOneCenter (T : Subgroup G) ≤ centerOf (pCoreOf 2 H) := by
  unfold quasithinOmegaOneCenter
  rw [Subgroup.closure_le]
  rintro z ⟨⟨hzT, hzC⟩, -⟩
  have hO : (pCoreOf 2 H : Set G) ⊆ ((T : Subgroup G) : Set G) :=
    pCoreOf_two_le_sylow H T hTH
  have hzC' : z ∈ Subgroup.centralizer (pCoreOf 2 H : Set G) := Subgroup.centralizer_le hO hzC
  exact ⟨hF ⟨hTH hzT, hzC'⟩, hzC'⟩

omit [Finite G] in
theorem sq_eq_one_of_mem_omegaOneCenter (T : Subgroup G) {z : G}
    (hz : z ∈ quasithinOmegaOneCenter T) : z ^ 2 = 1 := by
  have hle := B2F.omegaOneCenter_le_inf_centralizer T
  refine pow_eq_one_of_mem_closure
    (S := {z | z ∈ T ⊓ Subgroup.centralizer (T : Set G) ∧ z ^ 2 = 1}) (fun x hx => hx.2) ?_ hz
  intro x hx y hy
  exact (hle hy).2 x (hle hx).1

theorem conjClosure_le_centerOf_pCoreOf (H : Subgroup G) (T : Sylow 2 G)
    (hTH : (T : Subgroup G) ≤ H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H)
    {Z : Subgroup G} (hZ : Z ≤ quasithinOmegaOneCenter (T : Subgroup G)) :
    conjClosure Z H ≤ centerOf (pCoreOf 2 H) ∧ IsElemAbelian 2 (conjClosure Z H) := by
  have hZc : Z ≤ centerOf (pCoreOf 2 H) :=
    hZ.trans (omegaOneCenter_le_centerOf_pCoreOf H T hTH hF)
  have hle : conjClosure Z H ≤ centerOf (pCoreOf 2 H) :=
    conjClosure_le fun h hh z hz => conj_mem_centerOf (le_normalizer_pCoreOf 2 H hh) (hZc hz)
  have hcomm : ∀ x ∈ conjClosure Z H, ∀ y ∈ conjClosure Z H, x * y = y * x :=
    fun x hx y hy => (hle hy).2 x (hle hx).1
  refine ⟨hle, ⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩, fun x hx => ?_⟩
  refine pow_eq_one_of_mem_closure
    (S := {x | ∃ h ∈ H, ∃ z ∈ Z, h * z * h⁻¹ = x}) ?_ hcomm hx
  rintro _ ⟨h, -, z, hz, rfl⟩
  rw [conj_pow, sq_eq_one_of_mem_omegaOneCenter _ (hZ hz), mul_one, mul_inv_cancel]

private theorem le_sup_inf_of_two_power {K D : Subgroup G} (T : Sylow 2 G)
    (hTD : (T : Subgroup G) ≤ Subgroup.normalizer (D : Set G))
    (hDK : D ≤ Subgroup.normalizer (K : Set G)) (hD : ∀ d ∈ D, ∃ k : ℕ, d ^ (2 ^ k) ∈ K) :
    D ≤ (K ⊓ D) ⊔ ((T : Subgroup G) ⊓ D) := by
  obtain ⟨n, hn⟩ := exists_relIndex_eq_two_pow' hDK hD
  have hodd := s14111_odd_relIndex T.not_dvd_index hTD
  rw [← Subgroup.relIndex_eq_one]
  have h1 : ((K ⊓ D) ⊔ ((T : Subgroup G) ⊓ D)).relIndex D ∣ 2 ^ n :=
    ((Subgroup.inf_relIndex_right K D).trans hn) ▸ Subgroup.relIndex_dvd_of_le_left D le_sup_left
  have h2 : ((K ⊓ D) ⊔ ((T : Subgroup G) ⊓ D)).relIndex D ∣ ((T : Subgroup G) ⊓ D).relIndex D :=
    Subgroup.relIndex_dvd_of_le_left D le_sup_right
  have hcop : Nat.Coprime (2 ^ n) (((T : Subgroup G) ⊓ D).relIndex D) :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
  exact Nat.eq_one_of_dvd_coprimes hcop h1 h2

theorem isTwoReducedIn_conjClosure (H : Subgroup G) (T : Sylow 2 G)
    (hTH : (T : Subgroup G) ≤ H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H)
    {Z : Subgroup G} (hZ : Z ≤ quasithinOmegaOneCenter (T : Subgroup G)) :
    IsTwoReducedIn H (conjClosure Z H) := by
  obtain ⟨hle, hel⟩ := conjClosure_le_centerOf_pCoreOf H T hTH hF hZ
  refine ⟨hle.trans (inf_le_left.trans (pCoreOf_le 2 H)), le_normalizer_conjClosure Z H, hel, ?_⟩
  intro D hDH hDN hD
  have hTZ : (T : Subgroup G) ≤ Subgroup.centralizer (Z : Set G) :=
    Subgroup.le_centralizer_iff.mp
      ((hZ.trans (B2F.omegaOneCenter_le_inf_centralizer _)).trans inf_le_right)
  have hDle := le_sup_inf_of_two_power T (hTH.trans hDN)
    (hDH.trans ((le_normalizer_conjClosure Z H).trans (normalizer_le_normalizer_centralizer _))) hD
  have hDZ : D ≤ Subgroup.centralizer (Z : Set G) :=
    hDle.trans (sup_le (inf_le_left.trans (Subgroup.centralizer_le (le_conjClosure Z H)))
      (inf_le_left.trans hTZ))
  rw [Subgroup.le_centralizer_iff]
  refine conjClosure_le fun h hh z hz => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  have hd' : h⁻¹ * d * h ∈ D := by
    simpa using (Subgroup.mem_normalizer_iff.mp (hDN (H.inv_mem hh)) d).mp hd
  have hcomm : z * (h⁻¹ * d * h) = (h⁻¹ * d * h) * z := hDZ hd' z hz
  calc d * (h * z * h⁻¹) = h * ((h⁻¹ * d * h) * z) * h⁻¹ := by group
    _ = h * (z * (h⁻¹ * d * h)) * h⁻¹ := by rw [hcomm]
    _ = h * z * h⁻¹ * d := by group

theorem pCoreOf_two_le_of_sylowIn {H T : Subgroup G} (hTH : T ≤ H) (hT2 : IsPGroup 2 T)
    (hTodd : ¬ 2 ∣ T.relIndex H) : pCoreOf 2 H ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (T.subgroupOf H) :=
    hT2.of_equiv (Subgroup.subgroupOfEquivOfLe hTH).symm
  have : (pCore 2 H).Normal := pCore_normal 2
  have hle : pCore 2 H ≤ T.subgroupOf H := by
    have := (pCore_isPGroup 2 (G := H)).le_sylow_of_normal (hp.toSylow hTodd)
    rwa [IsPGroup.toSylow_coe hp hTodd] at this
  rintro _ ⟨y, hy, rfl⟩
  exact Subgroup.mem_subgroupOf.mp (hle hy)

theorem omegaOneCenter_le_centerOf_pCoreOf_of_sylowIn {H T : Subgroup G} (hTH : T ≤ H)
    (hT2 : IsPGroup 2 T) (hTodd : ¬ 2 ∣ T.relIndex H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H) :
    quasithinOmegaOneCenter T ≤ centerOf (pCoreOf 2 H) := by
  unfold quasithinOmegaOneCenter
  rw [Subgroup.closure_le]
  rintro z ⟨⟨hzT, hzC⟩, -⟩
  have hO : (pCoreOf 2 H : Set G) ⊆ (T : Set G) := pCoreOf_two_le_of_sylowIn hTH hT2 hTodd
  have hzC' : z ∈ Subgroup.centralizer (pCoreOf 2 H : Set G) := Subgroup.centralizer_le hO hzC
  exact ⟨hF ⟨hTH hzT, hzC'⟩, hzC'⟩

theorem conjClosure_le_centerOf_pCoreOf_of_sylowIn {H T : Subgroup G} (hTH : T ≤ H)
    (hT2 : IsPGroup 2 T) (hTodd : ¬ 2 ∣ T.relIndex H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H)
    {Z : Subgroup G} (hZ : Z ≤ quasithinOmegaOneCenter T) :
    conjClosure Z H ≤ centerOf (pCoreOf 2 H) ∧ IsElemAbelian 2 (conjClosure Z H) := by
  have hZc : Z ≤ centerOf (pCoreOf 2 H) :=
    hZ.trans (omegaOneCenter_le_centerOf_pCoreOf_of_sylowIn hTH hT2 hTodd hF)
  have hle : conjClosure Z H ≤ centerOf (pCoreOf 2 H) :=
    conjClosure_le fun h hh z hz => conj_mem_centerOf (le_normalizer_pCoreOf 2 H hh) (hZc hz)
  have hcomm : ∀ x ∈ conjClosure Z H, ∀ y ∈ conjClosure Z H, x * y = y * x :=
    fun x hx y hy => (hle hy).2 x (hle hx).1
  refine ⟨hle, ⟨⟨fun x y => Subtype.ext (hcomm x x.2 y y.2)⟩⟩, fun x hx => ?_⟩
  refine pow_eq_one_of_mem_closure
    (S := {x | ∃ h ∈ H, ∃ z ∈ Z, h * z * h⁻¹ = x}) ?_ hcomm hx
  rintro _ ⟨h, -, z, hz, rfl⟩
  rw [conj_pow, sq_eq_one_of_mem_omegaOneCenter _ (hZ hz), mul_one, mul_inv_cancel]

private theorem not_two_dvd_relIndex_inf_of_le {H S D : Subgroup G} (hSH : S ≤ H) (hDH : D ≤ H)
    (hS : ¬ 2 ∣ S.relIndex H) (hSN : S ≤ Subgroup.normalizer (D : Set G)) :
    ¬ 2 ∣ (S ⊓ D).relIndex D := by
  have h1 : (S ⊓ D).relIndex S * S.relIndex (S ⊔ D) = (S ⊓ D).relIndex (S ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left le_sup_left
  have h2 : (S ⊓ D).relIndex D * D.relIndex (S ⊔ D) = (S ⊓ D).relIndex (S ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le_sup_right
  have h3 : D.relIndex (S ⊔ D) = (S ⊓ D).relIndex S :=
    (relIndex_sup_of_le_normalizer_ctl hSN).trans (Subgroup.inf_relIndex_left S D).symm
  have h4 : 0 < (S ⊓ D).relIndex S :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := ((S ⊓ D).subgroupOf S)))
  have h5 : (S ⊓ D).relIndex D = S.relIndex (S ⊔ D) := by
    refine Nat.eq_of_mul_eq_mul_left h4 ?_
    rw [h3] at h2
    rw [mul_comm ((S ⊓ D).relIndex S) ((S ⊓ D).relIndex D), h2, ← h1]
  rw [h5]
  have h6 : S.relIndex (S ⊔ D) * (S ⊔ D).relIndex H = S.relIndex H :=
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hSH hDH)
  exact fun h => hS (h6 ▸ dvd_mul_of_dvd_left h _)

private theorem le_sup_inf_of_two_power_of_sylowIn {H T K D : Subgroup G} (hTH : T ≤ H)
    (hDH : D ≤ H) (hTodd : ¬ 2 ∣ T.relIndex H)
    (hTD : T ≤ Subgroup.normalizer (D : Set G))
    (hDK : D ≤ Subgroup.normalizer (K : Set G)) (hD : ∀ d ∈ D, ∃ k : ℕ, d ^ (2 ^ k) ∈ K) :
    D ≤ (K ⊓ D) ⊔ (T ⊓ D) := by
  obtain ⟨n, hn⟩ := exists_relIndex_eq_two_pow' hDK hD
  have hodd := not_two_dvd_relIndex_inf_of_le hTH hDH hTodd hTD
  rw [← Subgroup.relIndex_eq_one]
  have h1 : ((K ⊓ D) ⊔ (T ⊓ D)).relIndex D ∣ 2 ^ n :=
    ((Subgroup.inf_relIndex_right K D).trans hn) ▸ Subgroup.relIndex_dvd_of_le_left D le_sup_left
  have h2 : ((K ⊓ D) ⊔ (T ⊓ D)).relIndex D ∣ (T ⊓ D).relIndex D :=
    Subgroup.relIndex_dvd_of_le_left D le_sup_right
  have hcop : Nat.Coprime (2 ^ n) ((T ⊓ D).relIndex D) :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd)
  exact Nat.eq_one_of_dvd_coprimes hcop h1 h2

theorem isTwoReducedIn_conjClosure_of_sylowIn {H T : Subgroup G} (hTH : T ≤ H)
    (hT2 : IsPGroup 2 T) (hTodd : ¬ 2 ∣ T.relIndex H)
    (hF : H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H)
    {Z : Subgroup G} (hZ : Z ≤ quasithinOmegaOneCenter T) :
    IsTwoReducedIn H (conjClosure Z H) := by
  obtain ⟨hle, hel⟩ := conjClosure_le_centerOf_pCoreOf_of_sylowIn hTH hT2 hTodd hF hZ
  refine ⟨hle.trans (inf_le_left.trans (pCoreOf_le 2 H)), le_normalizer_conjClosure Z H, hel, ?_⟩
  intro D hDH hDN hD
  have hTZ : T ≤ Subgroup.centralizer (Z : Set G) :=
    Subgroup.le_centralizer_iff.mp
      ((hZ.trans (B2F.omegaOneCenter_le_inf_centralizer _)).trans inf_le_right)
  have hDle := le_sup_inf_of_two_power_of_sylowIn hTH hDH hTodd (hTH.trans hDN)
    (hDH.trans ((le_normalizer_conjClosure Z H).trans (normalizer_le_normalizer_centralizer _))) hD
  have hDZ : D ≤ Subgroup.centralizer (Z : Set G) :=
    hDle.trans (sup_le (inf_le_left.trans (Subgroup.centralizer_le (le_conjClosure Z H)))
      (inf_le_left.trans hTZ))
  rw [Subgroup.le_centralizer_iff]
  refine conjClosure_le fun h hh z hz => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro d hd
  have hd' : h⁻¹ * d * h ∈ D := by
    simpa using (Subgroup.mem_normalizer_iff.mp (hDN (H.inv_mem hh)) d).mp hd
  have hcomm : z * (h⁻¹ * d * h) = (h⁻¹ * d * h) * z := hDZ hd' z hz
  calc d * (h * z * h⁻¹) = h * ((h⁻¹ * d * h) * z) * h⁻¹ := by group
    _ = h * (z * (h⁻¹ * d * h)) * h⁻¹ := by rw [hcomm]
    _ = h * z * h⁻¹ * d := by group

end CFSG.Quasithin

end

namespace CFSG.Quasithin.MinParabolic
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {H : Subgroup G}

public theorem _root_.CFSG.Quasithin.A4.pCoreOf_le_centralizer_of_isTwoReducedIn {V : Subgroup G} (hV : IsTwoReducedIn H V) :
    pCoreOf 2 H ≤ Subgroup.centralizer (V : Set G) := by
  refine hV.2.2.2 _ (CFSG.LieType.BorelTits.pCoreOf_le 2 H)
    (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H) fun d hd => ?_
  obtain ⟨k, hk⟩ := CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H ⟨d, hd⟩
  refine ⟨k, ?_⟩
  have : d ^ 2 ^ k = 1 := congrArg Subtype.val hk
  rw [this]
  exact Subgroup.one_mem _

end CFSG.Quasithin.MinParabolic

namespace CFSG.Quasithin.A4
open CFSG.Open
open CFSG.LieType.BorelTits
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem le_pCoreOf_of_isTwoReducedIn {M V : Subgroup G} (hV : IsTwoReducedIn M V) :
    V ≤ pCoreOf 2 M := by
  have hp : IsPGroup 2 V := fun v => ⟨1, Subtype.ext (by simpa using hV.2.2.1.2 v v.2)⟩
  exact le_pCoreOf_of_le_normalizer 2 hV.1 hV.2.1 hp

end CFSG.Quasithin.A4

namespace CFSG.Quasithin.A4
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem isTwoReducedIn_bot (M : Subgroup G) : IsTwoReducedIn M ⊥ := by
  refine ⟨bot_le, ?_, ⟨inferInstance, fun x hx => ?_⟩, fun D _ _ _ => ?_⟩
  · rw [(Subgroup.normalizer_eq_top_iff).mpr Subgroup.normal_bot]
    exact le_top
  · rw [Subgroup.mem_bot.mp hx]
    simp
  · intro d _
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Subgroup.mem_bot.mp hh]
    simp

end CFSG.Quasithin.A4

namespace CFSG.Quasithin.E6
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem inf_centerOf_ne_bot {T W : Subgroup G} (hT : IsPGroup 2 T) (hWT : W ≤ T)
    (hTW : T ≤ Subgroup.normalizer (W : Set G)) (hW : W ≠ ⊥) : W ⊓ centerOf T ≠ ⊥ := by
  have : Group.IsNilpotent T := hT.isNilpotent
  have hnormal : (W.subgroupOf T).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hTW
  have hne : W.subgroupOf T ≠ ⊥ := by
    intro h
    apply hW
    rw [← Subgroup.map_subgroupOf_eq_of_le hWT, h, Subgroup.map_bot]
  obtain ⟨⟨y, hy⟩, hy1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  intro h0
  apply hy1
  have hyW : (y : G) ∈ W := hy.1
  have hyC : (y : G) ∈ Subgroup.centralizer (T : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy.2 ⟨t, ht⟩)
  have : (y : G) ∈ W ⊓ centerOf T := ⟨hyW, y.2, hyC⟩
  rw [h0, Subgroup.mem_bot] at this
  exact Subtype.ext (Subtype.ext this)

end CFSG.Quasithin.E6

namespace CFSG.Quasithin.S153H
open CFSG.Open
open CFSG.LieType.BorelTits
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem isPGroup_two_center_szn (hc : centerOf L = pCoreOf 2 L) :
    IsPGroup 2 ↥(Subgroup.center ↥L) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro z
  have hz : ((z : ↥L) : G) ∈ pCoreOf 2 L := by
    rw [← hc]
    refine ⟨(z : ↥L).2, ?_⟩
    show ((z : ↥L) : G) ∈ Subgroup.centralizer (L : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨g, hg⟩)
  obtain ⟨k, hk⟩ := pCoreOf_isPGroup 2 L ⟨((z : ↥L) : G), hz⟩
  refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
  have := congrArg Subtype.val hk
  simpa using this

end CFSG.Quasithin.S153H

namespace CFSG.Quasithin.Stroth.Rq.Track
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ASVolI.burnsideC135_U_comm {X : Subgroup G} {x y : G} (hx : x ∈ centerOf X) (hy : y ∈ X) :
    x * y = y * x :=
  ((Subgroup.mem_centralizer_iff.mp hx.2) y hy).symm

end CFSG.Quasithin.Stroth.Rq.Track

namespace CFSG.Quasithin.F112R.St84
open CFSG.Quasithin
open scoped commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem u4q_conj_mem_centerOf {Q : Subgroup H} {g z : H}
    (hg : g ∈ Subgroup.normalizer (Q : Set H)) (hz : z ∈ centerOf Q) :
    g * z * g⁻¹ ∈ centerOf Q := by
  refine ⟨(Subgroup.mem_normalizer_iff.mp hg z).mp hz.1, ?_⟩
  change g * z * g⁻¹ ∈ Subgroup.centralizer (Q : Set H)
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have hy' : g⁻¹ * y * g ∈ Q := by
    have h : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
    exact (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * y * g)).mpr (by rw [h]; exact hy)
  have h1 : (g⁻¹ * y * g) * z = z * (g⁻¹ * y * g) :=
    Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
  calc y * (g * z * g⁻¹) = g * ((g⁻¹ * y * g) * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * y * g)) * g⁻¹ := by rw [h1]
    _ = (g * z * g⁻¹) * y := by group

end CFSG.Quasithin.F112R.St84

namespace CFSG.Quasithin.H13.NQCat.G2Rad
open CFSG.Quasithin
variable {Y : Type*} {X : Type*} [Group Y] [Group X] {ι : Y →* X}

public theorem map_centerOf (hι : Function.Injective ι) (A : Subgroup Y) :
    (centerOf A).map ι = centerOf (A.map ι) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyA, hyC⟩, rfl⟩
    refine ⟨Subgroup.mem_map_of_mem ι hyA, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hyC a ha]
  · rintro ⟨⟨y, hyA, rfl⟩, hxC⟩
    refine ⟨y, ⟨hyA, Subgroup.mem_centralizer_iff.2 fun a ha => hι ?_⟩, rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.1 hxC _ (Subgroup.mem_map_of_mem ι ha)

end CFSG.Quasithin.H13.NQCat.G2Rad

namespace CFSG.Quasithin.H13
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.l32n_card_centerOf (Q : Subgroup G) :
    Nat.card ↥(centerOf Q) = Nat.card ↥(Subgroup.center ↥Q) := by
  have h : (Subgroup.center ↥Q).map Q.subtype = centerOf Q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun h hh => ?_⟩
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨h, hh⟩)
    · rintro ⟨hxQ, hxC⟩
      refine ⟨⟨x, hxQ⟩, Subgroup.mem_center_iff.mpr fun h => Subtype.ext ?_, rfl⟩
      exact Subgroup.mem_centralizer_iff.mp hxC h h.2
  rw [← h, Subgroup.card_map_of_injective Q.subtype_injective]

end CFSG.Quasithin.H13

namespace CFSG.Quasithin

public theorem card_centerOf_eq_card_center {G : Type*} [Group G] (R : Subgroup G) :
    Nat.card ↥(centerOf R) = Nat.card ↥(Subgroup.center ↥R) := by
  have h : (Subgroup.center ↥R).map R.subtype = centerOf R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Subgroup.mem_inf.mpr ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun g hg =>
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨g, hg⟩)⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, Subgroup.mem_center_iff.mpr fun g =>
        Subtype.ext (Subgroup.mem_centralizer_iff.mp hx.2 g g.2), rfl⟩
  rw [← h]
  exact Nat.card_congr ((Subgroup.center ↥R).equivMapOfInjective _ R.subtype_injective).symm

end CFSG.Quasithin

namespace CFSG.Quasithin.FFC
open CFSG.Open
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.Quasithin.C124.centerOf_le_genFitting' (G : Subgroup (MulAut V)) : centerOf G ≤ quasithinGenFitting G := by
  unfold quasithinGenFitting
  refine le_sup_of_le_left (le_sSup ⟨inf_le_left, ?_, ?_⟩)
  · refine ⟨fun x hx g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have hz : (g : MulAut V) * (x : MulAut V) * (g : MulAut V)⁻¹ = (x : MulAut V) :=
      mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_centralizer_iff.1 hx.2 (g : MulAut V) g.2)
    simpa [hz] using hx
  · have : IsMulCommutative ↥(centerOf G) := ⟨⟨fun a b => Subtype.ext
      (Subgroup.mem_centralizer_iff.1 b.2.2 _ a.2.1)⟩⟩
    infer_instance

end CFSG.Quasithin.FFC

namespace CFSG.Quasithin.H13.L14332
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.U3.GC137.centerOf_comm_gc (U : Subgroup G) : ∀ x ∈ centerOf U, ∀ y ∈ centerOf U, x * y = y * x := by
  intro x hx y hy
  exact (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hy).2 x (Subgroup.mem_inf.mp hx).1)

end CFSG.Quasithin.H13.L14332

namespace CFSG.Quasithin.H13.F431.L3.L3OutDatum
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.AGLEmbedding.mem_centerOf_iff_commute {X : Subgroup G} {x : G} :
    x ∈ centerOf X ↔ x ∈ X ∧ ∀ s ∈ X, s * x = x * s := by
  unfold centerOf
  rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  rfl

end CFSG.Quasithin.H13.F431.L3.L3OutDatum

namespace CFSG.GH74.QTGen4.DSGen4
open CFSG.Quasithin
open scoped commutatorElement

public theorem dsa2_centerOf_le {G : Type} [Group G] (X : Subgroup G) : centerOf X ≤ X :=
  fun _ hx => (Subgroup.mem_inf.mp hx).1

end CFSG.GH74.QTGen4.DSGen4

namespace CFSG.ASVolI
open CFSG.Quasithin
variable {M : Type*} {N : Type*} [Group M] [Group N]

public theorem burnsideB46_centerOf_map (φ : M →* N) (hφ : Function.Injective φ) (X : Subgroup M) :
    centerOf (X.map φ) = (centerOf X).map φ := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro x' hx'
    have := hy (φ x') ⟨x', hx', rfl⟩
    exact hφ (by rw [map_mul, map_mul]; exact this)
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg φ (hc x' hx')

end CFSG.ASVolI

namespace CFSG.Quasithin.S151S9U

public theorem mem_centerOf_subgroupOf {G : Type} [Group G] {L B : Subgroup G} (hBL : B ≤ L) (x : ↥L) :
    x ∈ centerOf (B.subgroupOf L) ↔ (x : G) ∈ centerOf B := by
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
    have hy' : (⟨y, hBL hy⟩ : ↥L) ∈ B.subgroupOf L := hy
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx2 _ hy')
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx2 (y : G) hy)

end CFSG.Quasithin.S151S9U

namespace CFSG.Quasithin.F53.Stellmacher
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem le_normalizer_of_le_centerOf {R X : Subgroup G} (h : R ≤ centerOf X) :
    X ≤ Subgroup.normalizer (R : Set G) := by
  intro x hx
  refine Subgroup.centralizer_le_normalizer _ ?_
  rw [Subgroup.mem_centralizer_iff]
  intro r hr
  exact ((Subgroup.mem_centralizer_iff.mp (h hr).2) x hx).symm

end CFSG.Quasithin.F53.Stellmacher

namespace CFSG.Quasithin.F112R
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.SBd9.centerOf_eq_map (Q : Subgroup G) :
    centerOf Q = (Subgroup.center ↥Q).map Q.subtype := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hc y y.2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun z hz => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z, hz⟩)

end CFSG.Quasithin.F112R

namespace CFSG.Quasithin.FFC.B59
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.Quasithin.InternalSec.centerOf_le_quasithinGenFitting {Ω : Type} [Group Ω] (J : Subgroup Ω) :
    centerOf J ≤ quasithinGenFitting J := by
  refine le_sup_of_le_left (le_sSup ⟨fun x hx => hx.1, ⟨fun n hn g => ?_⟩, ?_⟩)
  · rw [Subgroup.mem_subgroupOf] at hn ⊢
    have h1 := Subgroup.mem_centralizer_iff.mp hn.2 (g : Ω) g.2
    refine ⟨J.mul_mem (J.mul_mem g.2 hn.1) (J.inv_mem g.2), ?_⟩
    have e : (g : Ω) * (n : Ω) * (g : Ω)⁻¹ = n := by rw [h1, mul_inv_cancel_right]
    simpa [e] using hn.2
  · let _ : CommGroup ↥(centerOf J) :=
      { (inferInstance : Group ↥(centerOf J)) with
        mul_comm := fun a b => Subtype.ext
          ((Subgroup.mem_centralizer_iff.mp b.2.2 (a : Ω) a.2.1)) }
    exact CommGroup.isNilpotent

end CFSG.Quasithin.FFC.B59

namespace CFSG.Quasithin.H13
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.YS.centerOf_ne_bot_of_pGroup [Finite G] {P : Subgroup G} (hP : IsPGroup 2 P) (hne : P ≠ ⊥) :
    centerOf P ≠ ⊥ := by
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  have hc := hP.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
  intro h0
  have hzP : ((z : P) : G) ∈ centerOf P := by
    refine Subgroup.mem_inf.mpr ⟨(z : P).2, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨g, hg⟩)
  rw [h0, Subgroup.mem_bot] at hzP
  exact hz (Subtype.ext (Subtype.ext hzP))

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.GM22.CaseA3
variable {G : Type*} [Group G]

public theorem isPGroup_sup_two [Finite G] {A B : Subgroup G} (hAB : A ≤ Subgroup.normalizer (B : Set G))
    (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 ↥(A ⊔ B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := hA.exists_card_eq
  obtain ⟨b, hb⟩ := hB.exists_card_eq
  have h1 := Subgroup.relIndex_mul_card (H := B) (K := A ⊔ B)
  rw [inf_eq_left.mpr le_sup_right, relIndex_sup_of_le_normalizer_ctl hAB] at h1
  have h2 := Subgroup.relIndex_mul_card (H := B) (K := A)
  have h3 : B.relIndex A ∣ 2 ^ a := ha ▸ Dvd.intro _ h2
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h3
  exact IsPGroup.of_card (n := c + b) (by rw [← h1, hc, hb, pow_add])

end CFSG.Quasithin.H13.GM22.CaseA3

namespace CFSG.Quasithin.St84

public theorem _root_.CFSG.Quasithin.A1c.centerOf_eq_map_center {G : Type*} [Group G] (S : Subgroup G) :
    centerOf S = (Subgroup.center ↥S).map S.subtype := by
  ext x
  constructor
  · rintro ⟨hxS, hxc⟩
    refine Subgroup.mem_map.mpr ⟨⟨x, hxS⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    exact hxc y y.2
  · rintro ⟨y, hy, rfl⟩
    refine Subgroup.mem_inf.mpr ⟨y.2, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z, hz⟩)

end CFSG.Quasithin.St84

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs
open CFSG.Quasithin
variable {P : Type} {Y : Type} [Group P] [Group Y]

public theorem _root_.CFSG.ASVolI.burnsideC56_tr_centerOf {ι : P →* Y} (hι : Function.Injective ι) (T : Subgroup P) :
    centerOf (T.map ι) = (centerOf T).map ι := by
  ext y
  constructor
  · rintro ⟨hy, hyc⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_map.mpr ⟨x, ⟨hx, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩, rfl⟩
    have := Subgroup.mem_centralizer_iff.mp hyc (ι t) ⟨t, ht, rfl⟩
    exact hι (by rw [map_mul, map_mul]; exact this)
  · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
    refine ⟨Subgroup.mem_map.mpr ⟨x, hx, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hxc t ht]

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs

namespace CFSG.Quasithin.A4
open CFSG.Open
open CFSG.Quasithin.A4
variable {G : Type*} [Group G] [Finite G]

public theorem isTwoReducedIn_sup {M V₁ V₂ : Subgroup G} (h₁ : IsTwoReducedIn M V₁)
    (h₂ : IsTwoReducedIn M V₂) : IsTwoReducedIn M (V₁ ⊔ V₂) := by
  have hcomm : ∀ x ∈ V₁, ∀ y ∈ V₂, x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.mp (pCoreOf_le_centralizer_of_isTwoReducedIn h₁
      (le_pCoreOf_of_isTwoReducedIn h₂ hy)) x hx
  have hunion : V₁ ⊔ V₂ = Subgroup.closure ((V₁ : Set G) ∪ (V₂ : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  have hcommJ : IsMulCommutative (V₁ ⊔ V₂ : Subgroup G) := by
    rw [hunion]
    refine Subgroup.isMulCommutative_closure ?_
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact congrArg Subtype.val (h₁.2.2.1.1.is_comm.comm (⟨x, hx⟩ : V₁) ⟨y, hy⟩)
    · exact hcomm x hx y hy
    · exact (hcomm y hy x hx).symm
    · exact congrArg Subtype.val (h₂.2.2.1.1.is_comm.comm (⟨x, hx⟩ : V₂) ⟨y, hy⟩)
  have hsq : ∀ z ∈ V₁ ⊔ V₂, z ^ 2 = 1 := by
    intro z hz
    rw [hunion] at hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact h₁.2.2.1.2 x hx
      · exact h₂.2.2.1.2 x hx
    | one => simp
    | mul x y hx hy ihx ihy =>
      rw [← hunion] at hx hy
      have hxy : x * y = y * x :=
        congrArg Subtype.val (hcommJ.is_comm.comm (⟨x, hx⟩ : ↥(V₁ ⊔ V₂)) ⟨y, hy⟩)
      rw [(Commute.mul_pow hxy 2 : (x * y) ^ 2 = x ^ 2 * y ^ 2), ihx, ihy, mul_one]
    | inv x _ ih => rw [inv_pow, ih, inv_one]
  refine ⟨sup_le h₁.1 h₂.1, fun g hg =>
    Subgroup.inf_normalizer_le_normalizer_sup _ _ ⟨h₁.2.1 hg, h₂.2.1 hg⟩, ⟨hcommJ, hsq⟩, ?_⟩
  intro D hDM hMD hD
  have key : ∀ V : Subgroup G, V ≤ V₁ ⊔ V₂ → IsTwoReducedIn M V → D ≤ Subgroup.centralizer (V : Set G) := by
    intro V hV hred
    exact hred.2.2.2 D hDM hMD fun d hd => by
      obtain ⟨k, hk⟩ := hD d hd
      exact ⟨k, Subgroup.centralizer_le (fun x hx => hV hx) hk⟩
  exact Subgroup.le_centralizer_iff.mpr (sup_le
    (Subgroup.le_centralizer_iff.mp (key V₁ le_sup_left h₁))
    (Subgroup.le_centralizer_iff.mp (key V₂ le_sup_right h₂)))

end CFSG.Quasithin.A4

namespace CFSG.Quasithin.B2F
universe u
variable {G : Type u} [Group G] {A : Subgroup G} {B : Subgroup G}

end CFSG.Quasithin.B2F

namespace CFSG.Quasithin.E2.Pair
open CFSG.Open
variable {G : Type*} [Group G] {X : Subgroup G} [Finite G]

end CFSG.Quasithin.E2.Pair

namespace CFSG.Quasithin.F112R.St84
open CFSG.Quasithin
open scoped MatrixGroups commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_mem_centerOf_of_mem_normalizer {Q : Subgroup G} {h : G}
    (hh : h ∈ Subgroup.normalizer (Q : Set G)) {z : G} (hz : z ∈ centerOf Q) :
    h * z * h⁻¹ ∈ centerOf Q := by
  obtain ⟨hzQ, hzC⟩ := Subgroup.mem_inf.mp hz
  refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_normalizer_iff.mp hh z).mp hzQ, ?_⟩
  rw [Subgroup.mem_centralizer_iff] at hzC ⊢
  intro y hy
  have hy' : h⁻¹ * y * h ∈ Q := by
    simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) y).mp hy
  calc y * (h * z * h⁻¹) = h * ((h⁻¹ * y * h) * z) * h⁻¹ := by group
    _ = h * (z * (h⁻¹ * y * h)) * h⁻¹ := by rw [hzC (h⁻¹ * y * h) hy']
    _ = h * z * h⁻¹ * y := by group

end CFSG.Quasithin.F112R.St84

namespace CFSG.Quasithin.H13
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.normalizer_le_normalizer_centerOf_self (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) ≤ Subgroup.normalizer (centerOf P : Set G) :=
  Subgroup.le_set_normalizer_iff.mpr fun _ hg _ hx => F112R.St84.u4q_conj_mem_centerOf hg hx

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.F6

public theorem card_centerOf_eq {D E : Type*} [Group D] [Group E] {R : Subgroup D} {R' : Subgroup E}
    (e : ↥R ≃* ↥R') : Nat.card ↥(centerOf R) = Nat.card ↥(centerOf R') := by
  rw [card_centerOf_eq_card_center, card_centerOf_eq_card_center, ← Subgroup.map_center_eq e]
  exact Nat.card_congr ((Subgroup.center ↥R).equivMapOfInjective _ e.injective).toEquiv

end CFSG.Quasithin.F6

namespace CFSG.Quasithin.H13.F431.Un

public theorem centerOf_eq_of_ab {G : Type*} [Group G] {H : Subgroup G}
    (hab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : centerOf H = H := by
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  show x ∈ Subgroup.centralizer (H : Set G)
  rw [Subgroup.mem_centralizer_iff]
  exact fun y hy => hab y hy x hx

end CFSG.Quasithin.H13.F431.Un

namespace CFSG.Quasithin.A1c
open scoped commutatorElement
variable {L : Type*} [Group L]

public theorem mem_centerOf_iff {P : Subgroup L} {z : L} :
    z ∈ centerOf P ↔ z ∈ P ∧ ∀ y ∈ P, y * z = z * y := by
  constructor
  · rintro ⟨hz, hc⟩
    exact ⟨hz, fun y hy => Subgroup.mem_centralizer_iff.1 hc y hy⟩
  · rintro ⟨hz, hc⟩
    exact ⟨hz, Subgroup.mem_centralizer_iff.2 hc⟩

end CFSG.Quasithin.A1c

namespace CFSG.Quasithin.A4
variable {G : Type*} [Group G]

public theorem centerOf_le (R : Subgroup G) : centerOf R ≤ R := inf_le_left

end CFSG.Quasithin.A4

namespace CFSG.Quasithin.C35Pf
variable {A : Type} [Group A] {K : Subgroup A}

public theorem mem_centerOf_iff {x : ↥K} : (x : A) ∈ centerOf K ↔ x ∈ Subgroup.center ↥K := by
  constructor
  · rintro ⟨-, hc⟩
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.1 hc y y.2)
  · intro h
    refine ⟨x.2, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 h ⟨y, hy⟩)

end CFSG.Quasithin.C35Pf

namespace CFSG.AGLEmbedding.KFactProofs.Sp48
open CFSG.Quasithin
variable {G : Type*} {H : Type*} [Group G] [Group H] {f : G →* H}

public theorem centerOf_map (hf : Function.Injective f) (X : Subgroup G) :
    centerOf (X.map f) = (centerOf X).map f := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    refine ⟨x, ⟨hx, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩, rfl⟩
    have := Subgroup.mem_centralizer_iff.1 hz (f y) ⟨y, hy, rfl⟩
    apply hf
    rw [map_mul, map_mul]
    exact this
  · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, Subgroup.mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hxc y hy]

end CFSG.AGLEmbedding.KFactProofs.Sp48

namespace CFSG.Quasithin.R3c11
open CFSG.Quasithin
variable {Y : Type} {Y' : Type} [Group Y] [Group Y']

public theorem centerOf_map (e : Y ≃* Y') (T : Subgroup Y) :
    centerOf (T.map e.toMonoidHom) = (centerOf T).map e.toMonoidHom := by
  ext y'
  obtain ⟨y, rfl⟩ := e.surjective y'
  rw [mem_map_iff_symm]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_map_iff_symm e T y).mp h1, Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
    have := Subgroup.mem_centralizer_iff.mp h2 (e t) ((mem_map_iff_symm e T t).mpr ht)
    exact e.injective (by simpa using this)
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_map_iff_symm e T y).mpr h1, Subgroup.mem_centralizer_iff.mpr fun t' ht' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := ht'
    have := Subgroup.mem_centralizer_iff.mp h2 t ht
    simpa using congrArg e this

end CFSG.Quasithin.R3c11

namespace CFSG.Quasithin.C124
open CFSG.Open
open CFSG.LieType.BorelTits
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.H13.U3.pCoreOf_le_centralizer_of_reduced {X V : Subgroup G} (hred : IsTwoReducedIn X V) :
    pCoreOf 2 X ≤ Subgroup.centralizer (V : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine hred.2.2.2 _ (pCoreOf_le 2 X) (le_normalizer_pCoreOf 2 X) fun d hd => ?_
  obtain ⟨k, hk⟩ := (pCoreOf_isPGroup 2 X) ⟨d, hd⟩
  refine ⟨k, ?_⟩
  have h1 : d ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  rw [h1]
  exact Subgroup.one_mem _

end CFSG.Quasithin.C124

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecB.pCoreOf_le_centralizer_of_isTwoReducedIn {H J V : Subgroup G} (hred : IsTwoReducedIn H V) (hJH : J ≤ H)
    (hHJ : H ≤ Subgroup.normalizer (J : Set G)) :
    pCoreOf 2 J ≤ Subgroup.centralizer (V : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : pCoreOf 2 J ≤ H := (CFSG.LieType.BorelTits.pCoreOf_le 2 J).trans hJH
  have hN : H ≤ Subgroup.normalizer (pCoreOf 2 J : Set G) :=
    hHJ.trans (CFSG.LieType.BorelTits.normalizer_le_normalizer_pCoreOf 2 J)
  refine hred.2.2.2 _ hle hN fun d hd => ?_
  obtain ⟨k, hk⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 J) ⟨d, hd⟩
  refine ⟨k, ?_⟩
  have : d ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  rw [this]
  exact Subgroup.one_mem _

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.Quasithin.C1GN
variable {G : Type*} [Group G]

public theorem centerOf_subgroupOf (T : Subgroup G) :
    (centerOf T).subgroupOf T = Subgroup.center ↥T := by
  ext x
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨-, hx⟩ y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.1 hx (y : G) y.2)
  · intro hx
    refine ⟨x.2, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩
    exact congrArg Subtype.val (hx ⟨y, hy⟩)

end CFSG.Quasithin.C1GN

namespace CFSG.Quasithin.H13.S127.L5
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem map_center_eq_centerOf (K : Subgroup G) :
    (Subgroup.center ↥K).map K.subtype = centerOf K := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k.2, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨g, hg⟩)
  · rintro ⟨hxK, hxc⟩
    refine ⟨⟨x, hxK⟩, Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hxc g g.2

end CFSG.Quasithin.H13.S127.L5

namespace CFSG.Quasithin.EmptyFaithfulMultiple.L15421
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

public theorem relIndex_sup_eq_three {L T₀ : Subgroup G} (hTN : T₀ ≤ Subgroup.normalizer (L : Set G))
    (hinf : L ⊓ T₀ = pCoreOf 2 L) (h3 : (pCoreOf 2 L).relIndex L = 3) :
    T₀.relIndex (L ⊔ T₀) = 3 := by
  rw [sup_comm]
  have h1 := relIndex_sup_of_le_normalizer_ctl hTN
  have h2 := Subgroup.relIndex_mul_card L (T₀ ⊔ L)
  have h4 := Subgroup.relIndex_mul_card L T₀
  have h5 := Subgroup.relIndex_mul_card (pCoreOf 2 L) L
  have h6 := Subgroup.relIndex_mul_card T₀ (T₀ ⊔ L)
  rw [inf_eq_left.mpr le_sup_right, h1] at h2
  rw [hinf] at h4
  rw [inf_eq_left.mpr (CFSG.LieType.BorelTits.pCoreOf_le 2 L), h3] at h5
  rw [inf_eq_left.mpr le_sup_left] at h6
  have hpos : 0 < Nat.card T₀ := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h6, ← h2, ← h5, ← h4]
  ring

end CFSG.Quasithin.EmptyFaithfulMultiple.L15421
