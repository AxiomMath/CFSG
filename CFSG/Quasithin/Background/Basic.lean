module

public import CFSG.Quasithin.Background.TwoReduced

public section

namespace CFSG.Quasithin

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def omegaOneOf (X : Subgroup G) : Subgroup G := Subgroup.closure {x | x ∈ X ∧ x ^ 2 = 1}

@[expose] def omegaOneCenterOf (X : Subgroup G) : Subgroup G := omegaOneOf (centerOf X)

theorem omegaOneCenterOf_eq (T : Subgroup G) :
    omegaOneCenterOf T = quasithinOmegaOneCenter T := rfl

@[expose] def IsMaxElemAbelian (H A : Subgroup G) : Prop :=
  A ≤ H ∧ IsElemAbelian 2 A ∧
    ∀ B : Subgroup G, B ≤ H → IsElemAbelian 2 B → Nat.card B ≤ Nat.card A

@[expose] def thompsonJ (H : Subgroup G) : Subgroup G :=
  ⨆ (A : Subgroup G) (_ : IsMaxElemAbelian H A), A

@[expose] def baum (H : Subgroup G) : Subgroup G :=
  H ⊓ Subgroup.centralizer (omegaOneCenterOf (thompsonJ H) : Set G)

@[expose] def IsFFOffender (H V A : Subgroup G) : Prop :=
  IsMaxElemAbelian H A ∧ ¬ A ≤ Subgroup.centralizer (V : Set G)

@[expose] noncomputable def conjAct (V : Subgroup G) :
    Subgroup.normalizer (V : Set G) →* MulAut V :=
  (V.normalizerMonoidHom).comp (Subgroup.inclusion le_rfl)

@[expose] noncomputable def autOn (H V : Subgroup G) : Subgroup (MulAut V) :=
  ((H.subgroupOf (Subgroup.normalizer (V : Set G))).map (conjAct V))

@[expose] def CGS (S : Subgroup G) : Subgroup G :=
  ⨆ (C : Subgroup G) (_ : C ≤ S) (_ : C ≠ ⊥) (_ : (C.subgroupOf S).Characteristic),
    Subgroup.normalizer (C : Set G)

end CFSG.Quasithin

end

namespace CFSG.QuasithinUnique.GammaExtra
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.Setup.Campbell.thompsonJ_le_of_forall {H K : Subgroup G} (h : ∀ A, IsMaxElemAbelian H A → A ≤ K) :
    thompsonJ H ≤ K :=
  iSup₂_le h

end CFSG.QuasithinUnique.GammaExtra

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann

public theorem sbred_omegaOneCenterOf_le {Y : Type*} [Group Y] (R : Subgroup Y) :
    CFSG.Quasithin.omegaOneCenterOf R ≤ CFSG.Quasithin.centerOf R :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.1

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.Quasithin.H13.L32NSym
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.conjAct_coe15129 (W : Subgroup G) (g : Subgroup.normalizer (W : Set G)) (w : W) :
    ((conjAct W g w : W) : G) = g * w * g⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe W (Subgroup.inclusion le_rfl g) w

end CFSG.Quasithin.H13.L32NSym

namespace CFSG.Quasithin
variable {Γ : Type*} [Group Γ]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.SimsBaumann.sbl2triv_omega_le (Y : Subgroup Γ) : omegaOneCenterOf Y ≤ Y := by
  unfold omegaOneCenterOf omegaOneOf
  rw [Subgroup.closure_le]
  exact fun x hx => hx.1.1

end CFSG.Quasithin

namespace CFSG.RankThree.S4Free.Stell
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.exists_isMaxElemAbelian (H : Subgroup G) : ∃ A, IsMaxElemAbelian H A := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  obtain ⟨A, hA, hmax⟩ := Set.exists_max_image {B : Subgroup G | B ≤ H ∧ IsElemAbelian 2 B}
    (fun B => Nat.card B) (Set.toFinite _) ⟨⊥, bot_le, ⟨⟨⟨fun a b => Subsingleton.elim _ _⟩⟩,
      fun x hx => by rw [Subgroup.mem_bot.1 hx, one_pow]⟩⟩
  exact ⟨A, hA.1, hA.2, fun B hBH hB => hmax B ⟨hBH, hB⟩⟩

end CFSG.RankThree.S4Free.Stell

namespace CFSG.Quasithin.H13.Ch9.FFD
open CFSG.Quasithin
open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] {K : Subgroup G} {V : Subgroup G}

public theorem perfect_autOn (hKN : K ≤ Subgroup.normalizer (V : Set G)) (hperf : ⁅K, K⁆ = K) :
    ⁅autOn K V, autOn K V⁆ = autOn K V := by
  have hK' : ⁅K.subgroupOf (Subgroup.normalizer (V : Set G)),
      K.subgroupOf (Subgroup.normalizer (V : Set G))⁆ =
      K.subgroupOf (Subgroup.normalizer (V : Set G)) := by
    apply Subgroup.map_injective (Subgroup.normalizer (V : Set G)).subtype_injective
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_of_le_left hKN, hperf]
  unfold autOn
  rw [← Subgroup.map_commutator, hK']

end CFSG.Quasithin.H13.Ch9.FFD

namespace CFSG.Quasithin.AutOn
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem coe_conjAct_apply (V : Subgroup G) (g : Subgroup.normalizer (V : Set G)) (v : V) :
    ((conjAct V g v : V) : G) = g * v * (g : G)⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe V (Subgroup.inclusion le_rfl g) v

end CFSG.Quasithin.AutOn

namespace CFSG.Quasithin.H13.Ch4.E443
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.M22F.conjAct_apply_m22f (V : Subgroup G) (n : ↥(Subgroup.normalizer (V : Set G))) (v : ↥V) :
    ((conjAct V n v : ↥V) : G) = (n : G) * (v : G) * (n : G)⁻¹ := by
  unfold conjAct
  simp [Subgroup.normalizerMonoidHom_apply_apply_coe]

end CFSG.Quasithin.H13.Ch4.E443

namespace CFSG.QuasithinUnique.Setup
open CFSG.Quasithin
variable {G : Type*} [Group G] {V : Subgroup G}

public theorem _root_.CFSG.Quasithin.F95gens_conjAct_apply (g : Subgroup.normalizer (V : Set G)) (v : V) :
    ((conjAct V g v : V) : G) = g * v * (g : G)⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe V (Subgroup.inclusion le_rfl g) v

end CFSG.QuasithinUnique.Setup

namespace CFSG.Quasithin
open Subgroup
open CFSG
open scoped commutatorElement
variable {T : Type*} {G' : Type*} [Group T] [Group G']

public theorem omegaOneCenterOf_map_of_injective {f : T →* G'} (hf : Function.Injective f)
    (X : Subgroup T) : omegaOneCenterOf (X.map f) = (omegaOneCenterOf X).map f := by
  unfold omegaOneCenterOf omegaOneOf centerOf
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨⟨y, hyX, rfl⟩, hyC⟩, hx2⟩
    refine ⟨y, ⟨⟨hyX, ?_⟩, ?_⟩, rfl⟩
    · refine Subgroup.mem_centralizer_iff.2 fun w hw => hf ?_
      rw [map_mul, map_mul]
      exact Subgroup.mem_centralizer_iff.1 hyC (f w) ⟨w, hw, rfl⟩
    · apply hf
      rw [map_pow, map_one]
      exact hx2
  · rintro ⟨y, ⟨⟨hyX, hyC⟩, hy2⟩, rfl⟩
    refine ⟨⟨⟨y, hyX, rfl⟩, ?_⟩, by rw [← map_pow, hy2, map_one]⟩
    refine Subgroup.mem_centralizer_iff.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.1 hyC w hw]

end CFSG.Quasithin

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann

public theorem sbred_omegaOneCenterOf_normal {Y : Type*} [Group Y] (R : Subgroup Y)
    [hR : R.Normal] : (CFSG.Quasithin.omegaOneCenterOf R).Normal := by
  refine ⟨fun x hx g => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    have hc : g * y * g⁻¹ ∈ Subgroup.centralizer (R : Set Y) := by
      rw [Subgroup.mem_centralizer_iff]
      intro r hr
      have hr' : g⁻¹ * r * g ∈ R := by simpa using hR.conj_mem r hr g⁻¹
      have key := Subgroup.mem_centralizer_iff.mp hy.1.2 _ hr'
      calc r * (g * y * g⁻¹) = g * ((g⁻¹ * r * g) * y) * g⁻¹ := by group
        _ = g * (y * (g⁻¹ * r * g)) * g⁻¹ := by rw [key]
        _ = g * y * g⁻¹ * r := by group
    have hsq : (g * y * g⁻¹) ^ 2 = 1 := by
      calc (g * y * g⁻¹) ^ 2 = g * y ^ 2 * g⁻¹ := conj_pow
        _ = 1 := by rw [hy.2]; group
    exact Subgroup.subset_closure ⟨⟨hR.conj_mem y hy.1.1 g, hc⟩, hsq⟩
  | one => simp
  | mul x y _ _ ihx ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihx ihy
  | inv x _ ih => simpa [mul_assoc] using Subgroup.inv_mem _ ih

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.Quasithin.H13.A5.SpComp
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.omegaOneCenterOf_le_subgroup (P : Subgroup G) : omegaOneCenterOf P ≤ P :=
  (Subgroup.closure_le _).2 fun _ hx => hx.1.1

end CFSG.Quasithin.H13.A5.SpComp

namespace CFSG.Quasithin.H13.U3.GC137
open Subgroup
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G]

public theorem omegaOneCenterOf_le_gc (S' : Subgroup G) :
    omegaOneCenterOf S' ≤ centerOf S' :=
  (Subgroup.closure_le (centerOf S')).2 fun _ hx => hx.1

end CFSG.Quasithin.H13.U3.GC137

namespace CFSG.Quasithin.Vol2.Ch10.SecC
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem autOn_le_of_acts {A L W : Subgroup G} (hLW : L ≤ Subgroup.normalizer (W : Set G))
    (h : ∀ a ∈ A, ∃ x ∈ L, ∀ w ∈ W, a * w * a⁻¹ = x * w * x⁻¹) : autOn A W ≤ autOn L W := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxL, hx⟩ := h y hy
  refine ⟨⟨x, hLW hxL⟩, hxL, ?_⟩
  ext w
  change x * (w : G) * x⁻¹ = y * w * (y : G)⁻¹
  exact (hx w w.2).symm

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.Quasithin.Vol2.Ch10.SecF
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k90upc_omegaOneCenter_le_center (X : Subgroup G) :
    omegaOneCenterOf X ≤ X ⊓ Subgroup.centralizer (X : Set G) :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.1

end CFSG.Quasithin.Vol2.Ch10.SecF

namespace CFSG.Quasithin.H13.A5
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type} [Group G]

end CFSG.Quasithin.H13.A5

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22s
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22s

namespace CFSG.Quasithin.A4
variable {G : Type*} [Group G]

public theorem sq_eq_one_of_mem_omegaOneCenterOf {R : Subgroup G} {z : G} (hz : z ∈ omegaOneCenterOf R) :
    z ^ 2 = 1 :=
  sq_eq_one_of_mem_omegaOneCenter R hz

end CFSG.Quasithin.A4

namespace CFSG.Quasithin.ModB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_autOn_dvd_card (K V : Subgroup G) : Nat.card ↥(autOn K V) ∣ Nat.card ↥K := by
  refine (Subgroup.card_map_dvd (H := K.subgroupOf (Subgroup.normalizer (V : Set G)))
    (conjAct V)).trans ?_
  let f : ↥(K.subgroupOf (Subgroup.normalizer (V : Set G))) →* ↥K :=
    { toFun := fun x => ⟨(x : ↥(Subgroup.normalizer (V : Set G))).1, x.2⟩
      map_one' := rfl
      map_mul' := fun a b => rfl }
  exact Subgroup.card_dvd_of_injective f (fun a b hab => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : ↥K => (y : G)) hab)

end CFSG.Quasithin.ModB

namespace CFSG.Quasithin.S153D
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.S152Y.normalizer_le_CGS' {R C : Subgroup G} (hC : C ≤ R) (hC1 : C ≠ ⊥)
    (hchar : (C.subgroupOf R).Characteristic) : Subgroup.normalizer (C : Set G) ≤ CGS R := by
  unfold CGS
  exact le_iSup_of_le C (le_iSup_of_le hC (le_iSup_of_le hC1 (le_iSup_of_le hchar le_rfl)))

end CFSG.Quasithin.S153D

namespace CFSG.Quasithin.Vol2.Ch11.SecS
variable {G : Type} [Group G]

public theorem autOn_bot (V : Subgroup G) : autOn ⊥ V = ⊥ := by
  unfold autOn
  simp

end CFSG.Quasithin.Vol2.Ch11.SecS

namespace CFSG.CGT.PushingUpLit.BHS6.SymCover
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {Γ : Type} [Group Γ] {T : Subgroup Γ}

public theorem _root_.CFSG.AGLEmbedding.AscTenThree.le_centralizer_omegaOneCenterOf_self (T : Subgroup Γ) :
    T ≤ Subgroup.centralizer (omegaOneCenterOf T : Set Γ) := by
  intro t ht
  rw [Subgroup.mem_centralizer_iff]
  intro w hw
  have hωT : omegaOneCenterOf T ≤ Subgroup.centralizer (T : Set Γ) :=
    (Subgroup.closure_le _).2 fun x hx => hx.1.2
  exact ((Subgroup.mem_centralizer_iff.mp (hωT hw) t ht)).symm

end CFSG.CGT.PushingUpLit.BHS6.SymCover

namespace CFSG.Quasithin.Vol2.Ch10.SecC
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.CGT.PushingUpLit.T2K.le_thompsonJ' {T A : Subgroup G} (hA : IsMaxElemAbelian T A) :
    A ≤ thompsonJ T :=
  le_iSup₂ (f := fun (B : Subgroup G) (_ : IsMaxElemAbelian T B) => B) A hA

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.Quasithin.KGC31
open scoped Pointwise
variable {A : Type} [Group A]

public theorem thompsonJ_eq_of_unique {R E : Subgroup A} (hE : CFSG.Quasithin.IsMaxElemAbelian R E)
    (huniq : ∀ B : Subgroup A, CFSG.Quasithin.IsMaxElemAbelian R B → B = E) :
    CFSG.Quasithin.thompsonJ R = E := by
  apply le_antisymm
  · exact iSup₂_le fun B hB => (huniq B hB).le
  · exact le_iSup₂_of_le E hE le_rfl

end CFSG.Quasithin.KGC31

namespace CFSG.Quasithin.F112R.St84
open CFSG.Quasithin
open scoped MatrixGroups
variable {G : Type*} [Group G]

public theorem conj_mem_centerOf_tor {Q : Subgroup G} {p z : G}
    (hp : p ∈ Subgroup.normalizer (Q : Set G)) (hz : z ∈ centerOf Q) :
    p * z * p⁻¹ ∈ centerOf Q := by
  refine ⟨(Subgroup.mem_normalizer_iff.mp hp z).mp hz.1,
    Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  have hy' : p⁻¹ * y * p ∈ Q := by
    have e := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hp) y).mp hy
    rwa [inv_inv] at e
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
  calc y * (p * z * p⁻¹) = p * ((p⁻¹ * y * p) * z) * p⁻¹ := by group
    _ = p * (z * (p⁻¹ * y * p)) * p⁻¹ := by rw [hc]
    _ = p * z * p⁻¹ * y := by group

end CFSG.Quasithin.F112R.St84

namespace CFSG.Quasithin.H23P4
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem odd_orderOf_conjAct {V : Subgroup G} {x : G} (hx : x ∈ Subgroup.normalizer (V : Set G))
    (ho : Odd (orderOf x)) : Odd (orderOf (conjAct V ⟨x, hx⟩)) := by
  have h1 := orderOf_map_dvd (conjAct V) (⟨x, hx⟩ : Subgroup.normalizer (V : Set G))
  rw [Subgroup.orderOf_mk] at h1
  exact ho.of_dvd_nat h1

end CFSG.Quasithin.H23P4

namespace CFSG.Quasithin.Vol2.Ch10.SecC.C10KH
open CFSG.Quasithin
open scoped IsMulCommutative Matrix
variable {Γ : Type} [Group Γ] {H : Subgroup Γ} {J : Subgroup Γ} {V : Subgroup Γ}

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecC.C10KH.autOn_two_pow (h2 : ∀ h ∈ H, ∃ e : ℕ, h ^ 2 ^ e ∈ J) :
    ∀ x ∈ autOn H V, ∃ e : ℕ, x ^ 2 ^ e ∈ autOn J V := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : (g : Γ) ∈ H := Subgroup.mem_subgroupOf.mp hg
  obtain ⟨e, he⟩ := h2 _ hg'
  refine ⟨e, ⟨g ^ 2 ^ e, ?_, (map_pow _ _ _)⟩⟩
  show g ^ 2 ^ e ∈ J.subgroupOf (Subgroup.normalizer (V : Set Γ))
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  exact he

end CFSG.Quasithin.Vol2.Ch10.SecC.C10KH

namespace CFSG.Quasithin.Vol2.Ch11.OE1
open Subgroup
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.Quasithin.Vol2.Ch11.OE1

namespace CFSG.Quasithin.H13.VolI
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.omegaOneCenterOf_ne_bot' {T : Subgroup G} (hT : IsPGroup 2 T) (hT0 : T ≠ ⊥) :
    omegaOneCenterOf T ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT0
  have hZ : Nontrivial (Subgroup.center T) := hT.center_nontrivial
  have h2 : 2 ∣ Nat.card (Subgroup.center T) := by
    obtain ⟨k, hk⟩ := (hT.to_subgroup (Subgroup.center T)).exists_card_eq
    have h1 : 1 < Nat.card (Subgroup.center T) := Finite.one_lt_card
    rw [hk] at h1 ⊢
    exact dvd_pow_self 2 (by rintro rfl; simp at h1)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center T) 2 h2
  intro hbot
  have hzmem : ((z : T) : G) ∈ omegaOneCenterOf T := by
    refine Subgroup.subset_closure ⟨?_, ?_⟩
    · refine ⟨(z : T).2, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
      have := Subgroup.mem_center_iff.mp z.2 ⟨x, hx⟩
      exact congrArg (fun w : T => (w : G)) this
    · have h3 : (z : Subgroup.center T) ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
      have h4 := congrArg (fun w : Subgroup.center T => ((w : T) : G)) h3
      simpa using h4
  rw [hbot, Subgroup.mem_bot] at hzmem
  have h5 : z = 1 := Subtype.ext (Subtype.ext hzmem)
  rw [h5, orderOf_one] at hz
  exact absurd hz (by norm_num)

end CFSG.Quasithin.H13.VolI

namespace CFSG.Quasithin.Vol2.Ch11.SecA
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.SBc17.autOn_mono_left {A B V : Subgroup G} (h : A ≤ B) : autOn A V ≤ autOn B V :=
  Subgroup.map_mono fun _ hx => h hx

end CFSG.Quasithin.Vol2.Ch11.SecA

namespace CFSG.Quasithin.YG.AppD

public theorem baum_le_S' {G : Type} [Group G] (S : Subgroup G) : baum S ≤ S := inf_le_left

end CFSG.Quasithin.YG.AppD

namespace CFSG.QuasithinUnique.A5
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {S : Subgroup G}

omit [Finite G] in
public theorem baum_le_S : baum S ≤ S := fun _ hx => hx.1

end CFSG.QuasithinUnique.A5

namespace CFSG.Quasithin.FLc
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.SimsF5.tr_conjAct_apply {V : Subgroup G} {x : G} (hx : x ∈ Subgroup.normalizer (V : Set G)) (v : ↥V) :
    ((conjAct V ⟨x, hx⟩ v : ↥V) : G) = x * v * x⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe V _ v

end CFSG.Quasithin.FLc

namespace CFSG.Quasithin.H13.N1246
open CFSG.Quasithin
open scoped IsMulCommutative Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjAct_mul_mem {V : Subgroup G} {x y : G} (hx : x ∈ Subgroup.normalizer (V : Set G))
    (hy : y ∈ Subgroup.normalizer (V : Set G)) :
    conjAct V ⟨x * y, Subgroup.mul_mem _ hx hy⟩ = conjAct V ⟨x, hx⟩ * conjAct V ⟨y, hy⟩ :=
  map_mul (conjAct V) ⟨x, hx⟩ ⟨y, hy⟩

end CFSG.Quasithin.H13.N1246

namespace CFSG.Quasithin.Der6A
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem omegaOneCenterOf_le_centralizer (Y : Subgroup G) :
    omegaOneCenterOf Y ≤ Subgroup.centralizer (Y : Set G) :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.1.2

end CFSG.Quasithin.Der6A

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22so
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isMax_of_le {T R B : Subgroup G} (hB : CFSG.Quasithin.IsMaxElemAbelian T B) (hBR : B ≤ R)
    (hRT : R ≤ T) : CFSG.Quasithin.IsMaxElemAbelian R B :=
  ⟨hBR, hB.2.1, fun Y hYR hYel => hB.2.2 Y (hYR.trans hRT) hYel⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22so

namespace CFSG.Quasithin.F112Crit
variable {G : Type} [Group G] [Finite G]

public theorem omegaOneOf_ne_bot_of_isPGroup {Y : Subgroup G} (hY : IsPGroup 2 Y) (hne : Y ≠ ⊥) :
    omegaOneOf Y ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hY.exists_card_eq
  have h2 : 2 ∣ Nat.card Y := by
    rcases n with _ | n
    · exact absurd (Subgroup.eq_bot_of_card_eq Y (by simpa using hn)) hne
    · rw [hn, pow_succ]
      exact dvd_mul_left 2 _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 h2
  have hy2 : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
  have hy2' : (y : G) ^ 2 = 1 := by simpa using congrArg Subtype.val hy2
  intro hbot
  have hmem : (y : G) ∈ omegaOneOf Y := Subgroup.subset_closure ⟨y.2, hy2'⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have hy1 : y = 1 := Subtype.ext hmem
  rw [hy1, orderOf_one] at hy
  exact absurd hy (by norm_num)

end CFSG.Quasithin.F112Crit

namespace CFSG.Quasithin.Vol2.Ch11.SecB

public theorem exists_autOn_surjective {G : Type} [Group G] {Kp V : Subgroup G}
    (hKpN : Kp ≤ Subgroup.normalizer (V : Set G)) :
    ∃ f : ↥Kp →* ↥(autOn Kp V), Function.Surjective f :=
  ⟨((conjAct V).subgroupMap (Kp.subgroupOf (Subgroup.normalizer (V : Set G)))).comp
      (Subgroup.subgroupOfEquivOfLe hKpN).symm.toMonoidHom,
    (MonoidHom.subgroupMap_surjective _ _).comp (Subgroup.subgroupOfEquivOfLe hKpN).symm.surjective⟩

end CFSG.Quasithin.Vol2.Ch11.SecB

namespace CFSG.Quasithin.B6
variable {G : Type*} [Group G]

public theorem le_thompsonJ {S A : Subgroup G} (hA : IsMaxElemAbelian S A) : A ≤ thompsonJ S :=
  le_iSup₂_of_le A hA le_rfl

end CFSG.Quasithin.B6

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann

public theorem sbred_isElemAbelian {Y : Type*} [Group Y] (R : Subgroup Y) :
    CFSG.Open.IsElemAbelian 2 (CFSG.Quasithin.omegaOneCenterOf R) := by
  have hle := sbred_omegaOneCenterOf_le R
  have hcomm : ∀ x ∈ CFSG.Quasithin.omegaOneCenterOf R, ∀ y ∈ CFSG.Quasithin.omegaOneCenterOf R,
      x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.mp (hle hy).2 x (hle hx).1
  refine ⟨⟨⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩⟩, fun x hx => ?_⟩
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact hy.2
  | one => exact one_pow 2
  | mul x y hx hy ihx ihy =>
    rw [Commute.mul_pow (hcomm x hx y hy) 2, ihx, ihy, mul_one]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.Quasithin.C1GN
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.Setup.Campbell.thompsonJ_le_self' (S : Subgroup G) : thompsonJ S ≤ S :=
  iSup_le fun _ => iSup_le fun hA => hA.1

end CFSG.Quasithin.C1GN

namespace CFSG.QuasithinUnique.C5
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem thompsonJ_le_baum' (R : Subgroup G) : thompsonJ R ≤ baum R := by
  refine le_inf (iSup₂_le fun A hA => hA.1) ?_
  refine Subgroup.le_centralizer_iff.mpr ?_
  refine (Subgroup.closure_le _).mpr ?_
  rintro z ⟨hz, -⟩
  exact hz.2

end CFSG.QuasithinUnique.C5

namespace CFSG.Quasithin
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_VZ (T M : Subgroup G) : M ≤ Subgroup.normalizer (VZ T M : Set G) :=
  le_normalizer_conjClosure _ M

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
open Subgroup
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem case1_exists_isMaxElemAbelian (H : Subgroup G) :
    ∃ A : Subgroup G, IsMaxElemAbelian H A := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  set s := (Finset.univ : Finset (Subgroup G)).filter (fun A => A ≤ H ∧ IsElemAbelian 2 A)
    with hs
  have hbot : (⊥ : Subgroup G) ∈ s := by
    rw [hs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, bot_le, case1_isElemAbelian_bot⟩
  obtain ⟨A, hAs, hmax⟩ := s.exists_max_image (fun A => Nat.card A) ⟨⊥, hbot⟩
  rw [hs, Finset.mem_filter] at hAs
  refine ⟨A, hAs.2.1, hAs.2.2, fun B hB hBe => hmax B ?_⟩
  rw [hs, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hB, hBe⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

namespace CFSG.Quasithin.Vol2.Ch11.SecS
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.SmithC27.autOn_mono' {V A B : Subgroup G} (hAB : A ≤ B) : autOn A V ≤ autOn B V :=
  Subgroup.map_mono fun _ hx => hAB hx

end CFSG.Quasithin.Vol2.Ch11.SecS

namespace CFSG.CGT.PushingUpLit.BHS7
open CFSG.Quasithin
open scoped commutatorElement
variable {Γ : Type} [Group Γ]

public theorem _root_.CFSG.Quasithin.H13.autOn_sup_eq_sup_autOn {X Z V : Subgroup Γ} (hX : X ≤ Subgroup.normalizer (V : Set Γ))
    (hZ : Z ≤ Subgroup.normalizer (V : Set Γ)) : autOn (X ⊔ Z) V = autOn X V ⊔ autOn Z V := by
  unfold autOn
  rw [Subgroup.subgroupOf_sup hX hZ, Subgroup.map_sup]

end CFSG.CGT.PushingUpLit.BHS7

namespace CFSG.Quasithin.H13.Sec1211Nq
variable {G : Type} [Group G]

public theorem autOn_perfect {A U : Subgroup G} (hA : ⁅A, A⁆ = A)
    (hAU : A ≤ Subgroup.normalizer (U : Set G)) : ⁅autOn A U, autOn A U⁆ = autOn A U := by
  have h1 : ⁅A.subgroupOf (Subgroup.normalizer (U : Set G)),
      A.subgroupOf (Subgroup.normalizer (U : Set G))⁆ =
        A.subgroupOf (Subgroup.normalizer (U : Set G)) := by
    apply Subgroup.map_injective (Subgroup.normalizer (U : Set G)).subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hAU, hA]
  unfold autOn
  rw [← Subgroup.map_commutator, h1]

end CFSG.Quasithin.H13.Sec1211Nq

namespace CFSG.Quasithin.B6
open CFSG.Open
open B6
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.GammaExtra.thompsonJ_eq_of_le [Finite G] {S R : Subgroup G} (hJ : thompsonJ S ≤ R) (hRS : R ≤ S) :
    thompsonJ R = thompsonJ S := by
  obtain ⟨A₀, hA₀⟩ := exists_isMaxElemAbelian S
  apply le_antisymm
  · refine iSup₂_le fun B hB => ?_
    have hB' : IsMaxElemAbelian S B := by
      refine ⟨hB.1.trans hRS, hB.2.1, fun C hCS hC => ?_⟩
      have h1 : Nat.card A₀ ≤ Nat.card B := hB.2.2 A₀ ((le_thompsonJ hA₀).trans hJ) hA₀.2.1
      exact (hA₀.2.2 C hCS hC).trans h1
    exact le_thompsonJ hB'
  · refine iSup₂_le fun A hA => ?_
    have hA' : IsMaxElemAbelian R A :=
      ⟨(le_thompsonJ hA).trans hJ, hA.2.1, fun B hBR hB => hA.2.2 B (hBR.trans hRS) hB⟩
    exact le_thompsonJ hA'

end CFSG.Quasithin.B6

namespace CFSG.Quasithin.FLc
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem conjAct_conj {V : Subgroup G} {x y : G} (hx : x ∈ Subgroup.normalizer (V : Set G))
    (hy : y ∈ Subgroup.normalizer (V : Set G)) (hxyx : x * y * x⁻¹ ∈ Subgroup.normalizer (V : Set G)) :
    conjAct V ⟨x, hx⟩ * conjAct V ⟨y, hy⟩ * (conjAct V ⟨x, hx⟩)⁻¹ = conjAct V ⟨x * y * x⁻¹, hxyx⟩ := by
  have : (⟨x * y * x⁻¹, hxyx⟩ : ↥(Subgroup.normalizer (V : Set G))) =
      ⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_inv]

end CFSG.Quasithin.FLc

namespace CFSG.CGT.PushingUpLit.T2K
open CFSG
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem thompsonJ_le {Q : Subgroup G} : thompsonJ Q ≤ Q :=
  iSup_le fun _ => iSup_le fun hA => hA.1

end CFSG.CGT.PushingUpLit.T2K

namespace CFSG.Quasithin.Vol2.Ch10.SecF
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem omegaOneCenterOf_thompsonJ_le (T : Subgroup G) :
    omegaOneCenterOf (thompsonJ T) ≤ T := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro x ⟨hx, -⟩
  exact (iSup₂_le fun _ hA => hA.1 : thompsonJ T ≤ T) hx.1

end CFSG.Quasithin.Vol2.Ch10.SecF

namespace CFSG.Quasithin.H13.L32A.S2
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjAct_val (A : Subgroup G) {q : G} (hq : q ∈ Subgroup.normalizer (A : Set G))
    (a : ↥A) : ((conjAct A ⟨q, hq⟩ a : ↥A) : G) = q * a * q⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe A (Subgroup.inclusion le_rfl ⟨q, hq⟩) a

end CFSG.Quasithin.H13.L32A.S2

namespace CFSG.Quasithin.C1GN
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem thompsonJ_le_baum (T : Subgroup G) : thompsonJ T ≤ baum T := by
  refine le_inf (Setup.Campbell.thompsonJ_le_self' T) ?_
  intro j hj
  rw [Subgroup.mem_centralizer_iff]
  intro e he
  exact (Subgroup.mem_centralizer_iff.1 (RankThree.PartTwo.Sec15.SimsBaumann.sbred_omegaOneCenterOf_le (thompsonJ T) he).2 j hj).symm

end CFSG.Quasithin.C1GN

namespace CFSG.Quasithin.H13.Ch4.G2Ru
open CFSG.Quasithin
open scoped commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjAct_apply_coe {W₀ : Subgroup G} (n : Subgroup.normalizer (W₀ : Set G)) (w : ↥W₀) :
    ((conjAct W₀ n w : ↥W₀) : G) = (n : G) * w * (n : G)⁻¹ := by
  simp [conjAct, Subgroup.normalizerMonoidHom_apply_apply_coe]

end CFSG.Quasithin.H13.Ch4.G2Ru

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
open CFSG.Quasithin
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

public theorem mem_omegaOneCenter_of_centralizes {T V : Subgroup G} (hV : IsElemAbelian 2 V) (hVT : V ≤ T)
    {v : G} (hv : v ∈ V) (hcent : ∀ j ∈ thompsonJ T, j * v = v * j) :
    v ∈ omegaOneCenterOf (thompsonJ T) := by
  obtain ⟨A, hA⟩ := exists_isMaxElemAbelian T
  have hAJ : A ≤ thompsonJ T := B6.le_thompsonJ hA
  have hv2 : v ^ 2 = 1 := hV.2 v hv
  set B : Subgroup G := Subgroup.closure ((A : Set G) ∪ {v}) with hB
  have hBel : IsElemAbelian 2 B := by
    refine IsElemAbelian.closure_of_commute ?_ ?_
    · rintro a (ha | rfl) b (hb | rfl)
      · exact congrArg Subtype.val (hA.2.1.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
      · exact hcent a (hAJ ha)
      · exact (hcent b (hAJ hb)).symm
      · rfl
    · rintro a (ha | rfl)
      · exact hA.2.1.2 a ha
      · exact hv2
  have hBT : B ≤ T := (Subgroup.closure_le T).2 (by
    rintro a (ha | rfl)
    · exact hA.1 ha
    · exact hVT hv)
  have hAB : A ≤ B := fun a ha => Subgroup.subset_closure (Or.inl ha)
  have hBA : Nat.card B ≤ Nat.card A := hA.2.2 B hBT hBel
  have hAeq : A = B := Subgroup.eq_of_le_of_card_ge hAB hBA
  have hvA : v ∈ A := hAeq ▸ Subgroup.subset_closure (Or.inr rfl)
  refine Subgroup.subset_closure ⟨⟨hAJ hvA, ?_⟩, hv2⟩
  exact Subgroup.mem_centralizer_iff.2 fun j hj => hcent j hj

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound

namespace CFSG.Quasithin.S15223
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_isMaxElemAbelian_not_le {Q O : Subgroup G} (h : ¬ thompsonJ Q ≤ O) :
    ∃ A : Subgroup G, IsMaxElemAbelian Q A ∧ ¬ A ≤ O := by
  by_contra hcon
  push Not at hcon
  exact h (iSup₂_le fun A hA => hcon A hA)

end CFSG.Quasithin.S15223
