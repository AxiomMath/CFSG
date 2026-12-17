
module

public import CFSG.Quasithin.Background.G6Natural
public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank
open scoped Matrix

structure FFModel where
  Gam : Type
  [gamGroup : Group Gam]
  Amb : Type
  [ambGroup : CommGroup Amb]
  act : Gam → Amb → Amb
  sec : Subgroup Amb
  ker : Subgroup Amb

attribute [instance] FFModel.gamGroup FFModel.ambGroup

namespace FFModel

variable {V : Type*} [CommGroup V]

@[expose] def RealizesVia (D : FFModel) (H : Subgroup (MulAut V)) (U Z : Subgroup V)
    (π : D.Gam →* ↥H) : Prop :=
  Function.Surjective π ∧ Z ≤ U ∧ D.ker ≤ D.sec ∧
  (∀ h : ↥H, ∀ u ∈ U, (h : MulAut V) u ∈ U) ∧ (∀ h : ↥H, ∀ z ∈ Z, (h : MulAut V) z ∈ Z) ∧
  (∀ γ : D.Gam, ∀ m ∈ D.sec, D.act γ m ∈ D.sec) ∧ (∀ γ : D.Gam, ∀ m ∈ D.ker, D.act γ m ∈ D.ker) ∧
  ∃ β : ↥U →* ↥D.sec ⧸ D.ker.subgroupOf D.sec,
    Function.Surjective β ∧ (∀ u : ↥U, β u = 1 ↔ (u : V) ∈ Z) ∧
    ∀ (γ : D.Gam) (u : ↥U) (m : ↥D.sec) (hu : ((π γ : ↥H) : MulAut V) (u : V) ∈ U)
      (hm : D.act γ (m : D.Amb) ∈ D.sec),
      β u = QuotientGroup.mk m →
        β ⟨((π γ : ↥H) : MulAut V) (u : V), hu⟩ = QuotientGroup.mk ⟨D.act γ (m : D.Amb), hm⟩

@[expose] def Realizes (D : FFModel) (H : Subgroup (MulAut V)) (U Z : Subgroup V) : Prop :=
  ∃ π : D.Gam →* ↥H, D.RealizesVia H U Z π

@[expose] def RealizesMod (D : FFModel) (H : Subgroup (MulAut V)) : Prop :=
  D.Realizes H ⊤ ⊥

end FFModel

section Natural

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

@[expose] def natAct (Γ : Subgroup (Matrix.GeneralLinearGroup ι K)) (g : ↥Γ)
    (x : Multiplicative (ι → K)) : Multiplicative (ι → K) :=
  Multiplicative.ofAdd
    ((((g : Matrix.GeneralLinearGroup ι K) : Matrix ι ι K)).mulVec (Multiplicative.toAdd x))

@[expose] def FFModel.nat (Γ : Subgroup (Matrix.GeneralLinearGroup ι K)) : FFModel where
  Gam := ↥Γ
  Amb := Multiplicative (ι → K)
  act := natAct Γ
  sec := ⊤
  ker := ⊥

@[expose] def dualNatAct (Γ : Subgroup (Matrix.GeneralLinearGroup ι K)) (g : ↥Γ)
    (x : Multiplicative (ι → K)) : Multiplicative (ι → K) :=
  Multiplicative.ofAdd
    ((((g⁻¹ : ↥Γ) : Matrix.GeneralLinearGroup ι K) : Matrix ι ι K)ᵀ.mulVec (Multiplicative.toAdd x))

@[expose] def FFModel.dualNat (Γ : Subgroup (Matrix.GeneralLinearGroup ι K)) : FFModel where
  Gam := ↥Γ
  Amb := Multiplicative (ι → K)
  act := dualNatAct Γ
  sec := ⊤
  ker := ⊥

end Natural

section BinaryNatural

variable {V : Type*} [CommGroup V]

@[expose] def BinaryNaturalSL (H : Subgroup (MulAut V)) (U Z : Subgroup V) (d a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    (FFModel.nat (StatedSL d K)).Realizes H U Z

@[expose] def BinaryNaturalSp4 (H : Subgroup (MulAut V)) (U Z : Subgroup V) (a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ a ∧
    (FFModel.nat (StatedSp 2 K)).Realizes H U Z

@[expose] def BinaryNaturalSU3 (H : Subgroup (MulAut V)) (U Z : Subgroup V) (a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (2 ^ a) ^ 2 ∧
    (FFModel.nat (StatedSU 3 (2 ^ a) K)).Realizes H U Z

@[expose] def BinaryNaturalSz (H : Subgroup (MulAut V)) (U Z : Subgroup V) (f : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ f = 2 * a + 1 ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 2 ^ f ∧
    (FFModel.nat (CFSG.Blueprint.suzukiGroup a K)).Realizes H U Z

end BinaryNatural

@[expose] def FFModel.altDn (n : ℕ) : FFModel where
  Gam := ↥(alternatingGroup (Fin n))
  Amb := G6.PermMod n
  act σ x := G6.permAct n (σ : Equiv.Perm (Fin n)) x
  sec := G6.coreMod n
  ker := Subgroup.zpowers (G6.allOnes n) ⊓ G6.coreMod n

@[expose] def FFModel.symDn (n : ℕ) : FFModel where
  Gam := Equiv.Perm (Fin n)
  Amb := G6.PermMod n
  act σ x := G6.permAct n σ x
  sec := G6.coreMod n
  ker := Subgroup.zpowers (G6.allOnes n) ⊓ G6.coreMod n

section Alternating

variable {V : Type*} [CommGroup V]

@[expose] def AlternatingNatural (H : Subgroup (MulAut V)) (U Z : Subgroup V) (n : ℕ) : Prop :=
  (FFModel.altDn n).Realizes H U Z

@[expose] def SymmetricNatural (H : Subgroup (MulAut V)) (U Z : Subgroup V) (n : ℕ) : Prop :=
  (FFModel.symDn n).Realizes H U Z

end Alternating

@[expose] noncomputable def altLift7 :
    ↥(alternatingGroup (Fin 7)) →* ↥(alternatingGroup (Fin 8)) :=
  ((Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin 7 ↪ Fin 8)).comp
      (alternatingGroup (Fin 7)).subtype).codRestrict (alternatingGroup (Fin 8)) fun σ => by
    have h := σ.2
    rw [Equiv.Perm.mem_alternatingGroup] at h ⊢
    have key : Equiv.Perm.sign (Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin 7 ↪ Fin 8)
        (σ : Equiv.Perm (Fin 7))) = Equiv.Perm.sign (σ : Equiv.Perm (Fin 7)) := by
      classical
      rw [Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding]
      convert Equiv.Perm.sign_extendDomain (σ : Equiv.Perm (Fin 7))
        (Equiv.ofInjective (Fin.castSuccEmb : Fin 7 ↪ Fin 8).1 (Fin.castSuccEmb : Fin 7 ↪ Fin 8).2)
    exact key.trans h

@[expose] noncomputable def a7Act
    (α : ↥(alternatingGroup (Fin 8)) ≃* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2))
    (σ : ↥(alternatingGroup (Fin 7))) (x : Multiplicative (Fin 4 → ZMod 2)) :
    Multiplicative (Fin 4 → ZMod 2) :=
  Multiplicative.ofAdd
    ((((α (altLift7 σ) : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2))).mulVec
      (Multiplicative.toAdd x))

@[expose] noncomputable def FFModel.a7Four
    (α : ↥(alternatingGroup (Fin 8)) ≃* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) : FFModel where
  Gam := ↥(alternatingGroup (Fin 7))
  Amb := Multiplicative (Fin 4 → ZMod 2)
  act := a7Act α
  sec := ⊤
  ker := ⊥

section A7

variable {V : Type*} [CommGroup V]

@[expose] def A7Four (H : Subgroup (MulAut V)) (U Z : Subgroup V) : Prop :=
  ∃ α : ↥(alternatingGroup (Fin 8)) ≃* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2),
    (FFModel.a7Four α).Realizes H U Z

end A7

section TripleA6

variable {V : Type*} [CommGroup V]

@[expose] def TripleA6Six (H : Subgroup (MulAut V)) (U Z : Subgroup V) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K) (Γ₀ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) K)),
    Nat.card K = 4 ∧ (∀ g ∈ Γ₀, ((g : Matrix.GeneralLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = 1) ∧
    IsHat ↥Γ₀ ↥(alternatingGroup (Fin 6)) ∧
    (∀ g ∈ Subgroup.center ↥Γ₀, ∃ c : K,
      (((g : ↥Γ₀) : Matrix.GeneralLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = c • 1) ∧
    (FFModel.nat Γ₀).Realizes H U Z

end TripleA6

end CFSG.Quasithin

end

namespace CFSG.Quasithin.S153E58

public theorem realizesVia_mk_sub {V : Type*} [CommGroup V] {Γ : Type} [Group Γ] {A : Type} [CommGroup A]
    (act : Γ → A → A) (hact1 : ∀ γ, act γ 1 = 1) {H : Subgroup (MulAut V)} {U : Subgroup V}
    (π : Γ →* ↥H) (hπ : Function.Surjective π) (hHU : ∀ h : ↥H, ∀ u ∈ U, (h : MulAut V) u ∈ U)
    (e : ↥U ≃* A)
    (he : ∀ (γ : Γ) (u : ↥U) (hu : ((π γ : ↥H) : MulAut V) (u : V) ∈ U),
      e ⟨((π γ : ↥H) : MulAut V) (u : V), hu⟩ = act γ (e u)) :
    (FFModel.mk Γ A act ⊤ ⊥).RealizesVia H U ⊥ π := by
  refine ⟨hπ, bot_le, bot_le, hHU, ?_, fun _ _ _ => trivial, ?_, ?_⟩
  · intro h z hz
    rw [Subgroup.mem_bot] at hz ⊢
    rw [hz, map_one]
  · intro γ m hm
    change m ∈ (⊥ : Subgroup A) at hm
    change act γ m ∈ (⊥ : Subgroup A)
    rw [Subgroup.mem_bot] at hm ⊢
    rw [hm, hact1]
  · let β : ↥U →* ↥(⊤ : Subgroup A) ⧸ (⊥ : Subgroup A).subgroupOf ⊤ :=
      (QuotientGroup.mk' _).comp (Subgroup.topEquiv.symm.toMonoidHom.comp e.toMonoidHom)
    have hβ : ∀ u : ↥U,
        β u = ((Subgroup.topEquiv.symm (e u) : ↥(⊤ : Subgroup A)) :
          ↥(⊤ : Subgroup A) ⧸ (⊥ : Subgroup A).subgroupOf ⊤) := fun _ => rfl
    have hinj : ∀ a b : ↥(⊤ : Subgroup A), ((a : ↥(⊤ : Subgroup A) ⧸
        (⊥ : Subgroup A).subgroupOf ⊤) = b) → a = b := by
      intro a b h
      rw [QuotientGroup.eq, Subgroup.bot_subgroupOf, Subgroup.mem_bot] at h
      exact (inv_mul_eq_one.mp h)
    refine ⟨β, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨⟨m, -⟩, rfl⟩ := QuotientGroup.mk_surjective y
      refine ⟨e.symm m, ?_⟩
      rw [hβ]
      congr 1
      exact Subtype.ext (by simp)
    · intro u
      rw [hβ, QuotientGroup.eq_one_iff, Subgroup.bot_subgroupOf, Subgroup.mem_bot,
        Subgroup.mem_bot]
      constructor
      · intro h
        have h' := congrArg Subtype.val h
        simpa using h'
      · intro h
        have hu1 : u = 1 := Subtype.ext h
        apply Subtype.ext
        simp [hu1]
    · intro γ u m hu hm hum
      rw [hβ] at hum ⊢
      have hm' := hinj _ _ hum
      congr 1
      apply Subtype.ext
      change e ⟨((π γ : ↥H) : MulAut V) (u : V), hu⟩ = act γ (m : A)
      rw [he, ← hm']
      rfl

end CFSG.Quasithin.S153E58

namespace CFSG.Quasithin.FFC
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] {Γ : Subgroup (Matrix.GeneralLinearGroup ι K)}

public theorem natAct_one_right (γ : ↥Γ) : natAct Γ γ 1 = 1 := by
  simp [natAct]

end CFSG.Quasithin.FFC

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s15k_jp_card_eq {W : Type} [CommGroup W] {D : FFModel}
    {J : Subgroup (MulAut W)} {R : Subgroup W} (h : D.Realizes J R ⊥) (hker : D.ker = ⊥) :
    Nat.card R = Nat.card D.sec := by
  obtain ⟨π, -, -, -, -, -, -, -, β, hβs, hβk, -⟩ := h
  have hker' : D.ker.subgroupOf D.sec = ⊥ := by rw [hker, Subgroup.bot_subgroupOf]
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_one]
    intro u hu
    exact Subtype.ext (Subgroup.mem_bot.1 ((hβk u).1 hu))
  rw [Nat.card_congr (Equiv.ofBijective β ⟨hinj, hβs⟩)]
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker').trans
    QuotientGroup.quotientBot).toEquiv

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem s15k_jp_ker_three : (FFModel.symDn 3).ker = ⊥ := by
  show Subgroup.zpowers (G6.allOnes 3) ⊓ G6.coreMod 3 = ⊥
  rw [eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz1
  have hsq : G6.allOnes 3 * G6.allOnes 3 = 1 := by decide +kernel
  have hnot : G6.allOnes 3 ∉ G6.coreMod 3 := by
    rw [G6.mem_coreMod]
    decide +kernel
  have hord : orderOf (G6.allOnes 3) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact hsq) (by decide +kernel)
  have hmod := zpow_mod_orderOf (G6.allOnes 3) k
  rw [hord] at hmod
  simp only [Nat.cast_ofNat] at hmod
  rw [← hmod]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, zpow_zero]
  · exfalso
    apply hnot
    rw [← hmod, h, zpow_one] at hz2
    exact hz2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public theorem c23_binaryNatural_stable {V : Type*} [CommGroup V] {H : Subgroup (MulAut V)}
    {U Z : Subgroup V} {d a : ℕ} (h : BinaryNaturalSL H U Z d a) :
    ∀ φ ∈ H, ∀ u ∈ U, (φ : MulAut V) u ∈ U := by
  obtain ⟨K, _, _, _, π, hπ⟩ := h
  obtain ⟨-, -, -, hstable, -, -, -, -⟩ := hπ
  intro φ hφ u hu
  exact hstable ⟨φ, hφ⟩ u hu

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.C124.YL.A7

public theorem altLift7_inj : Function.Injective altLift7 := fun _ _ h =>
  Subtype.ext (Equiv.Perm.viaEmbeddingHom_injective _ (congrArg Subtype.val h))

end CFSG.Quasithin.C124.YL.A7

namespace CFSG.Quasithin.H13.T325

public theorem card_of_realizes_top {V : Type} [CommGroup V] {D : FFModel} {H : Subgroup (MulAut V)}
    (h : D.Realizes H ⊤ ⊥) : Nat.card V = Nat.card (↥D.sec ⧸ D.ker.subgroupOf D.sec) := by
  obtain ⟨-, -, -, -, -, -, -, -, β, hβs, hβk, -⟩ := h
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_one]
    intro u hu
    have := (hβk u).1 hu
    exact Subtype.ext (Subgroup.mem_bot.mp this)
  rw [← Nat.card_congr (Equiv.ofBijective β ⟨hinj, hβs⟩), Subgroup.card_top]

end CFSG.Quasithin.H13.T325

namespace CFSG.Quasithin.QA26
open Equiv
open Equiv.Perm
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS.K8.card_of_a7Four_bot {K : Subgroup (MulAut V)} {U : Subgroup V} (h : A7Four K U ⊥) :
    Nat.card U = 16 := by
  obtain ⟨α, π, -, -, -, -, -, -, -, β, hβs, hβk, -⟩ := h
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_one]
    intro u hu
    exact Subtype.ext (Subgroup.mem_bot.1 ((hβk u).1 hu))
  rw [Nat.card_congr (Equiv.ofBijective β ⟨hinj, hβs⟩)]
  have hker : (FFModel.a7Four α).ker.subgroupOf (FFModel.a7Four α).sec = ⊥ := by
    have hk : (FFModel.a7Four α).ker = ⊥ := rfl
    rw [hk, Subgroup.bot_subgroupOf]
  have e1 : (↥(FFModel.a7Four α).sec ⧸ (FFModel.a7Four α).ker.subgroupOf
      (FFModel.a7Four α).sec) ≃* ↥(FFModel.a7Four α).sec :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans QuotientGroup.quotientBot
  rw [Nat.card_congr e1.toEquiv]
  show Nat.card ↥(⊤ : Subgroup (Multiplicative (Fin 4 → ZMod 2))) = 16
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  simp

end CFSG.Quasithin.QA26

namespace CFSG.Quasithin.H13.T325

public theorem card_a7Four_sec
    (α : ↥(alternatingGroup (Fin 8)) ≃* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2)) :
    Nat.card (↥(FFModel.a7Four α).sec ⧸
      (FFModel.a7Four α).ker.subgroupOf (FFModel.a7Four α).sec) = 2 ^ 4 := by
  show Nat.card (↥(⊤ : Subgroup (Multiplicative (Fin 4 → ZMod 2))) ⧸
    (⊥ : Subgroup (Multiplicative (Fin 4 → ZMod 2))).subgroupOf ⊤) = 2 ^ 4
  rw [Subgroup.bot_subgroupOf, Nat.card_congr (QuotientGroup.quotientBot).toEquiv,
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin]

end CFSG.Quasithin.H13.T325

namespace CFSG.Quasithin.H13

public theorem zpowers_allOnes_inf_coreMod_five627 :
    Subgroup.zpowers (G6.allOnes 5) ⊓ G6.coreMod 5 = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨k, rfl⟩, hk⟩
  rw [Subgroup.mem_bot]
  have hval : ∀ i, Multiplicative.toAdd ((G6.allOnes 5) ^ k) i = (k : ZMod 2) := by
    intro i
    simp [G6.allOnes, toAdd_zpow]
  have hk' := G6.mem_coreMod.mp hk
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hk'
  have hk0 : (k : ZMod 2) = 0 := by
    have h5 : ∀ c : ZMod 2, (5 : ℕ) • c = c := by decide
    rw [← h5 (k : ZMod 2)]
    exact hk'
  apply Multiplicative.toAdd.injective
  funext i
  rw [hval, hk0]
  rfl

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13

public theorem altDn5_ker_828 : (FFModel.altDn 5).ker = ⊥ := by
  show Subgroup.zpowers (G6.allOnes 5) ⊓ G6.coreMod 5 = ⊥
  rw [eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  rw [Subgroup.mem_bot]
  have ha2 : G6.allOnes 5 * G6.allOnes 5 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    show (1 : ZMod 2) + 1 = 0
    decide
  have hinv : (G6.allOnes 5)⁻¹ = G6.allOnes 5 := inv_eq_of_mul_eq_one_right ha2
  have hzp : ∀ y ∈ Subgroup.zpowers (G6.allOnes 5), y = 1 ∨ y = G6.allOnes 5 := by
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    induction k using Int.induction_on with
    | zero => left; simp
    | succ i ih =>
      rw [zpow_add_one]
      rcases ih (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) with h | h
      · right; rw [h, one_mul]
      · left; rw [h, ha2]
    | pred i ih =>
      rw [zpow_sub_one]
      rcases ih (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) with h | h
      · right; rw [h, one_mul]; exact hinv
      · left; rw [h]; exact mul_inv_cancel _
  have hnot : G6.allOnes 5 ∉ G6.coreMod 5 := by
    rw [G6.mem_coreMod]
    decide
  rcases hzp x hx1 with h | h
  · exact h
  · exact absurd (h ▸ hx2) hnot

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.Ch3z
open G6

public theorem zpowers_allOnes_inf_core_eq_bot {n : ℕ} (hn : Odd n) :
    Subgroup.zpowers (allOnes n) ⊓ coreMod n = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  rw [Subgroup.mem_bot]
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx1
  have h1 : ∀ i : Fin n, Multiplicative.toAdd (allOnes n ^ j) i = (j : ZMod 2) := by
    intro i
    simp [allOnes, toAdd_zpow]
  have hx2' : allOnes n ^ j ∈ coreMod n := hx2
  rw [mem_coreMod] at hx2'
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hx2'
  have hn1 : (n : ZMod 2) = 1 := hn.natCast_zmod_two
  rw [hn1, one_mul] at hx2'
  apply Multiplicative.toAdd.injective
  funext i
  rw [h1 i, hx2']
  rfl

end CFSG.Quasithin.Ch3z

namespace CFSG.Quasithin.H13.A6.A6L76R
open Equiv
open CFSG.Quasithin

public theorem altLift7_last' (σ : alternatingGroup (Fin 7)) :
    ((altLift7 σ : alternatingGroup (Fin 8)) : Perm (Fin 8)) (Fin.last 7) = Fin.last 7 := by
  simp only [altLift7, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Equiv.Perm.viaEmbeddingHom_apply]
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

end CFSG.Quasithin.H13.A6.A6L76R

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s15k_jp_s3_altDn_three_ker : (FFModel.altDn 3).ker = ⊥ := by
  show Subgroup.zpowers (G6.allOnes 3) ⊓ G6.coreMod 3 = ⊥
  rw [eq_bot_iff]
  rintro z ⟨hz1, hz2⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz1
  have hsq : G6.allOnes 3 * G6.allOnes 3 = 1 := by decide +kernel
  have hnot : G6.allOnes 3 ∉ G6.coreMod 3 := by
    rw [G6.mem_coreMod]
    decide +kernel
  have hord : orderOf (G6.allOnes 3) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact hsq) (by decide +kernel)
  have hmod := zpow_mod_orderOf (G6.allOnes 3) k
  rw [hord] at hmod
  simp only [Nat.cast_ofNat] at hmod
  rw [← hmod]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [h, zpow_zero]
  · exfalso
    apply hnot
    rw [← hmod, h, zpow_one] at hz2
    exact hz2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin

public theorem permAct_mem_ker (n : ℕ) (σ : Equiv.Perm (Fin n)) {m : G6.PermMod n}
    (hm : m ∈ Subgroup.zpowers (G6.allOnes n) ⊓ G6.coreMod n) :
    G6.permAct n σ m ∈ Subgroup.zpowers (G6.allOnes n) ⊓ G6.coreMod n := by
  obtain ⟨hz, hcore⟩ := hm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
  refine ⟨Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩, G6.permAct_mem_coreMod σ hcore⟩
  rw [← hk, map_zpow, LocalAnalysis.UniquenessCase.PartTwo.s1611e3_permAct_allOnes]

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.Prop329.Alt7

public theorem _root_.CFSG.QuasithinUnique.B42A57.altDn7_ker : (FFModel.altDn 7).ker = ⊥ := by
  show Subgroup.zpowers (G6.allOnes 7) ⊓ G6.coreMod 7 = ⊥
  rw [eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx1
  have hx2 : G6.allOnes 7 ^ k ∈ G6.coreMod 7 := hx2
  rw [G6.mem_coreMod] at hx2
  simp only [A7.toAdd_allOnes_zpow_seven, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hx2
  have hk : (k : ZMod 2) = 0 := by
    have h7 : (7 : ZMod 2) = 1 := by decide
    rwa [nsmul_eq_mul, Nat.cast_ofNat, h7, one_mul] at hx2
  rw [Subgroup.mem_bot]
  apply Multiplicative.toAdd.injective
  funext i
  rw [A7.toAdd_allOnes_zpow_seven, hk]
  rfl

end CFSG.Quasithin.H13.Prop329.Alt7

namespace CFSG.Quasithin.B42Dispatch
variable {Ω : Type} [Group Ω] [Finite Ω]

public theorem _root_.CFSG.Quasithin.InternalSec.sqtkGroup_mono {G L : Subgroup Ω} (hS : SQTKGroup ↥G) (hLG : L ≤ G) :
    SQTKGroup ↥L := by
  refine ⟨fun p hp hp2 => ?_,
    (hS.2.subgroup (L.subgroupOf G)).of_mulEquiv (Subgroup.subgroupOfEquivOfLe hLG).symm⟩
  exact (CFSG.SectionRank.pRank_top_le_of_injective hp.one_lt (Subgroup.inclusion hLG)
    (Subgroup.inclusion_injective hLG)).trans (hS.1 p hp hp2)

end CFSG.Quasithin.B42Dispatch

namespace CFSG.Quasithin.H13.A7
open Subgroup
open CFSG.Quasithin
open scoped IsMulCommutative

public theorem altDn_seven_mk_injective :
    Function.Injective (QuotientGroup.mk : ↥(FFModel.altDn 7).sec →
      ↥(FFModel.altDn 7).sec ⧸ (FFModel.altDn 7).ker.subgroupOf (FFModel.altDn 7).sec) := by
  intro a b h
  rw [QuotientGroup.eq, mem_subgroupOf, QuasithinUnique.B42A57.altDn7_ker, Subgroup.mem_bot] at h
  have h' : a⁻¹ * b = 1 := Subtype.ext h
  rw [inv_mul_eq_one] at h'
  exact h'

end CFSG.Quasithin.H13.A7

namespace CFSG.Quasithin.EmptyFaithfulMultiple.FFL

public theorem toAdd_permAct_mul_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : G6.PermMod m) (i : Fin m) :
    Multiplicative.toAdd (G6.permAct m σ x * x⁻¹) i =
      Multiplicative.toAdd x (σ⁻¹ i) - Multiplicative.toAdd x i := by
  rw [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, G6.permAct_apply]
  exact (sub_eq_add_neg _ _).symm

end CFSG.Quasithin.EmptyFaithfulMultiple.FFL
