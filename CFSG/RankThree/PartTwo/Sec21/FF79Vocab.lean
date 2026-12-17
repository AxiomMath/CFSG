module

public import CFSG.RankThree.PartTwo.Sec21.HeringFFPaperStatements

public section
namespace CFSG.RankThree.PartTwo.Sec21.FF79

open CFSG CFSG.RankThree.PartTwo.Sec21
open CFSG.Assembly.RankThreeEven (localRank)
open CFSG.Assembly.LowTwoRank (StatedClassicalModel)

variable {G : Type} [Group G]

abbrev Cen (x : G) : Subgroup G := Subgroup.centralizer ({x} : Set G)
abbrev CenS (H : Subgroup G) : Subgroup G := Subgroup.centralizer (H : Set G)
abbrev Nor (H : Subgroup G) : Subgroup G := Subgroup.normalizer (H : Set G)
abbrev Op (p : ℕ) (H : Subgroup G) : Subgroup G := inSubgroup (pCore p) H
abbrev Opp (p : ℕ) (H : Subgroup G) : Subgroup G := inSubgroup (pPrimeCore p) H
abbrev Lay (H : Subgroup G) : Subgroup G := inSubgroup (fun K _ => layer K) H
abbrev OUpp (p : ℕ) (H : Subgroup G) : Subgroup G :=
  inSubgroup (fun K _ => Subgroup.normalClosure {g : K | ∃ k : ℕ, g ^ (p ^ k) = 1}) H
abbrev OUp (p : ℕ) (H : Subgroup G) : Subgroup G :=
  inSubgroup (fun K _ => Subgroup.normalClosure {g : K | Nat.Coprime p (orderOf g)}) H
abbrev OppE (p : ℕ) (H : Subgroup G) : Subgroup G :=
  ((layer (H ⧸ pPrimeCore p H)).comap (QuotientGroup.mk' (pPrimeCore p H))).map H.subtype

@[expose] def setMul (H K : Subgroup G) : Set G := {x | ∃ h ∈ H, ∃ k ∈ K, x = h * k}

@[expose] def setMul3 (H K M : Subgroup G) : Set G := {x | ∃ h ∈ H, ∃ k ∈ K, ∃ m ∈ M, x = h * k * m}

@[expose] def IsSylowOf (p : ℕ) (P H : Subgroup G) : Prop :=
  P ≤ H ∧ IsPGroup p P ∧ Nat.Coprime p (P.relIndex H)

@[expose] def ConjInto (x : G) (H : Subgroup G) : Prop := ∃ g : G, g * x * g⁻¹ ∈ H

abbrev conjBy (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

@[expose] def IsElemAb (p k : ℕ) (H : Subgroup G) : Prop :=
  IsElementaryAbelian p H ∧ Nat.card H = p ^ k

@[expose] def IsExtraspecialPlus (m : ℕ) (T : Subgroup G) : Prop :=
  IsExtraspecialPGroup 2 T ∧ Nat.card T = 2 ^ (2 * m + 1) ∧
    ∃ A : Subgroup G, A ≤ T ∧ IsElemAb 2 (m + 1) A

@[expose] def IsLnq (n p f : ℕ) (H : Subgroup G) : Prop :=
  StatedClassicalModel H .PSL n p f

@[expose] def IsTypeLnq (n p f : ℕ) (H : Subgroup G) : Prop :=
  StatedClassicalModel (H ⧸ Subgroup.center H) .PSL n p f

@[expose] def IsFullMonomial (B : Subgroup G) (b b₁ b₂ : G) : Prop :=
  IsElemAb 3 3 B ∧ B = Subgroup.closure {b, b₁, b₂} ∧
    (∀ n ∈ Nor B, ∀ x ∈ ({b, b₁, b₂} : Set G),
      n * x * n⁻¹ ∈ ({b, b⁻¹, b₁, b₁⁻¹, b₂, b₂⁻¹} : Set G)) ∧
    (∃ n ∈ Nor B, n * b * n⁻¹ = b⁻¹ ∧ n * b₁ * n⁻¹ = b₁ ∧ n * b₂ * n⁻¹ = b₂) ∧
    (∃ n ∈ Nor B, n * b * n⁻¹ = b₁ ∧ n * b₁ * n⁻¹ = b ∧ n * b₂ * n⁻¹ = b₂) ∧
    (∃ n ∈ Nor B, n * b * n⁻¹ = b₁ ∧ n * b₁ * n⁻¹ = b₂ ∧ n * b₂ * n⁻¹ = b)

@[expose] def ControlsFusionIn (B : Subgroup G) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ g : G, g * x * g⁻¹ = y → ∃ n ∈ Nor B, n * x * n⁻¹ = y

structure FF79Hyp [Finite G] (n : ℕ) (b : G) (J : Subgroup G) : Prop where
  ord : orderOf b = 3
  std : FFStandardJ b J
  model : IsTypeLnq n 2 1 J
  cyc : FFCentCyclicSylow J
  nsc : FFNotStronglyClosed b
  rank : localRank 3 G = CFSG.Open.pRank 3 (Cen b)

@[expose] def FF79_1_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), (n = 4 ∨ n = 5) → ∀ (b : G) (J : Subgroup G),
    FF79Hyp n b J → ∀ B : Subgroup G, IsSylowOf 3 B (Cen b) →
    IsElemAb 3 3 B ∧ IsElemAb 3 2 (B ⊓ J) ∧ Subgroup.zpowers b ⊔ (B ⊓ J) = B ∧
    ((¬ ConjInto b J ∧ ∀ D : Subgroup G, D ≤ B → Nat.card D = 3 →
        ((∃ g ∈ Nor B, conjBy g (Subgroup.zpowers b) = D) ↔ ¬ D ≤ J)) ∨
     (ConjInto b J ∧ ControlsFusionIn B ∧
        ∃ b₁ ∈ B ⊓ J, ∃ b₂ ∈ B ⊓ J, IsFullMonomial B b b₁ b₂))

@[expose] def FF79_1_4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), (n = 4 ∨ n = 5) → ∀ (b : G) (J : Subgroup G),
    FF79Hyp n b J → ∀ B : Subgroup G, IsSylowOf 3 B (Cen b) →
    Odd (Nat.card (Opp 3 (Cen b))) → (Odd (Nat.card (CenS B)) ∨ n = 5) →
    let X := Opp 3 (Cen b)
    X ≤ CenS B ∧ (X.subgroupOf (CenS B)).Normal ∧
      Nat.Coprime (Nat.card X) 6 ∧ Nat.Coprime (X.relIndex (CenS B)) (Nat.card X) ∧
      (∀ A : Subgroup G, A < B → ConjInto b A → Opp 3 (CenS A) = X) ∧
      ((setMul3 (Subgroup.zpowers b) J X = Cen b ∧
          Nat.card (Cen b) = 3 * Nat.card J * Nat.card X) ∨ Even (Nat.card (CenS B)))

@[expose] def FF79_1_6 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (J T T₀ : Subgroup G), IsLnq 5 2 1 J → IsPGroup 2 T →
    J ≤ Nor T → T₀ ≤ T → J ≤ Nor T₀ → ∀ β ∈ J, orderOf β = 3 → T ⊓ Cen β ≤ T₀ → T₀ = T

structure FF79Sec3 [Finite G] (b : G) (J : Subgroup G) : Prop where
  simple : IsSimpleGroup (generalizedFitting G)
  hyp : FF79Hyp 4 b J ∨ FF79Hyp 5 b J
  rank3 : localRank 3 G = 3
  notConj : ¬ ConjInto b J

structure FF79Sec3Data [Finite G] (b : G) (J B A P D : Subgroup G) : Prop where
  sylB : IsSylowOf 3 B (Cen b)
  sylP : IsSylowOf 3 P (Nor B)
  hAP : A ≤ P
  hbA : P = Subgroup.zpowers b ⊔ A
  hB0A : B ⊓ J ≤ A
  hA : Nat.card A = 3 ^ 4 ∧ IsMulCommutative A ∧ (Monoid.exponent A = 3 ∨ Monoid.exponent A = 9)
  hAN : P ≤ Nor A
  hcomm : ⁅Subgroup.zpowers b, A⁆ = B ⊓ J
  sylD : IsSylowOf 2 D (Nor B ⊓ J)
  hD : Nat.card D = 8 ∧ ¬ IsMulCommutative D ∧ ∃ d ∈ D, orderOf d = 4
  hDA : D ≤ Nor A
  hZ : ∀ z ∈ Subgroup.center D, z ≠ 1 → ∀ a ∈ A, z * a * z⁻¹ = a⁻¹

@[expose] def FF79_3_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J : Subgroup G), FF79Sec3 b J →
    ∀ B : Subgroup G, IsSylowOf 3 B (Cen b) → ∃ A P D : Subgroup G, FF79Sec3Data b J B A P D

@[expose] def FF79ThmAConcl (b : G) : Prop :=
  b ∉ generalizedFitting G ∧ ∀ S : Subgroup G, IsSylowOf 3 S (generalizedFitting G) →
    Nat.card S = 81 ∧ IsMulCommutative S ∧ Monoid.exponent S = 9 ∧
      Nat.card {x : G // x ∈ S ∧ x ^ 3 = 1} = 9

@[expose] def FF79_3_2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J B A P D : Subgroup G), FF79Sec3 b J →
    FF79Sec3Data b J B A P D →
    FF79ThmAConcl b ∨
      (IsElemAb 3 4 A ∧ Odd (Nat.card (CenS B)) ∧ J = OUpp 2 (Cen b) ∧ Monoid.exponent P = 3)

structure FF79Sec3Data' [Finite G] (b : G) (J B A P D : Subgroup G) : Prop
    extends FF79Sec3Data b J B A P D where
  elem : IsElemAb 3 4 A
  oddCB : Odd (Nat.card (CenS B))
  hJ : J = OUpp 2 (Cen b)
  expP : Monoid.exponent P = 3

@[expose] def FF79_3_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J B A P D : Subgroup G), FF79Sec3 b J →
    FF79Sec3Data' b J B A P D → ∀ As : Subgroup G, IsSylowOf 3 As (CenS A) → b ∈ Nor As →
    IsMulCommutative As ∧ IsSylowOf 3 (As ⊔ Subgroup.zpowers b) ⊤

@[expose] def FF79TheoremA_simpleK : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J : Subgroup G),
    IsSimpleGroup G → (∃ x y : G, x * y ≠ y * x) → CFSG.Assembly.KProper CFSG.Assembly.InCatalog G →
      (FF79Hyp 4 b J ∨ FF79Hyp 5 b J) → ConjInto b J

structure FF79Sec4 [Finite G] (b : G) (J B : Subgroup G) (b₁ b₂ : G) : Prop where
  simple : IsSimpleGroup G
  char2 : IsCharacteristicPType G 2
  hyp : FF79Hyp 5 b J
  conj : ConjInto b J
  sylB : IsSylowOf 3 B (Cen b)
  hb₁ : b₁ ∈ B ⊓ J
  hb₂ : b₂ ∈ B ⊓ J
  mono : IsFullMonomial B b b₁ b₂
  nonab : ∃ x y : G, x * y ≠ y * x
  kp : CFSG.Assembly.KProper CFSG.Assembly.InCatalog G

@[expose] def FF79_4_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J B : Subgroup G) (b₁ b₂ : G),
    FF79Sec4 b J B b₁ b₂ → Odd (Nat.card (Opp 3 (Cen b)))

@[expose] def FF79_4_2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J B : Subgroup G) (b₁ b₂ : G),
    FF79Sec4 b J B b₁ b₂ →
    let β := b₁ * b₂; let γ := b₁ ^ 2 * b₂; let H := OUp 3 (Cen β)
    let K := Lay (H ⊓ Cen b); let L := Lay (H ⊓ Cen γ)
    (Subgroup.zpowers β ⊔ H = Cen β ∧ Subgroup.zpowers β ⊓ H = ⊥) ∧
    IsSylowOf 3 (Subgroup.closure {b, γ}) H ∧
    IsLnq 2 2 2 K ∧ IsLnq 3 2 1 L ∧ b ∈ L ∧ γ ∈ K ∧
    Lay H = K ⊔ L ∧ K ⊓ L = ⊥ ∧ K ≤ CenS L ∧
    (setMul (H ⊓ CenS (Subgroup.closure {b, γ})) (Lay H) = H) ∧
    Opp 3 (CenS B) = Opp 3 H ∧ Opp 3 H = Opp 3 (Cen b)

@[expose] def FF79_4_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (b : G) (J B : Subgroup G) (b₁ b₂ : G),
    FF79Sec4 b J B b₁ b₂ →
    Odd (Nat.card (CenS B)) ∧
    (setMul3 (Subgroup.zpowers b) (Opp 3 (Cen b)) J = Cen b ∧
      Nat.card (Cen b) = 3 * Nat.card (Opp 3 (Cen b)) * Nat.card J)

end CFSG.RankThree.PartTwo.Sec21.FF79

end

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF79.m42_Op_le (p : ℕ) (H : Subgroup G) : Op p H ≤ H := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L41
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_conjBy (g : G) (H : Subgroup G) : Nat.card ↥(conjBy g H) = Nat.card ↥H :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.RankThree.PartTwo.Sec21.FF79.L41

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L13b
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.StandardType.GGFF.mem_nor_of_conj_mem {B : Subgroup G} {n : G} (h : ∀ y ∈ B, n * y * n⁻¹ ∈ B) :
    n ∈ Nor B := by
  have hle : B.map (MulAut.conj n).toMonoidHom ≤ B := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have heq : B.map (MulAut.conj n).toMonoidHom = B :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Subgroup.card_map_of_injective (MulAut.conj n).injective])
  refine Subgroup.mem_set_normalizer_iff.mpr (fun y => ⟨h y, fun hy => ?_⟩)
  have : n * y * n⁻¹ ∈ B.map (MulAut.conj n).toMonoidHom := by rw [heq]; exact hy
  obtain ⟨z, hz, hzy⟩ := this
  have : z = y := by
    have := congrArg (fun t => n⁻¹ * t * n) hzy
    simpa [MulAut.conj_apply, mul_assoc] using this
  rwa [← this]

end CFSG.RankThree.PartTwo.Sec21.FF79.L13b

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G]

public theorem cen_inv (x : G) : Cen x⁻¹ = Cen x := by
  ext c
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => by simpa using (show Commute c x⁻¹ from h).inv_right,
    fun h => (show Commute c x from h).inv_right⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem coprime_pPrimeCore (U : Subgroup G) :
    Nat.Coprime 3 (Nat.card (pPrimeCore 3 ↥(CenS U))) := pPrimeCore_coprime_card

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem op2_conj_mem {t c y : G} (hc : c ∈ Cen t) (hy : y ∈ Op 2 (Cen t)) :
    c * y * c⁻¹ ∈ Op 2 (Cen t) := by
  obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.mp hy
  refine Subgroup.mem_map.mpr ⟨⟨c, hc⟩ * y' * ⟨c, hc⟩⁻¹, ?_, by simp⟩
  exact (inferInstance : (CFSG.pCore 2 ↥(Cen t)).Normal).conj_mem y' hy' ⟨c, hc⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_op_two_self {t₀ : G} (ht : orderOf t₀ = 2) : t₀ ∈ Op 2 (Cen t₀) := by
  set c : Cen t₀ := ⟨t₀, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hn : (Subgroup.zpowers c).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hgc : g * c = c * g := Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.2)
    rw [(Commute.zpow_right hgc k).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers c k⟩
  have hp : IsPGroup 2 (Subgroup.zpowers c) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, ht, pow_one])
  have hle : Subgroup.zpowers c ≤ CFSG.pCore 2 ↥(Cen t₀) := le_sSup ⟨hn, hp⟩
  exact ⟨c, hle (Subgroup.mem_zpowers c), rfl⟩

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem op_two_isPGroup (t₀ : G) : IsPGroup 2 (Op 2 (Cen t₀)) :=
  CFSG.pCore_isPGroup.map (Cen t₀).subtype

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem op_two_le (t₀ : G) : Op 2 (Cen t₀) ≤ Cen t₀ := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem v_zpowers_le_nor {x y : G} (h : x * y = y * x) :
    Subgroup.zpowers x ≤ Nor (Subgroup.zpowers y) := by
  have hx : x ∈ Subgroup.centralizer (Subgroup.zpowers y : Set G) := by
    refine Subgroup.mem_centralizer_iff.mpr fun w hw => ?_
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact (Commute.zpow_left (Commute.symm h) m).eq
  exact (Subgroup.zpowers_le).mpr (Subgroup.centralizer_le_normalizer _ hx)

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF81.F4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79

public theorem _root_.CFSG.StandardType.GGFF.mem_conjBy {G : Type} [Group G] {g x : G} {H : Subgroup G} :
    x ∈ conjBy g H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

end CFSG.RankThree.PartTwo.Sec21.FF81.F4

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S58
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s58_conjBy_inf (g : G) (U V : Subgroup G) :
    conjBy g (U ⊓ V) = conjBy g U ⊓ conjBy g V :=
  Subgroup.map_inf_eq _ _ _ (MulAut.conj g).injective

end CFSG.RankThree.PartTwo.Sec21.FF81.S58

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G]

public theorem lay_le (H : Subgroup G) : Lay H ≤ H := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cen_comm {x g : G} (hg : g ∈ Cen x) : x * g = g * x :=
  Subgroup.mem_centralizer_iff.mp hg x rfl

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise
variable {G : Type} [Group G]

public lemma op2_conj {H : Subgroup G} {g y : G} (hg : g ∈ H) (hy : y ∈ Op 2 H) :
    g * y * g⁻¹ ∈ Op 2 H := by
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hy
  exact Subgroup.mem_map.mpr
    ⟨⟨g, hg⟩ * w * ⟨g, hg⟩⁻¹, (pCore_normal (p := 2) (G := H)).conj_mem w hw ⟨g, hg⟩, rfl⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.S3.S36_op2_isPGroup (H : Subgroup G) : IsPGroup 2 (Op 2 H) :=
  (CFSG.pCore_isPGroup (p := 2) (G := H)).map H.subtype

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S36
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.S3.S36_op2_le (K : Subgroup G) : Op 2 K ≤ K := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF81.S36

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF79.m42_mem_cen {x g : G} (h : x * g = g * x) : g ∈ Cen x := by
  rw [Subgroup.mem_centralizer_iff]
  intro h' hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  exact h

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S36
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {t₀ : G}

omit [Finite G] in
public theorem t₀_comm (ht₀L : t₀ ∈ CenS L) {l : G} (hl : l ∈ L) : l * t₀ = t₀ * l :=
  Subgroup.mem_centralizer_iff.mp ht₀L l hl

end CFSG.RankThree.PartTwo.Sec21.FF81.S36

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L14
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem Opp_le (p : ℕ) (H : Subgroup G) : Opp p H ≤ H := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF79.L14

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L14
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF79.m42_Opp_conj_mem {p : ℕ} {H : Subgroup G} {g z : G} (hg : g ∈ H) (hz : z ∈ Opp p H) :
    g * z * g⁻¹ ∈ Opp p H := by
  obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
  refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩ * z' * ⟨g, hg⟩⁻¹, ?_, by simp⟩
  exact (CFSG.pPrimeCore_normal (p := p) (G := H)).conj_mem z' hz' ⟨g, hg⟩

end CFSG.RankThree.PartTwo.Sec21.FF79.L14

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L14
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem Opp_coprime (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    Nat.Coprime p (Nat.card (Opp p H)) := by
  have h : Opp p H = (pPrimeCore p H).map H.subtype := rfl
  rw [h, Subgroup.card_map_of_injective H.subtype_injective]
  exact CFSG.pPrimeCore_coprime_card (p := p) (G := H)

end CFSG.RankThree.PartTwo.Sec21.FF79.L14

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S36
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {t₀ : G}

omit [Finite G] in
public theorem le_cen_of_cenS (ht₀L : t₀ ∈ CenS L) : L ≤ Cen t₀ := fun l hl =>
  Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp ht₀L l hl)

end CFSG.RankThree.PartTwo.Sec21.FF81.S36

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem fs79_cen_le_nor_zpowers (x : H) : Cen x ≤ Nor (Subgroup.zpowers x) := by
  intro g hg
  refine Subgroup.centralizer_le_normalizer _ ?_
  refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact (Commute.zpow_right (Subgroup.mem_centralizer_singleton_iff.mp hg : Commute g x) k).eq.symm

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cen_le_cen_of_mem_zpowers {u x : G} (hx : x ∈ Subgroup.zpowers u) : Cen u ≤ Cen x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  intro z hz
  rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
  exact (Commute.zpow_right hz k).eq

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

public theorem exists_isSylowOf_le {p : ℕ} [Fact p.Prime] {Y R : Subgroup G} (hRY : R ≤ Y)
    (hR : IsPGroup p R) : ∃ Q : Subgroup G, IsSylowOf p Q Y ∧ R ≤ Q := by
  obtain ⟨Q, hQ⟩ := (hR.comap_of_injective Y.subtype Subtype.coe_injective).exists_le_sylow
  refine ⟨(Q : Subgroup Y).map Y.subtype, ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, ?_⟩,
    fun x hx => ⟨⟨x, hRY hx⟩, hQ (Subgroup.mem_comap.mpr hx), rfl⟩⟩
  show Nat.Coprime p ((((Q : Subgroup Y).map Y.subtype).subgroupOf Y).index)
  rw [show ((Q : Subgroup Y).map Y.subtype).subgroupOf Y = Q from
    Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr Q.not_dvd_index

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Levi
open CFSG.RankThree.PartTwo.Sec21.FF79 (Cen Nor)

public theorem _root_.CFSG.StandardType.GGFF.mem_nor_of_closure {G : Type} [Group G] [Finite G] {S : Set G} {y : G}
    (h : ∀ x ∈ S, y * x * y⁻¹ ∈ Subgroup.closure S) : y ∈ Nor (Subgroup.closure S) := by
  have hle : (Subgroup.closure S).map (MulAut.conj y).toMonoidHom ≤ Subgroup.closure S := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact h x hx
  exact Subgroup.mem_normalizer_fintype fun n hn => hle ⟨n, hn, rfl⟩

end CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Levi

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L13b
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem exists_sylowOf (H : Subgroup G) : ∃ P : Subgroup G, IsSylowOf 3 P H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ : Nonempty (Sylow 3 H) := inferInstance
  refine ⟨(P : Subgroup H).map H.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact P.isPGroup.map H.subtype
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (P.not_dvd_index)

end CFSG.RankThree.PartTwo.Sec21.FF79.L13b

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem exists_conj_le_sylowOf {H P Q : Subgroup G} (hP : IsSylowOf 3 P H) (hQH : Q ≤ H)
    (hQ : IsPGroup 3 Q) : ∃ k ∈ H, ∀ x ∈ Q, k * x * k⁻¹ ∈ P := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hPH, hPp, hPi⟩ := hP
  let A : Subgroup ↥H := P.subgroupOf H
  let Q' : Subgroup ↥H := Q.subgroupOf H
  have hAp : IsPGroup 3 A := hPp.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  have hQ'p : IsPGroup 3 Q' := hQ.of_equiv (Subgroup.subgroupOfEquivOfLe hQH).symm
  have hAi : ¬ 3 ∣ A.index := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hPi
  obtain ⟨S, hS⟩ := hQ'p.exists_le_sylow
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq ↥H (hAp.toSylow hAi) S
  refine ⟨((k : ↥H) : G)⁻¹, H.inv_mem k.2, fun x hx => ?_⟩
  have hxS : (⟨x, hQH hx⟩ : ↥H) ∈ ((k • hAp.toSylow hAi : Sylow 3 ↥H) : Subgroup ↥H) := by
    rw [hk]
    exact hS (show (⟨x, hQH hx⟩ : ↥H) ∈ Q' from hx)
  rw [Sylow.coe_subgroup_smul, IsPGroup.toSylow_coe,
    Subgroup.mem_smul_pointwise_iff_exists] at hxS
  obtain ⟨s, hs, hseq⟩ := hxS
  have h1 := congrArg Subtype.val hseq
  have hsP : (s : G) ∈ P := hs
  have h2 : ((k : ↥H) : G) * (s : G) * ((k : ↥H) : G)⁻¹ = x := by
    simpa [MulAut.smul_def, MulAut.conj_apply] using h1
  have h3 : ((k : ↥H) : G)⁻¹ * x * ((k : ↥H) : G) = s := by
    rw [← h2]; group
  have : ((k : ↥H) : G)⁻¹ * x * ((k : ↥H) : G)⁻¹⁻¹ = s := by rw [inv_inv]; exact h3
  rw [this]
  exact hsP

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79.TLn

public theorem sylowOf_card {G : Type} [Group G] [Finite G] {H P : Subgroup G}
    (h : IsSylowOf 3 P H) : Nat.card P = 3 ^ (Nat.card H).factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hle, hp, hcop⟩ := h
  obtain ⟨a, ha⟩ := hp.exists_card_eq
  have h1 := Subgroup.relIndex_mul_card P H
  rw [inf_of_le_left hle, ha] at h1
  have hne : P.relIndex H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact Nat.card_pos.ne' h1.symm
  have hf : (P.relIndex H).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop)
  rw [← h1, Nat.factorization_mul hne (by positivity), add_apply, hf,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, zero_add, ha]

end CFSG.RankThree.PartTwo.Sec21.FF79.TLn

namespace CFSG.RankThree.PartTwo.Sec21.FF81.F4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF81.S36.conjBy_zp {G : Type} [Group G] (y x : G) :
    conjBy y (Subgroup.zpowers x) = Subgroup.zpowers (y * x * y⁻¹) := by
  have := MonoidHom.map_zpowers (MulAut.conj y).toMonoidHom x
  simp [MulAut.conj_apply]

end CFSG.RankThree.PartTwo.Sec21.FF81.F4

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem br_Bcomm {b : G} {J B : Subgroup G} {b₁ b₂ : G} (h4 : FF79Sec4 b J B b₁ b₂) :
    ∀ u ∈ B, ∀ v ∈ B, u * v = v * u := fun u hu v hv =>
  congrArg Subtype.val (h4.mono.1.1.toIsMulCommutative.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem exists_sylowOf_three_ge {H Z : Subgroup G} (hZH : Z ≤ H) (hZ : IsPGroup 3 Z) :
    ∃ R : Subgroup G, IsSylowOf 3 R H ∧ Z ≤ R := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hZ' : IsPGroup 3 (Z.subgroupOf H) := hZ.of_equiv (Subgroup.subgroupOfEquivOfLe hZH).symm
  obtain ⟨P, hP⟩ := hZ'.exists_le_sylow
  refine ⟨(P : Subgroup H).map H.subtype, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact P.isPGroup.map H.subtype
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (P.not_dvd_index)
  · intro x hx
    exact ⟨⟨x, hZH hx⟩, hP (show (⟨x, hZH hx⟩ : ↥H) ∈ Z.subgroupOf H from hx), rfl⟩

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem coprime_three_card_opp (N : Subgroup G) : Nat.Coprime 3 (Nat.card (Opp 3 N)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold Opp inSubgroup
  rw [Subgroup.card_map_of_injective N.subtype_injective]
  exact pPrimeCore_coprime_card

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_cen_iff {x z : G} : z ∈ Cen x ↔ z * x = x * z :=
  Subgroup.mem_centralizer_singleton_iff

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise
variable {G : Type} [Group G]

public lemma card_cent_transport {J' : Subgroup G} {K : Type} [Group K] (e : J' ≃* K) (b : G)
    (hb : b ∈ J') :
    Nat.card ↥(Subgroup.centralizer ({e ⟨b, hb⟩} : Set K)) = Nat.card ↥(J' ⊓ Cen b) := by
  set b' : J' := ⟨b, hb⟩
  have h1 : (Subgroup.centralizer ({e b'} : Set K)).map e.symm.toMonoidHom =
      Subgroup.centralizer ({b'} : Set J') := by
    ext g
    rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff]
    simp only [MulEquiv.symm_symm]
    constructor
    · intro h
      apply e.injective
      rw [map_mul, map_mul]; exact h
    · intro h
      have := congrArg e h
      rwa [map_mul, map_mul] at this
  have h2 : (Subgroup.centralizer ({b'} : Set J')).map J'.subtype = J' ⊓ Cen b := by
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.subtype_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.2, congrArg Subtype.val hc⟩
    · rintro ⟨hg, hc⟩
      exact ⟨⟨g, hg⟩, Subtype.ext hc, rfl⟩
  rw [← h2, Subgroup.card_map_of_injective J'.subtype_injective, ← h1,
    Subgroup.card_map_of_injective e.symm.injective]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
variable {G : Type} [Group G]

public theorem nor_inf {H K : Subgroup G} {g : G} (hH : g ∈ Nor H) (hK : g ∈ Nor K) : g ∈ Nor (H ⊓ K) := by
  rw [Subgroup.mem_normalizer_iff] at hH hK ⊢
  intro x
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hH x, hK x]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF81.F4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF81.S59.comm_elemAb {G : Type} [Group G] {p k : ℕ} {B : Subgroup G} (h : IsElemAb p k B) :
    ∀ x ∈ B, ∀ y ∈ B, x * y = y * x := by
  intro x hx y hy
  have := h.1.toIsMulCommutative.is_comm.comm (⟨x, hx⟩ : B) ⟨y, hy⟩
  exact congrArg Subtype.val this

end CFSG.RankThree.PartTwo.Sec21.FF81.F4

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S55
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cenS_symm {A C : Subgroup G} (h : A ≤ CenS C) : C ≤ CenS A :=
  Subgroup.le_centralizer_iff.mp h

end CFSG.RankThree.PartTwo.Sec21.FF81.S55

namespace CFSG.RankThree.PartTwo.Sec21.FF81.F4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79

public theorem elemAb_pow {G : Type} [Group G] {p k : ℕ} {B : Subgroup G} (h : IsElemAb p k B) :
    ∀ x ∈ B, x ^ p = 1 := by
  have := h.1
  intro x hx
  exact CFSG.elemPow_eq_one_of_isElementaryAbelian x hx

end CFSG.RankThree.PartTwo.Sec21.FF81.F4

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S36
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF79.AS.mem_nor_zpowers_of_comm {t g : G} (h : g * t = t * g) : g ∈ Nor (Subgroup.zpowers t) :=
  Subgroup.mem_normalizer_fintype fun c hc => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
    rw [(Commute.zpow_right h k).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers t k

end CFSG.RankThree.PartTwo.Sec21.FF81.S36

namespace CFSG.RankThree.PartTwo.Sec21.FF79.L13b
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem conj_mem_of_nor {B : Subgroup G} {n x : G} (hn : n ∈ Nor B) (hx : x ∈ B) :
    n * x * n⁻¹ ∈ B :=
  ((Subgroup.mem_set_normalizer_iff.mp hn) x).mp hx

end CFSG.RankThree.PartTwo.Sec21.FF79.L13b

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_cenS_of_le {T V : Subgroup G} (hT : IsMulCommutative T) (hVT : V ≤ T) : T ≤ CenS V :=
  fun _x hx => Subgroup.mem_centralizer_iff.mpr fun _h hh => setLike_mul_comm (hVT hh) hx

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_cenS_pair_iff {u v y : G} :
    y ∈ CenS (Subgroup.closure {u, v}) ↔ y * u = u * y ∧ y * v = v * y := by
  constructor
  · intro h
    exact ⟨(Subgroup.mem_centralizer_iff.mp h u (Subgroup.subset_closure (by simp))).symm,
      (Subgroup.mem_centralizer_iff.mp h v (Subgroup.subset_closure (by simp))).symm⟩
  · rintro ⟨hu, hv⟩
    refine Subgroup.mem_centralizer_iff.mpr fun h hh => ?_
    have hle : Subgroup.closure ({u, v} : Set G) ≤ Cen y := (Subgroup.closure_le _).mpr (by
      rintro _ (rfl | rfl)
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hu.symm
      · exact Subgroup.mem_centralizer_singleton_iff.mpr hv.symm)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle hh)

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
open scoped Pointwise
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem opp_le (K : Subgroup H) : Opp 3 K ≤ K := Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec21.FF81

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open scoped Pointwise
variable {G : Type} [Group G]

public lemma z_op2_pow {t y : G} (hy : y ∈ Op 2 (Cen t)) : ∃ n : ℕ, y ^ (2 ^ n) = 1 := by
  obtain ⟨n, hn⟩ := FF81.op_two_isPGroup t ⟨y, hy⟩
  exact ⟨n, congrArg Subtype.val hn⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF84.S3.Op_isPGroup (p : ℕ) (H : Subgroup G) : IsPGroup p (Op p H) := by
  intro z
  obtain ⟨z', hz', hzz⟩ := Subgroup.mem_map.mp z.2
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := p) (G := ↥H)) ⟨z', hz'⟩
  refine ⟨k, Subtype.ext ?_⟩
  have := congrArg (fun w : ↥(pCore p ↥H) => ((w : ↥H) : G)) hk
  simp only [Subgroup.coe_pow, OneMemClass.coe_one] at this ⊢
  rw [← hzz]
  simpa using this

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem Op_conj_mem {p : ℕ} {H : Subgroup G} {g z : G} (hg : g ∈ H) (hz : z ∈ Op p H) :
    g * z * g⁻¹ ∈ Op p H := by
  obtain ⟨z', hz', rfl⟩ := Subgroup.mem_map.mp hz
  refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩ * z' * ⟨g, hg⟩⁻¹, ?_, by simp⟩
  have : (pCore p ↥H).Normal := CFSG.pCore_normal
  exact Subgroup.Normal.conj_mem z' hz' ⟨g, hg⟩

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
open CFSG.RankThree.PartTwo.Sec21.FF79.L41
variable {G : Type} [Group G] [Finite G] {A : Subgroup G}

public theorem conjBy_eq_of_mem_nor {k : G} (hk : k ∈ Nor A) : conjBy k A = A := by
  have hle : conjBy k A ≤ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact (Subgroup.mem_set_normalizer_iff.mp hk y).1 hy
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [card_conjBy])

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G]

public theorem exists_isSylowOf [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G) :
    ∃ B : Subgroup G, IsSylowOf p B H := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  refine ⟨(P : Subgroup H).map H.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · exact P.isPGroup.map H.subtype
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (P.not_dvd_index)

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S55
open CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G] [Finite G]

public theorem nor_sup {A B : Subgroup G} {a : G} (hA : a ∈ Nor A) (hB : a ∈ Nor B) : a ∈ Nor (A ⊔ B) := by
  have key : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj a).toMonoidHom := sup_le
    (fun x hx => by
      change a * x * a⁻¹ ∈ A ⊔ B
      exact Subgroup.mem_sup_left ((Subgroup.mem_normalizer_iff.mp hA x).mp hx))
    (fun x hx => by
      change a * x * a⁻¹ ∈ A ⊔ B
      exact Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp hB x).mp hx))
  exact Subgroup.mem_normalizer_fintype fun y hy => key hy

end CFSG.RankThree.PartTwo.Sec21.FF81.S55

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.FF79.L14.isSylowOf_of_card {H P : Subgroup G} (hle : P ≤ H)
    (hc : Nat.card P = 3 ^ (Nat.card H).factorization 3) : IsSylowOf 3 P H := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨hle, IsPGroup.of_card hc, ?_⟩
  have h1 := Subgroup.relIndex_mul_card P H
  rw [inf_of_le_left hle, hc] at h1
  have hne : P.relIndex H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact Nat.card_pos.ne' h1.symm
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hdvd
  have hpos : 0 < (P.relIndex H).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hne hdvd
  have h2 : (P.relIndex H * 3 ^ (Nat.card H).factorization 3).factorization 3 =
      (Nat.card H).factorization 3 := by rw [h1]
  rw [Nat.factorization_mul hne (by positivity), add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same] at h2
  omega

end CFSG.RankThree.PartTwo.Sec21.FF79
