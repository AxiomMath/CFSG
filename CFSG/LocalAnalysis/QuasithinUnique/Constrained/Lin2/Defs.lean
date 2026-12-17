module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Basic245

public section

namespace CFSG.QuasithinUnique.Lin2

open CFSG.Open CFSG.Quasithin
open scoped Pointwise

variable {G : Type*} [Group G]

@[expose] def IsHallTwoPrimeOf (D X : Subgroup G) : Prop :=
  D ≤ X ∧ Odd (Nat.card D) ∧ ∃ k : ℕ, D.relIndex X = 2 ^ k

@[expose] def nonIdentity (Z : Subgroup G) : Set G := {z | z ∈ Z ∧ z ≠ 1}

@[expose] def ActsRegularlyOn (B : Subgroup G) (Δ : Set G) : Prop :=
  (∀ b ∈ B, ∀ z ∈ Δ, b⁻¹ * z * b ∈ Δ) ∧
    (∀ z ∈ Δ, ∀ z' ∈ Δ, ∃ b ∈ B, b⁻¹ * z * b = z') ∧
    ∀ z ∈ Δ, ∀ b ∈ B, b⁻¹ * z * b = z → b = 1

open scoped Classical in
@[expose] noncomputable def lin2Z (L R : Subgroup G) : Subgroup G :=
  if centerOf L = ⊥ then centerOf R else centerOf L

@[expose] def strongClosure (A T : Subgroup G) : Subgroup G :=
  Subgroup.closure {y | y ∈ T ∧ ∃ a ∈ A, ∃ g : G, y = g⁻¹ * a * g}

@[expose] def weakClosure (A T : Subgroup G) : Subgroup G :=
  ⨆ (g : G) (_ : conjR A g ≤ T), conjR A g

@[expose] def IsSpecialTwoGroup (P : Subgroup G) : Prop :=
  IsPGroup 2 P ∧ ⁅P, P⁆ = centerOf P ∧ ⁅P, P⁆ ≠ ⊥ ∧ IsElemAbelian 2 (centerOf P) ∧
    ∀ x ∈ P, x ^ 2 ∈ ⁅P, P⁆

@[expose] def lin2Delta (R Z : Subgroup G) (x : G) : Set G :=
  {u | u ∈ centerOf R ∧ u ∉ Z ∧ u ∉ conjR Z x}

structure Lin2Cfg (G : Type) [Group G] [Finite G] (T M H S L : Subgroup G) (n : ℕ)
    (D : Subgroup G) : Prop where
  cs : ConstrainedSetting G T M H S L
  single : conjJoin S L = L
  one_lt : 1 < n
  lin2 : IsLin2Type L n
  hall : IsHallTwoPrimeOf D (L ⊓ M)
  norm : D ≤ Subgroup.normalizer ((L ⊓ S : Subgroup G) : Set G)

structure Lin2Cfg2 (G : Type) [Group G] [Finite G] (T M H S L : Subgroup G) (n : ℕ)
    (D : Subgroup G) : Prop where
  cs : ConstrainedSetting G T M H S L
  double : conjJoin S L ≠ L
  one_lt : 1 < n
  lin2 : IsLin2Type L n
  hall : IsHallTwoPrimeOf D (conjJoin S L ⊓ M)
  norm : D ≤ Subgroup.normalizer ((conjJoin S L ⊓ S : Subgroup G) : Set G)

@[expose] def Lin2BProps (T S R D B : Subgroup G) : Prop :=
  D ≤ B ∧ IsHallTwoPrimeOf B (T ⊔ D) ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧
    ((T ⊔ D : Subgroup G) : Set G) = (T : Set G) * (B : Set G) ∧
    S ≤ Subgroup.normalizer ((R ⊔ D : Subgroup G) : Set G) ∧
    B ≤ Subgroup.normalizer (R : Set G) ∧
    T ⊔ D ≤ Subgroup.normalizer ((R ⊔ B : Subgroup G) : Set G) ∧
    R ⊓ Subgroup.centralizer (B : Set G) = ⊥ ∧
    R ⊔ (T ⊓ Subgroup.normalizer (B : Set G)) = T ∧
    R ⊓ (T ⊓ Subgroup.normalizer (B : Set G)) = ⊥ ∧
    ∀ x ∈ T ⊓ Subgroup.normalizer (B : Set G), x ∉ S → B = D ⊔ conjR D x

@[expose] def Lin2Statement
    (P : ∀ (G : Type) [Group G] [Finite G] (T M H S L D : Subgroup G) (n : ℕ),
      Lin2Cfg G T M H S L n D → Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (T M H S L D : Subgroup G) (n : ℕ)
    (h : Lin2Cfg G T M H S L n D), P G T M H S L D n h

end CFSG.QuasithinUnique.Lin2

end

namespace CFSG.Quasithin.Vol2.Ch11.SecC
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isHallTwoPrimeOf_conj {U X : Subgroup G}
    (hU : QuasithinUnique.Lin2.IsHallTwoPrimeOf U X) {y : G} (hy : y ∈ X) :
    QuasithinUnique.Lin2.IsHallTwoPrimeOf (U.map (MulAut.conj y).toMonoidHom) X := by
  obtain ⟨hUX, hodd, k, hk⟩ := hU
  have hc : Nat.card (U.map (MulAut.conj y).toMonoidHom) = Nat.card U :=
    Subgroup.card_map_of_injective (MulAut.conj y).injective
  have hle : U.map (MulAut.conj y).toMonoidHom ≤ X := by
    rintro _ ⟨u, hu, rfl⟩
    exact X.mul_mem (X.mul_mem hy (hUX hu)) (X.inv_mem hy)
  refine ⟨hle, hc ▸ hodd, k, ?_⟩
  have h1 := Subgroup.relIndex_mul_card (U.map (MulAut.conj y).toMonoidHom) X
  have h2 := Subgroup.relIndex_mul_card U X
  rw [inf_eq_left.mpr hle, hc] at h1
  rw [inf_eq_left.mpr hUX, hk] at h2
  rw [← h2] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1

end CFSG.Quasithin.Vol2.Ch11.SecC

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open Subgroup
open CFSG.QuasithinUnique.Lin2 (ActsRegularlyOn nonIdentity)
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inf_centralizer_eq_bot_of_regular_action {V X : Subgroup G}
    (hcommV : ⁅V, X⁆ ≤ V) (hcomm_ne : ⁅V, X⁆ ≠ ⊥)
    (hreg : ActsRegularlyOn X (nonIdentity ⁅V, X⁆)) :
    X ⊓ Subgroup.centralizer (V : Set G) = ⊥ := by
  rw [eq_bot_iff]
  rintro x hx
  obtain ⟨hxX, hxV⟩ := Subgroup.mem_inf.1 hx
  obtain ⟨⟨z, hzmem⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hcomm_ne
  have hzV : z ∈ V := hcommV hzmem
  have hzfix : x⁻¹ * z * x = z := by
    have h1 := (Subgroup.mem_centralizer_iff.1 hxV) z hzV
    simp only [mul_assoc]
    rw [h1, inv_mul_cancel_left]
  exact Subgroup.mem_bot.2 (hreg.2.2 z ⟨hzmem, fun h => hz1 (Subtype.ext h)⟩ x hxX hzfix)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
