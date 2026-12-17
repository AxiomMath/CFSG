module

public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.ExcInnerBase

public section

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus

open CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.HardMathSupport.Timmesfeld.LocalTwo
  CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.AlgebraicGroups
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.RankThree.PartOne.KE CFSG.HardMathSupport.Timmesfeld.DefChar

set_option linter.unusedSectionVars false


@[expose] noncomputable def diagramAt (τ : Tag) (L : Type) [Field L] (t : TwistTag)
    (h : t.tag = τ) : ModGL τ L := h ▸ diagramMap t L

@[expose] def IsSteinbergEnd (τ : Tag) (L : Type) [Field L] (q : ℕ)
    (Φ : ModGL τ L →* ModGL τ L) : Prop :=
  ∃ Fr : L →+* L, (∀ c, Fr c = c ^ q) ∧ ∃ P : ModGL τ L,
    (P = 1 ∨ ∃ (t : TwistTag) (h : t.tag = τ), P = diagramAt τ L t h) ∧
      ∀ g, Φ g = P * Units.map (entrywiseHom Fr) g * P⁻¹

structure LangDatum (τ : Tag) (L : Type) [Field L] where
  Φ : ModGL τ L →* ModGL τ L
  q : ℕ
  n : ModGL τ L
  g0 : ModGL τ L
  steinberg : IsSteinbergEnd τ L q Φ
  n_weyl : ∃ w : WeylGroup τ, n = canonicalRep (coxeterSystem τ) L w
  g0_mem : g0 ∈ adjointGroup τ L
  lang : Φ g0 = g0 * n

namespace LangDatum

variable {τ : Tag} {L : Type} [Field L] (D : LangDatum τ L)

@[expose] noncomputable def step : ModGL τ L →* ModGL τ L :=
  (MulAut.conj D.n).toMonoidHom.comp D.Φ

@[expose] noncomputable def model : Subgroup (ModGL τ L) :=
  adjointGroup τ L ⊓ D.step.eqLocus (MonoidHom.id _)

@[expose] noncomputable def torus : Subgroup (ModGL τ L) := twistedTorusOf D.n D.Φ

@[expose] noncomputable def Γ : Subgroup (ModGL τ L) := ⁅D.model, D.model⁆

theorem mem_model {y : ModGL τ L} :
    y ∈ D.model ↔ y ∈ adjointGroup τ L ∧ D.n * D.Φ y * D.n⁻¹ = y := Iff.rfl

end LangDatum

structure FrobRootMap {τ : Tag} {L : Type} [Field L] (D : LangDatum τ L)
    (ρ : Equiv.Perm (Fin τ.rank → ℤ)) : Prop where
  isRoot_iff : ∀ γ, IsRoot τ (ρ γ) ↔ IsRoot τ γ
  neg_eq : ∀ γ, ρ (-γ) = -ρ γ
  iform_eq : ∀ γ δ, CFSG.LieType.Steinberg.Adjoint.iform (ρ γ) (ρ δ) =
    CFSG.LieType.Steinberg.Adjoint.iform γ δ
  map_rootSubgroup : ∀ γ, IsRoot τ γ →
    (rootSubgroup τ L γ).map D.step = rootSubgroup τ L (ρ γ)
  rootChar_eq : ∀ a : Fin τ.rank → Lˣ, rootDiagUnit τ a ∈ D.torus → ∀ γ, IsRoot τ γ →
    rootChar a (ρ γ) = rootChar a γ ^ D.q

@[expose] def FrobeniusOnRoots : Prop :=
  ∀ (τ : Tag) (L : Type) [Field L] [IsAlgClosed L] (D : LangDatum τ L), ∃ ρ : Equiv.Perm (Fin τ.rank → ℤ),
    FrobRootMap D ρ

structure LangSetup (τ : Tag) (L : Type) [Field L] [IsAlgClosed L] (p : ℕ) where
  D : LangDatum τ L
  ρ : Equiv.Perm (Fin τ.rank → ℤ)
  frob : FrobRootMap D ρ
  E : Subgroup (ModGL τ L)
  hp : p.Prime
  hq : 5 ≤ p ∨ 4 ≤ D.q
  hqpow : IsPrimePow D.q ∧ ((D.q : ℕ) : L) = 0
  hpq : ¬ p ∣ D.q
  finite : Finite D.model
  E_le : E ≤ D.torus ⊓ D.Γ
  E_exp : ∀ x ∈ E, x ^ p = 1
  E_all : ∀ x ∈ D.torus ⊓ D.Γ, x ^ p = 1 → x ∈ E

namespace LangSetup

variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)

@[expose] noncomputable def Γ : Subgroup (ModGL τ L) := S.D.Γ

end LangSetup

section Rational

variable {τ : Tag} {L : Type} [Field L]

@[expose] def rationalRoots (ρ : Equiv.Perm (Fin τ.rank → ℤ))
    (χ : Multiplicative (Fin τ.rank → ℤ) →* Lˣ) (i : KernelComponent χ) :
    Set (Fin τ.rank → ℤ) :=
  {γ | ∃ (k : ℕ) (δ : Fin τ.rank → ℤ), δ ∈ componentRoots χ i ∧ γ = (ρ : (Fin τ.rank → ℤ) → _)^[k] δ}

@[expose] noncomputable def rationalSpan (ρ : Equiv.Perm (Fin τ.rank → ℤ))
    (Γ : Subgroup (ModGL τ L)) (χ : Multiplicative (Fin τ.rank → ℤ) →* Lˣ)
    (i : KernelComponent χ) : Subgroup (ModGL τ L) :=
  rootSpan τ L (rationalRoots ρ χ i) ⊓ Γ

@[expose] noncomputable def rationalComponent (ρ : Equiv.Perm (Fin τ.rank → ℤ))
    (Γ : Subgroup (ModGL τ L)) (χ : Multiplicative (Fin τ.rank → ℤ) →* Lˣ)
    (i : KernelComponent χ) : Subgroup (ModGL τ L) :=
  ⁅rationalSpan ρ Γ χ i, rationalSpan ρ Γ χ i⁆

end Rational

inductive TwistKind
  | inner
  | suN
  | twoD
  | exc
  deriving DecidableEq

section Kind

variable {τ : Tag} {L : Type} [Field L]

@[expose] noncomputable def compRank (Ψ : Set (Fin τ.rank → ℤ)) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ ((fun γ (i : Fin τ.rank) => (γ i : ℚ)) '' Ψ))

@[expose] def twistInner (Ψ : Set (Fin τ.rank → ℤ)) (σ : (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ)) :
    Prop :=
  ∃ w ∈ Subgroup.closure {s : WeylGroup τ | ∃ γ ∈ Ψ, s = rootReflection γ}, ∀ γ ∈ Ψ, σ γ = w • γ

@[expose] noncomputable def componentOrbitLength (ρ : Equiv.Perm (Fin τ.rank → ℤ))
    (Ψ : Set (Fin τ.rank → ℤ)) : ℕ :=
  sInf {s : ℕ | 0 < s ∧ (ρ : (Fin τ.rank → ℤ) → _)^[s] '' Ψ = Ψ}

@[expose] def HasDiagramSymmetryType (Ψ : Set (Fin τ.rank → ℤ)) : Prop :=
  (2 ≤ compRank Ψ ∧ Ψ.ncard = compRank Ψ * (compRank Ψ + 1)) ∨
    (4 ≤ compRank Ψ ∧ Ψ.ncard = 2 * compRank Ψ * (compRank Ψ - 1)) ∨
    (compRank Ψ = 6 ∧ Ψ.ncard = 72)

open Classical in
@[expose] noncomputable def twistKind (ρ : Equiv.Perm (Fin τ.rank → ℤ))
    (χ : Multiplicative (Fin τ.rank → ℤ) →* Lˣ) (i : KernelComponent χ) : TwistKind :=
  if twistInner (componentRoots χ i)
      ((ρ : (Fin τ.rank → ℤ) → _)^[componentOrbitLength ρ (componentRoots χ i)]) then .inner
  else if (compRank (componentRoots χ i) = 6 ∧ (componentRoots χ i).ncard = 72) ∨
      (compRank (componentRoots χ i) = 4 ∧ (componentRoots χ i).ncard = 24 ∧
        ¬ twistInner (componentRoots χ i)
          ((ρ : (Fin τ.rank → ℤ) → _)^[2 * componentOrbitLength ρ (componentRoots χ i)])) then .exc
  else if 4 ≤ compRank (componentRoots χ i) ∧
      (componentRoots χ i).ncard = 2 * compRank (componentRoots χ i) * (compRank (componentRoots χ i) - 1)
    then .twoD
  else if 2 ≤ compRank (componentRoots χ i) ∧
      (componentRoots χ i).ncard = compRank (componentRoots χ i) * (compRank (componentRoots χ i) + 1)
    then .suN
  else .inner

@[expose] def RootAutIsWeyl : Prop :=
  ∀ (τ : Tag) (Ψ : Set (Fin τ.rank → ℤ)), IsRootComponent Ψ → ¬ HasDiagramSymmetryType Ψ →
    ∀ σ : (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ), Set.BijOn σ Ψ Ψ →
      (∀ γ ∈ Ψ, ∀ δ ∈ Ψ, CFSG.LieType.Steinberg.Adjoint.iform (σ γ) (σ δ) =
        CFSG.LieType.Steinberg.Adjoint.iform γ δ) → (∀ γ ∈ Ψ, σ (-γ) = -σ γ) →
      twistInner Ψ σ

end Kind

@[expose] def LangSubnormal : Prop :=
  ∀ (τ : Tag) (L : Type) [Field L] [IsAlgClosed L] (p : ℕ) (S : LangSetup τ L p)
    (a : Fin τ.rank → Lˣ), rootDiagUnit τ a ∈ S.E → rootDiagUnit τ a ≠ 1 →
    ∀ i : KernelComponent (rootCharHom a),
      rationalComponent S.ρ S.Γ (rootCharHom a) i ≤
          S.Γ ⊓ Subgroup.centralizer {rootDiagUnit τ a} ∧
        ((rationalComponent S.ρ S.Γ (rootCharHom a) i).subgroupOf
          (S.Γ ⊓ Subgroup.centralizer {rootDiagUnit τ a})).IsSubnormal

@[expose] def LangComponentsQuasisimple (k : TwistKind) : Prop :=
  ∀ (τ : Tag) (L : Type) [Field L] [IsAlgClosed L] (p : ℕ) (S : LangSetup τ L p)
    (a : Fin τ.rank → Lˣ), rootDiagUnit τ a ∈ S.E → rootDiagUnit τ a ≠ 1 →
    ∀ i : KernelComponent (rootCharHom a), twistKind S.ρ (rootCharHom a) i = k →
      ¬ Nat.Coprime p (Nat.card (rationalComponent S.ρ S.Γ (rootCharHom a) i)) →
      CFSG.IsQuasisimple (rationalComponent S.ρ S.Γ (rootCharHom a) i)

@[expose] def LangGeneration (P : ℕ → Prop) : Prop :=
  ∀ (τ : Tag) (L : Type) [Field L] [IsAlgClosed L] (p : ℕ) (S : LangSetup τ L p), P p →
    ∀ (D₁ : Subgroup (ModGL τ L)), D₁ ≤ S.E → Nat.card D₁ = p ^ 2 →
    S.Γ ≤ Subgroup.closure {x | ∃ a : Fin τ.rank → Lˣ, rootDiagUnit τ a ∈ D₁ ∧
      rootDiagUnit τ a ≠ 1 ∧ ∃ i : KernelComponent (rootCharHom a),
        ¬ Nat.Coprime p (Nat.card (rationalComponent S.ρ S.Γ (rootCharHom a) i)) ∧
        x ∈ rationalComponent S.ρ S.Γ (rootCharHom a) i}

@[expose] def excTag : LieFamily → Tag
  | .E6 | .twistedE6 => .E6
  | .E7 => .E7
  | .E8 => .E8
  | .F4 => .F4
  | .G2 => .G2
  | .trialityD4 => .D4
  | _ => .G2

@[expose] def LangTorusAt (k : LieFamily) (R : ℕ → ℕ → Prop) : Prop :=
  IsExceptionalFam k → ∀ (q : TauCeti.PrimePower) (hv : (excIndex k q).Valid) (p : ℕ),
    p.Prime → R p q.card → p ≠ q.p →
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (S : LangSetup (excTag k) L p),
      S.D.q = q.card ∧
      (∃ S₀ : Sylow p S.Γ, (S₀ : Subgroup S.Γ) ≤ S.D.torus.subgroupOf S.Γ) ∧
      Nonempty (CatT ⟨excIndex k q, hv⟩ ≃* S.Γ)

@[expose] def LangTorusAtP (k : LieFamily) (e : ℕ) (R : ℕ → Prop) : Prop :=
  LangTorusAt k fun p c => R p ∧ orderOf ((c : ℕ) : ZMod p) = e

structure LangPieces (P : ℕ → Prop) : Prop where
  frobenius : FrobeniusOnRoots
  subnormal : LangSubnormal
  generation : LangGeneration P
  inner : LangComponentsQuasisimple .inner
  suN : LangComponentsQuasisimple .suN
  twoD : LangComponentsQuasisimple .twoD
  exc : LangComponentsQuasisimple .exc

end CFSG.HardMathSupport.Timmesfeld.LangTorus

end

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint.Chevalley
open CFSG.Blueprint
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem tc_finite_of_le_gamma
    {τ : Tag} {Lf : Type} [Field Lf] [IsAlgClosed Lf] {p₀ : ℕ} (S : LangSetup τ Lf p₀)
    {Y : Subgroup (ModGL τ Lf)} (hY : Y ≤ S.Γ) : Finite ↥Y := by
  have := S.finite
  have hΓ : S.Γ ≤ S.D.model := Subgroup.commutator_le_self _
  exact Finite.of_injective (Subgroup.inclusion (hY.trans hΓ)) (Subgroup.inclusion_injective _)

end CFSG.StandardType.TableCRes

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint.Chevalley
open scoped Matrix
variable {τ : Tag}

public theorem compRank_le_rank (Ψ : Set (Fin τ.rank → ℤ)) : compRank Ψ ≤ τ.rank := by
  unfold compRank
  calc _ ≤ Module.finrank ℚ (Fin τ.rank → ℚ) := Submodule.finrank_le _
    _ = τ.rank := Module.finrank_fin_fun ℚ

end CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CFSG.HardMathSupport.Dickson.Sec6.Up34Exc.InnExcCong
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.HardMathSupport.Timmesfeld.LangTorus
set_option linter.unusedSectionVars false
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p₀ : ℕ} (S : LangSetup τ L p₀)

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.LangTorus.iform_rho_iterate (n : ℕ) (y z : Fin τ.rank → ℤ) :
    iform ((S.ρ : (Fin τ.rank → ℤ) → _)^[n] y) ((S.ρ : (Fin τ.rank → ℤ) → _)^[n] z) =
      iform y z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.frob.iform_eq, ih]

end CFSG.HardMathSupport.Dickson.Sec6.Up34Exc.InnExcCong

namespace CFSG.HardMathSupport.Dickson.Sec6
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups
open CFSG.HardMathSupport.Timmesfeld.LangTorus
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ}

public theorem ssTw_finite_rationalComponent (S : LangSetup τ L p) {a : Fin τ.rank → Lˣ}
    (i : KernelComponent (rootCharHom a)) :
    Finite ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i) := by
  have := S.finite
  have hcomm : ∀ H : Subgroup (ModGL τ L), ⁅H, H⁆ ≤ H := fun H =>
    Subgroup.commutator_le.2 fun x hx y hy => by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  have hΓ : S.Γ ≤ S.D.model := hcomm S.D.model
  have hR : rationalComponent S.ρ S.Γ (rootCharHom a) i ≤ S.D.model :=
    (hcomm _).trans (inf_le_right.trans hΓ)
  exact Finite.of_injective (Subgroup.inclusion hR) (Subgroup.inclusion_injective hR)

end CFSG.HardMathSupport.Dickson.Sec6

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24.CubeCentre
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open scoped MatrixGroups
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p) {ta : Fin τ.rank → Lˣ}

public theorem step_rootDiagUnit (hT : rootDiagUnit τ ta ∈ S.D.torus) :
    S.D.step (rootDiagUnit τ ta) = rootDiagUnit τ ta :=
  (CFSG.RankThree.PartOne.KE.mem_twistedTorusOf.1 hT).2

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSNotAll24.CubeCentre

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem compRank_allRoots_eq_rank {τ : Tag} :
    compRank ({α : Fin τ.rank → ℤ | IsRoot τ α}) = τ.rank := by
  unfold compRank
  have htop : Submodule.span ℚ ((fun γ (i : Fin τ.rank) => (γ i : ℚ)) ''
      {α : Fin τ.rank → ℤ | IsRoot τ α}) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ k, v k • (Pi.single k (1 : ℚ) : Fin τ.rank → ℚ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne (Ne.symm hk), mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]
    rw [hv]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨Pi.single k 1, IsRoot.basis k, ?_⟩
    funext j
    simp [Pi.single_apply]
  rw [htop]
  simp

end CFSG.StandardType.TableCRes

namespace CFSG.StandardType.LangRat
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.HardMathSupport.Timmesfeld.LangTorus

end CFSG.StandardType.LangRat

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open scoped commutatorElement Matrix
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] (D : LangDatum τ L)

omit [IsAlgClosed L] in
public theorem tw_Γ_le_model : D.Γ ≤ D.model := by
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open scoped commutatorElement
variable {τ : Tag} {L : Type} [Field L] (D : LangDatum τ L)

public theorem commutator_mem_Γ {y₁ y₂ : ModGL τ L} (h₁ : y₁ ∈ D.model) (h₂ : y₂ ∈ D.model) :
    ⁅y₁, y₂⁆ ∈ D.Γ :=
  Subgroup.commutator_mem_commutator h₁ h₂

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw

namespace CFSG.StandardType.LangRat
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem orbitTwo_charP_two
    {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p₀ f : ℕ} (S : LangSetup τ L p₀)
    (hq : S.D.q = 2 ^ f) : CharP L 2 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    have h := S.hqpow.1
    rw [hq, pow_zero] at h
    exact not_isPrimePow_one h
  have h2L : ((2 : ℕ) : L) = 0 := by
    have h := S.hqpow.2
    rw [hq, Nat.cast_pow] at h
    exact (pow_eq_zero_iff hf0).1 h
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2L

end CFSG.StandardType.LangRat

namespace CFSG.StandardType.LieKnownR2.ExcPos
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem u1aE3i_image_eq_of_componentOrbitLength_eq_one {τ : Tag}
    {ρ : Equiv.Perm (Fin τ.rank → ℤ)} {Ψ : Set (Fin τ.rank → ℤ)}
    (h : componentOrbitLength ρ Ψ = 1) :
    (ρ : (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ)) '' Ψ = Ψ := by
  let S : Set ℕ :=
    {s : ℕ | 0 < s ∧ (ρ : (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ))^[s] '' Ψ = Ψ}
  have hS : componentOrbitLength ρ Ψ = sInf S := rfl
  have hne : S.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    simp [hS, hc] at h
  have hmem := Nat.sInf_mem hne
  rw [← hS, h] at hmem
  simpa [S] using hmem.2

end CFSG.StandardType.LieKnownR2.ExcPos

namespace CFSG.StandardType
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem step_mem_adjointGroup_aux
    {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] [CharP L 2]
    (D : LangDatum τ L) (ρ : Equiv.Perm (Fin τ.rank → ℤ)) (hρ : FrobRootMap D ρ)
    {g : ModGL τ L} (hg : g ∈ adjointGroup τ L) : D.step g ∈ adjointGroup τ L := by
  have hmap : (rootSpan τ L {α | IsRoot τ α}).map D.step ≤ rootSpan τ L {α | IsRoot τ α} := by
    refine Subgroup.map_le_iff_le_comap.2 ?_
    refine iSup₂_le fun γ hγ => ?_
    intro x hx
    rw [Subgroup.mem_comap]
    have h1 : D.step x ∈ (rootSubgroup τ L γ).map D.step := ⟨x, hx, rfl⟩
    rw [hρ.map_rootSubgroup γ hγ] at h1
    exact Subgroup.mem_iSup_of_mem (ρ γ)
      (Subgroup.mem_iSup_of_mem ((hρ.isRoot_iff γ).2 hγ) h1)
  rw [adjointGroup_eq_rootSpan]
  exact hmap ⟨g, by rwa [adjointGroup_eq_rootSpan] at hg, rfl⟩

end CFSG.StandardType

namespace CFSG.StandardType.LieKnownR2.ExcPos
open CFSG.StandardType
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem postd_step_conj_apply
    {τ : Tag} {L : Type} [Field L] (D : LangDatum τ L) (x : ModGL τ L) :
    D.step (D.g0⁻¹ * x * D.g0) = D.g0⁻¹ * D.Φ x * D.g0 := by
  unfold LangDatum.step
  change D.n * D.Φ (D.g0⁻¹ * x * D.g0) * D.n⁻¹ = D.g0⁻¹ * D.Φ x * D.g0
  simp only [map_mul, map_inv, D.lang]
  group

end CFSG.StandardType.LieKnownR2.ExcPos

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
variable {τ : Tag}

public theorem twistInner_congr {Ψ : Set (Fin τ.rank → ℤ)}
    {σ σ' : (Fin τ.rank → ℤ) → (Fin τ.rank → ℤ)} (h : ∀ γ ∈ Ψ, σ γ = σ' γ) :
    twistInner Ψ σ ↔ twistInner Ψ σ' := by
  unfold twistInner
  constructor
  · rintro ⟨w, hw, hσ⟩
    exact ⟨w, hw, fun γ hγ => (h γ hγ).symm.trans (hσ γ hγ)⟩
  · rintro ⟨w, hw, hσ⟩
    exact ⟨w, hw, fun γ hγ => (h γ hγ).trans (hσ γ hγ)⟩

end CFSG.StandardType.TableCRes

namespace CFSG.StandardType.GGK0LQ
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem lqKindE_orbit_image {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p₀ : ℕ}
    (S : LangSetup τ L p₀) (Ψ : Set (Fin τ.rank → ℤ)) :
    ((S.ρ : (Fin τ.rank → ℤ) → _)^[componentOrbitLength S.ρ Ψ]) '' Ψ = Ψ := by
  by_cases h : ({s : ℕ | 0 < s ∧ (S.ρ : (Fin τ.rank → ℤ) → _)^[s] '' Ψ = Ψ}).Nonempty
  · exact (Nat.sInf_mem h).2
  · have h0 : componentOrbitLength S.ρ Ψ = 0 := by
      unfold componentOrbitLength
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
    rw [h0]
    simp

end CFSG.StandardType.GGK0LQ

namespace CFSG.StandardType
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.AlgebraicGroups
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem step_eq_frobTwistGL
    {τ : Tag} {L : Type} [Field L] [CharP L 2]
    (D : LangDatum τ L) {f : ℕ} {P : ModGL τ L}
    (hΦ : ∀ g, D.Φ g = P * Units.map (entrywiseHom (iterateFrobenius L 2 f)) g * P⁻¹) :
    D.step = frobTwistGL τ L 2 f (D.n * P) := by
  apply MonoidHom.ext
  intro g
  rw [frobTwistGL_apply]
  change D.n * D.Φ g * D.n⁻¹ =
    (D.n * P) * Units.map (entrywiseHom (iterateFrobenius L 2 f)) g * (D.n * P)⁻¹
  rw [hΦ g]
  group

end CFSG.StandardType

namespace CFSG.StandardType.E6Two
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.LieType.AlgebraicGroups
open scoped MatrixGroups commutatorElement

public theorem _root_.CFSG.StandardType.tw_map_fix_le_rationalComponent
    {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)
    {a : Fin τ.rank → Lˣ} (i : KernelComponent (rootCharHom a))
    {X : Type*} [Group X] (ψ : X →* ModGL τ L)
    (hψS : ∀ y, ψ y ∈ rootSpan τ L (rationalRoots S.ρ (rootCharHom a) i))
    (hψA : ∀ y, ψ y ∈ adjointGroup τ L) (F' : X →* X)
    (hψF : ∀ y, S.D.step (ψ y) = ψ (F' y)) (K : Subgroup X) (hK : ∀ y ∈ K, F' y = y)
    (hKperf : ⁅K, K⁆ = K) :
    ∀ y ∈ K, ψ y ∈ rationalComponent S.ρ S.Γ (rootCharHom a) i := by
  intro y hy
  set P : Subgroup (ModGL τ L) := K.map ψ with hP
  have hPmodel : P ≤ S.D.model := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hψA u, ?_⟩
    change S.D.step (ψ u) = ψ u
    rw [hψF, hK u hu]
  have hPspan : P ≤ rootSpan τ L (rationalRoots S.ρ (rootCharHom a) i) := by
    rintro _ ⟨u, -, rfl⟩
    exact hψS u
  have hPperf : ⁅P, P⁆ = P := by
    rw [hP, ← Subgroup.map_commutator, hKperf]
  have hPΓ : P ≤ S.Γ := by
    rw [← hPperf]
    exact Subgroup.commutator_mono hPmodel hPmodel
  have hPrat : P ≤ rationalSpan S.ρ S.Γ (rootCharHom a) i :=
    fun g hg => ⟨hPspan hg, hPΓ hg⟩
  have hcomm : ⁅P, P⁆ ≤ rationalComponent S.ρ S.Γ (rootCharHom a) i :=
    Subgroup.commutator_mono hPrat hPrat
  rw [hPperf] at hcomm
  exact hcomm ⟨y, hy, rfl⟩

end CFSG.StandardType.E6Two

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint.Chevalley
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)

public theorem rho_iterate_neg (n : ℕ) (γ : Fin τ.rank → ℤ) :
    (S.ρ : (Fin τ.rank → ℤ) → _)^[n] (-γ) = -(S.ρ : (Fin τ.rank → ℤ) → _)^[n] γ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, S.frob.neg_eq]

end CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus

public theorem twistInner_smul_image
    (i : Fin Tag.E6.rank)
    (Ψ : Set (Fin Tag.E6.rank → ℤ))
    (τ : (Fin Tag.E6.rank → ℤ) → (Fin Tag.E6.rank → ℤ))
    (hΨ : ∀ γ ∈ Ψ, IsRoot Tag.E6 γ) :
    twistInner ((fun x => simple Tag.E6 i • x) '' Ψ)
      (fun x => simple Tag.E6 i • (τ (simple Tag.E6 i • x))) ↔ twistInner Ψ τ := by
  set g : WeylGroup Tag.E6 := simple Tag.E6 i with hg
  have hgg : g * g = 1 := (coxeterSystem Tag.E6).simple_mul_simple_self i
  constructor
  · rintro ⟨w, hw, hact⟩
    refine ⟨g⁻¹ * w * g, ?_, fun δ hδ => ?_⟩
    · refine closure_conj_subset (u := g⁻¹) ?_ w hw
      rintro s ⟨γ, ⟨ε, hε, rfl⟩, rfl⟩
      refine ⟨ε, hε, ?_⟩
      rw [rootReflection_smul_root g (hΨ ε hε)]
      group
    · have h := hact (g • δ) ⟨δ, hδ, rfl⟩
      simp only [smul_smul, hgg, one_smul] at h
      have h2 := congrArg (fun x => g⁻¹ • x) h
      simpa [← mul_smul, mul_assoc] using h2
  · rintro ⟨w, hw, hact⟩
    refine ⟨g * w * g⁻¹, ?_, fun γ hγ => ?_⟩
    · refine closure_conj_subset (u := g) ?_ w hw
      rintro s ⟨ε, hε, rfl⟩
      exact ⟨g • ε, ⟨ε, hε, rfl⟩, (rootReflection_smul_root g (hΨ ε hε)).symm⟩
    · obtain ⟨δ, hδ, rfl⟩ := hγ
      have h := hact δ hδ
      show g • (τ (g • (g • δ))) = (g * w * g⁻¹) • (g • δ)
      rw [smul_smul, hgg, one_smul, h, mul_smul, mul_smul]
      have hcancel : g⁻¹ • (g • δ) = δ := by rw [← mul_smul, inv_mul_cancel, one_smul]
      rw [hcancel]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.HardMathSupport.Dickson.Sec6.Up34Exc.InnExcCong
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
set_option linter.unusedSectionVars false
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p₀ : ℕ} (S : LangSetup τ L p₀)

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.LangTorus.LangSetup.iterate_isRoot (n : ℕ) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) :
    IsRoot τ ((S.ρ : (Fin τ.rank → ℤ) → _)^[n] γ) := by
  induction n with
  | zero => exact hγ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (S.frob.isRoot_iff _).2 ih

end CFSG.HardMathSupport.Dickson.Sec6.Up34Exc.InnExcCong

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open scoped commutatorElement
variable {τ : Tag} {L : Type} [Field L] (D : LangDatum τ L)

public theorem model_conj_mem_Γ {y g : ModGL τ L} (hy : y ∈ D.model) (hg : g ∈ D.Γ) :
    y * g * y⁻¹ ∈ D.Γ := by
  have hgM : g ∈ D.model := tw_Γ_le_model D hg
  have h := (commutator_subgroupOf_normal D.model).conj_mem ⟨g, hgM⟩
    (Subgroup.mem_subgroupOf.2 hg) ⟨y, hy⟩
  exact Subgroup.mem_subgroupOf.1 h

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw
