module

public import CFSG.LieType.Universal.SpecialLinearExtras
public import CFSG.LieType.Universal.SymplecticExtras
public import CFSG.LieType.Universal.Spin.Twisted.Datum
public import CFSG.LieType.Universal.IrreducibleQuadratic
public import CFSG.LieType.Steinberg.Exceptional.Universal
public import CFSG.LieType.Universal.Unitary.Extras

public section

namespace CFSG.LieType.Universal

open CFSG.Assembly.LowTwoRank CFSG.LieType.Steinberg.Exceptional

structure LieUniversal : Type 1 where
  K : Type
  [instGroup : Group K]
  D : UniversalRootDatum K

attribute [instance] LieUniversal.instGroup

@[expose] def bnRank : StatedLieTag → ℕ → ℕ
  | .PSL, n => n - 1
  | .PSU, n => n / 2
  | .PSp, n => n
  | .POmegaOdd, n => n
  | .POmegaPlus, n => n
  | .POmegaMinus, n => n - 1
  | .F4, _ => 4
  | .twistedE6, _ => 4
  | .E6, _ => 6
  | .E7, _ => 7
  | .E8, _ => 8
  | .G2, _ => 2
  | .trialityD4, _ => 2
  | .twistedF4, _ => 2
  | .Tits, _ => 2
  | .twistedB2, _ => 1
  | .twistedG2, _ => 1

@[expose] noncomputable def trivialUniversal : LieUniversal :=
  ⟨Matrix.SpecialLinearGroup (Fin 1) (ZMod 2), SpecialLinear.rootDatum 0 (ZMod 2)⟩

theorem card_galoisField_two_mul (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    Nat.card (GaloisField p (2 * f)) = (p ^ f) ^ 2 := by
  rw [GaloisField.card p (2 * f) (by omega), ← pow_mul, mul_comm]

@[expose] noncomputable def minusCoeffs (p f : ℕ) [Fact p.Prime] :
    GaloisField p f × GaloisField p f :=
  ((exists_irreducible_quadratic (GaloisField p f)).choose,
    (exists_irreducible_quadratic (GaloisField p f)).choose_spec.choose)

theorem minusCoeffs_irr (p f : ℕ) [Fact p.Prime] :
    ∀ s : GaloisField p f, s ^ 2 + (minusCoeffs p f).1 * s + (minusCoeffs p f).2 ≠ 0 :=
  (exists_irreducible_quadratic (GaloisField p f)).choose_spec.choose_spec

@[expose] noncomputable def lieUniversal (t : StatedLieTag) (n p f : ℕ) (hp : p.Prime) :
    LieUniversal :=
  haveI : Fact p.Prime := ⟨hp⟩
  match t, n with
  | .PSL, m + 1 =>
    ⟨Matrix.SpecialLinearGroup (Fin (m + 1)) (GaloisField p f),
      SpecialLinear.rootDatum m (GaloisField p f)⟩
  | .PSU, n =>
    if hf : 1 ≤ f then ⟨Unitary.SU (CFSG.LieType.BorelTits.unitaryInvolution (GaloisField p (2 * f)) p f) n,
      Unitary.rootDatum (card_galoisField_two_mul p f hf) n⟩ else trivialUniversal
  | .PSp, n => ⟨StatedSp n (GaloisField p f), Symplectic.rootDatum n (GaloisField p f)⟩
  | .POmegaOdd, n => ⟨spinGroup (Spin.quadOdd n (GaloisField p f)),
      Spin.oddDatum n (GaloisField p f)⟩
  | .POmegaMinus, n =>
    ⟨spinGroup (Spin.quadMinus n (GaloisField p f) (minusCoeffs p f).1 (minusCoeffs p f).2),
      Spin.Twisted.minusDatum n (minusCoeffs_irr p f)⟩
  | .POmegaPlus, n =>
    if hn : 3 ≤ n then ⟨spinGroup (Spin.quadPlus n (GaloisField p f)),
      Spin.plusDatum n (GaloisField p f) hn⟩ else trivialUniversal
  | .F4, _ => ⟨↥(CFSG.Blueprint.Chevalley.adjointGroup .F4 (GaloisField p f)),
      CFSG.LieType.Steinberg.Adjoint.f4Datum (GaloisField p f)⟩
  | .E8, _ => ⟨↥(CFSG.Blueprint.Chevalley.adjointGroup .E8 (GaloisField p f)),
      CFSG.LieType.Steinberg.Adjoint.e8Datum (GaloisField p f)⟩
  | .E6, _ => ⟨e6UniversalGroup p f, e6UniversalDatum p f⟩
  | .E7, _ => ⟨e7UniversalGroup p f, e7UniversalDatum p f⟩
  | .twistedE6, _ => ⟨twistedE6Group p f, twistedE6Datum p f⟩
  | _, _ => trivialUniversal

end CFSG.LieType.Universal

end

namespace CFSG.StandardType.LieKnownR2.Short
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped commutatorElement

public theorem false_of_mem_roots_trivialUniversal (L : LieUniversal) (hL : L = trivialUniversal)
    {β : Fin L.D.rank → ℤ} (hβ : β ∈ L.D.roots) : False := by
  subst hL
  rcases hβ with ⟨w, i, -⟩ | ⟨w, i, -, -⟩ <;> exact i.elim0

end CFSG.StandardType.LieKnownR2.Short

namespace CFSG.ClassicalInvolution.Uniform
open CFSG.LieType.Universal

public theorem cartan_congr {Y X : LieUniversal} (h : Y = X) (i j : Fin Y.D.rank)
    (i' j' : Fin X.D.rank) (hi : i.val = i'.val) (hj : j.val = j'.val) :
    Y.D.cartan i j = X.D.cartan i' j' := by
  subst h
  rw [Fin.ext hi, Fin.ext hj]

end CFSG.ClassicalInvolution.Uniform

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal

public lemma bmstm_minusCoeffs_fst_ne_zero (f : ℕ) : (minusCoeffs 2 f).1 ≠ 0 := by
  intro hβ
  obtain ⟨s, hs⟩ := isSquare_of_charTwo' (minusCoeffs 2 f).2
  apply minusCoeffs_irr 2 f s
  rw [hβ]
  rw [hs]
  ring_nf
  simp [CharTwo.two_eq_zero]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType.LieKnownR2.ExcPos

public theorem excU7Cover_card_field (f : ℕ) (hf : 1 ≤ f) :
    Nat.card (GaloisField 2 (2 * f)) = (2 ^ f) ^ 2 :=
  CFSG.LieType.Universal.card_galoisField_two_mul 2 f hf

end CFSG.StandardType.LieKnownR2.ExcPos
