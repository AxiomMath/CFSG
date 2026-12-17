module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6Defs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

@[expose] def IsOm6P (L : Subgroup G) : Prop :=
  IsQuasisimple L ∧ IsOmega6Plus L

@[expose] def IsOm6M (L : Subgroup G) : Prop :=
  IsQuasisimple L ∧ IsOmega6Minus L

@[expose] def IsOm5Q (L : Subgroup G) : Prop :=
  IsQuasisimple L ∧ IsOmega5 L

@[expose] def twoRes (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {g | g ∈ H ∧ Odd (orderOf g)}

@[expose] def twoPrimeRes (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {g | g ∈ H ∧ ∃ k : ℕ, orderOf g = 2 ^ k}

@[expose] def XOut (L : Subgroup G) (s : G) : Subgroup G :=
  twoPrimeRes (twoRes (L ⊓ centralizer ({s} : Set G)))

@[expose] def InnerOn (L : Subgroup G) (s : G) : Prop :=
  s ∈ L ⊔ centralizer (L : Set G)

@[expose] def InducesProjective (L : Subgroup G) (n : ℕ) (ε : ℤˣ) (s : G) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : FiniteDimensional (ZMod 3) V)
    (Q : QuadraticForm (ZMod 3) V) (hQ : Q.Nondegenerate)
    (e : ↥L ⧸ Subgroup.center ↥L ≃* omegaProj hQ) (x : ProjSim Q),
    Module.finrank (ZMod 3) V = n ∧ quadSign Q = ε ∧
      InducesViaP L (Subgroup.center ↥L) hQ e s x ∧ SimIsProjective x

@[expose] def TypesInModel (L : Subgroup G) (n : ℕ) (ε : ℤˣ) (r : ℕ) (α : ℤˣ) (r' : ℕ) (α' : ℤˣ)
    (s s' : G) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : FiniteDimensional (ZMod 3) V)
    (Q : QuadraticForm (ZMod 3) V) (hQ : Q.Nondegenerate)
    (e : ↥L ⧸ Subgroup.center ↥L ≃* omegaProj hQ) (x x' : ProjSim Q),
    Module.finrank (ZMod 3) V = n ∧ quadSign Q = ε ∧
      InducesViaP L (Subgroup.center ↥L) hQ e s x ∧ SimHasType x r α ∧
      InducesViaP L (Subgroup.center ↥L) hQ e s' x' ∧ SimHasType x' r' α'

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega

public theorem fg_twoPrimeRes_le {G : Type} [Group G] (H : Subgroup G) :
    twoPrimeRes H ≤ H := by
  unfold twoPrimeRes
  rw [Subgroup.closure_le]
  exact fun x hx => hx.1

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega

public lemma twoRes_mono {G : Type} [Group G] {K₁ K₂ : Subgroup G} (h : K₁ ≤ K₂) :
    twoRes K₁ ≤ twoRes K₂ := by
  unfold twoRes
  exact Subgroup.closure_mono fun g hg => ⟨h hg.1, hg.2⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public lemma s888_twoRes_le (H : Subgroup G) : twoRes H ≤ H :=
  (Subgroup.closure_le (K := H)).2 fun _ hx => hx.1

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {A : Type} [Group A]

public lemma twoPrimeRes_subgroupOf_normal (D : Subgroup A) :
    ((twoPrimeRes D).subgroupOf D).Normal := by
  let S : Set A := {g | g ∈ D ∧ ∃ k : ℕ, orderOf g = 2 ^ k}
  have hSdef : twoPrimeRes D = Subgroup.closure S := rfl
  have hS : ∀ k ∈ D, ∀ g ∈ S, k * g * k⁻¹ ∈ S := by
    rintro k hk g ⟨hgD, m, hm⟩
    refine ⟨D.mul_mem (D.mul_mem hk hgD) (D.inv_mem hk), m, ?_⟩
    rw [← hm]
    simpa [MulAut.conj_apply] using (MulEquiv.orderOf_eq (MulAut.conj k) g)
  have hle : D ≤ Subgroup.normalizer (twoPrimeRes D) := by
    rw [hSdef]
    exact (Subgroup.le_normalizer_closure_iff (H := D) (s := S)).mpr
      fun k hk g hg => Subgroup.subset_closure (hS k hk g hg)
  exact Subgroup.normal_subgroupOf_of_le_normalizer hle

end CFSG.OddStandard.SmallF3.Omega
