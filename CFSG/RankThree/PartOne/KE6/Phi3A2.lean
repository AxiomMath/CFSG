module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.RankThree.Classical2.TwistedE6Phi3A2
public import CFSG.RankThree.PartOne.KE.A1Main
public import CFSG.RankThree.PartOne.KE.OrdinaryEPointwise

public noncomputable section

namespace CFSG.RankThree.PartOne.KE6

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.RankThree.E6
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.RankThree.Classical2 CFSG.RankThree.Classical
open CFSG.RankThree.PartOne.KE (twistedTorus mem_twistedTorus twistedFixedPoints
  mem_twistedFixedPoints)
open Matrix
open scoped Matrix MatrixGroups Pointwise

variable {Ω : Type} [Field Ω]

section Generic




theorem exists_mulEquiv_fixSubgroup_gen {w : WeylGroup Tag.E6}
    {S : Set (Fin Tag.E6.rank → ℤ)} (θ θw : ModGL Tag.E6 Ω →* ModGL Tag.E6 Ω)
    (hθw : ∀ y, θw (canonicalRep (coxeterSystem Tag.E6) Ω w * y *
        (canonicalRep (coxeterSystem Tag.E6) Ω w)⁻¹) =
      canonicalRep (coxeterSystem Tag.E6) Ω w * θ y * (canonicalRep (coxeterSystem Tag.E6) Ω w)⁻¹)
    (hQ : (rootSpan Tag.E6 Ω S).map
        (MulAut.conj (canonicalRep (coxeterSystem Tag.E6) Ω w)).toMonoidHom =
      subsystemGroup Tag.E6 Ω support13)
    (hmaps : ∀ g ∈ subsystemGroup Tag.E6 Ω support13,
      θw g ∈ subsystemGroup Tag.E6 Ω support13)
    (Φ : SL(3, Ω) ≃* SL(3, Ω))
    (hΦ : ∀ g : subsystemGroup Tag.E6 Ω support13,
      ((Φ (a2Equiv₁ Ω g) : SL(3, Ω)) : Matrix (Fin 3) (Fin 3) Ω) =
        a2Mat₁ (θw g)) :
    ∃ e : ↥(rootSpan Tag.E6 Ω S ⊓ θ.eqLocus (MonoidHom.id _)) ≃*
        ↥(fixSubgroup Φ),
      ∀ y, ((e y : SL(3, Ω)) : Matrix (Fin 3) (Fin 3) Ω) =
        a2Mat₁ (canonicalRep (coxeterSystem Tag.E6) Ω w * (y : ModGL Tag.E6 Ω) *
          (canonicalRep (coxeterSystem Tag.E6) Ω w)⁻¹) := by
  set n := canonicalRep (coxeterSystem Tag.E6) Ω w with hn
  have hmemQ₁ : ∀ y ∈ rootSpan Tag.E6 Ω S, n * y * n⁻¹ ∈ subsystemGroup Tag.E6 Ω support13 :=
    fun y hy => by
      rw [← hQ]
      exact ⟨y, hy, rfl⟩
  have hfix : ∀ y ∈ rootSpan Tag.E6 Ω S ⊓ θ.eqLocus (MonoidHom.id _),
      θw (n * y * n⁻¹) = n * y * n⁻¹ := fun y hy => by
    rw [hθw]
    have : θ y = y := hy.2
    rw [this]
  let f : ↥(rootSpan Tag.E6 Ω S ⊓ θ.eqLocus (MonoidHom.id _)) →* SL(3, Ω) :=
    { toFun := fun y => a2Equiv₁ Ω ⟨n * (y : ModGL Tag.E6 Ω) * n⁻¹, hmemQ₁ y y.2.1⟩
      map_one' := by
        rw [← map_one (a2Equiv₁ Ω)]
        congr 1
        exact Subtype.ext (by simp)
      map_mul' := fun y z => by
        rw [← map_mul]
        congr 1
        exact Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hfmat : ∀ y, ((f y : SL(3, Ω)) : Matrix (Fin 3) (Fin 3) Ω) =
      a2Mat₁ (n * (y : ModGL Tag.E6 Ω) * n⁻¹) := fun y => by
      change ((a2Equiv₁ Ω ⟨n * (y : ModGL Tag.E6 Ω) * n⁻¹, hmemQ₁ y y.2.1⟩ : SL(3, Ω)) :
        Matrix (Fin 3) (Fin 3) Ω) = _
      rw [a2Equiv₁_apply, coe_a2Rep₁]
  have hf_mem : ∀ y, f y ∈ fixSubgroup Φ := fun y => by
    change Φ (f y) = f y
    apply Subtype.ext
    have h := hΦ ⟨n * (y : ModGL Tag.E6 Ω) * n⁻¹, hmemQ₁ y y.2.1⟩
    change ((Φ (f y) : SL(3, Ω)) : Matrix (Fin 3) (Fin 3) Ω) =
      a2Mat₁ (θw (n * (y : ModGL Tag.E6 Ω) * n⁻¹)) at h
    rw [h, hfmat, hfix y y.2]
  let f' := f.codRestrict (fixSubgroup Φ) hf_mem
  have hinj : Function.Injective f' := by
    intro y z hyz
    have h1 : f y = f z := congrArg Subtype.val hyz
    have h2 := congrArg Subtype.val ((a2Equiv₁ Ω).injective h1)
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h2))
  have hsurj : Function.Surjective f' := by
    rintro ⟨X, hX⟩
    obtain ⟨g', rfl⟩ : ∃ g', a2Equiv₁ Ω g' = X := ⟨_, MulEquiv.apply_symm_apply _ _⟩
    have hg'Q : (g' : ModGL Tag.E6 Ω) ∈ (rootSpan Tag.E6 Ω S).map
        (MulAut.conj n).toMonoidHom := by
      rw [hQ]
      exact g'.2
    obtain ⟨y, hyS, hy⟩ := hg'Q
    change n * y * n⁻¹ = (g' : ModGL Tag.E6 Ω) at hy
    have hθg : θw g' = g' := by
      have h1 := hΦ g'
      have hX' : Φ (a2Equiv₁ Ω g') = a2Equiv₁ Ω g' := hX
      rw [hX', a2Equiv₁_apply, coe_a2Rep₁] at h1
      have h2 : a2Rep₁ Ω ⟨θw g', hmaps g' g'.2⟩ = a2Rep₁ Ω g' := by
        apply Subtype.ext
        rw [coe_a2Rep₁, coe_a2Rep₁]
        exact h1.symm
      exact congrArg Subtype.val (a2Rep₁_injective h2)
    have hyR : y ∈ θ.eqLocus (MonoidHom.id _) := by
      rw [← hy, hθw] at hθg
      exact mul_left_cancel (mul_right_cancel hθg)
    refine ⟨⟨y, hyS, hyR⟩, Subtype.ext ?_⟩
    change a2Equiv₁ Ω ⟨n * y * n⁻¹, _⟩ = a2Equiv₁ Ω g'
    congr 1
    exact Subtype.ext hy
  exact ⟨MulEquiv.ofBijective f' ⟨hinj, hsurj⟩, fun y => hfmat y⟩


end Generic

end CFSG.RankThree.PartOne.KE6
