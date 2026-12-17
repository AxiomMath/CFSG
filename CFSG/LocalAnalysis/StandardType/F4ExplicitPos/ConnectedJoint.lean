module

public import CFSG.LieType.AlgebraicGroups.SupportedNativeLang
public import CFSG.Monster.B.Fischer.Fi22Order
public import CFSG.RankThree.PartOne.KE6.Phi3Kernel
public import CFSG.RankThree.PartTwo.Sec21.LangTwistedProofD4SecIrred
public import CFSG.LieType.AlgebraicGroups.ConvolutionPoints
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBPrimeJoinInteraction
public import CFSG.RankThree.Chevalley.SteinbergBID4CentralKernel
public import CFSG.RankThree.Chevalley.SteinbergBIE6FiniteLayers
public import CFSG.RankThree.Classical2.TwistedE6Phi3Lines
public import CFSG.RankThree.Lattice.SteinbergBIE6EvenBruhat
public import CFSG.RankThree.Lattice.SteinbergBIE6Qplus
public import CFSG.RankThree.Lattice.SteinbergBIGenPerfect
public import CFSG.RankThree.Lattice.SteinbergBIGenQuasisimple
public import CFSG.RankThree.Lattice.SteinbergBIOrbitQuotFull
public import CFSG.RankThree.PartOne.KE.CTCasesCycloGlue
public import CFSG.RankThree.PartOne.KE6.Phi3Frame
public import CFSG.RankThree.PartOne.KE6.Phi3Orbit
public import CFSG.RankThree.PartOne.KE6.Phi3Std
public import CFSG.RankThree.PartOne.KE6.Phi3Torsion
public import CFSG.RankThree.PartOne.KE6.Phi3Transport
public import CFSG.RankThree.PartOne.KE6.Phi6Arith
public import CFSG.RankThree.PartOne.KF4.KernelTools
public import Certificates.Certificate1953
public import Certificates.Certificate1954
import CFSG.LocalAnalysis.StandardType.F4ExplicitPos.Sp6Port419ReadyPart23

@[expose] public section

public noncomputable section

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint

open CFSG.LieType.AlgebraicGroups CFSG.LieType.AlgebraicGroups.SeminaireExp3

open scoped CFSG.ConvolutionPoints

namespace CFSG.StandardType.F4ExplicitPos.ConnectedJoint

variable {τ : Tag} {R S : Type} [CommRing R] [CommRing S]

theorem mapRange_smul_local (f : R →+* S) (r : R) (x : RootModule τ R) :
    Finsupp.mapRange f f.map_zero (r • x) =
      f r • Finsupp.mapRange f f.map_zero x := by
  ext a
  simp

variable {f : R →+* S}

section Certificates

end Certificates

theorem isDomainImage_torusCurve_no117 {k : Type} [Field k] [IsAlgClosed k]
    (i : Fin τ.rank) :
    SeminaireExp3.IsDomainImage k
      (SeminaireExp3.ZariskiGL.pt '' (modGLZariski τ k '' Set.range (torusElt τ k i))) := by
  let A := TorusAffine k 1 0
  let u : Aˣ := torusUnit k 1 0 0
  have hbc : ∀ z : A →ₐ[k] k,
      z.comp (unitCo k (wordUnit τ A (torusWord τ A i u))) =
        (modGLPoint τ k (torusElt τ k i
          (Units.map (z : A →+* k).toMonoidHom u))).ofConv := fun z => by
    rw [LieType.AlgebraicGroups.comp_unitCo_wordUnit, mapWord_torusWord, wordUnit_torusWord]
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    unitCo k (wordUnit τ A (torusWord τ A i u)), ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
    let t : Fin 1 → kˣ := fun _ => v
    refine ⟨torusAffinePoint t (Fin.elim0), ?_⟩
    show (torusAffinePoint t (Fin.elim0)).comp _ = _
    rw [hbc]
    have hu : Units.map
        ((torusAffinePoint t (Fin.elim0) : A →+* k)).toMonoidHom u = v := by
      simpa [u, t] using units_map_torusUnit (k := k) t (Fin.elim0) (0 : Fin 1)
    rw [hu, pt_modGLZariski]
  · rintro ⟨z, rfl⟩
    refine ⟨_, ⟨_, ⟨Units.map (z : A →+* k).toMonoidHom u, rfl⟩, rfl⟩, ?_⟩
    rw [pt_modGLZariski]
    exact (hbc z).symm

theorem isConnectedAlgebraicSubgroup_torus_sup_rootSpan_no117 {k : Type} [Field k]
    [IsAlgClosed k]
    (S : Set (Fin τ.rank → ℤ)) :
    IsConnectedAlgebraicSubgroup k
      ((torusGroup τ k ⊔ rootSpan τ k S).map (modGLPoint τ k).toMonoidHom) := by
  let W : (Fin τ.rank ⊕ ↥S) → Set (SeminaireExp3.ZariskiGL (Label τ) k) := fun q =>
    match q with
    | Sum.inl i => modGLZariski τ k '' Set.range (torusElt τ k i)
    | Sum.inr α => modGLZariski τ k '' Set.range (pinnedX τ k α.1)
  have hW : ∀ q, SeminaireExp3.IsDomainImage k
      (SeminaireExp3.ZariskiGL.pt '' W q) := by
    rintro (i | α)
    · exact isDomainImage_torusCurve_no117 i
    · exact LieType.AlgebraicGroups.isDomainImage_pinnedXCurve α.1
  have h1 : ∀ q, (1 : SeminaireExp3.ZariskiGL (Label τ) k) ∈ W q := by
    rintro (i | α)
    · exact ⟨1, ⟨1, torusElt_one i⟩, map_one _⟩
    · exact ⟨1, ⟨0, pinnedX_zero τ k α.1⟩, map_one _⟩
  obtain ⟨-, -, a, ha⟩ := SeminaireExp3.ZariskiGL.closure_eq_wordSet W hW h1
  have hspanT : torusGroup τ k =
      Subgroup.closure (⋃ i : Fin τ.rank, Set.range (torusElt τ k i)) := by
    rw [torusGroup]
    congr 1
    ext g
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨⟨i, v⟩, rfl⟩
      exact ⟨i, v, rfl⟩
    · rintro ⟨i, v, rfl⟩
      exact ⟨⟨i, v⟩, rfl⟩
  have hspanR : rootSpan τ k S =
      Subgroup.closure (⋃ α : ↥S, Set.range (pinnedX τ k α.1)) := by
    rw [rootSpan, iSup_subtype']
    simp only [rootSubgroup, Subgroup.closure_iUnion]
  have hmap : (torusGroup τ k ⊔ rootSpan τ k S).map (modGLZariski τ k).toMonoidHom =
      Subgroup.closure (⋃ q, W q) := by
    rw [Subgroup.map_sup, hspanT, hspanR, MonoidHom.map_closure, MonoidHom.map_closure,
      ← Subgroup.closure_union]
    congr 1
    simp only [W, Set.image_iUnion, Set.iUnion_sum]
    rfl
  have hdom : SeminaireExp3.IsDomainImage k
      (transportPoints (modGLPoint τ k)
        ((torusGroup τ k ⊔ rootSpan τ k S : Subgroup (ModGL τ k)) : Set (ModGL τ k))) := by
    have himg : modGLZariski τ k ''
        ((torusGroup τ k ⊔ rootSpan τ k S : Subgroup (ModGL τ k)) : Set (ModGL τ k)) =
        SeminaireExp3.ZariskiGL.wordSet W a := by
      rw [← ha, ← hmap, Subgroup.coe_map]
      rfl
    rw [transportPoints_eq_image_modGLZariski, himg]
    exact SeminaireExp3.ZariskiGL.isDomainImage_wordSet W hW a
  exact (isConnectedAlgebraicSubgroup_map (modGLPoint τ k) (torusGroup τ k ⊔ rootSpan τ k S)
    hdom.isPointConstructible hdom.isPointIrreducible).2.1

theorem exists_frobTwist_eq_mul_torus_sup_rootSpan_no117 {k : Type} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (S : Set (Fin τ.rank → ℤ)) (e : ℕ) (he : 1 ≤ e) (Q : ModGL τ k)
    (hQ : ∀ g ∈ (torusGroup τ k ⊔ rootSpan τ k S),
      frobTwistGL τ k p e Q g ∈ (torusGroup τ k ⊔ rootSpan τ k S)) :
    ∀ y ∈ (torusGroup τ k ⊔ rootSpan τ k S),
      ∃ z ∈ (torusGroup τ k ⊔ rootSpan τ k S),
        frobTwistGL τ k p e Q z = z * y := by
  have hconn := isConnectedAlgebraicSubgroup_torus_sup_rootSpan_no117 (τ := τ) (k := k) S
  obtain ⟨-, -, -, hlang⟩ := exists_frobTwist_restriction (τ := τ) p hconn he Q hQ
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hlang y hy
  exact ⟨z, hz, by rw [← hzy]; group⟩

theorem exists_frobTwistGL_F4_eq_mul_torus_sup_kernelRoots_no117 {Ω M : Type} [Field Ω]
    [IsAlgClosed Ω] [CharP Ω 2] [CommGroup M]
    (χ : Multiplicative (Fin Tag.F4.rank → ℤ) →* M) (f : ℕ) (hf : 1 ≤ f)
    (Q : ModGL Tag.F4 Ω)
    (hQ : ∀ g ∈ (torusGroup Tag.F4 Ω ⊔ rootSpan Tag.F4 Ω (kernelRoots χ)),
      frobTwistGL Tag.F4 Ω 2 f Q g ∈
        (torusGroup Tag.F4 Ω ⊔ rootSpan Tag.F4 Ω (kernelRoots χ))) :
    ∀ y ∈ (torusGroup Tag.F4 Ω ⊔ rootSpan Tag.F4 Ω (kernelRoots χ)),
      ∃ z ∈ (torusGroup Tag.F4 Ω ⊔ rootSpan Tag.F4 Ω (kernelRoots χ)),
        frobTwistGL Tag.F4 Ω 2 f Q z = z * y :=
  exists_frobTwist_eq_mul_torus_sup_rootSpan_no117 (τ := Tag.F4) (k := Ω) (p := 2)
    (S := kernelRoots χ) f hf Q hQ

end CFSG.StandardType.F4ExplicitPos.ConnectedJoint

end

end
