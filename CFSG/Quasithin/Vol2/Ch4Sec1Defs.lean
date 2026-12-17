module

public import CFSG.Quasithin.Background.OrderingMax
public import CFSG.LocalAnalysis.QuasithinUnique.QTKECore
public import CFSG.Quasithin.Background.A4Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.Quasithin.H13.Ch4

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin CFSG.Quasithin.A4

section Defs

variable {G : Type} [Group G]

structure Hyp4_1_1 (G : Type) [Group G] [Finite G] (T M Mp : Subgroup G) : Prop where
  simple : IsSimpleGroup G
  nonabelian : ∃ a b : G, a * b ≠ b * a
  qtke : quasithinIsQTKECat G
  sylow : quasithinIsSylowTwo T
  maxTwoLocal : quasithinIsMaxTwoLocal M
  T_le : T ≤ M
  oTwoUpper_eq : oTwoUpper Mp = Mp
  Mp_le : Mp ≤ M
  normal : M ≤ Subgroup.normalizer (Mp : Set G)
  unique : ∀ I : Subgroup G, I ≤ M →
    Mp ⊔ (T ⊓ centralizerSection M Mp (pCoreOf 2 Mp)) ≤ I →
    centralizerSection M Mp (pCoreOf 2 Mp) ⊔ I = M → IsUniqueM I M

@[expose] def IsSigma (M Mp Mm : Subgroup G) : Prop :=
  Mm ≤ M ∧ Mp ⊔ centralizerSection M Mp (pCoreOf 2 Mp) ≤ Mm

@[expose] def IsIota (M Mp Mm I : Subgroup G) : Prop :=
  I ≤ Mm ∧ I ⊔ centralizerSection M Mp (pCoreOf 2 Mp) = Mm ∧ Mp ≤ I ⊔ pCoreOf 2 Mp ∧
    pCoreOf 2 I ≠ ⊥

@[expose] def IsGamma (M Mp Mm I : Subgroup G) : Prop :=
  IsIota M Mp Mm I ∧ ∃ H : Subgroup G, InH I H ∧ ¬ H ≤ M

@[expose] def OrdLE (Mp I₁ I₂ : Subgroup G) : Prop :=
  pCoreOf 2 I₁ ≤ pCoreOf 2 I₂ ∧ I₁ ⊓ Mp ≤ I₂ ⊓ Mp

@[expose] def IsGammaStar (M Mp Mm I : Subgroup G) : Prop :=
  IsGamma M Mp Mm I ∧
    ∀ I₁ : Subgroup G, IsGamma M Mp Mm I₁ → OrdLE Mp I I₁ → ¬ pCoreOf 2 I < pCoreOf 2 I₁

end Defs

section Conj

variable {G : Type} [Group G]

theorem map_conj_mono {K L : Subgroup G} (h : K ≤ L) (g : G) :
    K.map (MulAut.conj g).toMonoidHom ≤ L.map (MulAut.conj g).toMonoidHom :=
  Subgroup.map_mono h

theorem isUniqueM_map_conj {X M : Subgroup G} (hU : IsUniqueM X M) {g : G} (hg : g ∈ M) :
    IsUniqueM (X.map (MulAut.conj g).toMonoidHom) M := by
  have hgM : g ∈ Subgroup.normalizer (M : Set G) := Subgroup.le_normalizer hg
  refine ⟨⟨hU.1.1, ?_⟩, fun M' hM' => ?_⟩
  · exact (map_conj_mono hU.1.2 g).trans (map_conj_le_of_mem_normalizer hgM)
  · have h1 : X ≤ M'.map (MulAut.conj g⁻¹).toMonoidHom := by
      have := map_conj_mono hM'.2 g⁻¹
      rwa [StandardType.ggQ2s08t1c_map_conj_map_conj_inv] at this
    have h2 := hU.2 _ ⟨quasithinIsMaxTwoLocal_map_conj hM'.1 g⁻¹, h1⟩
    have h3 := congrArg (fun K : Subgroup G => K.map (MulAut.conj g).toMonoidHom) h2
    simp only [map_conj_cancel] at h3
    rw [h3]
    exact map_conj_eq_self hgM

theorem isUniqueM_normalizer_le [Finite G] {X M P : Subgroup G} (hU : IsUniqueM X M)
    (hP : P ≠ ⊥) (hP2 : IsPGroup 2 P) (hXP : X ≤ Subgroup.normalizer (P : Set G)) :
    Subgroup.normalizer (P : Set G) ≤ M :=
  isUniqueM_le_of_isTwoLocal hU ⟨P, hP, hP2, rfl⟩ hXP

end Conj

section Sylow

variable {G : Type} [Group G] [Finite G]

theorem sup_inf_normalizer_eq {M N P : Subgroup G} (hNM : N ≤ M)
    (hMN : M ≤ Subgroup.normalizer (N : Set G)) (hP : IsSylowTwoOf P N) :
    N ⊔ M ⊓ Subgroup.normalizer (P : Set G) = M := by
  refine le_antisymm (sup_le hNM inf_le_left) fun m hm => ?_
  have hPm := Vol2.Ch10.SecD.isSylowTwoOf_map_conj hP (hMN hm)
  obtain ⟨n, hn, hnP⟩ := exists_conj_of_isSylowTwoOf hP hPm
  have hnm : n⁻¹ * m ∈ M ⊓ Subgroup.normalizer (P : Set G) := by
    refine ⟨M.mul_mem (M.inv_mem (hNM hn)) hm, ?_⟩
    show n⁻¹ * m ∈ Subgroup.normalizer (P : Set G)
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have h1 : m * x * m⁻¹ ∈ P.map (MulAut.conj m).toMonoidHom := ⟨x, hx, rfl⟩
      have h2 := (hnP _).mp h1
      have e : n⁻¹ * m * x * (n⁻¹ * m)⁻¹ = n⁻¹ * (m * x * m⁻¹) * n := by group
      rwa [e]
    · intro hx
      have e : n⁻¹ * (m * x * m⁻¹) * n = n⁻¹ * m * x * (n⁻¹ * m)⁻¹ := by group
      have h1 := (hnP (m * x * m⁻¹)).mpr (e ▸ hx)
      rw [mem_conj_map] at h1
      simpa [mul_assoc] using h1
  have e : m = n * (n⁻¹ * m) := by group
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hnm)

end Sylow

end CFSG.Quasithin.H13.Ch4
