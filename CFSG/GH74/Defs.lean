module

public import CFSG.Foundations.Basic
public import CFSG.Blueprint.Catalog

public section

namespace CFSG.GH74

open Subgroup Blueprint Assembly.LowTwoRank

@[expose] def SectionalTwoRankLE (X : Type*) [Group X] (r : ℕ) : Prop :=
  ∀ P : Subgroup X, IsPGroup 2 P →
    ∃ s : Finset X, s.card ≤ r ∧ Subgroup.closure (s : Set X) = P

@[expose] def Gen4 (X : Type*) [Group X] : Prop :=
  SectionalTwoRankLE X 4

@[expose] noncomputable def sectionalTwoRank (X : Type*) [Group X] : ℕ :=
  sInf {r | SectionalTwoRankLE X r}

@[expose] def IsTwoConstrained (Y : Type*) [Group Y] : Prop :=
  IsCharacteristicP 2 (Y ⧸ pPrimeCore 2 Y)

@[expose] def IsCentralInvolution {G : Type*} [Group G] (z : G) : Prop :=
  orderOf z = 2 ∧ ∃ S : Sylow 2 G, z ∈ (S : Subgroup G) ∧ ∀ s ∈ (S : Subgroup G), s * z = z * s

abbrev CentralizerBar {G : Type*} [Group G] (x : G) : Type _ :=
  ↥(centralizer ({x} : Set G)) ⧸ pPrimeCore 2 ↥(centralizer ({x} : Set G))

@[expose] def layerBar {G : Type*} [Group G] (x : G) : Subgroup (CentralizerBar x) :=
  layer (CentralizerBar x)

@[expose] def AllComponentsNonsimple {G : Type*} [Group G] (x : G) : Prop :=
  ∀ K : Subgroup (CentralizerBar x), IsComponent K → ¬ IsSimpleGroup K

@[expose] def HasSimpleComponent {G : Type*} [Group G] (x : G) : Prop :=
  ∃ K : Subgroup (CentralizerBar x), IsComponent K ∧ IsSimpleGroup K

@[expose] def GHList (X : Type) [Group X] : Prop :=
  (∃ n : ℕ, 7 ≤ n ∧ n ≤ 11 ∧ Nonempty (X ≃* alternatingGroup (Fin n))) ∨
  (NativeSporadic.IsSporadic X .M11 ∨ NativeSporadic.IsSporadic X .M12 ∨
    NativeSporadic.IsSporadic X .M22 ∨ NativeSporadic.IsSporadic X .M23 ∨
    NativeSporadic.IsSporadic X .J1 ∨ NativeSporadic.IsSporadic X .J2 ∨
    NativeSporadic.IsSporadic X .J3 ∨ NativeSporadic.IsSporadic X .McL ∨
    NativeSporadic.IsSporadic X .Ly) ∨
  (∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧
    ((p ≠ 2 ∧ (LieModel X .PSL 2 p f ∨ LieModel X .PSL 3 p f ∨ LieModel X .PSU 3 p f ∨
        LieModel X .PSp 2 p f ∨ LieModel X .G2 0 p f ∨ LieModel X .trialityD4 0 p f)) ∨
      (p ≠ 2 ∧ p ^ f % 8 ≠ 1 ∧ LieModel X .PSL 4 p f) ∨
      (p ≠ 2 ∧ p ^ f % 8 ≠ 7 ∧ LieModel X .PSU 4 p f) ∨
      (p ^ f % 4 = 3 ∧ LieModel X .PSL 5 p f) ∨
      (p ^ f % 4 = 1 ∧ LieModel X .PSU 5 p f) ∨
      LieModel X .twistedG2 0 3 f ∨
      (p = 2 ∧ (LieModel X .PSL 2 2 3 ∨ LieModel X .PSL 2 2 4 ∨ LieModel X .PSL 3 2 2 ∨
        LieModel X .PSU 3 2 2 ∨ LieModel X .twistedB2 0 2 3))))

@[expose] def KGH (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → ∀ (N : Subgroup H) (_ : N.Normal),
    IsSimpleGroup (H ⧸ N) → (∃ a b : H ⧸ N, a * b ≠ b * a) → GHList (H ⧸ N)

@[expose] def R1 (G : Type) [Group G] [Finite G] : Prop :=
  IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧ 3 ≤ Open.twoRank G ∧
    (∀ S : Sylow 2 G, ¬ IsMulCommutative (S : Subgroup G)) ∧ Gen4 G ∧ KGH G ∧
    (∃ x : G, orderOf x = 2 ∧ layerBar x ≠ ⊥) ∧
    (∀ x : G, orderOf x = 2 → Group.IsSolvable (centralizer ({x} : Set G)) ∨
      ¬ IsTwoConstrained (centralizer ({x} : Set G))) ∧
    ¬ ∃ x : G, orderOf x = 2 ∧ sectionalTwoRank (layerBar x) = 4 ∧ AllComponentsNonsimple x

abbrev QuaternionDihedralCentralProduct : Type :=
  (QuaternionGroup 2 × DihedralGroup 4) ⧸
    Subgroup.normalClosure {((QuaternionGroup.a 2 : QuaternionGroup 2), (DihedralGroup.r 2 :
      DihedralGroup 4))}

end CFSG.GH74

end

namespace CFSG.RankThree.PartTwo.Sec6
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_two_eq_inSubgroup (H : Subgroup G) :
    CFSG.Assembly.pCoreOf 2 H = inSubgroup (CFSG.pCore 2) H := by
  simp only [CFSG.Assembly.pCoreOf, inSubgroup]

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open scoped Pointwise commutatorElement
open CFSG
open CFSG.GH74
variable {G : Type} [Group G] [Finite G]

public theorem exists_conj_mem_cen {z : G} (hcen : IsCentralInvolution z) {u : G} (hu : orderOf u = 2) :
    ∃ g : G, g * u * g⁻¹ ∈ centralizer ({z} : Set G) := by
  obtain ⟨-, S₀, hzS, hSz⟩ := hcen
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hup : IsPGroup 2 ↥(Subgroup.zpowers u) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hu]; simp)
  obtain ⟨S₁, hS₁⟩ := hup.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S₁ S₀
  have hu1 : u ∈ (S₁ : Subgroup G) := hS₁ (Subgroup.mem_zpowers u)
  have h2 : g * u * g⁻¹ ∈ (S₀ : Subgroup G) := by
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨u, hu1, by simp [MulAut.smul_def]⟩
  refine ⟨g, ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact hSz _ h2

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.GH74.GLS

public theorem _root_.CFSG.GH74.Uniqueness.pPrimeCore_quotient_pPrimeCore (X : Type*) [Group X] [Finite X] :
    pPrimeCore 2 (X ⧸ pPrimeCore 2 X) = ⊥ := by
  rw [pPrimeCore_eq_bot_iff]
  intro H hH hcop
  set N : Subgroup X := pPrimeCore 2 X with hN
  let P : Subgroup X := H.comap (QuotientGroup.mk' N)
  have hP : P.Normal := hH.comap _
  have hcard : Nat.card P = Nat.card N * Nat.card H :=
    QuotientGroup.card_preimage_mk N (H : Set (X ⧸ N))
  have hPcop : Nat.Coprime 2 (Nat.card P) := by
    rw [hcard]
    exact Nat.Coprime.mul_right pPrimeCore_coprime_card hcop
  have hPN : P ≤ N := le_sSup ⟨hP, hPcop⟩
  have hH' : H = P.map (QuotientGroup.mk' N) := by
    rw [Subgroup.map_comap_eq,
      MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N), top_inf_eq]
  rw [hH', eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  have : x ∈ N := hPN hx
  simp [QuotientGroup.eq_one_iff, this]

end CFSG.GH74.GLS

namespace CFSG.GH74

public theorem _root_.CFSG.CGT.PushingUpLit.SolK.sectionalTwoRankLE_of_sylow {X : Type*} [Group X] [Finite X] {r : ℕ} (S : Sylow 2 X)
    (h : SectionalTwoRankLE (S : Subgroup X) r) : SectionalTwoRankLE X r := by
  classical
  intro P hP
  obtain ⟨Q, hPQ⟩ := hP.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X S Q
  let f : (S : Subgroup X) →* X := (MulAut.conj g).toMonoidHom.comp (S : Subgroup X).subtype
  have hf : Function.Injective f := (MulAut.conj g).injective.comp Subtype.val_injective
  have hrange : P ≤ f.range := by
    intro x hx
    have hxQ : x ∈ (Q : Subgroup X) := hPQ hx
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hxQ
    obtain ⟨y, hy, rfl⟩ := hxQ
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨s, hs, hsP⟩ := h (P.comap f) (hP.comap_of_injective f hf)
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hsP, Subgroup.map_comap_eq,
    inf_eq_right.mpr hrange]

end CFSG.GH74

namespace CFSG.GH74.GLS.IVK.Proofs2
open Subgroup
variable {G : Type} {H : Type} [Group G] [Group H] [Finite G] [Finite H]

public theorem isCentralInvolution_map (e : G ≃* H) {z : G} (hz : CFSG.GH74.IsCentralInvolution z) :
    CFSG.GH74.IsCentralInvolution (e z) := by
  obtain ⟨hz2, S, hzS, hzc⟩ := hz
  let S' : Sylow 2 H := Sylow.ofCard ((S : Subgroup G).map e.toMonoidHom) (by
    rw [Subgroup.card_map_of_injective e.injective, Sylow.card_eq_multiplicity,
      Nat.card_congr e.toEquiv])
  have hS' : (S' : Subgroup H) = (S : Subgroup G).map e.toMonoidHom := Sylow.coe_ofCard _ _
  refine ⟨by rw [MulEquiv.orderOf_eq]; exact hz2, S', ?_, ?_⟩
  · rw [hS']
    exact ⟨z, hzS, rfl⟩
  · intro s hs
    rw [hS'] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    show e s' * e z = e z * e s'
    rw [← map_mul, ← map_mul, hzc s' hs']

end CFSG.GH74.GLS.IVK.Proofs2
