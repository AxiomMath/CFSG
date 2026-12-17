module

public import CFSG.Quasithin.Background.GoldschmidtS146RPair
public import CFSG.Quasithin.H13.L32NLem14324o
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Quasithin.Background.A3ComponentsQuotient

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.QuasithinUnique CFSG.Quasithin.GoldS146R

namespace L14324

section Lift

end Lift

variable {G : Type} [Group G] [Finite G]

@[expose] noncomputable def rhoH {T V : Subgroup G} (D : HatModelU (fsuU T V)) :
    ↥(l32nH T V) →* ↥(D.img (l32nH T V)) :=
  (D.ρ.comp (Subgroup.inclusion (L14332.l32nH_le_normalizer_fsuU T V))).codRestrict
    (D.img (l32nH T V)) fun x => L128A.HatU.rho_mem_img D x.2 _

omit [Finite G] in
theorem coe_rhoH {T V : Subgroup G} (D : HatModelU (fsuU T V)) (x : ↥(l32nH T V)) :
    ((rhoH D x : ↥(D.img (l32nH T V))) : D.V ≃ₗ[ZMod 2] D.V) =
      D.ρ ⟨x, L14332.l32nH_le_normalizer_fsuU T V x.2⟩ := rfl

omit [Finite G] in
theorem rhoH_surjective {T V : Subgroup G} (D : HatModelU (fsuU T V)) :
    Function.Surjective (rhoH D) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨h, hh, hhN, rfl⟩ := (L128A.HatU.mem_img D).mp hγ
  exact ⟨⟨h, hh⟩, rfl⟩

namespace Ctx5

variable {T L V V₂ : Subgroup G} {g a : G} {D : HatModelU (fsuU T V)}
  (C : Ctx5 G T L V V₂ g a D)
include C

theorem pCoreOf_ne : pCoreOf 2 (l32nH T V) ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 ↥(fsuV1 T V) := IsPGroup.of_card (n := 1) (by rw [C.card_V1]; norm_num)
  have hle := CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
    (Subgroup.le_normalizer : fsuV1 T V ≤ l32nH T V) le_rfl hp
  intro hbot
  rw [hbot, le_bot_iff] at hle
  have := C.card_V1
  rw [hle, Subgroup.card_bot] at this
  norm_num at this

theorem rho_eq_one_of_pCoreOf {x : G} (hx : x ∈ pCoreOf 2 (l32nH T V))
    (hxN : x ∈ Subgroup.normalizer (fsuU T V : Set G)) : D.ρ ⟨x, hxN⟩ = 1 := by
  rw [← C.q_tilde] at hx
  exact (L128A.HatU.rho_eq_one_iff D ⟨x, hxN⟩).mpr fun u hu => C.V1_le_zU (hx.2.2 u hu)

theorem exists_comp (h37 : A37ForSQTK) (h39 : A39ForSQTK)
    (M : S8Five.Model5 (D.img (l32nH T V))) :
    ∃ K ∈ cComp (l32nH T V), D.img K = M.A ∧
      l32nH T V ≤ Subgroup.normalizer (K : Set G) := by
  classical
  have hH := C.pCoreOf_ne
  have hspanH : cCompSpan (l32nH T V) = perfectCore (l32nH T V) :=
    lemma_1_2_1_one C.hyp.fsu.qtke C.hyp.fsu.simple C.hyp.fsu.nonabelian h39 hH
  have hspanTop : cCompSpan (⊤ : Subgroup ↥(l32nH T V)) =
      perfectCore (⊤ : Subgroup ↥(l32nH T V)) := by
    apply Subgroup.map_injective (l32nH T V).subtype_injective
    rw [← cCompSpan_eq_map_subtype, hspanH, map_perfectCore, Subgroup.map_top,
      Subgroup.range_subtype]
  have : IsSimpleGroup ↥M.A := M.isSimpleGroup_A
  set Kd : Subgroup ↥(D.img (l32nH T V)) := M.A.subgroupOf (D.img (l32nH T V)) with hKd
  have hKn : Kd.Normal := ⟨fun n hn γ => M.A_normal γ.2 hn⟩
  have hKs : IsSimpleGroup ↥Kd := (Subgroup.subgroupOfEquivOfLe M.A_le).isSimpleGroup
  have ha9A : M.ψ S8Five.a9 ∈ M.A :=
    ⟨S8Five.a9, Equiv.Perm.mem_alternatingGroup.mpr S8Five.e9_facts.2.2.2.1, rfl⟩
  have hn1A : M.ψ S8Five.n1 ∈ M.A :=
    ⟨S8Five.n1, Equiv.Perm.mem_alternatingGroup.mpr S8Five.e9_facts.2.2.2.2.2.1, rfl⟩
  have hnc : M.ψ S8Five.a9 * M.ψ S8Five.n1 ≠ M.ψ S8Five.n1 * M.ψ S8Five.a9 := by
    rw [← map_mul, ← map_mul]
    intro h
    exact absurd (M.ψ_injective h) (by decide)
  have hKnc : ¬ IsMulCommutative ↥Kd := by
    rintro ⟨⟨hc⟩⟩
    apply hnc
    have := hc ⟨⟨_, M.A_le ha9A⟩, ha9A⟩ ⟨⟨_, M.A_le hn1A⟩, hn1A⟩
    exact congrArg (fun x : ↥Kd => ((x : ↥(D.img (l32nH T V))) : D.V ≃ₗ[ZMod 2] D.V)) this
  obtain ⟨L', hL', hL'ρ⟩ := SzPS8.exists_cComp_map_eq hspanTop (rhoH D) (rhoH_surjective D) hKn hKs
    hKnc
  set K : Subgroup G := L'.map (l32nH T V).subtype with hKdef
  have hK : K ∈ cComp (l32nH T V) := map_subtype_mem_cComp hL'
  have hKH : K ≤ l32nH T V := le_of_mem_cComp hK
  have hKimg : D.img K = M.A := by
    apply le_antisymm
    · intro γ hγ
      obtain ⟨k, hk, hkN, rfl⟩ := (L128A.HatU.mem_img D).mp hγ
      obtain ⟨k', hk', hkk'⟩ := hk
      have hmem : rhoH D k' ∈ Kd := hL'ρ ▸ ⟨k', hk', rfl⟩
      have e : D.ρ ⟨k, hkN⟩ =
          ((rhoH D k' : ↥(D.img (l32nH T V))) : D.V ≃ₗ[ZMod 2] D.V) := by
        rw [coe_rhoH]
        congr 2
        exact hkk'.symm
      rw [e]
      exact hmem
    · intro α hα
      have hmem : (⟨α, M.A_le hα⟩ : ↥(D.img (l32nH T V))) ∈ Kd := hα
      rw [← hL'ρ] at hmem
      obtain ⟨k', hk', hkk'⟩ := hmem
      refine (L128A.HatU.mem_img D).mpr ⟨k', ⟨k', hk', rfl⟩, H_N k'.2, ?_⟩
      have := congrArg Subtype.val hkk'
      rw [coe_rhoH] at this
      exact this
  refine ⟨K, hK, hKimg, fun h hh => ?_⟩
  by_contra hn
  set K₂ : Subgroup G := K.map (MulAut.conj h).toMonoidHom with hK₂def
  have hK₂ : K₂ ∈ cComp (l32nH T V) := map_conj_mem_cComp hK hh
  have hne : K ≠ K₂ := fun hKK => hn (LocalAnalysis.WeakClosure81.NGM.map_conj_eq_self_iff.mp hKK.symm)
  have hc2 := lemma_1_2_1_two C.hyp.fsu.qtke C.hyp.fsu.simple C.hyp.fsu.nonabelian h37 hH hK hK₂
    hne
  have hcomm : ⁅K, K₂⁆ ≤ pCoreOf 2 (l32nH T V) := hc2.1.trans hc2.2
  have hhN := H_N hh
  have hK₂img : ∀ β ∈ M.A, ∃ k ∈ K₂, ∃ hkN : k ∈ Subgroup.normalizer (fsuU T V : Set G),
      D.ρ ⟨k, hkN⟩ = β := by
    intro β hβ
    have hβ' : (D.ρ ⟨h, hhN⟩)⁻¹ * β * (D.ρ ⟨h, hhN⟩)⁻¹⁻¹ ∈ M.A :=
      M.A_normal (Subgroup.inv_mem _ (L128A.HatU.rho_mem_img D hh hhN)) hβ
    rw [← hKimg] at hβ'
    obtain ⟨k, hk, hkN, hke⟩ := (L128A.HatU.mem_img D).mp hβ'
    have hN' : h * k * h⁻¹ ∈ Subgroup.normalizer (fsuU T V : Set G) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hhN hkN) (Subgroup.inv_mem _ hhN)
    refine ⟨h * k * h⁻¹, ⟨k, hk, rfl⟩, hN', ?_⟩
    have e : D.ρ ⟨h * k * h⁻¹, hN'⟩ = D.ρ ⟨h, hhN⟩ * D.ρ ⟨k, hkN⟩ * (D.ρ ⟨h, hhN⟩)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
    rw [e, hke]
    group
  apply hnc
  have hα : M.ψ S8Five.a9 ∈ D.img K := hKimg ▸ ha9A
  obtain ⟨k₁, hk₁, hk₁N, hk₁e⟩ := (L128A.HatU.mem_img D).mp hα
  obtain ⟨k₂, hk₂, hk₂N, hk₂e⟩ := hK₂img _ hn1A
  have hck : k₁ * k₂ * k₁⁻¹ * k₂⁻¹ ∈ pCoreOf 2 (l32nH T V) := by
    apply hcomm
    have := Subgroup.commutator_mem_commutator hk₁ hk₂
    rwa [commutatorElement_def] at this
  have hN' : k₁ * k₂ * k₁⁻¹ * k₂⁻¹ ∈ Subgroup.normalizer (fsuU T V : Set G) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hk₁N hk₂N)
      (Subgroup.inv_mem _ hk₁N)) (Subgroup.inv_mem _ hk₂N)
  have h1 := C.rho_eq_one_of_pCoreOf hck hN'
  have e : D.ρ ⟨k₁ * k₂ * k₁⁻¹ * k₂⁻¹, hN'⟩ =
      D.ρ ⟨k₁, hk₁N⟩ * D.ρ ⟨k₂, hk₂N⟩ * (D.ρ ⟨k₁, hk₁N⟩)⁻¹ * (D.ρ ⟨k₂, hk₂N⟩)⁻¹ := by
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    rfl
  rw [e, hk₁e, hk₂e] at h1
  calc M.ψ S8Five.a9 * M.ψ S8Five.n1 =
      (M.ψ S8Five.a9 * M.ψ S8Five.n1 * (M.ψ S8Five.a9)⁻¹ * (M.ψ S8Five.n1)⁻¹) *
        (M.ψ S8Five.n1 * M.ψ S8Five.a9) := by group
    _ = M.ψ S8Five.n1 * M.ψ S8Five.a9 := by rw [h1, one_mul]

end Ctx5

end L14324

end CFSG.Quasithin.H13
