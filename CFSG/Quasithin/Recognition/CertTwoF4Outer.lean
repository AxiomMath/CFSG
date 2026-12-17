module

public import CFSG.Quasithin.Recognition.CertTwoF4Lattice
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public noncomputable section

namespace CFSG.Quasithin

open CFSG.ComponentClassification.OuterAutomorphisms CFSG.Sporadic.Schreier.Tits

@[expose] def TitsOutBound : Prop := Nat.card (Outer CFSG.Open.quasithinTits) ≤ 2

instance finite_mulAut_titsD : Finite (MulAut titsD) :=
  Finite.of_injective (fun α : MulAut titsD => (α : titsD → titsD)) fun _ _ h =>
    MulEquiv.ext fun x => congrFun h x

instance finite_quasithinTits :
    Finite CFSG.Open.quasithinTits :=
  Finite.of_equiv titsD quasithinTitsEquivD.symm.toEquiv

theorem card_mulAut_titsD_le
    (h : TitsOutBound) : Nat.card (MulAut titsD) ≤ 2 * Nat.card titsD := by
  have h1 := GH74.GLS.Stage2.Signalizer.Ivk8.mulAut_card_le_of_outer h quasithinTitsEquivD
  rwa [Nat.card_congr quasithinTitsEquivD.toEquiv] at h1

theorem card_twoF4M
    : Nat.card twoF4M = 2 * Nat.card titsD := by
  have h := Subgroup.card_mul_index (titsD.subgroupOf twoF4M)
  rw [index_titsD_twoF4M, natCard_subgroupOf titsD_le_twoF4M] at h
  omega

theorem twoF4D_normal
    : (titsD.subgroupOf twoF4M).Normal :=
  Subgroup.normal_of_index_eq_two index_titsD_twoF4M

@[expose] def twoF4ConjD
    : twoF4M →* MulAut titsD :=
  (MulAut.congr (Subgroup.subgroupOfEquivOfLe titsD_le_twoF4M)).toMonoidHom.comp
    (@MulAut.conjNormal _ _ (titsD.subgroupOf twoF4M) twoF4D_normal)

theorem twoF4ConjD_apply
    (x : twoF4M) (g : titsD) :
    ((twoF4ConjD x g : titsD) : Equiv.Perm (Fin 1755)) = x * g * (x : Equiv.Perm (Fin 1755))⁻¹ :=
  rfl

theorem twoF4ConjD_injective
    : Function.Injective twoF4ConjD := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply centralizer_titsD_eq_one
  intro g hg
  have e := congrArg (fun α : MulAut titsD => ((α ⟨g, hg⟩ : titsD) : Equiv.Perm (Fin 1755)))
    (MonoidHom.mem_ker.1 hx)
  simp only [twoF4ConjD_apply, MulAut.one_apply] at e
  calc (x : Equiv.Perm (Fin 1755)) * g
      = (x * g * (x : Equiv.Perm (Fin 1755))⁻¹) * x := by group
    _ = g * x := by rw [e]

theorem twoF4ConjD_bijective
    (h : TitsOutBound) : Function.Bijective twoF4ConjD :=
  twoF4ConjD_injective.bijective_of_nat_card_le (by
    rw [card_twoF4M]
    exact card_mulAut_titsD_le h)

@[expose] def twoF4MulEquiv
    (h : TitsOutBound) : MulAut titsD ≃* twoF4M :=
  (MulEquiv.ofBijective twoF4ConjD (twoF4ConjD_bijective h)).symm

@[expose] def twoF4AutEquiv
    (h : TitsOutBound) :
    MulAut CFSG.Open.quasithinTits ≃* twoF4M :=
  (MulAut.congr quasithinTitsEquivD).trans (twoF4MulEquiv h)

end CFSG.Quasithin

end

namespace CFSG.ASVolI
open CFSG.Quasithin
open CFSG.Sporadic.Schreier.Tits

public theorem burnsideF4h_tits_Dm_eq_commutator :
    titsD.subgroupOf twoF4M = ⁅(⊤ : Subgroup ↥twoF4M), (⊤ : Subgroup ↥twoF4M)⁆ := by
  apply le_antisymm
  · calc titsD.subgroupOf twoF4M = ⁅titsD.subgroupOf twoF4M, titsD.subgroupOf twoF4M⁆ :=
          burnsideF4h_tits_Dm_perfect.symm
      _ ≤ ⁅(⊤ : Subgroup ↥twoF4M), (⊤ : Subgroup ↥twoF4M)⁆ :=
          Subgroup.commutator_mono le_top le_top
  · have : (titsD.subgroupOf twoF4M).Normal := twoF4D_normal
    have hc2 : Nat.card (↥twoF4M ⧸ titsD.subgroupOf twoF4M) = 2 := by
      rw [← Subgroup.index_eq_card, index_titsD_twoF4M]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic (↥twoF4M ⧸ titsD.subgroupOf twoF4M) := isCyclic_of_prime_card hc2
    have hcomm : commutator ↥twoF4M ≤ titsD.subgroupOf twoF4M := by
      rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
      exact ⟨⟨fun a b => hcyc.commGroup.mul_comm a b⟩⟩
    exact hcomm

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.Quasithin
open CFSG.Sporadic.Schreier.Tits

public theorem burnsideF4gF4Two_commutator_equiv {M' : Type} [Group M'] (Γ : Subgroup M')
    (Φ' : ↥Γ ≃* ↥twoF4M) :
    ∃ Θ : ↥⁅Γ, Γ⁆ ≃* ↥titsD, ∀ x : ↥⁅Γ, Γ⁆,
      ((Θ x : ↥titsD) : Equiv.Perm (Fin 1755)) =
        ((Φ' ⟨x, Subgroup.commutator_le_self Γ x.2⟩ : ↥twoF4M) : Equiv.Perm (Fin 1755)) := by
  have hle : ⁅Γ, Γ⁆ ≤ Γ := Subgroup.commutator_le_self Γ
  have h1 : (⁅(⊤ : Subgroup ↥Γ), (⊤ : Subgroup ↥Γ)⁆).map Γ.subtype = ⁅Γ, Γ⁆ := by
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hCg : (⁅Γ, Γ⁆).subgroupOf Γ = ⁅(⊤ : Subgroup ↥Γ), (⊤ : Subgroup ↥Γ)⁆ := by
    rw [← h1]
    exact Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective _
  have hCD : ((⁅Γ, Γ⁆).subgroupOf Γ).map Φ'.toMonoidHom = titsD.subgroupOf twoF4M := by
    rw [hCg, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ Φ'.surjective,
      ← burnsideF4h_tits_Dm_eq_commutator]
  exact ⟨(Subgroup.subgroupOfEquivOfLe hle).symm.trans ((Φ'.subgroupMap _).trans
    ((MulEquiv.subgroupCongr hCD).trans (Subgroup.subgroupOfEquivOfLe titsD_le_twoF4M))),
    fun x => rfl⟩

end CFSG.ASVolI
