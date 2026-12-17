module

public import CFSG.LocalAnalysis.StandardType.GGNbrLangQ1RLevel

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

open scoped commutatorElement

@[expose] def q2CoverMap {X R : Type} [Group X] [Group R] (θ : X ⧸ Subgroup.center X ≃* R) : X →* R :=
  θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center X))

theorem q2_cover_data {X R : Type} [Group X] [Finite X] [Group R] (_hX : commutator X = ⊤)
    (θ : X ⧸ Subgroup.center X ≃* R) (u : MulAut X) (J : Subgroup X)
    (hJ : CFSG.Open.IsComponentOf J (ggAutFixedSubgroup u)) :
    CFSG.Open.IsComponentOf (J.map (q2CoverMap θ)) (ggAutFixedSubgroup (ggInducedAut θ u)) ∧
    ∃ ι : ↥J ⧸ Subgroup.center ↥J ≃*
        ↥(J.map (q2CoverMap θ)) ⧸ Subgroup.center ↥(J.map (q2CoverMap θ)),
      ∀ j : ↥J, ι (QuotientGroup.mk j) =
        QuotientGroup.mk ⟨q2CoverMap θ (j : X), Subgroup.mem_map_of_mem _ j.2⟩ := by
  let π : X →* R := q2CoverMap θ
  have hπ : Function.Surjective π := θ.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker_le : π.ker ≤ Subgroup.center X := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have h1 : (x : X ⧸ Subgroup.center X) = 1 := by
      apply θ.injective
      simpa [π, q2CoverMap] using hx
    rwa [QuotientGroup.eq_one_iff] at h1
  have hcomm_all : ∀ (b : MulAut X) (x : X),
      π (b.toMonoidHom x) = ggInducedAut θ b (π x) := by
    intro b x
    simpa [π, q2CoverMap] using (ggInducedAut_apply θ b x).symm
  have hJ' : CFSG.Assembly.IsComponentOf J (ggAutFixedSubgroup u) :=
    CFSG.Assembly.isComponentOf_iff_open.2 hJ
  obtain ⟨hJ₀, -⟩ := CFSG.StandardType.S2MathAs51600.centralFixedComponentTransfer_of_normal
    π hπ hker_le u (ggInducedAut θ u) (fun x => hcomm_all u x) J hJ'
  have hJ₀open : CFSG.Open.IsComponentOf (J.map π) (ggAutFixedSubgroup (ggInducedAut θ u)) :=
    CFSG.Assembly.isComponentOf_iff_open.1 hJ₀
  have hJcomm : commutator ↥J = ⊤ := hJ.2.2.1
  let ψ : ↥J →* ↥(J.map π) := π.subgroupMap J
  have hψ : Function.Surjective ψ := π.subgroupMap_surjective J
  have hψker : ψ.ker ≤ Subgroup.center ↥J := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : (x : X) ∈ π.ker := by
      rw [MonoidHom.mem_ker]
      have h2 : ((ψ x : ↥(J.map π)) : R) = 1 := by
        simpa using congrArg Subtype.val hx
      simpa [ψ, MonoidHom.subgroupMap_apply_coe] using h2
    have hxc : (x : X) ∈ Subgroup.center X := hker_le hx1
    apply Subtype.ext
    simpa using Subgroup.mem_center_iff.mp hxc (y : X)
  obtain ⟨ι, ι_mk⟩ := l02qt1_exists_quotientCentralEquiv ψ hψ hψker hJcomm
  refine ⟨hJ₀open, ι, ?_⟩
  intro j
  rw [ι_mk j]
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  rfl

end CFSG.StandardType

end
