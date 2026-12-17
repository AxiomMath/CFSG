module

public import CFSG.LocalAnalysis.SignalizerFunctor.CompatibleConjugation

public section

universe groupUniverse

namespace CFSG.SignalizerFunctor.Helpers

variable {GroupType : Type groupUniverse} [Group GroupType] [Finite GroupType]

theorem normal_subgroup_coprime_of_sylow_inf_bot (prime : ℕ) (prime_prime : prime.Prime)
    (normal : Subgroup GroupType) [normal.Normal] (sylow : Sylow prime GroupType)
    (trivial : normal ⊓ (sylow : Subgroup GroupType) = ⊥) : Nat.Coprime prime (Nat.card normal) := by
  classical
  let : Fact prime.Prime := ⟨prime_prime⟩
  let internalSylow : Sylow prime normal := Classical.choice inferInstance
  let embedded := (internalSylow : Subgroup normal).map normal.subtype
  have embedded_pgroup : IsPGroup prime embedded := internalSylow.isPGroup.map normal.subtype
  obtain ⟨ambientSylow, embedded_le⟩ := embedded_pgroup.exists_le_sylow
  obtain ⟨conjugator, conjugates⟩ := MulAction.exists_smul_eq GroupType ambientSylow sylow
  have ambient_eq : conjugateSubgroup conjugator (ambientSylow : Subgroup GroupType) = sylow :=
    congrArg (fun result : Sylow prime GroupType => (result : Subgroup GroupType)) conjugates
  have conjugated_le : conjugateSubgroup conjugator embedded ≤ (sylow : Subgroup GroupType) := by
    have mapped := Subgroup.map_mono (f := (MulAut.conj conjugator).toMonoidHom) embedded_le
    change conjugateSubgroup conjugator embedded ≤ conjugateSubgroup conjugator (ambientSylow : Subgroup GroupType)
      at mapped
    rwa [ambient_eq] at mapped
  have conjugated_normal : conjugateSubgroup conjugator embedded ≤ normal := by
    rintro _ ⟨original, member, rfl⟩
    exact (inferInstance : normal.Normal).conj_mem original
      (Subgroup.map_subtype_le _ member) conjugator
  have conjugated_bot : conjugateSubgroup conjugator embedded = ⊥ :=
    le_bot_iff.mp ((le_inf conjugated_normal conjugated_le).trans trivial.le)
  have embedded_bot : embedded = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj conjugator).injective).mp conjugated_bot
  have internal_bot : (internalSylow : Subgroup normal) = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ normal.subtype_injective).mp embedded_bot
  have index_prime := internalSylow.not_dvd_index
  rw [internal_bot, Subgroup.index_bot] at index_prime
  exact prime_prime.coprime_iff_not_dvd.mpr index_prime

end CFSG.SignalizerFunctor.Helpers
