module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.Mathlib.GroupTheory.SpecificGroups.Dihedral
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2DihedralSylow

namespace CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent
open CFSG.GorensteinWalter

public theorem card_elemTwo_pgl2_le_four {K : Type} [Field K] [Finite K]
    (hodd : IsOddPrimePower (Nat.card K)) (E : Subgroup (PGL2 K))
    (h2 : ∀ x ∈ E, x * x = 1) : Nat.card E ≤ 4 := by
  have : Finite (PGL2 K) :=
    Finite.of_surjective Matrix.ProjGenLinGroup.mk Matrix.ProjGenLinGroup.mk_surjective
  have hP : IsPGroup 2 E := fun x => ⟨1, by
    apply Subtype.ext
    simpa [pow_two] using h2 x.1 x.2⟩
  obtain ⟨S, hS⟩ := hP.exists_le_sylow
  obtain ⟨m, -, ⟨ψ⟩⟩ := pgl2_odd_hasDihedralSylowTwo_model K hodd S
  let E' : Subgroup (DihedralGroup (2 ^ m)) :=
    (E.subgroupOf (S : Subgroup (PGL2 K))).map ψ.toMonoidHom
  have hE' : ∀ a ∈ E', a * a = 1 := by
    rintro a ⟨b, hb, rfl⟩
    have := h2 b.1 hb
    change ψ b * ψ b = 1
    rw [← map_mul]
    have hb2 : b * b = 1 := Subtype.ext this
    rw [hb2, map_one]
  have h4 := card_le_four_of_dihedral E' hE'
  calc Nat.card E = Nat.card (E.subgroupOf (S : Subgroup (PGL2 K))) :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS).toEquiv).symm
    _ = Nat.card E' :=
        (Nat.card_congr (Subgroup.equivMapOfInjective _ ψ.toMonoidHom ψ.injective).toEquiv)
    _ ≤ 4 := h4

end CFSG.Quasithin.Background.Harris.CaseClassificationAndDescent
