module

public import CFSG.Quasithin.Vol2.Ch1Xi
public import CFSG.Quasithin.Background.D2Params

public section

namespace CFSG.Quasithin.EmptyFaithfulMultiple

open CFSG.Open CFSG.Quasithin

variable {G : Type*} [Group G]

@[expose] def IsSmallXi (T X : Subgroup G) : Prop :=
  X = oTwoUpper X ∧ T ≤ Subgroup.normalizer (X : Set G) ∧ InH T (X ⊔ T) ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (pCoreOf 2 X).relIndex X = p

@[expose] def IsSmallXiStar (T X : Subgroup G) : Prop :=
  IsSmallXi T X ∧ ∃ M : Subgroup G, IsUniqueM (X ⊔ T) M

@[expose] def IsSmallXiF (T X : Subgroup G) : Prop := IsSmallXi T X ∧ IsXf X

@[expose] def IsYFamily (T Y : Subgroup G) : Prop :=
  (IsXi T Y ∨ IsSmallXi T Y) ∧ ⁅Y, thompsonJ T⁆ = Y

@[expose] noncomputable def qhatInt [Finite G] (H V : Subgroup G) (hV : IsElemAbelian 2 V) :
    WithTop ℚ :=
  @qhatOf ↥V (commGroupOfElemAbelian hV) inferInstance (autOn H V)

end CFSG.Quasithin.EmptyFaithfulMultiple

end

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem isYFamily_basic {T Y : Subgroup G} (hY : IsYFamily T Y) :
    Y = oTwoUpper Y ∧ T ≤ Subgroup.normalizer (Y : Set G) ∧ pCoreOf 2 (Y ⊔ T) ≠ ⊥ := by
  rcases hY.1 with h | h
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1.2⟩

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.Quasithin.EmptyFaithfulMultiple
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.EmptyFaithfulMultiple.IsYFamily.exists_inM [Finite G] {T Y : Subgroup G} (hY : IsYFamily T Y) :
    ∃ M : Subgroup G, InM T M ∧ Y ≤ M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, hP⟩ := isYFamily_basic hY
  have h2 : IsTwoLocal (Subgroup.normalizer (pCoreOf 2 (Y ⊔ T) : Set G)) :=
    ⟨pCoreOf 2 (Y ⊔ T), hP, CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 _, rfl⟩
  obtain ⟨M, hM, hle⟩ := H13.U3.exists_maxTwoLocal_le h2
  have hYT := (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 (Y ⊔ T)).trans hle
  exact ⟨M, ⟨hM, le_sup_right.trans hYT⟩, le_sup_left.trans hYT⟩

end CFSG.Quasithin.EmptyFaithfulMultiple
