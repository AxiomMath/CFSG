module

public import CFSG.LieType.ChevTwo.OppositeFixedExcBase
public import CFSG.Assembly.LowTwoRankDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.LieType.ChevTwo

open CFSG.Open CFSG.LieType.BorelTits

@[expose] def OppositeFixedInner (K : Type) [Group K] : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ R : Subgroup (MulAut K), IsPGroup p R →
    R ≤ (MulAut.conj : K →* MulAut K).range →
    ∀ Q : Subgroup K, Q ≠ ⊥ → IsPGroup 2 Q →
      pCoreOf 2 (Subgroup.normalizer (Q : Set K)) = Q → Subgroup.normalizer (Q : Set K) ≠ ⊤ →
        (∀ α ∈ R, Q.map α.toMonoidHom = Q) →
          autCentralizer R ≤ Subgroup.normalizer (Q : Set K) → autCentralizer R ⊓ Q = ⊥

theorem oppositeFixedInner_of_mulEquiv {K K' : Type} [Group K] [Group K'] (e : K ≃* K')
    (h : OppositeFixedInner K') : OppositeFixedInner K :=
  fun p hp hp2 _R hR hRinn Q =>
    oppositeFixedAt_of_map_congr e
      (h p hp hp2 _ (hR.map _) (evenTheta_map_range_le e hRinn) (Q.map e.toMonoidHom))

end CFSG.LieType.ChevTwo
