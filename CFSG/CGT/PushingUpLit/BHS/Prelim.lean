module

public import CFSG.Quasithin.Background.A1bBasic
public import CFSG.Quasithin.Background.CharTwoLocal
import CFSG.LocalAnalysis.QuasithinUnique.CharTwoTransport
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.LocalCore
import CFSG.Shared.LocalAnalysis.QuasithinUnique.CharTwoTransport

public section

namespace CFSG.CGT.PushingUpLit.BHS

open CFSG.Quasithin CFSG.Quasithin.A1b CFSG.Open CFSG.QuasithinUnique
open scoped commutatorElement

variable {Γ : Type*} [Group Γ]

theorem conjSub_iSup {ι : Sort*} (a : Γ) (H : ι → Subgroup Γ) :
    conjSub a (⨆ i, H i) = ⨆ i, conjSub a (H i) :=
  Subgroup.map_iSup _ _

theorem two_two_normalizes [Finite Γ] {G L : Subgroup Γ} (hG : CharTwo G) (hLG : L ≤ G)
    (hn : pCoreOf 2 G ≤ Subgroup.normalizer (L : Set Γ)) : CharTwo L := by
  have hJG : L ⊔ pCoreOf 2 G ≤ G :=
    sup_le hLG (CFSG.RankThreeCoreUniqueness.Helpers.pCoreOf_le 2 G)
  have hJ : CharTwo (L ⊔ pCoreOf 2 G) := two_two_core hG le_sup_right hJG
  have hnorm : (L.subgroupOf (L ⊔ pCoreOf 2 G)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr
      (sup_le Subgroup.le_normalizer hn)
  exact CharTwo.of_normal hJ le_sup_left hnorm

theorem opResidual_conjSub (p : ℕ) (m : Γ) (A : Subgroup Γ) :
    opResidual p (conjSub m A) = conjSub m (opResidual p A) := by
  unfold opResidual conjSub
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rwa [orderOf_injective (MulAut.conj m).toMonoidHom (MulAut.conj m).injective] at hc
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rwa [orderOf_injective (MulAut.conj m).toMonoidHom (MulAut.conj m).injective]

theorem opResidual_mono (p : ℕ) {A B : Subgroup Γ} (h : A ≤ B) : opResidual p A ≤ opResidual p B :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.CGT.PushingUpLit.BHS
