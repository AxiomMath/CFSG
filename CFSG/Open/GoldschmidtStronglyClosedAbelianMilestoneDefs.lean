module

public import CFSG.Open.Defs
public import CFSG.GroupTheory.Fitting.WholeGroupConstruction

public section

namespace CFSG.Open

open CFSG.Open

open Matrix
open scoped MatrixGroups

@[expose] def goldschmidtOddCore (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ Odd (Nat.card N)}

instance goldschmidtOddCore_normal (H : Type*) [Group H] : (goldschmidtOddCore H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def goldschmidtLayer (Q : Type*) [Group Q] : Subgroup Q :=
  CFSG.WholeGroup.layerOf fun K : Subgroup Q => IsComponentOf K ⊤

theorem goldschmidtLayer.eq_sSup (Q : Type*) [Group Q] :
    goldschmidtLayer Q = sSup {K : Subgroup Q | IsComponentOf K ⊤} :=
  rfl

attribute [eqns goldschmidtLayer.eq_sSup] goldschmidtLayer

@[expose] def goldschmidtJ1GenA : Matrix (Fin 7) (Fin 7) (ZMod 11) :=
  !![0, 7, 9, 9, 10, 7, 9;
     7, 0, 1, 4, 3, 3, 4;
     9, 1, 2, 8, 3, 6, 2;
     9, 4, 8, 10, 1, 6, 0;
     10, 3, 3, 1, 8, 9, 1;
     7, 3, 6, 6, 9, 1, 3;
     9, 4, 2, 0, 1, 3, 0]

@[expose] def goldschmidtJ1GenB : Matrix (Fin 7) (Fin 7) (ZMod 11) :=
  !![5, 7, 1, 8, 5, 8, 2;
     10, 4, 10, 0, 3, 3, 8;
     5, 10, 8, 9, 1, 2, 1;
     2, 3, 3, 6, 1, 2, 9;
     7, 4, 7, 2, 10, 7, 3;
     3, 9, 0, 4, 2, 3, 5;
     3, 4, 3, 3, 9, 4, 9]

@[expose] def goldschmidtJ1 : Subgroup (GL (Fin 7) (ZMod 11)) :=
  Subgroup.closure {g | (g : Matrix (Fin 7) (Fin 7) (ZMod 11)) = goldschmidtJ1GenA ∨
    (g : Matrix (Fin 7) (Fin 7) (ZMod 11)) = goldschmidtJ1GenB}

@[expose] def goldschmidtSimpleType (L : Type) [Group L] : Prop :=
  (∃ f : ℕ, 3 ≤ f ∧ Nonempty (L ≃* PSL(2, GaloisField 2 f))) ∨
  (∃ n : ℕ, 1 ≤ n ∧ Nonempty (L ≃* Sz n)) ∨
  (∃ f : ℕ, 2 ≤ f ∧ Nonempty (L ≃* PSU3 2 f)) ∨
  (∃ p f : ℕ, ∃ _hp : Fact p.Prime, Odd p ∧ 0 < f ∧ 5 ≤ p ^ f ∧
      (p ^ f % 8 = 3 ∨ p ^ f % 8 = 5) ∧ Nonempty (L ≃* PSL(2, GaloisField p f))) ∨
  (∃ m : ℕ, 1 ≤ m ∧ Nat.card L = ordRee (3 ^ (2 * m + 1))) ∨
  Nonempty (L ≃* goldschmidtJ1)

end CFSG.Open

end

namespace CFSG.OddStandard.SmallF3.Omega
open CFSG.Open
open Subgroup

public theorem s888_goldschmidtSimpleType_of_mulEquiv {L M : Type} [Group L] [Group M]
    (h : goldschmidtSimpleType L) (e : L ≃* M) : goldschmidtSimpleType M := by
  classical
  simp only [goldschmidtSimpleType] at h ⊢
  rcases h with ⟨f, hf, hne⟩ | ⟨n, hn, hne⟩ | ⟨f, hf, hne⟩ |
    ⟨p, f, hp, hpo, hf, hp5, h8, hne⟩ | ⟨m, hm, hcard⟩ | hne
  · exact Or.inl ⟨f, hf, ⟨e.symm.trans hne.some⟩⟩
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans hne.some⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨e.symm.trans hne.some⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p, f, hp, hpo, hf, hp5, h8, ⟨e.symm.trans hne.some⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨m, hm, (Nat.card_congr e.toEquiv).symm.trans hcard⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans hne.some⟩))))

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.Goldschmidt
open CFSG.Open

public theorem _root_.CFSG.ComponentClassification.AschbacherTheorem5.DeltaGlobal.goldschmidtSimpleType_of_equiv {L L' : Type} [Group L] [Group L'] (e : L ≃* L')
    (h : goldschmidtSimpleType L') : goldschmidtSimpleType L := by
  unfold goldschmidtSimpleType at h ⊢
  rcases h with ⟨f, hf, ⟨e'⟩⟩ | ⟨n, hn, ⟨e'⟩⟩ | ⟨f, hf, ⟨e'⟩⟩ |
      ⟨p, f, hp, hodd, hf, h5, h8, ⟨e'⟩⟩ | ⟨k, hk, hcard⟩ | ⟨⟨e'⟩⟩
  · exact Or.inl ⟨f, hf, ⟨e.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨e.trans e'⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, f, hp, hodd, hf, h5, h8, ⟨e.trans e'⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, hk, (Nat.card_congr e.toEquiv).trans hcard⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans e'⟩))))

end CFSG.Goldschmidt

namespace CFSG.EvenSporadicStandard.HNRecog.Harada
open Subgroup
open CFSG.Open

public theorem goldschmidtOddCore_eq_pPrimeCore_local (H : Type*) [Group H] :
    goldschmidtOddCore H = CFSG.pPrimeCore 2 H := by
  unfold goldschmidtOddCore CFSG.pPrimeCore
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, Nat.coprime_two_left]

end CFSG.EvenSporadicStandard.HNRecog.Harada

namespace CFSG.Goldschmidt
open CFSG.Open
open scoped commutatorElement

public theorem goldschmidtSimpleType_congr {L L' : Type} [Group L] [Group L'] (e : L ≃* L')
    (h : goldschmidtSimpleType L) : goldschmidtSimpleType L' := by
  unfold goldschmidtSimpleType at h ⊢
  rcases h with ⟨f, hf, ⟨e'⟩⟩ | ⟨n, hn, ⟨e'⟩⟩ | ⟨f, hf, ⟨e'⟩⟩ |
      ⟨p, f, hp, hodd, hf, h5, h8, ⟨e'⟩⟩ | ⟨k, hk, hcard⟩ | ⟨⟨e'⟩⟩
  · exact Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, f, hp, hodd, hf, h5, h8, ⟨e.symm.trans e'⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨k, hk, (Nat.card_congr e.symm.toEquiv).trans hcard⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans e'⟩))))

end CFSG.Goldschmidt

namespace CFSG.CGT.Timmesfeld75
open CFSG
open CFSG.Open

public theorem odd_card_goldschmidtOddCore (H : Type*) [Group H] [Finite H] :
    Odd (Nat.card (goldschmidtOddCore H)) := by
  rw [EvenSporadicStandard.HNRecog.Harada.goldschmidtOddCore_eq_pPrimeCore_local]
  exact Nat.coprime_two_left.1 (pPrimeCore_coprime_card (p := 2) (G := H))

end CFSG.CGT.Timmesfeld75

namespace CFSG.Goldschmidt75
open CFSG.Open
open Subgroup

public theorem oddCore_eq_bot_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : goldschmidtOddCore B = ⊥) : goldschmidtOddCore A = ⊥ := by
  rw [EvenSporadicStandard.HNRecog.Harada.goldschmidtOddCore_eq_pPrimeCore_local] at h ⊢
  have h1 := CFSG.pPrimeCore_map_iso 2 e
  rw [h] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h1

end CFSG.Goldschmidt75
