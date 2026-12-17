module

public import Mathlib.GroupTheory.SpecificGroups.ZGroup

namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative

/-!
# Cyclic Sylow intersection with commutator
-/

/-- If a Sylow subgroup is cyclic, then its intersection with the commutator subgroup is either
trivial or the Sylow subgroup lies in the commutator subgroup. -/
public theorem CFSG.sylow_inf_commutator_eq_bot_or_le_commutator
    {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G)
    (hcyc : IsCyclic (↥(S : Subgroup G))) :
    ((S : Subgroup G) ⊓ commutator G = ⊥) ∨ (S : Subgroup G) ≤ commutator G := by
  let : IsCyclic S := by
    simpa using hcyc
  rcases Sylow.not_dvd_card_commutator_or_not_dvd_index_commutator S with hnot_card | hnot_index
  · left
    have hInfP : IsPGroup p ↥((S : Subgroup G) ⊓ commutator G) := S.isPGroup.to_inf_left
    rcases hInfP.card_eq_or_dvd with hInfCard | hInfDvd
    · exact Subgroup.card_eq_one.mp hInfCard
    · exfalso
      exact hnot_card (hInfDvd.trans (Subgroup.card_dvd_of_le inf_le_right))
  · right
    have hpg : IsPGroup p ↥(Subgroup.map (QuotientGroup.mk' (commutator G)) (S : Subgroup G)) :=
      IsPGroup.map S.isPGroup _
    have hdvd : Nat.card ↥(Subgroup.map (QuotientGroup.mk' (commutator G)) (S : Subgroup G))
        ∣ (commutator G).index := by
      rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := G ⧸ commutator G)]
      exact Subgroup.card_dvd_of_le le_top
    have hbot : Subgroup.map (QuotientGroup.mk' (commutator G)) (S : Subgroup G) = ⊥ :=
      Subgroup.card_eq_one.mp <|
        (hpg.card_eq_or_dvd.resolve_right fun h => hnot_index (h.trans hdvd))
    have hle := (Subgroup.map_eq_bot_iff (f := QuotientGroup.mk' (commutator G))
      (S : Subgroup G)).mp hbot
    rwa [QuotientGroup.ker_mk'] at hle

namespace CFSG.Quasithin.FFC

public theorem det_map_symm {K : Type} [Field K] (e : K ≃+* ZMod 2) {n : ℕ} (g : GL (Fin n) (ZMod 2)) :
    ((Matrix.GeneralLinearGroup.map e.symm.toRingHom g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).det = 1 := by
  have h1 : ((Matrix.GeneralLinearGroup.map e.symm.toRingHom g : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) =
        e.symm.toRingHom.mapMatrix (g : Matrix (Fin n) (Fin n) (ZMod 2)) := rfl
  have h2 : (Matrix.GeneralLinearGroup.det g : (ZMod 2)ˣ) = 1 := Subsingleton.elim _ _
  have h3 : (g : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
    have := congrArg Units.val h2
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  rw [h1, ← RingHom.map_det, h3, map_one]

end CFSG.Quasithin.FFC

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.L62F

public theorem _root_.CFSG.HardMathSupport.U4FF.ClassFinal.natCard_eq_two_pow_finrank_base (X : Type) [AddCommGroup X] [Module (ZMod 2) X] [Finite X] :
    Nat.card X = 2 ^ Module.finrank (ZMod 2) X := by
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
  simp

end CFSG.LocalAnalysis.GLTheoremA.CatB.L62F

namespace CFSG.Quasithin.H13.VolI

public theorem zmod2_add_neg (u : ZMod 2) : u + -u = 0 := by
  revert u
  decide

end CFSG.Quasithin.H13.VolI

namespace CFSG

public theorem pkF_two : (2 : ZMod 3) = -1 := by decide

end CFSG

namespace CFSG.ASVolI

public theorem burnsideTA11_charP_of_card {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hf : 1 ≤ f) (hK : Nat.card K = p ^ f) : CharP K p := by
  have : Fintype K := Fintype.ofFinite K
  have := ringChar.charP K
  obtain ⟨n, hp', hn⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card, hK] at hn
  have hdvd : p ∣ ringChar K ^ (n : ℕ) := by
    rw [← hn]
    exact dvd_pow_self p (by omega)
  have : p = ringChar K := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdvd)
  rw [this]
  infer_instance

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21bOrdProof
variable {F : Type} [Field F]

end CFSG.LocalAnalysis.RankThreeUC.S15.K21bOrdProof

namespace CFSG

end CFSG

namespace CFSG.RankThree.GF2n.Stroth80

public theorem endgK_card_eq_two_pow (K : Type) [Field K] [Finite K] [CharP K 2] :
    ∃ f : ℕ, Nat.card K = 2 ^ f := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  exact ⟨(n : ℕ), by rw [Nat.card_eq_fintype_card, hn]⟩

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Smith81

public theorem _root_.CFSG.ASVolI.burnsideB49_charP_two {K : Type} [Field K] [Finite K] {n : ℕ} (_hn : 1 ≤ n)
    (h : Nat.card K = 2 ^ n) : CharP K 2 := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hcp, m, hpp, hm⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card, h] at hm
  have hdvd : p ∣ 2 ^ n := by
    rw [hm]
    exact dvd_pow_self p (PNat.ne_zero m)
  have hpeq : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hdvd)
  subst hpeq
  exact hcp

end CFSG.RankThree.GF2n.Smith81

namespace CFSG

public theorem spHomTriv_card (F : Type) [Field F] [Finite F] [CharP F 2] :
    ∃ f : ℕ, 1 ≤ f ∧ Nat.card F = 2 ^ f := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

end CFSG

namespace CFSG

public theorem sfm4_two_eq_zero {K : Type} [Field K] [Finite K] {n : ℕ} (_hn : 1 ≤ n)
    (hK : Nat.card K = 2 ^ n) : (2 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hc, m, hp, hcard⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card, hK] at hcard
  have hdvd : p ∣ 2 ^ n := by
    rw [hcard]
    exact dvd_pow_self p m.ne_zero
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  simpa using CharP.cast_eq_zero K 2

end CFSG

namespace CFSG.Quasithin.H13.L32A

public theorem det_GL_zmod_two {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    (A : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
  have h : Matrix.GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
  have := congrArg Units.val h
  rwa [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at this

end CFSG.Quasithin.H13.L32A

namespace CFSG.Quasithin.C41Pf.AltN

public theorem zmod2_cases (u v w : ZMod 2) (h : u ≠ v) :
    (w = u ∧ u + w = 0 ∧ v + u = 1 ∧ w + v = 1) ∨ (w = v ∧ u + w = 1 ∧ v + u = 1 ∧ w + v = 0) := by
  revert u v w; decide

end CFSG.Quasithin.C41Pf.AltN

namespace CFSG.ComponentClassification.Sol78

public theorem klein_comm :
    ∀ u v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), u * v = v * u := by
  decide +kernel

end CFSG.ComponentClassification.Sol78

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02
open CFSG
variable {K : Type} [Field K] [Finite K]

public theorem ringChar_ne_two_of_odd_card (hodd : Odd (Nat.card K)) : ringChar K ≠ 2 := by
  have := Fintype.ofFinite K
  intro h
  have h1 := (FiniteField.even_card_iff_char_two (F := K)).mp h
  rw [← Nat.card_eq_fintype_card] at h1
  have h2 := Nat.odd_iff.mp hodd
  omega

end CFSG.ComponentClassification.Sol76.Sig.GSYard02

namespace CFSG

public theorem _root_.CFSG.Quasithin.H13.S126C.ringAut_eq_one {K : Type} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hK : Nat.card K = p) (σ : K ≃+* K) : σ = 1 := by
  have : Fintype K := Fintype.ofFinite K
  let φ : ZMod p ≃+* K := ZMod.ringEquivOfPrime K hp (by rwa [← Nat.card_eq_fintype_card])
  have h := RingHom.ext_zmod (σ.toRingHom.comp φ.toRingHom) φ.toRingHom
  ext x
  have hx := DFunLike.congr_fun h (φ.symm x)
  simpa using hx

end CFSG

namespace CFSG.AGLEmbedding.UnitaryModel

public theorem charP_of_card {F : Type} [Field F] [Finite F] {p f : ℕ} (hp : p.Prime)
    (hF : Nat.card F = (p ^ f) ^ 2) : CharP F p := by
  have := Fintype.ofFinite F
  obtain ⟨r, hch, n, hr, hcard⟩ := FiniteField.card' F
  have hdvd : r ∣ p := by
    have : r ∣ (p ^ f) ^ 2 := by
      rw [← hF, Nat.card_eq_fintype_card, hcard]
      exact dvd_pow_self r n.ne_zero
    exact hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow this)
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd] at hch

end CFSG.AGLEmbedding.UnitaryModel

namespace CFSG.ClassicalInvolution.Q3.TA3.Q5GL2
open Matrix
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

public theorem scalar_mul_comm (c : Fˣ) (B : GL (Fin 2) F) :
    GeneralLinearGroup.scalar (Fin 2) c * B = B * GeneralLinearGroup.scalar (Fin 2) c :=
  Units.ext (by
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_scalar]
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)

end CFSG.ClassicalInvolution.Q3.TA3.Q5GL2

namespace CFSG.Quasithin.H13.L1447

public theorem sub_eq_add_vec {n : ℕ} (a b : Fin n → ZMod 2) : a - b = a + b :=
  funext fun i => CharTwo.sub_eq_add (a i) (b i)

end CFSG.Quasithin.H13.L1447

namespace CFSG

public theorem _root_.CFSG.Quasithin.SBc17.charP_two_of_card_eq_pow {F : Type} [Field F] [Fintype F] {f : ℕ}
    (hF : Fintype.card F = 2 ^ f) : CharP F 2 := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hd : ringChar F ∣ 2 ^ f := by
    rw [← hF, hn]
    exact dvd_pow_self _ n.ne_zero
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  rw [← h2]
  exact ringChar.charP F

end CFSG
