module

public import CFSG.RankThree.PartTwo.Sec21.Item211Res5ProofL3Red
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.RankThree.PartTwo.Sec21

namespace Item211Res6Proof

open Item211Res5Proof
open scoped commutatorElement

section Abstract

variable {M : Type*} [Group M]

@[expose] def OuterCentConcl (I T : Subgroup M) : Prop :=
  (∀ P : Subgroup M, P ≤ threeClosureIn I T → IsPGroup 2 P →
      threeClosureIn I T ≤ Subgroup.normalizer (P : Set M) →
      ∀ x ∈ P, ∀ n ∈ threeClosureIn I T, x * n = n * x) ∧
    ∀ P : Subgroup M, P ≤ I ⊓ Subgroup.centralizer (T : Set M) ⊓
      Subgroup.centralizer (threeClosureIn I T : Set M) → IsPGroup 2 P → IsCyclic P

theorem commute_of_perfect {S : Subgroup M} (hS : ⁅S, S⁆ = S) {x : M}
    (hxS : ∀ s ∈ S, x * s * x⁻¹ ∈ S)
    (hz : ∀ s ∈ S, ∀ s' ∈ S, (x * s * x⁻¹ * s⁻¹) * s' = s' * (x * s * x⁻¹ * s⁻¹)) :
    ∀ s ∈ S, x * s = s * x := by
  have hle : ⁅S, S⁆ ≤ Subgroup.centralizer ({x} : Set M) := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_centralizer_singleton_iff]
    set za := x * a * x⁻¹ * a⁻¹ with hza
    set zb := x * b * x⁻¹ * b⁻¹ with hzb
    have hzaS : za ∈ S := S.mul_mem (hxS a ha) (S.inv_mem ha)
    have hzbS : zb ∈ S := S.mul_mem (hxS b hb) (S.inv_mem hb)
    have hxa : x * a * x⁻¹ = za * a := by rw [hza]; group
    have hxb : x * b * x⁻¹ = zb * b := by rw [hzb]; group
    have hzab : za * zb = zb * za := hz a ha zb hzbS
    have hzba : zb * a = a * zb := (hz b hb a ha)
    have hzab' : za * b = b * za := hz a ha b hb
    have hc : x * ⁅a, b⁆ * x⁻¹ = ⁅a, b⁆ := by
      have e1 : x * ⁅a, b⁆ * x⁻¹ =
          (x * a * x⁻¹) * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ * (x * b * x⁻¹)⁻¹ := by
        rw [commutatorElement_def]; group
      rw [e1, hxa, hxb]
      have hcS : ⁅a, b⁆ ∈ S := by
        rw [← hS]
        exact Subgroup.commutator_mem_commutator ha hb
      have hzac : za * ⁅a, b⁆ = ⁅a, b⁆ * za := hz a ha _ hcS
      have hzbc : zb * ⁅a, b⁆ = ⁅a, b⁆ * zb := hz b hb _ hcS
      calc za * a * (zb * b) * (za * a)⁻¹ * (zb * b)⁻¹
          = za * (a * zb) * b * a⁻¹ * za⁻¹ * b⁻¹ * zb⁻¹ := by group
        _ = za * (zb * a) * b * a⁻¹ * za⁻¹ * b⁻¹ * zb⁻¹ := by rw [hzba]
        _ = za * zb * a * b * a⁻¹ * (za⁻¹ * b⁻¹) * zb⁻¹ := by group
        _ = za * zb * a * b * a⁻¹ * (b⁻¹ * za⁻¹) * zb⁻¹ := by
            rw [show za⁻¹ * b⁻¹ = (b * za)⁻¹ by group, ← hzab', mul_inv_rev]
        _ = za * zb * ⁅a, b⁆ * za⁻¹ * zb⁻¹ := by rw [commutatorElement_def]; group
        _ = za * (zb * ⁅a, b⁆) * za⁻¹ * zb⁻¹ := by group
        _ = za * (⁅a, b⁆ * zb) * za⁻¹ * zb⁻¹ := by rw [hzbc]
        _ = (za * ⁅a, b⁆) * zb * za⁻¹ * zb⁻¹ := by group
        _ = (⁅a, b⁆ * za) * zb * za⁻¹ * zb⁻¹ := by rw [hzac]
        _ = ⁅a, b⁆ * (za * zb) * za⁻¹ * zb⁻¹ := by group
        _ = ⁅a, b⁆ * (zb * za) * za⁻¹ * zb⁻¹ := by rw [hzab]
        _ = ⁅a, b⁆ := by group
    exact (calc x * ⁅a, b⁆ = x * ⁅a, b⁆ * x⁻¹ * x := by group
      _ = ⁅a, b⁆ * x := by rw [hc]).symm
  intro s hs
  rw [← hS] at hs
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hs)).symm

theorem threeClosureIn_le (I T : Subgroup M) :
    threeClosureIn I T ≤ I ⊓ Subgroup.centralizer (T : Set M) :=
  (Subgroup.closure_le _).mpr fun _ h => h.1

theorem le_threeClosureIn {I T S : Subgroup M} (hSC : S ≤ I ⊓ Subgroup.centralizer (T : Set M))
    (hSgen : S ≤ Subgroup.closure {s | s ∈ S ∧ s ^ 3 = 1}) : S ≤ threeClosureIn I T :=
  hSgen.trans (Subgroup.closure_mono fun _ hs => ⟨hSC hs.1, hs.2⟩)

theorem outerCentConcl_of_sub {I T S : Subgroup M}
    (hSC : S ≤ I ⊓ Subgroup.centralizer (T : Set M))
    (hSgen : S ≤ Subgroup.closure {s | s ∈ S ∧ s ^ 3 = 1})
    (hnorm : ∀ c ∈ I ⊓ Subgroup.centralizer (T : Set M), ∀ s ∈ S, c * s * c⁻¹ ∈ S)
    (hQ : ∀ Q : Subgroup M, Q ≤ S → IsPGroup 2 Q → (∀ s ∈ S, ∀ q ∈ Q, s * q * s⁻¹ ∈ Q) →
      ∀ q ∈ Q, ∀ s ∈ S, q * s = s * q)
    (hperf : ⁅S, S⁆ = S)
    (hcent : ∀ c ∈ I ⊓ Subgroup.centralizer (T : Set M), (∀ s ∈ S, c * s = s * c) →
      ∀ c' ∈ I ⊓ Subgroup.centralizer (T : Set M), c * c' = c' * c)
    (hcyc : ∀ P : Subgroup M, P ≤ I ⊓ Subgroup.centralizer (T : Set M) →
      (∀ x ∈ P, ∀ s ∈ S, x * s = s * x) → IsPGroup 2 P → IsCyclic P) :
    OuterCentConcl I T := by
  have hSN := le_threeClosureIn hSC hSgen
  have hNC := threeClosureIn_le I T
  refine ⟨fun P hPN hP2 hNP x hx n hn => ?_, fun P hP hP2 => ?_⟩
  ·
    have hxC : x ∈ I ⊓ Subgroup.centralizer (T : Set M) := hNC (hPN hx)
    have hxS : ∀ s ∈ S, x * s * x⁻¹ ∈ S := fun s hs => hnorm x hxC s hs
    have hSP : ∀ s ∈ S, ∀ q ∈ P, s * q * s⁻¹ ∈ P := fun s hs q hq =>
      (Subgroup.mem_normalizer_iff.mp (hNP (hSN hs)) q).mp hq
    have hQS := hQ (P ⊓ S) inf_le_right (hP2.to_le inf_le_left) (fun s hs q hq =>
      ⟨hSP s hs q hq.1, S.mul_mem (S.mul_mem hs hq.2) (S.inv_mem hs)⟩)
    have hz : ∀ s ∈ S, ∀ s' ∈ S, (x * s * x⁻¹ * s⁻¹) * s' = s' * (x * s * x⁻¹ * s⁻¹) := by
      intro s hs s' hs'
      have hmemP : x * s * x⁻¹ * s⁻¹ ∈ P := by
        have h1 : s * x⁻¹ * s⁻¹ ∈ P := hSP s hs _ (P.inv_mem hx)
        have e : x * s * x⁻¹ * s⁻¹ = x * (s * x⁻¹ * s⁻¹) := by group
        rw [e]
        exact P.mul_mem hx h1
      have hmemS : x * s * x⁻¹ * s⁻¹ ∈ S := S.mul_mem (hxS s hs) (S.inv_mem hs)
      exact hQS _ ⟨hmemP, hmemS⟩ s' hs'
    have hxcomm := commute_of_perfect hperf hxS hz
    exact hcent x hxC hxcomm n (hNC hn)
  ·
    refine hcyc P (fun y hy => (hP hy).1) (fun y hy s hs => ?_) hP2
    have h := Subgroup.mem_centralizer_iff.mp (hP hy).2 s (hSN hs)
    exact h.symm

end Abstract

section Transport

variable {M : Type*} [Group M]

theorem threeClosureIn_map_conj_le {I T : Subgroup M} {a : M}
    (haI : ∀ g : M, g ∈ I → a * g * a⁻¹ ∈ I) :
    (threeClosureIn I T).map (MulAut.conj a).toMonoidHom ≤
      threeClosureIn I (T.map (MulAut.conj a).toMonoidHom) := by
  rw [threeClosureIn, threeClosureIn, MonoidHom.map_closure]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨τ, ⟨hτC, hτ3⟩, rfl⟩
  obtain ⟨hτI, hτT⟩ := Subgroup.mem_inf.mp hτC
  refine ⟨Subgroup.mem_inf.mpr ⟨haI τ hτI, ?_⟩, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, ht, rfl⟩
    have h := Subgroup.mem_centralizer_iff.mp hτT t ht
    change a * t * a⁻¹ * (a * τ * a⁻¹) = a * τ * a⁻¹ * (a * t * a⁻¹)
    calc a * t * a⁻¹ * (a * τ * a⁻¹) = a * (t * τ) * a⁻¹ := by group
      _ = a * (τ * t) * a⁻¹ := by rw [h]
      _ = a * τ * a⁻¹ * (a * t * a⁻¹) := by group
  · change (a * τ * a⁻¹) ^ 3 = 1
    rw [conj_pow, hτ3, mul_one, mul_inv_cancel]

theorem threeClosureIn_map_conj {I T : Subgroup M} [I.Normal] (a : M) :
    threeClosureIn I (T.map (MulAut.conj a).toMonoidHom) =
      (threeClosureIn I T).map (MulAut.conj a).toMonoidHom := by
  have haI : ∀ (b g : M), g ∈ I → b * g * b⁻¹ ∈ I := fun b g hg =>
    (inferInstance : I.Normal).conj_mem g hg b
  refine le_antisymm ?_ (threeClosureIn_map_conj_le (haI a))
  have h1 := threeClosureIn_map_conj_le (I := I) (T := T.map (MulAut.conj a).toMonoidHom)
    (haI a⁻¹)
  rw [conj_conj_inv] at h1
  have h2 := Subgroup.map_mono (f := (MulAut.conj a).toMonoidHom) h1
  rw [Subgroup.map_map] at h2
  convert h2 using 1
  convert (Subgroup.map_id _).symm
  ext x
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply, MonoidHom.id_apply]
  group

theorem outerCentConcl_of_conj {I T : Subgroup M} [I.Normal] (a : M)
    (h : OuterCentConcl I (T.map (MulAut.conj a).toMonoidHom)) : OuterCentConcl I T := by
  set κ := (MulAut.conj a).toMonoidHom with hκ
  have hκinj : Function.Injective κ := (MulAut.conj a).injective
  have hN := threeClosureIn_map_conj (I := I) (T := T) a
  have haI : ∀ g : M, g ∈ I → a * g * a⁻¹ ∈ I := fun g hg =>
    (inferInstance : I.Normal).conj_mem g hg a
  obtain ⟨ha, hb⟩ := h
  refine ⟨fun P hPN hP2 hNP x hx n hn => ?_, fun P hP hP2 => ?_⟩
  · have hP'N : P.map κ ≤ threeClosureIn I (T.map κ) := by
      rw [hN]; exact Subgroup.map_mono hPN
    have hP'2 : IsPGroup 2 (P.map κ) := hP2.map κ
    have hNP' : threeClosureIn I (T.map κ) ≤
        Subgroup.normalizer ((P.map κ : Subgroup M) : Set M) := by
      rw [hN]
      exact (Subgroup.map_mono hNP).trans (Subgroup.le_normalizer_map κ)
    have := ha (P.map κ) hP'N hP'2 hNP' (κ x) ⟨x, hx, rfl⟩ (κ n)
      (by rw [hN]; exact ⟨n, hn, rfl⟩)
    apply hκinj
    rw [map_mul, map_mul]
    exact this
  · have hP' : P.map κ ≤ I ⊓ Subgroup.centralizer ((T.map κ : Subgroup M) : Set M) ⊓
        Subgroup.centralizer ((threeClosureIn I (T.map κ) : Subgroup M) : Set M) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hP hy
      have hyI : y ∈ I := (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hy').1).1
      have hyT : y ∈ Subgroup.centralizer (T : Set M) :=
        (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hy').1).2
      have hyN : y ∈ Subgroup.centralizer (threeClosureIn I T : Set M) :=
        (Subgroup.mem_inf.mp hy').2
      refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨haI y hyI, ?_⟩, ?_⟩
      · rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨t, ht, rfl⟩
        rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hyT t ht]
      · rw [Subgroup.mem_centralizer_iff]
        intro z hz
        rw [SetLike.mem_coe, hN] at hz
        obtain ⟨n, hn, rfl⟩ := hz
        rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hyN n hn]
    have hcyc := hb (P.map κ) hP' (hP2.map κ)
    exact isCyclic_of_surjective
      ((Subgroup.equivMapOfInjective P κ hκinj).symm.toMonoidHom)
      (Subgroup.equivMapOfInjective P κ hκinj).symm.surjective

end Transport

end Item211Res6Proof

end CFSG.RankThree.PartTwo.Sec21
