module

public import CFSG.Certificates.NativeSchreierCard
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
import CFSG.Shared.Mathlib.Algebra.Order.Ring.Nat

public section

namespace CFSG.Quasithin.KGC31

open CFSG.Certificates CFSG.Certificates.Native CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native

variable {n k : ℕ}

@[expose] noncomputable def arrChain (hn : 1 ≤ n) (S : Array (Array ℕ)) (m : ℕ) (hm : m ≤ S.size)
    (base : Vector (Fin n) k) (hb : base.toList.Nodup) (W : Array (List ℤ)) :
    RawSchreierDatum n where
  degree_pos := hn
  originalCount := m
  strongCount := S.size
  baseCount := k
  originalCount_le := hm
  original := Vector.ofFn fun i : Fin m => permOfArr n S[i.val]!
  strong := Vector.ofFn fun j : Fin S.size => permOfArr n S[j.val]!
  base := base
  base_distinct := hb
  derivation j _ := toLetters j.val W[j.val]!

@[expose] def arrO (S : Array (Array ℕ)) (m : ℕ) : Array (Array ℕ) := S.extract 0 m

@[expose] def arrBase (base : Vector (Fin n) k) : Array ℕ := base.toArray.map Fin.val

theorem arrO_get {S : Array (Array ℕ)} {m j : ℕ} (hm : m ≤ S.size) (hj : j < m) :
    (arrO S m)[j]! = S[j]! := by
  rw [arrO, getElem!_pos _ j (by simp; omega), Array.getElem_extract,
    getElem!_pos S j (by omega)]
  simp

theorem arrChainArrays (hn : 1 ≤ n) {S : Array (Array ℕ)} {m : ℕ} (hm : m ≤ S.size)
    {base : Vector (Fin n) k} (hb : base.toList.Nodup) {W : Array (List ℤ)} {chunks : ℕ}
    (hF : ChainCheckFacts n (arrO S m) S (arrBase base) W chunks) :
    ChainArrays (arrChain hn S m hm base hb W) (arrO S m) S (arrBase base) W where
  orig_size := by simp [arrO, arrChain]; omega
  strong_size := rfl
  base_size := by simp [arrBase, arrChain]
  orig i := by
    obtain ⟨i, hi⟩ := i
    have hi' : i < m := hi
    have hj : i < S.size := by omega
    have h := hF.strong_inv i hj
    rw [rawInvs, getElem!_map_of_lt _ _ hj] at h
    have e : (arrChain hn S m hm base hb W).original.get ⟨i, hi⟩ = permOfArr n S[i]! := by
      change (Vector.ofFn fun i : Fin m => permOfArr n S[i.val]!).get ⟨i, hi'⟩ = _
      simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
      rfl
    rw [e, arrO_get hm hi']
    exact (rep_permOfArr h).1
  strong j := by
    obtain ⟨j, hj⟩ := j
    have hj' : j < S.size := hj
    have h := hF.strong_inv j hj'
    rw [rawInvs, getElem!_map_of_lt _ _ hj'] at h
    have e : (arrChain hn S m hm base hb W).strong.get ⟨j, hj⟩ = permOfArr n S[j]! := by
      change (Vector.ofFn fun j : Fin S.size => permOfArr n S[j.val]!).get ⟨j, hj'⟩ = _
      simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
      rfl
    rw [e]
    exact (rep_permOfArr h).1
  base_val i := by
    have hi : (i : ℕ) < k := i.2
    change ((base.get i : Fin n) : ℕ) = (base.toArray.map Fin.val)[(i : ℕ)]!
    rw [getElem!_pos _ (i : ℕ) (by simpa using hi)]
    simp [Vector.get]
    rfl
  deriv _ _ := rfl

theorem arrChain_valid (hn : 1 ≤ n) {S : Array (Array ℕ)} {m : ℕ} (hm : m ≤ S.size)
    {base : Vector (Fin n) k} (hb : base.toList.Nodup) {W : Array (List ℤ)} {chunks : ℕ}
    (hc : 0 < chunks) (h : rawChainOK n (arrO S m) S (arrBase base) W chunks = true) :
    ValidSchreier (arrChain hn S m hm base hb W) :=
  (validSchreier_of_chainOK (arrChainArrays hn hm hb (chainCheckFacts h)) hc h).1

theorem card_arrChain (hn : 1 ≤ n) {S : Array (Array ℕ)} {m : ℕ} (hm : m ≤ S.size)
    {base : Vector (Fin n) k} (hb : base.toList.Nodup) {W : Array (List ℤ)} {chunks : ℕ}
    (hc : 0 < chunks) (h : rawChainOK n (arrO S m) S (arrBase base) W chunks = true) :
    Nat.card (arrChain hn S m hm base hb W).originalSubgroup =
      (rawOrbitSizes n S (arrBase base)).prod :=
  card_originalSubgroup_of_chainOK (arrChainArrays hn hm hb (chainCheckFacts h)) hc h

theorem arrChain_original_toList (hn : 1 ≤ n) (S : Array (Array ℕ)) (m : ℕ) (hm : m ≤ S.size)
    (base : Vector (Fin n) k) (hb : base.toList.Nodup) (W : Array (List ℤ)) :
    (arrChain hn S m hm base hb W).original.toList =
      (List.range m).map fun i => permOfArr n S[i]! := by
  change (Vector.ofFn fun i : Fin m => permOfArr n S[i.val]!).toList = _
  rw [Vector.toList_ofFn, List.ofFn_eq_map]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp

theorem arrChain_originalSubgroup (hn : 1 ≤ n) (S : Array (Array ℕ)) (m : ℕ) (hm : m ≤ S.size)
    (base : Vector (Fin n) k) (hb : base.toList.Nodup) (W : Array (List ℤ)) :
    (arrChain hn S m hm base hb W).originalSubgroup =
      Subgroup.closure {g | ∃ i < m, permOfArr n S[i]! = g} := by
  rw [RawSchreierDatum.originalSubgroup, arrChain_original_toList]
  congr 1
  ext g
  simp

end CFSG.Quasithin.KGC31

end
