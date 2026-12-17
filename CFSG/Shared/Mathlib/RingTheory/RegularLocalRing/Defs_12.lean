module

public import CFSG.ClassicalGroups.Orthogonal.OmegaSiegelFrame
import CFSG.ClassicalGroups.Orthogonal.OmegaSiegelRoot
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_f_p {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![f, p] :=
  linearIndependent_pair_of_polar (z₁ := e) (z₂ := p')
    (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)
    (by rw [polar_comm QN p e, hF.ep]) (by rw [hF.pp']; exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_f_w0p {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![f, w 0 + p] :=
  linearIndependent_pair_of_polar (z₁ := e) (z₂ := p')
    (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)
    (by
      rw [polar_add_left, polar_comm QN (w 0) e, hF.w_e 0 hF.pos, polar_comm QN p e, hF.ep,
        add_zero])
    (by
      rw [polar_add_left, polar_comm QN (w 0) p', hF.w_p' 0 hF.pos, hF.pp', zero_add]
      exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_w0_f {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![w 0, f] :=
  linearIndependent_pair_of_polar (z₁ := w j₁) (z₂ := e) (by rw [hF.hyp]; exact one_ne_zero)
    (hF.w_f j₁ hF.j₁_lt) (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_w0_p {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![w 0, p] :=
  linearIndependent_pair_of_polar (z₁ := w j₁) (z₂ := p') (by rw [hF.hyp]; exact one_ne_zero)
    (hF.w_p j₁ hF.j₁_lt) (by rw [hF.pp']; exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_f_p' {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![f, p'] :=
  linearIndependent_pair_of_polar (z₁ := e) (z₂ := p)
    (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)
    (by rw [polar_comm QN p' e, hF.ep']) (by rw [polar_comm QN p' p, hF.pp']; exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_f_w0p' {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![f, w 0 + p'] :=
  linearIndependent_pair_of_polar (z₁ := e) (z₂ := p)
    (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)
    (by
      rw [polar_add_left, polar_comm QN (w 0) e, hF.w_e 0 hF.pos, polar_comm QN p' e, hF.ep',
        add_zero])
    (by
      rw [polar_add_left, polar_comm QN (w 0) p, hF.w_p 0 hF.pos, polar_comm QN p' p, hF.pp',
        zero_add]
      exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_f_w0 {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![f, w 0] :=
  linearIndependent_pair_of_polar (z₁ := e) (z₂ := w j₁)
    (by rw [polar_comm QN f e, hF.ef]; exact one_ne_zero)
    (by rw [polar_comm QN (w 0) e, hF.w_e 0 hF.pos]) (by rw [hF.hyp]; exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel

namespace CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
open QuadraticMap
open Module
variable {K' : Type*} [Field K'] [CharP K' 2] [Finite K'] {N : Type*} [AddCommGroup N] [Module K' N] [FiniteDimensional K' N] {QN : QuadraticForm K' N}

omit [CharP K' 2] [Finite K'] [FiniteDimensional K' N] in
public theorem li_w0_fp {e f p p' : N} {w : ℕ → N} {k j₁ : ℕ}
    (hF : IsListFrame QN e f p p' w k j₁) : LinearIndependent K' ![w 0, f + p] :=
  linearIndependent_pair_of_polar (z₁ := w j₁) (z₂ := e) (by rw [hF.hyp]; exact one_ne_zero)
    (by rw [polar_add_left, hF.w_f j₁ hF.j₁_lt, hF.w_p j₁ hF.j₁_lt, add_zero])
    (by
      rw [polar_add_left, polar_comm QN f e, hF.ef, polar_comm QN p e, hF.ep, add_zero]
      exact one_ne_zero)

end CFSG.ClassicalGroups.Orthogonal.OmegaSiegel
