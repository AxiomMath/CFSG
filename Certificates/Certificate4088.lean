module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23CheckInputs
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Orb
import Certificates.Kernel.LocalQT.Insp.C4088a
import Certificates.Kernel.LocalQT.Insp.C4088b
import Certificates.Kernel.LocalQT.Insp.C4088g
import Certificates.Data.Kernel.LocalQT.Insp
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.LocalAnalysis.ComponentClassification.DisjointSolvableKernels
public import CFSG.LocalAnalysis.ComponentClassification.LayerMultiplication
public import CFSG.LocalAnalysis.ComponentClassification.MinimalBCenter
public import CFSG.LocalAnalysis.ComponentClassification.OrdinaryComponentJoins
public import CFSG.LocalAnalysis.ComponentClassification.TwoLayer
public import CFSG.LocalAnalysis.ComponentClassification.UniversalOrbitBlock
public import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.Certificates.Kernel.LocalQTSyl24Sound
import CFSG.Certificates.Kernel.LocalQTSylSound
public import CFSG.Foundations.Catalog
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Ch1.L239InspM23Data

set_option maxRecDepth 100000
set_option Elab.async false

public section

namespace CFSG.QuasithinUnique.Vol2Native.L239.M23Insp
open scoped Pointwise
open CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.QuasithinUnique.Setup.X1

end CFSG.QuasithinUnique.Vol2Native.L239.M23Insp

namespace Certificates

open CFSG CFSG.QuasithinUnique CFSG.QuasithinUnique.Vol2Native CFSG.QuasithinUnique.Vol2Native.L239 CFSG.QuasithinUnique.Vol2Native.L239.M23Insp in
open scoped Pointwise in
open CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.QuasithinUnique.Setup.X1 in
theorem certificate4088 : (data.B₀.card = 7)
    ∧ (Reach data.gens data.B₀ data.H data.hp data.hl)
    ∧ (ClosedUnder data.gens data.H)
    ∧ (data.H.Nodup)
    ∧ (∀ g ∈ data.ks, g • data.B₀ = data.B₀)
    ∧ (Reach data.ks data.r₁ data.R₁ data.p₁ data.l₁)
    ∧ (Reach data.ks data.r₂ data.R₂ data.p₂ data.l₂)
    ∧ (data.R₁.Nodup)
    ∧ (data.R₂.Nodup)
    ∧ (AllMem data.R₁ (fun B => B ∈ data.H))
    ∧ (AllMem data.R₂ (fun B => B ∈ data.H))
    ∧ (data.B₀ ∉ data.R₁)
    ∧ (data.B₀ ∉ data.R₂)
    ∧ (AllMem data.H (fun B => B ≠ data.B₀ → B ∈ data.R₁ ∨ B ∈ data.R₂))
    ∧ (AllMem data.H
          (fun B => B ≠ data.B₀ → (B ∈ data.R₁ ↔ (B ∩ data.B₀).card = data.c₁)))
    ∧ (AllMem data.H
          (fun B => B ≠ data.B₀ → (B ∈ data.R₂ ↔ (B ∩ data.B₀).card = data.c₂)))
    ∧ (∀ k ∈ List.range data.H.length, k ∣ data.H.length →
          k < 1 + data.R₁.length ∧ k < 1 + data.R₂.length)
    ∧ (Reach data.ks data.t₀ data.T data.tp data.tl)
    ∧ ((data.T.map CFSG.QuasithinUnique.Vol2Native.L239.M23Insp.enc).Nodup)
    ∧ (∀ i, data.t₀ i ∈ data.B₀)
    ∧ (data.Es.length = 16)
    ∧ (data.Es.Nodup)
    ∧ (∀ e ∈ data.Es, ∀ x ∈ data.B₀, e • x = x)
    ∧ (∀ e ∈ data.Es, e * e = 1)
    ∧ (∀ e ∈ data.Es, ∀ f ∈ data.Es, e * f = f * e)
    ∧ (∃ k ∈ data.ks, ∃ e ∈ data.Es, k * e ≠ e * k)
    ∧ (data.T.length * 2 = Nat.factorial 7)
    ∧ (data.H.length * (16 * data.T.length) = 2 ^ data.e * data.u)
    ∧ (16 * data.T.length = 2 ^ data.e * data.u')
    ∧ (¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₁.length)
    ∧ (¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₂.length)
    ∧ (data.H.length = 253)
    ∧ (data.T.length = 2520) :=
  ⟨M23Insp.chk_card,
    M23Insp.chk_H_reach,
    KD.LQT.C4088.H_closed,
    KD.LQT.C4088.H_nodup,
    M23Insp.chk_ks_fix,
    M23Insp.chk_R₁_reach,
    M23Insp.chk_R₂_reach,
    M23Insp.chk_R₁_nodup,
    M23Insp.chk_R₂_nodup,
    M23Insp.chk_R₁_sub,
    M23Insp.chk_R₂_sub,
    M23Insp.chk_B₀_not₁,
    M23Insp.chk_B₀_not₂,
    KD.LQT.C4088.cover,
    KD.LQT.C4088.lev₁,
    KD.LQT.C4088.lev₂,
    M23Insp.chk_harith,
    KD.LQT.C4088.T_reach,
    KD.LQT.C4088.T_nodup,
    M23Insp.chk_t₀_mem,
    M23Insp.chk_Es_len,
    M23Insp.chk_Es_nodup,
    M23Insp.chk_Es_fix,
    M23Insp.chk_Es_sq,
    KD.LQT.C4088.Es_comm,
    M23Insp.chk_noncentral,
    M23Insp.chk_T_len,
    M23Insp.chk_num_M,
    M23Insp.chk_num_K,
    M23Insp.chk_div₁,
    M23Insp.chk_div₂,
    M23Insp.chk_H_len,
    M23Insp.chk_T_len'⟩

end Certificates
