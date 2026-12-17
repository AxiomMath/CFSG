module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22CheckInputs
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Orb
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Ch1.L239InspM22Data

set_option maxRecDepth 100000
set_option Elab.async false

public section

namespace CFSG.QuasithinUnique.Vol2Native.L239.M22Insp
open scoped Pointwise
open CFSG.Blueprint CFSG.Sporadic.Mathieu CFSG.QuasithinUnique.Setup.X1

end CFSG.QuasithinUnique.Vol2Native.L239.M22Insp

namespace Certificates

open CFSG CFSG.QuasithinUnique CFSG.QuasithinUnique.Vol2Native CFSG.QuasithinUnique.Vol2Native.L239 CFSG.QuasithinUnique.Vol2Native.L239.M22Insp in
open scoped Pointwise in
open CFSG.Blueprint CFSG.Sporadic.Mathieu CFSG.QuasithinUnique.Setup.X1 in
theorem certificate4087 : (data.B₀.card = 6)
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
    ∧ ((data.T.map enc).Nodup)
    ∧ (∀ i, data.t₀ i ∈ data.B₀)
    ∧ (data.Es.length = 16)
    ∧ (data.Es.Nodup)
    ∧ (∀ e ∈ data.Es, ∀ x ∈ data.B₀, e • x = x)
    ∧ (∀ e ∈ data.Es, e * e = 1)
    ∧ (∀ e ∈ data.Es, ∀ f ∈ data.Es, e * f = f * e)
    ∧ (∃ k ∈ data.ks, ∃ e ∈ data.Es, k * e ≠ e * k)
    ∧ (data.T.length * 2 = Nat.factorial 6)
    ∧ (data.H.length * (16 * data.T.length) = 2 ^ data.e * data.u)
    ∧ (16 * data.T.length = 2 ^ data.e * data.u')
    ∧ (¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₁.length)
    ∧ (¬ 2 ^ data.e ∣ (2 ^ data.e * data.u') / data.R₂.length)
    ∧ (AllMem data.H (fun B => delta • B ∈ data.H))
    ∧ (data.H.length = 77)
    ∧ (data.T.length = 360) :=
  ⟨M22Insp.chk_card,
    M22Insp.chk_H_reach,
    M22Insp.chk_H_closed,
    M22Insp.chk_H_nodup,
    M22Insp.chk_ks_fix,
    M22Insp.chk_R₁_reach,
    M22Insp.chk_R₂_reach,
    M22Insp.chk_R₁_nodup,
    M22Insp.chk_R₂_nodup,
    M22Insp.chk_R₁_sub,
    M22Insp.chk_R₂_sub,
    M22Insp.chk_B₀_not₁,
    M22Insp.chk_B₀_not₂,
    M22Insp.chk_cover,
    M22Insp.chk_lev₁,
    M22Insp.chk_lev₂,
    M22Insp.chk_harith,
    M22Insp.chk_T_reach,
    M22Insp.chk_T_nodup_map,
    M22Insp.chk_t₀_mem,
    M22Insp.chk_Es_len,
    M22Insp.chk_Es_nodup,
    M22Insp.chk_Es_fix,
    M22Insp.chk_Es_sq,
    M22Insp.chk_Es_comm,
    M22Insp.chk_noncentral,
    M22Insp.chk_T_len,
    M22Insp.chk_num_M,
    M22Insp.chk_num_K,
    M22Insp.chk_div₁,
    M22Insp.chk_div₂,
    M22Insp.chk_delta,
    M22Insp.chk_H_len,
    M22Insp.chk_T_len'⟩

end Certificates
