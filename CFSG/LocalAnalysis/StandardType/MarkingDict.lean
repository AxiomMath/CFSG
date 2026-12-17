module

public import CFSG.Assembly.LargeEvenDefs
public import CFSG.Blueprint.Catalog
public import CFSG.Open.StatedAPI

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.Blueprint

@[expose] def markTag (lab : LargeEvenLabel) : StatedLieTag :=
  match lab.tag with
  | .A => .PSL
  | .twA => .PSU
  | .B | .C => .PSp
  | .D => if lab.rank = 3 then .PSL else .POmegaPlus
  | .twD => if lab.rank = 2 then .PSL else if lab.rank = 3 then .PSU else .POmegaMinus
  | .E6 => .E6
  | .E7 => .E7
  | .E8 => .E8
  | .F4 => .F4
  | .G2 => .G2
  | .twE6 => .twistedE6
  | .triD4 => .trialityD4
  | .twB2 => .twistedB2
  | .twF4 => .twistedF4
  | .B2der => .PSL
  | .G2der => .PSU
  | .twF4der => .Tits

@[expose] def markRank (lab : LargeEvenLabel) : ℕ :=
  match lab.tag with
  | .A | .twA => lab.rank + 1
  | .B | .C => lab.rank
  | .D => if lab.rank = 3 then 4 else lab.rank
  | .twD => if lab.rank = 2 then 2 else if lab.rank = 3 then 4 else lab.rank
  | .B2der => 2
  | .G2der => 3
  | _ => 0

@[expose] def markChar (lab : LargeEvenLabel) : ℕ :=
  match lab.tag with
  | .B2der | .G2der => 3
  | _ => 2

@[expose] def markDeg (lab : LargeEvenLabel) : ℕ :=
  match lab.tag with
  | .twD => if lab.rank = 2 then 2 * lab.n else lab.n
  | .B2der => 2
  | .G2der => 1
  | _ => lab.n

@[expose] def MarkedModel (lab : LargeEvenLabel) (R : Type) [Group R] : Prop :=
  LieModel R (markTag lab) (markRank lab) (markChar lab) (markDeg lab)

theorem MarkedModel.of_mulEquiv {lab : LargeEvenLabel} {R R' : Type} [Group R] [Group R']
    (e : R ≃* R') (h : MarkedModel lab R) : MarkedModel lab R' :=
  LieModel.of_mulEquiv e h

theorem MarkedModel.catalog {lab : LargeEvenLabel} {R : Type} [Group R]
    (h : MarkedModel lab R) : Catalog R :=
  lieModel_catalog R _ _ _ _ h

end CFSG.StandardType

end

namespace CFSG.LocalAnalysis.GLTheoremA.S265
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.StandardType (markChar markDeg)

public theorem quFour_n_one {lab : CFSG.Assembly.LargeEvenLabel} (hc : markChar lab = 2)
    (hd : markDeg lab = 1) : lab.n = 1 := by
  obtain ⟨t, r, n⟩ := lab
  cases t <;> simp only [markChar, markDeg] at hc hd ⊢ <;> (try split_ifs at hd) <;> omega

end CFSG.LocalAnalysis.GLTheoremA.S265

namespace CFSG.StandardType
open CFSG.Assembly

public theorem ggRk1SplitMember_n_le_markDeg {lab : LargeEvenLabel} (h0 : LargeEvenInLambda2 lab) :
    lab.n ≤ markDeg lab := by
  obtain ⟨tg, rk, m⟩ := lab
  cases tg <;> simp only [LargeEvenInLambda2, markDeg] at h0 ⊢ <;> (try split_ifs) <;> omega

end CFSG.StandardType

namespace CFSG.StandardType.SCFourCover
open CFSG
open CFSG.Assembly

public theorem eq_twA_of_dict {lab : LargeEvenLabel} {r f : ℕ} (ht : markTag lab = .PSU)
    (hc : markChar lab = 2) (hr : markRank lab = r + 1) (hf : markDeg lab = f) (h4 : r ≠ 3) :
    lab = ⟨.twA, r, f⟩ := by
  obtain ⟨t, l, m⟩ := lab
  cases t <;> dsimp only [markTag, markRank, markChar, markDeg] at ht hc hr hf
  case twA =>
    obtain rfl := Nat.add_right_cancel hr
    subst hf
    rfl
  case twD =>
    split_ifs at ht hr; exact absurd (by omega) h4
  case G2der => exact absurd hc (by decide)
  all_goals (try split_ifs at ht)
  all_goals exact absurd ht (by decide)

end CFSG.StandardType.SCFourCover

namespace CFSG.StandardType.SCFourCover
open CFSG
open CFSG.Assembly

public theorem eq_D4_of_dict {lab : LargeEvenLabel} {n : ℕ} (ht : markTag lab = .POmegaPlus)
    (hr : markRank lab = 4) (hf : markDeg lab = n) : lab = ⟨.D, 4, n⟩ := by
  obtain ⟨t, r, m⟩ := lab
  cases t <;> dsimp only [markTag, markRank, markDeg] at ht hr hf
  case D =>
    by_cases h3 : r = 3
    · rw [ite_eq_left h3] at ht
      exact absurd ht (by decide)
    · rw [ite_eq_right h3] at hr
      subst hr hf
      rfl
  all_goals (try split_ifs at ht)
  all_goals exact absurd ht (by decide)

end CFSG.StandardType.SCFourCover
