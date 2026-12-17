module

public import CFSG.LocalAnalysis.StandardType.GGKacK0V2
public import CFSG.LocalAnalysis.StandardType.GGKacK1
public import CFSG.LocalAnalysis.StandardType.GGMultTableCl
public import CFSG.LocalAnalysis.StandardType.GGTPNDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open

@[expose] def GGK1Comps (nf : ℕ) (D : GGKacDatum) (R : Type) [Group R] (φ : MulAut R) : Prop :=
  (∀ J : Subgroup R, CFSG.Assembly.IsComponentOf J (ggFixSub φ) →
      ∃ o ∈ D.orbits, o.qs = true ∧ nf ∣ o.lab.n ∧ LargeEvenInLambda2 o.lab ∧
        GGHasLabel o.lab (J ⧸ Subgroup.center J)) ∧
    (∀ o ∈ D.orbits, o.qs = true → ∃ J : Subgroup R,
      CFSG.Assembly.IsComponentOf J (ggFixSub φ) ∧ GGHasLabel o.lab (J ⧸ Subgroup.center J))

@[expose] def GGK1Dvd (p : ℕ) (R : Type) [Group R] (φ : MulAut R) : Prop :=
  ∀ J : Subgroup R, CFSG.Assembly.IsComponentOf J (ggFixSub φ) → p ∣ Nat.card J

@[expose] def GGK1Center (p : ℕ) (D : GGKacDatum) (R : Type) [Group R] (I : Set (MulAut R))
    (φ : MulAut R) : Prop :=
  2 ≤ D.rZ → ∃ E : Subgroup R, IsElemAbelian p E ∧ Nat.card E = p ^ D.rZ ∧
    E ≤ ggFixSub φ ∧ (∀ z ∈ E, ∀ g ∈ ggFixSub φ, g * z = z * g) ∧
    ∀ ψ ∈ I, ψ ^ p = 1 → Commute ψ φ → ∀ z ∈ E, ψ z = z

@[expose] def GGK1Core (Valid : LargeEvenLabel → ℕ → GGKacDatum → Prop) (p : ℕ)
    (lab : LargeEvenLabel) (R : Type) [Group R] (I : Set (MulAut R)) : Prop :=
  ∀ φ ∈ I, φ ^ p = 1 → ∃ D : GGKacDatum, Valid lab p D ∧ GGK1Comps lab.n D R φ ∧
    GGK1Dvd p R φ ∧ GGK1Center p D R I φ ∧ GGKacCompBij D R φ ∧
    GGKacSigmaClause p I D R (MonoidHom.id R) φ

@[expose] def GGK1Cont (Valid : LargeEvenLabel → ℕ → GGKacDatum → Prop) (p : ℕ)
    (lab : LargeEvenLabel) (R : Type) [Group R] (I : Set (MulAut R)) : Prop :=
  ∀ (L' : Type) [Group L'] [Finite L'] (ψ : L' →* R), Function.Surjective ψ →
    ψ.ker ≤ Subgroup.center L' → commutator L' = ⊤ →
    ∀ e : MulAut L', e ^ p = 1 → (∃ φ ∈ I, ∀ l : L', φ (ψ l) = ψ (e l)) →
      ∃ D : GGKacDatum, Valid lab p D ∧
        (∀ J : Subgroup L', CFSG.Assembly.IsComponentOf J (ggFixSub e) →
          ∃ o ∈ D.orbits, o.qs = true ∧ lab.n ∣ o.lab.n ∧ LargeEvenInLambda2 o.lab ∧
            GGHasLabel o.lab (J ⧸ Subgroup.center J)) ∧
        (∀ o ∈ D.orbits, o.qs = true → ∃ J : Subgroup L',
          CFSG.Assembly.IsComponentOf J (ggFixSub e) ∧
            GGHasLabel o.lab (J ⧸ Subgroup.center J)) ∧
        (∀ J : Subgroup L', CFSG.Assembly.IsComponentOf J (ggFixSub e) → p ∣ Nat.card J) ∧
        (2 ≤ D.rZ → ∃ E : Subgroup L', IsElemAbelian p E ∧ Nat.card E = p ^ D.rZ ∧
          E ≤ ggFixSub e ∧ (∀ z ∈ E, ∀ g ∈ ggFixSub e, g * z = z * g) ∧
          ∀ A : Subgroup (MulAut L'), e ∈ A → IsElemAbelian p A →
            (∀ a ∈ A, ∃ φ ∈ I, ∀ l : L', φ (ψ l) = ψ (a l)) → ∀ z ∈ E, ∀ a ∈ A, a z = z) ∧
        GGKacCompBij D L' e ∧ GGKacSigmaClause p I D L' ψ e

theorem ggK0MainBS_of_cont {Gen : LargeEvenLabel → ℕ → Prop}
    {Valid : LargeEvenLabel → ℕ → GGKacDatum → Prop}
    (h : ∀ p : ℕ, ∀ lab : LargeEvenLabel, LargeEvenInLambda2 lab → Gen lab p →
      LargeEvenLabelAll lab fun R _ I _ => GGK1Cont Valid p lab R I) : GGK0MainBS Gen Valid :=
  fun p lab hlab hgen => h p lab hlab hgen

end CFSG.StandardType

end

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ltrd4a_datum
    (hB : GGK0MainBS GGKacGenericCl GGMultValidCl)
    {L : Type} [Group L] [Finite L] {J : Subgroup L} {y : MulAut L}
    {E : Subgroup (MulAut L)} {labL : LargeEvenLabel}
    (hΛL : LargeEvenInLambda2 labL)
    (hgen : GGKacGenericCl labL 3) (hperfL : commutator L = ⊤)
    (hraw : LargeEvenRawDatum labL (fun R _ I _F =>
      IsSimpleGroup R ∧ (∃ a b : R, a * b ≠ b * a) ∧
        ∃ θ : L ⧸ Subgroup.center L ≃* R, GGInducedInn E θ I))
    (hyE : y ∈ E) (hy3 : y ^ 3 = 1)
    (hcomp : IsComponentOf J (ggAutFixedSubgroup y)) :
    ∃ D : GGKacDatum, GGMultValidCl labL 3 D ∧ ∃ o ∈ D.orbits,
      LargeEvenInLambda2 o.lab ∧ GGHasLabel o.lab (J ⧸ Subgroup.center J) := by
  have hmain := hB 3 labL hΛL hgen _ hraw
  obtain ⟨R, hRgrp, I, _F, hQR⟩ := largeEvenRawDatum_exists hmain
  obtain ⟨hsimple, hna, θ, hInd⟩ := hQR.1
  let ψ : L →* R := θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L))
  have hψ : Function.Surjective ψ := by
    intro r
    obtain ⟨q, hq⟩ := θ.surjective r
    obtain ⟨l, hl⟩ := QuotientGroup.mk'_surjective (Subgroup.center L) q
    refine ⟨l, ?_⟩
    show θ (QuotientGroup.mk' (Subgroup.center L) l) = r
    rw [hl]
    exact hq
  have hker_le : ψ.ker ≤ Subgroup.center L := by
    intro l hl
    rw [MonoidHom.mem_ker] at hl
    have hl' : θ (QuotientGroup.mk' (Subgroup.center L) l) = 1 := by simpa [ψ] using hl
    have hl'' : QuotientGroup.mk' (Subgroup.center L) l = 1 :=
      θ.injective (by simpa using hl')
    exact (QuotientGroup.eq_one_iff l).mp hl''
  have hfixsub : ggFixSub y = ggAutFixedSubgroup y := by ext l; rfl
  have hcomp' : IsComponentOf J (ggFixSub y) := by rw [hfixsub]; exact hcomp
  have hφ_apply : ∀ l : L, ggInducedAut θ y (ψ l) = ψ (y l) := by
    intro l
    change ggInducedAut θ y (θ (l : L ⧸ Subgroup.center L)) =
      θ ((y l : L) : L ⧸ Subgroup.center L)
    exact ggInducedAut_apply θ y l
  have hφ_mem : ggInducedAut θ y ∈ I := hInd y hyE
  obtain ⟨D, hDval, ha, -⟩ :=
    hQR.2 L ψ hψ hker_le hperfL y hy3 ⟨ggInducedAut θ y, hφ_mem, hφ_apply⟩
  obtain ⟨o, ho, hqs, hdvd, hΛo, hHasO⟩ := ha J hcomp'
  exact ⟨D, hDval, o, ho, hΛo, hHasO⟩

end CFSG.StandardType
