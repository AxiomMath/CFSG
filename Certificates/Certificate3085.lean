
module


public import CFSG.Sporadic.Ly.WordFacts
public import CFSG.Sporadic.Ly.FiveFacts
import Certificates.Kernel.Ly3085.Facts3085
import Certificates.Kernel.Ly3085.SeedFacts
import Certificates.Kernel.Ly.Bridge
import Certificates.Kernel.Ly3085.RootKey
import Certificates.Kernel.SporSch.Ly.Cover2184
import Certificates.Kernel.SporSch.Ly.R3E2187
import Certificates.Kernel.SporSch.Ly.Syl2190
import Certificates.Kernel.Sporadic.LyBr.Rels
public import CFSG.Sporadic.Schreier.LyCheckR3E
public import CFSG.Sporadic.Schreier.LyCheckSeven
import Certificates.Kernel.Ly3085.Five.Cover
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

public section

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Omega CFSG.Sporadic.LySchreier.Native TauCeti

public section

namespace Certificates

open CertificateChecks

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Omega CFSG.Sporadic.LySchreier.Native TauCeti in
theorem certificate3085 :
    (∃ hseed : LySeed, LyFacts hseed ∧ LyWordFacts hseed ∧ LyFiveFacts hseed) ∧ coverCertificate () = true ∧
    bpRootChecks () = true ∧
    r3eCertificate () = true ∧ sevenCertificate () = true ∧ sylowCertificate () = true ∧
    (Finite TauCeti.SporadicName.Ly.Group ∧
      Nat.card TauCeti.SporadicName.Ly.Group ≤ 51765179004000000) ∧
    ∃ φ : Sporadic.Lyons.presentation.Group →* GL (Fin 111) (ZMod 5),
      ∀ g : GL (Fin 111) (ZMod 5), g.val = CFSG.Sporadic.Ly.mA ∨ g.val = CFSG.Sporadic.Ly.mB → g ∈ φ.range := by
  have : CFSG.Sporadic.Ly.LySeed := KernelLy.Omega.seedFacts
  exact ⟨⟨this, KernelLy.Omega.lyFacts this, KernelLy.Omega.wordFacts this,
      KernelLy.Omega.fiveFacts_of this⟩,
    KernelSporSch.LyCvF.facts, KernelLy.rootChecks,
    KernelSporSch.LyR3E.facts, KernelSporSch.LySvF.facts, KernelSporSch.LySyF.facts, KernelBounds.ly,
    KernelSpor.LyRels.le_range⟩

end Certificates

namespace Certificates

open CertificateChecks

instance certificate3085.lySeed : LySeed := Certificates.certificate3085.1.fst

end Certificates
