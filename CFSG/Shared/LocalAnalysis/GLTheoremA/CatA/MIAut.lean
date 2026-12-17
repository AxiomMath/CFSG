module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.F151Defs
import CFSG.LocalAnalysis.GLTheoremA.CatA.MIAut

namespace CFSG.LocalAnalysis.GLTheoremA.F151
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.LocalAnalysis.GLTheoremA

public theorem markTransport_holds : MarkTransport := by
  intro G G' _ _ _ _ p J J' b b' e hcomm hb hpres hdiag
  obtain ⟨hzp, -, lab, hlab, hraw⟩ := hdiag
  have hb' : b' ∈ Subgroup.normalizer (J' : Set G') := hzp (Subgroup.mem_zpowers b')
  have key : MulAut.congr e (MI.indAut p J b hb) = MI.indAut p J' b' hb' := by
    refine MulEquiv.ext fun s => ?_
    obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (e.symm s)
    have hs : s = e (QuotientGroup.mk q) := by rw [hq, MulEquiv.apply_symm_apply]
    obtain ⟨q', hq'⟩ := MI.indRel_total (p := p) (L := J) hb q
    have h1 := MI.indAut_apply_mk hb hq'
    have h2 : indRelS p J b (QuotientGroup.mk q) (QuotientGroup.mk q') :=
      ⟨q, q', hq', rfl, rfl⟩
    obtain ⟨r, r', hrr', hr, hr'⟩ := hpres _ _ h2
    have h4 := MI.indAut_apply_mk hb' hrr'
    rw [hs]
    calc
      (MulAut.congr e (MI.indAut p J b hb)) (e (QuotientGroup.mk q))
          = e ((MI.indAut p J b hb) (QuotientGroup.mk q)) := by
            simp [MulAut.congr_apply, MulEquiv.trans_apply]
      _ = e (QuotientGroup.mk q') := by rw [h1]
      _ = QuotientGroup.mk r' := hr'.symm
      _ = (MI.indAut p J' b' hb') (QuotientGroup.mk r) := h4.symm
      _ = (MI.indAut p J' b' hb') (e (QuotientGroup.mk q)) := by rw [hr.symm]
  refine ⟨Subgroup.zpowers_le.2 hb, hcomm, lab, hlab, ?_⟩
  refine CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_ hraw
  rintro R _ I F ⟨hs, hna, θ, hθ⟩
  refine ⟨hs, hna, e.trans θ, ?_⟩
  intro c hc
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  have hb'k : b' ^ k ∈ Subgroup.zpowers b' := Subgroup.zpow_mem _ (Subgroup.mem_zpowers b') k
  obtain ⟨φ, hφI, hφ⟩ := hθ (b' ^ k) hb'k
  refine ⟨φ, hφI, ?_⟩
  have hbk : b ^ k ∈ Subgroup.normalizer (J : Set G) := Subgroup.zpow_mem _ hb k
  have hb'k' : b' ^ k ∈ Subgroup.normalizer (J' : Set G') := Subgroup.zpow_mem _ hb' k
  have hkeyk : MulAut.congr e (MI.indAut p J (b ^ k) hbk) =
      MI.indAut p J' (b' ^ k) hb'k' := by
    calc
      MulAut.congr e (MI.indAut p J (b ^ k) hbk)
          = MulAut.congr e ((MI.indAut p J b hb) ^ k) := by rw [T171Sh.KExit.indAut_zpow hb k hbk]
      _ = (MulAut.congr e (MI.indAut p J b hb)) ^ k :=
          map_zpow (MulAut.congr e).toMonoidHom _ k
      _ = (MI.indAut p J' b' hb') ^ k := by rw [key]
      _ = MI.indAut p J' (b' ^ k) hb'k' := (T171Sh.KExit.indAut_zpow hb' k hb'k').symm
  have hφ' := (MI.induces_indRel_iff hb'k' θ).1 hφ
  refine (MI.induces_indRel_iff hbk (e.trans θ)).2 ?_
  rw [hφ']
  calc
    MulAut.congr θ (MI.indAut p J' (b' ^ k) hb'k')
        = MulAut.congr θ (MulAut.congr e (MI.indAut p J (b ^ k) hbk)) := by rw [hkeyk]
    _ = MulAut.congr (e.trans θ) (MI.indAut p J (b ^ k) hbk) := by
        ext r
        simp [MulAut.congr_apply, MulEquiv.trans_apply]

end CFSG.LocalAnalysis.GLTheoremA.F151
