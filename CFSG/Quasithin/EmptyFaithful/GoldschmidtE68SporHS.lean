module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtE68SporAsm
public import CFSG.Quasithin.EmptyFaithful.GoldschmidtE68SporCen
public import CFSG.Quasithin.EmptyFaithful.S151S9THeCen
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHS
public import Certificates.Certificate4214
import all CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatHS
import Certificates.Kernel.LocalQT.Base.C4140

public section

namespace CFSG.Quasithin.E6.Spor

open CFSG.Open CFSG.QuasithinUnique CFSG.QuasithinUnique.Ch1.SporLat
  CFSG.QuasithinUnique.Ch1.SporLat.HS CFSG.QuasithinUnique.K1.SporadicPerm CFSG.Sporadic.SmallF2
  CFSG.Blueprint CFSG.Quasithin.S151S9T
open CFSG.Sporadic.HS.Native (hsData)

theorem hsCtx_centre :
    ∃ z₀ : J hsData, orderOf z₀ = 2 ∧ centerOf (hsCtx hsLat_of_cert).S = Subgroup.zpowers z₀ ∧
      (tab hsData.n z₀).toArray = hsSLP[164]! := by
  have hk : 0 < (hsCtx hsLat_of_cert).k := by
    have : (hsCtx hsLat_of_cert).k = 9 := rfl
    omega
  obtain ⟨z₀, hz2, hZ, hzT⟩ := centre_of_baseCertS_base (hsCtx hsLat_of_cert) hk hsB (base_lt CFSG.Sporadic.HS.hsFacts)
    (base_property CFSG.Sporadic.HS.hsFacts) (a hsData) (b hsData) hsProg KD.LQT.C4140.valid hsQp 164 202 206 204 208
    hsEnum.1 hsEnum.2.1 hsEnum.2.2 9 hs_cert' rfl
  refine ⟨z₀, hz2, hZ, ?_⟩
  rw [hzT, hs_ta, hs_tb]
  rfl

theorem cent2NoComp_hs_model :
    Cent2NoComp (J hsData) := by
  obtain ⟨z₀, hz2, hZ, hzT⟩ := hsCtx_centre
  have : FaithfulSMul (J hsData) (Fin hsData.n) :=
    faithfulSMul_of_base (base_lt CFSG.Sporadic.HS.hsFacts) (base_property CFSG.Sporadic.HS.hsFacts)
  obtain ⟨-, hw⟩ := Certificates.certificate4214
  obtain ⟨hnc, hR⟩ := hw z₀ hzT
  have hmax : ∀ j < (#[1, 15, 21, 3, 3] : Array ℕ).size, (hsCtx hsLat_of_cert).Y 1 ≤ (hsCtx hsLat_of_cert).Y j → j = 1 := by
    intro j hj hle
    have h1 := Subgroup.card_dvd_of_le hle
    rw [CFSG.Quasithin.E2P.SporB.lat_card (hsCtx hsLat_of_cert) (hs_Om_map hsLat_of_cert) 1 (by decide),
      CFSG.Quasithin.E2P.SporB.lat_card (hsCtx hsLat_of_cert) (hs_Om_map hsLat_of_cert) j hj] at h1
    have hk : (hsCtx hsLat_of_cert).k = 9 := rfl
    rw [hk] at h1
    have hj5 : j < 5 := hj
    revert h1
    interval_cases j <;> decide
  exact cent2NoComp_of_lat_route (hsCtx hsLat_of_cert) (hs_Om_map hsLat_of_cert) (hs_S_sylow hsLat_of_cert) hz2 hZ hnc (q := 1)
    (by decide) hmax (m := 15) (r := 5) (by norm_num) (by norm_num) (by norm_num) hR
    (by decide) (by norm_num) (by norm_num)

theorem cent2NoComp_hs :
    Cent2NoComp (NativeSporadic.Carrier .HS) :=
  @Cent2NoComp.of_mulEquiv (NativeSporadic.Carrier .HS) (J hsData) _ _
    (seedEquiv CFSG.Sporadic.HS.hsFacts.toBaseFacts) cent2NoComp_hs_model

end CFSG.Quasithin.E6.Spor
