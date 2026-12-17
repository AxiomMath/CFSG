module

public import CFSG.Quasithin.Background.F918V3T3D
public import CFSG.Quasithin.Background.F918V3Stmt
public import CFSG.Quasithin.Background.A3StructureListNative
public import CFSG.Quasithin.Background.A3Structure36AList

public section

namespace CFSG.Quasithin

open CFSG.Open

namespace F918V3T3

end F918V3T3

theorem d392_three_dvd_component
    
    {W : Type} [CommGroup W] [Finite W] {M K : Subgroup (MulAut W)}
    (hM : IsQuotientOfSQTKTC ↥M) (hK : IsComponentOf K M) (hnsz : ¬ IsSuzukiComponent K) :
    3 ∣ Nat.card ↥K := by
  obtain ⟨S, _, _, hSQT, hKgrp, φ, hφ⟩ := hM
  obtain ⟨hKM, -, hq⟩ := hK
  let K' : Subgroup ↥M := K.subgroupOf M
  let π : ↥(K'.comap φ) →* ↥K :=
    (Subgroup.subgroupOfEquivOfLe hKM).toMonoidHom.comp (φ.subgroupComap K')
  have hπ : Function.Surjective π :=
    (Subgroup.subgroupOfEquivOfLe hKM).surjective.comp
      (MonoidHom.subgroupComap_surjective φ K' hφ)
  let q : ↥(K'.comap φ) →* ↥K ⧸ Subgroup.center ↥K :=
    (QuotientGroup.mk' (Subgroup.center ↥K)).comp π
  have hqs : Function.Surjective q := (QuotientGroup.mk'_surjective _).comp hπ
  let e : ↥(K'.comap φ) ⧸ q.ker ≃* ↥K ⧸ Subgroup.center ↥K :=
    QuotientGroup.quotientKerEquivOfSurjective q hqs
  have hsimple : IsSimpleGroup (↥(K'.comap φ) ⧸ q.ker) :=
    (MulEquiv.isSimpleGroup_congr e).2 hq.2
  have hnonab : ∃ a b : ↥(K'.comap φ) ⧸ q.ker, a * b ≠ b * a := by
    obtain ⟨u, v, huv⟩ := HardMathSupport.Solomon.Coordinator.ChevQ.SeitzBridgeAux.exists_noncomm_quot hq
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    exact ⟨a, b, fun h => huv (by rw [← map_mul, ← map_mul, h])⟩
  have hlist : A23List (↥K ⧸ Subgroup.center ↥K) :=
    A36A.a23List_of_mulEquiv e.symm
      (a23SQTKListFact S ⟨hSQT, hKgrp⟩ (K'.comap φ) q.ker hsimple hnonab)
  have hfin : Finite ↥K := Finite.of_surjective π hπ
  have h3 : 3 ∣ Nat.card (↥K ⧸ Subgroup.center ↥K) := three_dvd_card_of_a23List hlist hnsz
  exact h3.trans ⟨Nat.card (Subgroup.center ↥K), Subgroup.card_eq_card_quotient_mul_card_subgroup _⟩

end CFSG.Quasithin
