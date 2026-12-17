module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtNoE9Z4MinDefs
public import CFSG.Quasithin.EmptyFaithful.S14612GA0

public section

namespace CFSG.Quasithin.NoE9Z4MinGrp

open scoped commutatorElement

variable {G : Type*} [Group G]

section ClassMap

variable {Q U Z Hs : Subgroup G} {z : G} {P : PairCtx Q U Z Hs z}
  {K : Type*} [CommGroup K] {β : ↥Hs →* MulAut K} {cls : G → K}

private def clsPre (D : ClsData P β cls) (W : Subgroup K) : Subgroup G where
  carrier := {u | u ∈ U ∧ cls u ∈ W}
  one_mem' := ⟨U.one_mem, by rw [ClsData.cls_one D]; exact W.one_mem⟩
  mul_mem' := fun hu hu' => ⟨U.mul_mem hu.1 hu'.1, by
    rw [D.mul _ hu.1 _ hu'.1]; exact W.mul_mem hu.2 hu'.2⟩
  inv_mem' := fun hu => ⟨U.inv_mem hu.1, by rw [ClsData.cls_inv D hu.1]; exact W.inv_mem hu.2⟩

private theorem mem_clsPre_aux (D : ClsData P β cls) {W : Subgroup K} {u : G} :
    u ∈ clsPre D W ↔ u ∈ U ∧ cls u ∈ W := Iff.rfl

private theorem exists_eq_mul_aux (D : ClsData P β cls) {u v : G} (hu : u ∈ U) (hv : v ∈ U)
    (h : cls u = cls v) : ∃ c ∈ Z, u = v * c := by
  have hvu : v⁻¹ * u ∈ U := U.mul_mem (U.inv_mem hv) hu
  refine ⟨v⁻¹ * u, (D.eq_one _ hvu).mp ?_, (mul_inv_cancel_left v u).symm⟩
  rw [D.mul _ (U.inv_mem hv) _ hu, ClsData.cls_inv D hv, h, inv_mul_cancel]

private theorem clsPre_decomp_aux (D : ClsData P β cls) {W₁ W₂ : Subgroup K}
    (h : W₁ ⊔ W₂ = ⊤) :
    ∀ u ∈ U, ∃ u₁ ∈ clsPre D W₁, ∃ u₂ ∈ clsPre D W₂, u = u₁ * u₂ := by
  intro u hu
  have hk : cls u ∈ W₁ ⊔ W₂ := by rw [h]; exact Subgroup.mem_top _
  obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ := Subgroup.mem_sup.mp hk
  obtain ⟨u₁, hu₁, rfl⟩ := D.surj k₁
  obtain ⟨u₂, hu₂, rfl⟩ := D.surj k₂
  obtain ⟨c, hc, hc'⟩ := exists_eq_mul_aux D hu (U.mul_mem hu₁ hu₂)
    (by rw [D.mul _ hu₁ _ hu₂, hk])
  have hcU : c ∈ U := P.Z_le_U hc
  refine ⟨u₁, ⟨hu₁, hk₁⟩, u₂ * c, ⟨U.mul_mem hu₂ hcU, ?_⟩, by rw [hc', mul_assoc]⟩
  rw [D.mul _ hu₂ _ hcU, (D.eq_one c hcU).mpr hc, mul_one]
  exact hk₂

private theorem comm_mem_Z_aux (D : ClsData P β cls) {W : Subgroup K} {y : ↥Hs}
    (hy : ∀ c ∈ W, β y c = c) {u : G} (hu : u ∈ clsPre D W) : ⁅(y : G), u⁆ ∈ Z := by
  obtain ⟨huU, huW⟩ := (mem_clsPre_aux D).mp hu
  have h1 : (y : G) * u * (y : G)⁻¹ ∈ U := P.normU _ y.2 u huU
  rw [commutatorElement_def]
  refine (D.eq_one _ (U.mul_mem h1 (U.inv_mem huU))).mp ?_
  rw [D.mul _ h1 _ (U.inv_mem huU), D.conj y u huU, ClsData.cls_inv D huU, hy _ huW, mul_inv_cancel]

private theorem conj_mem_clsPre_aux (D : ClsData P β cls) {W : Subgroup K} {y : ↥Hs}
    (hy : ∀ c ∈ W, β y c ∈ W) {u : G} (hu : u ∈ clsPre D W) :
    (y : G) * u * (y : G)⁻¹ ∈ clsPre D W := by
  obtain ⟨huU, huW⟩ := (mem_clsPre_aux D).mp hu
  exact ⟨P.normU _ y.2 u huU, by rw [D.conj y u huU]; exact hy _ huW⟩

private theorem kill_mem_Z_aux (D : ClsData P β cls) {W : Subgroup K} {x : ↥Hs}
    (hinv : ∀ c ∈ W, β x c ∈ W) (hord : ∀ c : K, β x (β x (β x c)) = c)
    (hfree : ∀ c ∈ W, β x c = c → c = 1) {u : G} (hu : u ∈ clsPre D W) :
    u * ((x : G) * u * (x : G)⁻¹) * ((x : G) * (x : G) * u * (x : G)⁻¹ * (x : G)⁻¹) ∈ Z := by
  obtain ⟨huU, huW⟩ := (mem_clsPre_aux D).mp hu
  have h1 : (x : G) * u * (x : G)⁻¹ ∈ U := P.normU _ x.2 u huU
  have e2 : (x : G) * (x : G) * u * (x : G)⁻¹ * (x : G)⁻¹ =
      ((x * x : ↥Hs) : G) * u * ((x * x : ↥Hs) : G)⁻¹ := by
    rw [Subgroup.coe_mul]; group
  have h2 : (x : G) * (x : G) * u * (x : G)⁻¹ * (x : G)⁻¹ ∈ U := by
    rw [e2]; exact P.normU _ (x * x).2 u huU
  have hc1 : cls ((x : G) * u * (x : G)⁻¹) = β x (cls u) := D.conj x u huU
  have hc2 : cls ((x : G) * (x : G) * u * (x : G)⁻¹ * (x : G)⁻¹) = β x (β x (cls u)) := by
    rw [e2, D.conj (x * x) u huU, map_mul]; rfl
  have hprod : cls (u * ((x : G) * u * (x : G)⁻¹) *
      ((x : G) * (x : G) * u * (x : G)⁻¹ * (x : G)⁻¹)) =
      cls u * β x (cls u) * β x (β x (cls u)) := by
    rw [D.mul _ (U.mul_mem huU h1) _ h2, D.mul _ huU _ h1, hc1, hc2]
  have hmW : cls u * β x (cls u) * β x (β x (cls u)) ∈ W :=
    W.mul_mem (W.mul_mem huW (hinv _ huW)) (hinv _ (hinv _ huW))
  have hfix : β x (cls u * β x (cls u) * β x (β x (cls u))) =
      cls u * β x (cls u) * β x (β x (cls u)) := by
    rw [map_mul, map_mul, hord (cls u)]
    ac_rfl
  refine (D.eq_one _ (U.mul_mem (U.mul_mem huU h1) h2)).mp ?_
  rw [hprod]
  exact hfree _ hmW hfix

private theorem Z_le_clsPre_aux (D : ClsData P β cls) (W : Subgroup K) : Z ≤ clsPre D W :=
  fun c hc => ⟨P.Z_le_U hc, by rw [(D.eq_one c (P.Z_le_U hc)).mpr hc]; exact W.one_mem⟩

private theorem clsPre_le_aux (D : ClsData P β cls) (W : Subgroup K) : clsPre D W ≤ U :=
  fun _ hu => ((mem_clsPre_aux D).mp hu).1

private theorem gen_clsPre_aux [Finite K] (D : ClsData P β cls) (hK : ∀ v : K, v ^ 2 = 1)
    {W : Subgroup K} (hW : Nat.card W = 4) :
    ∃ w₁ ∈ clsPre D W, ∃ w₂ ∈ clsPre D W, ∀ u ∈ clsPre D W,
      ∃ c ∈ Z, u = c ∨ u = w₁ * c ∨ u = w₂ * c ∨ u = w₁ * w₂ * c := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ := NoE9Z4GenGrp.exists_gens_of_card_four_aux hK hW
  obtain ⟨w₁, hw₁, rfl⟩ := D.surj k₁
  obtain ⟨w₂, hw₂, rfl⟩ := D.surj k₂
  refine ⟨w₁, ⟨hw₁, hk₁⟩, w₂, ⟨hw₂, hk₂⟩, fun u hu => ?_⟩
  obtain ⟨huU, huW⟩ := (mem_clsPre_aux D).mp hu
  rcases hk _ huW with h | h | h | h
  · exact ⟨u, (D.eq_one u huU).mp h, Or.inl rfl⟩
  · obtain ⟨c, hc, e⟩ := exists_eq_mul_aux D huU hw₁ h
    exact ⟨c, hc, Or.inr (Or.inl e)⟩
  · obtain ⟨c, hc, e⟩ := exists_eq_mul_aux D huU hw₂ h
    exact ⟨c, hc, Or.inr (Or.inr (Or.inl e))⟩
  · obtain ⟨c, hc, e⟩ := exists_eq_mul_aux D huU (U.mul_mem hw₁ hw₂)
      (by rw [h, D.mul _ hw₁ _ hw₂])
    exact ⟨c, hc, Or.inr (Or.inr (Or.inr e))⟩

end ClassMap

theorem exists_wtCtx {Q U Z Hs : Subgroup G} {z : G} (P : PairCtx Q U Z Hs z)
    {K : Type} [CommGroup K] [Finite K] {β : ↥Hs →* MulAut K} {cls : G → K}
    (D : ClsData P β cls) {Tb Pb : Subgroup (MulAut K)}
    (hES : CFSG.Quasithin.E9Z4Str β.range Tb Pb) :
    ∃ (a b : G) (Ua Ub : Subgroup G), WtCtx P a b Ua Ub := by
  obtain ⟨P₁, P₂, hP₁Pb, hP₂Pb, hc₁, hc₂, -, hdisj, hcsup, hf₁, hf₂, σ, -, hσP⟩ := hES.planes
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨α₁, hα₁, -, hz₁, ho₁⟩ := exists_generator_of_prime_card hc₁
  obtain ⟨α₂, hα₂, -, hz₂, ho₂⟩ := exists_generator_of_prime_card hc₂
  have hPbX : Pb ≤ β.range := by rw [hES.eq]; exact le_sup_left
  obtain ⟨x₁, rfl⟩ := MonoidHom.mem_range.mp (hPbX (hP₁Pb hα₁))
  obtain ⟨x₂, rfl⟩ := MonoidHom.mem_range.mp (hPbX (hP₂Pb hα₂))
  have hrkBA : rk (commV P₂) = rk (commV P₁) := by rw [← hσP, rk_commV_conjBy]
  have hinf : commV P₁ ⊓ commV P₂ = ⊥ := disjoint_iff.mp hdisj
  have hsum := rk_sup_add_rk_inf (commV P₁) (commV P₂)
  rw [hcsup, hinf, rk_top, rk_bot, hES.rk_four] at hsum
  have hcard₁ : Nat.card (commV P₁) = 4 := by
    rw [card_eq_two_pow hES.sq, show rk (commV P₁) = 2 by omega]
    norm_num
  have hcard₂ : Nat.card (commV P₂) = 4 := by
    rw [card_eq_two_pow hES.sq, show rk (commV P₂) = 2 by omega]
    norm_num
  obtain ⟨hord₁, hfree₁, hinv₁⟩ := NoE9Z4GenGrp.plane_aux hES.sq hz₁ ho₁ hc₁
  obtain ⟨hord₂, hfree₂, hinv₂⟩ := NoE9Z4GenGrp.plane_aux hES.sq hz₂ ho₂ hc₂
  have hinvx₁ : ∀ c ∈ commV P₁, β x₁⁻¹ c ∈ commV P₁ := fun c hc =>
    hinv₁ _ (by rw [map_inv]; exact P₁.inv_mem hα₁) c hc
  have hinvx₂ : ∀ c ∈ commV P₂, β x₂⁻¹ c ∈ commV P₂ := fun c hc =>
    hinv₂ _ (by rw [map_inv]; exact P₂.inv_mem hα₂) c hc
  refine ⟨(x₁ : G), (x₂ : G), clsPre D (commV P₁), clsPre D (commV P₂), ?_⟩
  exact
    { a_mem := x₁.2
      b_mem := x₂.2
      Ua_le := clsPre_le_aux D _
      Ub_le := clsPre_le_aux D _
      Z_le_Ua := Z_le_clsPre_aux D _
      Z_le_Ub := Z_le_clsPre_aux D _
      decomp := clsPre_decomp_aux D hcsup
      b_triv := fun u hu => comm_mem_Z_aux D (fun c hc => hf₁ hc _ hα₂) hu
      a_triv := fun u hu => comm_mem_Z_aux D (fun c hc => hf₂ hc _ hα₁) hu
      a_kill := fun u hu => kill_mem_Z_aux D (fun c hc => hinv₁ _ hα₁ c hc) hord₁ hfree₁ hu
      b_kill := fun u hu => kill_mem_Z_aux D (fun c hc => hinv₂ _ hα₂ c hc) hord₂ hfree₂ hu
      a_inv := fun u hu => by simpa using conj_mem_clsPre_aux D hinvx₁ hu
      b_inv := fun u hu => by simpa using conj_mem_clsPre_aux D hinvx₂ hu
      a_gen := gen_clsPre_aux D hES.sq hcard₁
      b_gen := gen_clsPre_aux D hES.sq hcard₂ }

end CFSG.Quasithin.NoE9Z4MinGrp
