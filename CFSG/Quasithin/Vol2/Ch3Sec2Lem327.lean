module

public import CFSG.Quasithin.H13.StatementsL6
public import CFSG.Quasithin.Vol2.Ch5ModulesNat
public import CFSG.LieType.Simplicity.Classical

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint

variable {G : Type} [Group G]

variable [Finite G]

theorem lieModel_autOn_fsuV_of_case3_2_6_iii {T L V₀ : Subgroup G} (hfsu : FSU G T L V₀)
    (hiii : Case3_2_6_iii T L V₀) : LieModel ↥(autOn L (conjClosure V₀ T)) .PSL 3 2 1 := by
  obtain ⟨-, hLie, -⟩ := hiii
  set V := conjClosure V₀ T with hVdef
  set L₀ := conjClosure L T with hL₀
  set VM := conjClosure V (Subgroup.normalizer (L₀ : Set G)) with hVM
  have hLL₀ : L ≤ L₀ := le_conjClosure L T
  have hTV : T ≤ Subgroup.normalizer (V : Set G) := le_normalizer_conjClosure V₀ T
  have hL₀V : L₀ ≤ Subgroup.normalizer (V : Set G) :=
    le_normalizer_conjClosure_aux hfsu.irrPlus.2.2.1 (le_normalizer_conjClosure L T)
  have hLV : L ≤ Subgroup.normalizer (V : Set G) := hLL₀.trans hL₀V
  have hLVM : L ≤ Subgroup.normalizer (VM : Set G) :=
    (hLL₀.trans Subgroup.le_normalizer).trans (le_normalizer_conjClosure _ _)
  obtain ⟨r, hrs, -⟩ := exists_autOn_restrict hLVM hLV (le_conjClosure V _)
  rcases hLie with ⟨ht, hmodel⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  swap
  · exact absurd h0 (by norm_num)
  swap
  · exact absurd h0 (by norm_num)
  swap
  · exact absurd h0 (by norm_num)
  obtain ⟨-, hsimp⟩ := CFSG.LieType.Simplicity.fam_PSL_simplicity _ 3 2 1 hmodel
  have hinj : Function.Injective r := by
    rcases hsimp.eq_bot_or_eq_top_of_normal r.ker with hk | hk
    · exact (MonoidHom.ker_eq_bot_iff r).mp hk
    · exfalso
      have hLC : L ≤ Subgroup.centralizer (V : Set G) := by
        intro l hl
        have hmem : A4.actionOn V L hLV ⟨l, hl⟩ ∈ autOn L V :=
          (A4.mem_autOn_iff hLV).mpr ⟨⟨l, hl⟩, rfl⟩
        obtain ⟨a, ha⟩ := hrs ⟨_, hmem⟩
        have ha1 : r a = 1 := (MonoidHom.mem_ker).mp (hk ▸ Subgroup.mem_top a)
        rw [ha1] at ha
        have h1 : A4.actionOn V L hLV ⟨l, hl⟩ = 1 := (congrArg Subtype.val ha).symm
        exact (A4.actionOn_eq_one_iff hLV ⟨l, hl⟩).mp h1
      have hL₀C : L₀ ≤ Subgroup.centralizer (V : Set G) := by
        refine conjClosure_le fun t ht l hl => ?_
        rw [Subgroup.mem_centralizer_iff]
        intro v hv
        have hv' : t⁻¹ * v * t⁻¹⁻¹ ∈ V :=
          (Subgroup.mem_normalizer_iff.mp (hTV (T.inv_mem ht)) v).mp hv
        have hc : t⁻¹ * v * t * l = l * (t⁻¹ * v * t) := by
          have := Subgroup.mem_centralizer_iff.mp (hLC hl) _ (by simpa using hv')
          exact this
        calc v * (t * l * t⁻¹) = t * (t⁻¹ * v * t * l) * t⁻¹ := by group
          _ = t * (l * (t⁻¹ * v * t)) * t⁻¹ := by rw [hc]
          _ = t * l * t⁻¹ * v := by group
      have hV₀ : V₀ ≤ V := le_conjClosure V₀ T
      have hcomm : ⁅V₀, L₀⁆ = ⊥ := by
        rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro v hv
        rw [Subgroup.mem_centralizer_iff]
        intro l hl
        exact (Subgroup.mem_centralizer_iff.mp (hL₀C hl) v (hV₀ hv)).symm
      exact hfsu.irrPlus.2.1 (hfsu.irrPlus.2.2.2.1.symm.trans hcomm)
  let e := MulEquiv.ofBijective r ⟨hinj, hrs⟩
  obtain ⟨hadm, K, hK, hKf, hcard, ⟨e'⟩⟩ := hmodel
  exact Or.inl ⟨ht, hadm, K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩

end CFSG.Quasithin.H13
