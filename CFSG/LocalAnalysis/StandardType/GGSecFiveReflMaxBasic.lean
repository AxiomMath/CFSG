module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveReflMaxDefs
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem ggRM_ainf_le_induced {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} : (ggAInf p B Bs x L D J : Set (MulAut ↥Bs)) ⊆ ggInduced ⊤ Bs := by
  intro φ hφ
  exact bar_ggAInf_le_induced p B Bs x L D J hφ

theorem ggAutomizer_le_ggAInf_of_nbr {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G}
    {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G} (hK : GGNbr p B x D J y K) :
    ggAutomizer K Bs ≤ ggAInf p B Bs x L D J := by
  rw [ggAInf]
  refine le_sup_of_le_right ?_
  exact (le_iSup (fun _ : GGNbr p B x D J y K => ggAutomizer K Bs) hK).trans
    ((le_iSup (fun K' : Subgroup G =>
        ⨆ (_ : GGNbr p B x D J y K'), ggAutomizer K' Bs) K).trans
      (le_iSup (fun y' => ⨆ K' : Subgroup G,
        ⨆ (_ : GGNbr p B x D J y' K'), ggAutomizer K' Bs) y))

theorem GGNbrSet.automizerJoin_le_ggAInf {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {𝒦 : Finset (Subgroup G)}
    (h𝒦 : GGNbrSet p B x D J 𝒦) : ggAutomizerJoin L Bs 𝒦 ≤ ggAInf p B Bs x L D J := by
  rw [ggAutomizerJoin]
  refine sup_le le_sup_left (iSup_le fun K => iSup_le fun hK => ?_)
  obtain ⟨y, hy⟩ := h𝒦.2 K hK
  exact ggAutomizer_le_ggAInf_of_nbr hy

theorem ggRM_AL_fixes_x
    {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {𝒦 : Finset (Subgroup G)} (hcfg : GGSecFiveRouteCfg' p B Bs x L D J 𝒦) (hxBs : x ∈ Bs) :
    ∀ a ∈ ggAutomizer L Bs, a ⟨x, hxBs⟩ = ⟨x, hxBs⟩ := by
  intro a ha
  obtain ⟨-, -, -, hLx, -⟩ := (hcfg.1.1).tableB_facts
  exact ggResII_automizer_fix hxBs hLx a ha

theorem ggRM_zero_fixes_x
    (hFix : GGSecFiveFixInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    {𝒦 : Finset (Subgroup G)} (hcfg : GGSecFiveRouteCfg' p B Bs x L D J 𝒦) (hsplit : GGSplitLie p L)
    (hxBs : x ∈ Bs) (hC : ¬ ∀ b : ↥Bs, (∀ φ ∈ ggAInf p B Bs x L D J, φ b = b) → b = 1) :
    ∀ φ ∈ ggAInf p B Bs x L D J, φ ⟨x, hxBs⟩ = ⟨x, hxBs⟩ := by
  have hconf : GGConfig p B Bs x L D J := hcfg.1.1
  obtain ⟨hp, hBs_ea, -, -, -⟩ := hconf.tableB_facts
  have : Fact p.Prime := ⟨hp⟩
  have hle : ggAutomizer L Bs ≤ ggAInf p B Bs x L D J := le_sup_left
  push Not at hC
  obtain ⟨b, hb, hb1⟩ := hC
  have hbmem : (b : G) ∈ Subgroup.zpowers x :=
    hFix G p B Bs x L D J 𝒦 hcfg hsplit b fun φ hφ => hb φ (hle hφ)
  have hbG1 : (b : G) ≠ 1 := fun h => hb1 (Subtype.ext h)
  have hx1 : x ≠ 1 := by
    intro hx
    apply hbG1
    have hbot : Subgroup.zpowers x = ⊥ := by rw [hx, Subgroup.zpowers_one_eq_bot]
    rw [hbot] at hbmem
    simpa using hbmem
  have hxpow : x ^ p = 1 := hBs_ea.2 x hxBs
  have hox : orderOf x = p := orderOf_eq_prime hxpow hx1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_ne_one' hp hox hbmem hbG1)
  intro φ hφ
  have hφb : φ b = b := hb φ hφ
  have hbn : b ^ n = (⟨x, hxBs⟩ : ↥Bs) := by
    apply Subtype.ext
    rw [Subgroup.coe_zpow]
    exact hn
  calc φ ⟨x, hxBs⟩ = φ (b ^ n) := by rw [← hbn]
    _ = (φ b) ^ n := map_zpow φ b n
    _ = b ^ n := by rw [hφb]
    _ = ⟨x, hxBs⟩ := hbn

end CFSG.StandardType

end
