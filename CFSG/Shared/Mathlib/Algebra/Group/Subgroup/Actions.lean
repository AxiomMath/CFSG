module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

namespace CFSG.FiveTransitive.OyamaMinimalOrbitChoice
open MulAction

public theorem fixedPoints_map_subtype
    {G X : Type*} [Group G] [MulAction G X] (H:Subgroup G) (Q:Subgroup H) :
    fixedPoints (Q.map H.subtype) X=fixedPoints Q X := by
  ext x
  constructor
  · intro hx
    rw [mem_fixedPoints]
    intro q
    exact mem_fixedPoints.mp hx ⟨q.val.val,⟨q.val,q.property,rfl⟩⟩
  · intro hx
    rw [mem_fixedPoints]
    intro q
    obtain ⟨r,hr,he⟩ := q.property
    have h := mem_fixedPoints.mp hx ⟨r,hr⟩
    change (r:G) • x=x at h
    change (q:G) • x=x
    change (r:G)=(q:G) at he
    rwa [he] at h

end CFSG.FiveTransitive.OyamaMinimalOrbitChoice

namespace CFSG.FiveTransitive.CentralizingSingletonFixed
open MulAction

public theorem fixed_zpowers
    {G X : Type*} [Group G] [MulAction G X] (g : G) :
    fixedPoints (Subgroup.zpowers g) X = fixedBy X g := by
  ext x
  constructor
  · intro hx
    exact hx ⟨g,Subgroup.mem_zpowers g⟩
  · intro hx a
    have hle : Subgroup.zpowers g ≤ stabilizer G x := Subgroup.zpowers_le.mpr hx
    exact hle a.property

end CFSG.FiveTransitive.CentralizingSingletonFixed
