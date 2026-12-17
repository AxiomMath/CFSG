module

public import CFSG.Sporadic.Th.TableSpec

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.WordG

open CFSG.Sporadic.Th

theorem wordG_nil {G : Type*} [Group G] (g : ℤ → G) : wordG g [] = 1 := by simp [wordG]

theorem wordG_cons {G : Type*} [Group G] (g : ℤ → G) (z : ℤ) (l : List ℤ) :
    wordG g (z :: l) = g z * wordG g l := by simp [wordG]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.WordG
