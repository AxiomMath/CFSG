module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

structure Sec10Setting (G : Type) [Group G] [Finite G] (t : G) (L : Subgroup G) : Prop
    extends Sec3SettingLB G t L where
  psp4 : LieModel (L ⧸ oddCore L) .PSp 2 3 1

structure Sec10Z (G : Type) [Group G] [Finite G] (t : G) (L S : Subgroup G) (z : G) : Prop
    extends Sec10Setting G t L, Asc82Notation t L S z

structure Sec10Ctx (G : Type) [Group G] [Finite G] (t : G) (L S : Subgroup G) (z : G)
    (K1 K2 : Subgroup G) : Prop extends Sec10Z G t L S z where
  pocket1 : Sl23PocketIn L z K1
  pocket2 : Sl23PocketIn L z K2
  ne : K1 ≠ K2

@[expose] def secQ (K1 K2 : Subgroup G) : Subgroup G :=
  twoCoreIn (K1 ⊔ K2)

@[expose] def secK0 (t z : G) : Subgroup G :=
  oTwoRes (centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G))

@[expose] def secW (t : G) (K1 K2 : Subgroup G) : Subgroup G :=
  secQ K1 K2 ⊔ zpowers t

@[expose] def secB (S L : Subgroup G) : Subgroup G :=
  JElem (S ⊓ L)

@[expose] def secA (t : G) (S L : Subgroup G) : Subgroup G :=
  secB S L ⊔ zpowers t

@[expose] def secM (t : G) (S L : Subgroup G) : Subgroup G :=
  normalizer (secA t S L : Set G)

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec10T_mem_secK0_of_mem_inf_of_odd {t z x : G}
    (hx : x ∈ centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G))
    (hodd : Odd (orderOf x)) : x ∈ secK0 t z := by
  unfold secK0 oTwoRes
  exact Subgroup.subset_closure ⟨hx, hodd⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec11_K0_le (t z : G) :
    secK0 t z ≤ centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G) := by
  unfold secK0 oTwoRes
  exact (Subgroup.closure_le _).mpr (fun x hx => hx.1)

end CFSG.OddStandard.SmallF3.Omega
