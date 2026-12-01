module

public import CFSG.GH74.QTGen4.DSGen4.MainAmal
public import CFSG.GH74.QTGen4.DSGen4.Leaf.Bruhat
public import CFSG.GH74.QTGen4.DSGen4.Leaf.ChiefOfA5
public import CFSG.GH74.QTGen4.DSGen4.Leaf.SylowS
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSANoField
public import CFSG.GH74.QTGen4.DSGen4.Leaf.ZiStructure
public import CFSG.GH74.QTGen4.DSGen4.Leaf.ZiChief
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M3
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M4
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIOffender
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIFrattini
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIStep4
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSAA6
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIIOmega
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M5
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIIQQ
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIIStep3
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSACaseIIStep4
public import CFSG.GH74.QTGen4.DSGen4.Leaf.Short2OfA5
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSAVertex
public import CFSG.GH74.QTGen4.DSGen4.Leaf.S3Module
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBJZ2
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBJV1
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M8a
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M8b
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBJQ1
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBJQ2
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBReduce
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBUQQ
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBUQ1
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBUQ2
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBZSJ
public import CFSG.GH74.QTGen4.DSGen4.Leaf.DSBZSU
public import CFSG.GH74.QTGen4.DSGen4.Leaf.L34Glue
public import CFSG.GH74.QTGen4.DSGen4.Leaf.L34Local
public import CFSG.GH74.QTGen4.DSGen4.Leaf.L34Model
public import CFSG.GH74.QTGen4.DSGen4.Leaf.UAmalCoordsPlain
public import CFSG.GH74.QTGen4.DSGen4.Leaf.UAmalExtA5
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M2
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M6
public import CFSG.GH74.QTGen4.DSGen4.Leaf.M7
public import CFSG.GH74.QTGen4.DSGen4.Leaf.Lin2OfNatural
public import CFSG.GH74.QTGen4.DSGen4.Leaf.Alt5OfOrth
public import CFSG.GH74.QTGen4.DSGen4.Leaf.Omega4MinusOfOrth
public import CFSG.GH74.QTGen4.DSGen4.Leaf.L34DC

public section

namespace CFSG.GH74.QTGen4.DSGen4

instance : DSLeaf LeafBruhat := ⟨leafBruhat⟩
instance : DSLeaf LeafFaithfulA5 := ⟨leafFaithfulA5⟩
instance : DSLeaf LeafChiefOfA5 := ⟨leafChiefOfA5 inferInstance⟩
instance : DSLeaf LeafSylowS := ⟨leafSylowS⟩
instance : DSLeaf LeafRankBounds := ⟨leafRankBounds⟩
instance : DSLeaf LeafFrattiniFaithful := ⟨leafFrattiniFaithful⟩
instance : DSLeaf LeafM7 := ⟨leafM7 inferInstance inferInstance⟩
instance : DSLeaf LeafFrattiniChief := ⟨leafFrattiniChief inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafM2 := ⟨leafM2 inferInstance inferInstance⟩
instance : DSLeaf LeafDSANoField := ⟨leafDSANoField inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafZiStructure := ⟨leafZiStructure inferInstance inferInstance⟩
instance : DSLeaf LeafZiChief := ⟨leafZiChief inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafM3 := ⟨leafM3⟩
instance : DSLeaf LeafM4 := ⟨leafM4⟩
instance : DSLeaf LeafDSACaseIOffender := ⟨leafDSACaseIOffender inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSACaseIFrattini := ⟨leafDSACaseIFrattini inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSACaseIStep4 := ⟨leafDSACaseIStep4 inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSAA6 := ⟨leafDSAA6 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSACaseIIOmega := ⟨leafDSACaseIIOmega inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafM5 := ⟨leafM5⟩
instance : DSLeaf LeafDSACaseIIQQ := ⟨leafDSACaseIIQQ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSACaseIIStep3 := ⟨leafDSACaseIIStep3 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSACaseIIStep4 := ⟨leafDSACaseIIStep4 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafShort2OfA5 := ⟨leafShort2OfA5 inferInstance⟩
instance : DSLeaf LeafLin2OfNatural := ⟨leafLin2OfNatural⟩
instance : DSLeaf LeafDSAVertex := ⟨leafDSAVertex inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBA5Vertex := ⟨leafDSBA5Vertex inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBS3Vertex := ⟨leafDSBS3Vertex inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafS3Module := ⟨leafS3Module⟩
instance : DSLeaf LeafDSBJZ2 := ⟨leafDSBJZ2 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBJV1 := ⟨leafDSBJV1 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafM8a := ⟨leafM8a⟩
instance : DSLeaf LeafM8b := ⟨leafM8b⟩
instance : DSLeaf LeafM6 := ⟨leafM6⟩
instance : DSLeaf LeafDSBJQ1 := ⟨leafDSBJQ1 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBJQ2 := ⟨leafDSBJQ2 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBReduce := ⟨leafDSBReduce⟩
instance : DSLeaf LeafDSBUQQ := ⟨leafDSBUQQ inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBUQ1 := ⟨leafDSBUQ1 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBUQ2 := ⟨leafDSBUQ2 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBZSJ := ⟨leafDSBZSJ inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafDSBZSU := ⟨leafDSBZSU inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafL34DC := ⟨leafL34DC⟩
instance : DSLeaf LeafL34Glue := ⟨leafL34Glue inferInstance⟩
instance : DSLeaf LeafL34Local := ⟨leafL34Local inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafL34Model := ⟨leafL34Model⟩
instance : DSLeaf LeafAlt5OfOrth := ⟨leafAlt5OfOrth⟩
instance : DSLeaf LeafUAmalCoordsPlain := ⟨leafUAmalCoordsPlain inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafUAmalExtA5 := ⟨leafUAmalExtA5 inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance⟩
instance : DSLeaf LeafOmega4MinusOfOrth := ⟨leafOmega4MinusOfOrth inferInstance inferInstance inferInstance inferInstance⟩

theorem dsALoc_F4_holds : DSALoc_F4 :=
  dsALoc_F4_of_leaves (DSLeaf.holds (L := LeafDSANoField)) (DSLeaf.holds (L := LeafZiStructure))
    (DSLeaf.holds (L := LeafDSACaseIIStep3)) (DSLeaf.holds (L := LeafDSACaseIIStep4))
    (DSLeaf.holds (L := LeafDSAVertex))

theorem dsAAmal_F4_holds : DSAAmal_F4 :=
  dsAAmal_F4_of_leaves (DSLeaf.holds (L := LeafDSANoField)) (DSLeaf.holds (L := LeafZiStructure))
    (DSLeaf.holds (L := LeafDSACaseIIStep3)) (DSLeaf.holds (L := LeafDSACaseIIStep4))
    (DSLeaf.holds (L := LeafDSACaseIStep4)) (DSLeaf.holds (L := LeafL34Model))
    (DSLeaf.holds (L := LeafL34Local)) (DSLeaf.holds (L := LeafL34Glue))

theorem dsBLoc_F4_holds : DSBLoc_F4 :=
  dsBLoc_F4_of_leaves (DSLeaf.holds (L := LeafDSBReduce)) (DSLeaf.holds (L := LeafDSBJQ1))
    (DSLeaf.holds (L := LeafDSBJQ2)) (DSLeaf.holds (L := LeafDSBUQ1)) (DSLeaf.holds (L := LeafDSBUQ2))
    (DSLeaf.holds (L := LeafShort2OfA5))
    (DSLeaf.holds (L := LeafAlt5OfOrth)) (DSLeaf.holds (L := LeafOmega4MinusOfOrth))
    (DSLeaf.holds (L := LeafDSBZSU)) (DSLeaf.holds (L := LeafDSBZSJ))

end CFSG.GH74.QTGen4.DSGen4
