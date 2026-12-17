
module

public import CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary.Cover3
public import Certificates.Data.CFSGNative.ComponentPrimary.Cover3Th
public import CFSG.Certificates.CosetTableShort
public import CFSG.Certificates.NativeSchreierCard
public import CFSG.GroupTheory.LocalCores.Fitting
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
public import CFSG.Sporadic.Recognition.CoverCubeTransfer
import CFSG.Certificates.Kernel.Misc.Coset.TableFactSub
import CFSG.Certificates.Kernel.Misc.Coset.TableZSound
import CFSG.Sporadic.Recognition.CoverIndex
import Certificates.Kernel.Bounds.AssembleZ
import Certificates.Kernel.Bounds.Family
import CFSG.Certificates.Kernel.LaneChainSound
import CFSG.Certificates.Kernel.OpsLayKSndP
import CFSG.Certificates.Kernel.OpsRenLSound
import Certificates.Kernel.LocalComp.LaySnapsFrom
import Certificates.Kernel.Th3.Snaps

@[expose] public section

open CFSG.CosetTable CFSG.SectionRank.Native CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.ComponentPrimary

namespace Certificates

instance thMax6Cover3_neZero : NeZero thMax6Cover3.m := ⟨by decide⟩

end Certificates

