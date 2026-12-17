module

public import Certificates.Data.CFSGNative.PSL3Four.L34Aut
public meta import Certificates.Data.CFSGNative.PSL3Four.L34Aut

public section

namespace Certificates.L34Borel

open CFSG.PSL3Four.Native

@[expose] def u0T : Tab :=
  #[13, 1, 5, 17, 9, 15, 14, 0, 16, 19, 10, 3, 8, 7, 18, 2, 12, 11, 6, 4, 20, 29, 38, 23, 32, 35,
    21, 27, 28, 26, 40, 24, 31, 34, 39, 36, 25, 30, 41, 33, 37, 22]

@[expose] def u0iT : Tab :=
  #[7, 1, 15, 11, 19, 2, 18, 13, 12, 4, 10, 17, 16, 0, 6, 5, 8, 3, 14, 9, 20, 26, 41, 23, 31, 36,
    29, 27, 28, 21, 37, 32, 24, 39, 33, 25, 35, 40, 22, 34, 30, 38]

@[expose] def sylGens : Array (Array Tab) := #[
  #[
    #[0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 5, 6, 7, 8, 9, 10, 11, 12, 21, 38, 41, 39,
      40, 26, 27, 28, 29, 34, 36, 37, 35, 30, 33, 31, 32, 22, 24, 25, 23],
    #[4, 1, 3, 2, 0, 17, 10, 7, 16, 13, 6, 11, 20, 9, 18, 15, 8, 5, 14, 19, 12, 21, 37, 35, 34,
      36, 26, 27, 28, 29, 39, 40, 38, 41, 24, 23, 25, 22, 32, 30, 31, 33],
    #[7, 1, 19, 15, 11, 8, 6, 0, 5, 16, 10, 4, 17, 20, 14, 3, 9, 12, 18, 2, 13, 28, 22, 40, 36,
      32, 29, 27, 21, 26, 37, 31, 25, 38, 41, 35, 24, 30, 33, 39, 23, 34],
    #[8, 1, 16, 12, 20, 11, 14, 17, 2, 15, 18, 9, 4, 7, 6, 5, 0, 19, 10, 13, 3, 29, 36, 25, 39,
      30, 28, 27, 26, 21, 32, 38, 23, 35, 40, 24, 31, 34, 22, 33, 41, 37]
  ],
  #[
    #[0, 1, 2, 3, 4, 17, 18, 19, 20, 13, 14, 15, 16, 9, 10, 11, 12, 5, 6, 7, 8, 21, 34, 36, 37,
      35, 26, 27, 28, 29, 38, 41, 39, 40, 22, 25, 23, 24, 30, 32, 33, 31],
    #[3, 1, 4, 0, 2, 5, 18, 11, 16, 9, 14, 7, 20, 13, 10, 19, 8, 17, 6, 15, 12, 21, 25, 24, 23,
      22, 26, 27, 28, 29, 33, 32, 31, 30, 35, 34, 37, 36, 40, 41, 38, 39],
    #[7, 1, 11, 19, 15, 6, 5, 0, 8, 18, 13, 2, 12, 10, 17, 4, 16, 14, 9, 3, 20, 27, 22, 39, 35,
      31, 29, 21, 28, 26, 41, 25, 32, 34, 33, 24, 36, 38, 37, 23, 40, 30],
    #[17, 1, 5, 9, 13, 3, 15, 6, 12, 2, 11, 14, 8, 0, 19, 18, 20, 4, 7, 10, 16, 26, 35, 25, 40,
      33, 21, 29, 28, 27, 36, 23, 41, 31, 37, 32, 24, 39, 34, 38, 30, 22]
  ],
  #[
    #[0, 18, 20, 19, 17, 15, 14, 16, 13, 9, 10, 11, 12, 8, 6, 5, 7, 4, 1, 3, 2, 32, 38, 23, 35,
      29, 34, 27, 41, 25, 30, 33, 21, 31, 26, 24, 39, 37, 22, 36, 40, 28],
    #[8, 17, 2, 11, 14, 5, 7, 6, 0, 13, 10, 3, 19, 9, 4, 15, 18, 1, 16, 12, 20, 21, 22, 23, 24,
      25, 36, 37, 34, 35, 40, 41, 38, 39, 28, 29, 26, 27, 32, 33, 30, 31],
    #[12, 14, 5, 19, 4, 2, 18, 7, 13, 11, 10, 9, 0, 8, 1, 20, 16, 17, 6, 3, 15, 36, 41, 23, 26,
      31, 24, 27, 38, 33, 30, 25, 39, 29, 35, 34, 21, 37, 28, 32, 40, 22],
    #[16, 13, 15, 14, 0, 20, 8, 12, 1, 4, 10, 7, 17, 6, 19, 2, 9, 11, 3, 18, 5, 39, 28, 23, 34,
      33, 38, 40, 21, 41, 37, 32, 26, 24, 25, 36, 29, 30, 31, 22, 27, 35]
  ],
  #[
    #[0, 18, 20, 19, 17, 15, 14, 16, 13, 9, 10, 11, 12, 8, 6, 5, 7, 4, 1, 3, 2, 32, 38, 23, 35,
      29, 34, 27, 41, 25, 30, 33, 21, 31, 26, 24, 39, 37, 22, 36, 40, 28],
    #[4, 1, 3, 2, 0, 13, 6, 11, 20, 17, 10, 7, 16, 5, 14, 19, 12, 9, 18, 15, 8, 21, 39, 40, 38,
      41, 26, 27, 28, 29, 37, 35, 34, 36, 32, 31, 33, 30, 24, 22, 23, 25],
    #[12, 6, 15, 3, 17, 20, 1, 16, 8, 11, 10, 9, 0, 13, 18, 2, 7, 4, 14, 19, 5, 39, 28, 23, 34,
      33, 35, 27, 22, 31, 30, 29, 36, 25, 24, 26, 32, 37, 41, 21, 40, 38],
    #[19, 14, 4, 12, 5, 17, 18, 20, 0, 8, 10, 3, 13, 11, 1, 7, 15, 2, 6, 9, 16, 36, 34, 37, 21,
      35, 24, 27, 38, 33, 40, 32, 22, 28, 31, 41, 26, 23, 29, 25, 30, 39]
  ],
  #[
    #[0, 8, 5, 7, 6, 2, 4, 3, 1, 14, 15, 13, 16, 11, 9, 10, 12, 17, 18, 19, 20, 36, 26, 23, 31,
      41, 22, 32, 28, 40, 38, 24, 27, 33, 34, 37, 21, 35, 30, 39, 29, 25],
    #[3, 6, 15, 17, 12, 10, 8, 19, 13, 18, 5, 16, 11, 1, 0, 2, 4, 14, 7, 9, 20, 27, 40, 23, 30,
      37, 35, 22, 39, 31, 25, 32, 41, 34, 33, 36, 38, 24, 26, 28, 21, 29],
    #[8, 17, 2, 11, 14, 5, 7, 6, 0, 13, 10, 3, 19, 9, 4, 15, 18, 1, 16, 12, 20, 21, 22, 23, 24,
      25, 36, 37, 34, 35, 40, 41, 38, 39, 28, 29, 26, 27, 32, 33, 30, 31],
    #[19, 8, 10, 3, 13, 15, 11, 7, 1, 9, 2, 6, 16, 4, 14, 5, 12, 18, 17, 0, 20, 32, 29, 23, 38,
      35, 40, 36, 28, 22, 31, 30, 21, 33, 34, 25, 27, 41, 24, 39, 26, 37]
  ],
  #[
    #[0, 8, 5, 7, 6, 2, 4, 3, 1, 14, 15, 13, 16, 11, 9, 10, 12, 17, 18, 19, 20, 36, 26, 23, 31,
      41, 22, 32, 28, 40, 38, 24, 27, 33, 34, 37, 21, 35, 30, 39, 29, 25],
    #[2, 1, 0, 4, 3, 17, 14, 11, 8, 13, 18, 7, 12, 9, 6, 19, 16, 5, 10, 15, 20, 21, 36, 34, 35,
      37, 26, 27, 28, 29, 41, 38, 40, 39, 23, 24, 22, 25, 31, 33, 32, 30],
    #[6, 16, 9, 2, 19, 3, 17, 15, 12, 5, 7, 0, 8, 18, 10, 14, 1, 11, 4, 13, 20, 25, 35, 33, 40,
      26, 31, 37, 28, 38, 22, 21, 24, 23, 39, 36, 30, 29, 27, 34, 41, 32],
    #[19, 12, 5, 14, 4, 2, 6, 9, 16, 7, 15, 11, 1, 13, 3, 10, 8, 18, 17, 0, 20, 41, 31, 23, 26,
      36, 24, 35, 28, 30, 29, 22, 37, 33, 34, 27, 25, 32, 40, 39, 38, 21]
  ]]

@[expose] def conjU (t : Tab) : Tab := conjTab 42 u0T u0iT t

@[expose] def sylEnum (j : Nat) : Enum := enumBFS 42 sylGens[j]! 64

@[expose] def sylOK (idxS : Std.HashMap Tab Nat) (ES : Array Tab) (j : Nat) : Bool :=
  let E := sylEnum j
  let idx := indexOf E.tabs
  (allBelow sylGens[j]!.size fun i => found idxS ES sylGens[j]![i]!) &&
    enumOK 42 sylGens[j]! E && E.tabs.size == 64 &&
    allBelow E.tabs.size fun k => found idx E.tabs (conjU E.tabs[k]!)

@[expose] def coverScan (ES : Array Tab) (Es : Array (Array Tab))
    (idxs : Array (Std.HashMap Tab Nat)) : Bool :=
  allBelow ES.size fun k =>
    let t := ES[k]!
    let t1 := conjU t
    let t2 := conjU t1
    t == idTab 42 || !(comp 42 t t == idTab 42) || !(comp 42 t t1 == comp 42 t1 t) ||
      let C := centTabs 42 (centTabs 42 (centTabs 42 ES t) t1) t2
      anyBelow 6 fun j => allBelow C.size fun i => found idxs[j]! Es[j]! C[i]!

@[expose] def normScan (ES : Array Tab) (Es : Array (Array Tab))
    (idxs : Array (Std.HashMap Tab Nat)) : Bool :=
  allBelow 6 fun j =>
    allBelow ES.size fun k =>
      let s := ES[k]!
      let si := invTab 42 s
      si.size == 42 && comp 42 si s == idTab 42 &&
        (!(allBelow sylGens[j]!.size fun i =>
            found idxs[j]! Es[j]! (conjTab 42 s si sylGens[j]![i]!)) ||
          found idxs[j]! Es[j]! s || found idxs[j]! Es[j]! (comp 42 u0iT s) ||
          found idxs[j]! Es[j]! (comp 42 u0iT (comp 42 u0iT s)))

@[expose] def l34BorelCheck (ES : Array Tab) : Bool :=
  let idxS := indexOf ES
  let Es : Array (Array Tab) := (Array.range 6).map fun j => (sylEnum j).tabs
  let idxs := Es.map indexOf
  found idxS ES u0T && comp 42 u0iT u0T == idTab 42 && u0iT.size == 42 &&
    !(u0T == idTab 42) && comp 42 u0T (comp 42 u0T u0T) == idTab 42 && sylGens.size == 6 &&
    (allBelow 6 fun j => sylOK idxS ES j) && coverScan ES Es idxs && normScan ES Es idxs

end Certificates.L34Borel

end

namespace CertificateChecks.KernelLC.L34Bo
open CFSG.PSL3Four.Native
open Certificates.L34Borel
set_option maxRecDepth 100000

public theorem idxs_get {j : Nat} (hj : j < 6) :
    (((Array.range 6).map fun j => (sylEnum j).tabs).map indexOf)[j]! =
      indexOf (sylEnum j).tabs := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, Array.getElem_map,
    Array.getElem_range]

end CertificateChecks.KernelLC.L34Bo

namespace CertificateChecks.KernelLC.L34Bo
open CFSG.PSL3Four.Native
open Certificates.L34Borel
set_option maxRecDepth 100000

public theorem Es_get {j : Nat} (hj : j < 6) :
    ((Array.range 6).map fun j => (sylEnum j).tabs)[j]! = (sylEnum j).tabs := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_map, Array.getElem_range]

end CertificateChecks.KernelLC.L34Bo
