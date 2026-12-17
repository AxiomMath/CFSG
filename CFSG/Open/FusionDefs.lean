module

public import CFSG.Open.Defs

public section

namespace CFSG.Open

open scoped MatrixGroups

section Embedding

variable {G : Type*} [Group G]

@[expose] def fusionStronglyEmbedded (M : Subgroup G) : Prop :=
  M ≠ ⊤ ∧ Even (Nat.card M) ∧
    ∀ g : G, g ∉ M → Odd (Nat.card ↥(M ⊓ M.map (MulAut.conj g⁻¹).toMonoidHom))

@[expose] def fusionStronglyClosed (A : Set G) (S : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ g : G, g⁻¹ * a * g ∈ S → g⁻¹ * a * g ∈ A

@[expose] def fusionIsTI (U : Subgroup G) : Prop :=
  ∀ g : G, U.map (MulAut.conj g).toMonoidHom ≠ U →
    U ⊓ U.map (MulAut.conj g).toMonoidHom = ⊥

end Embedding

@[expose] def fusionIsBenderGroup (K : Type*) [Group K] : Prop :=
  (∃ f : ℕ, 2 ≤ f ∧ Nonempty (K ≃* PSL(2, GaloisField 2 f))) ∨
  (∃ f : ℕ, 2 ≤ f ∧ Nonempty (K ≃* PSU3 2 f)) ∨
  (∃ a : ℕ, 1 ≤ a ∧ Nonempty (K ≃* Sz a))

@[expose] def fusionOddCore (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ Odd (Nat.card N)}

instance fusionOddCore_normal (H : Type*) [Group H] : (fusionOddCore H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def fusionZStar (H : Type*) [Group H] : Subgroup H :=
  (Subgroup.center (H ⧸ fusionOddCore H)).comap (QuotientGroup.mk' (fusionOddCore H))

instance fusionZStar_normal (H : Type*) [Group H] : (fusionZStar H).Normal := by
  unfold fusionZStar
  infer_instance

section TwoComponents

variable {G : Type*} [Group G]

@[expose] def fusionOddCoreOf (H : Subgroup G) : Subgroup G :=
  (fusionOddCore H).map H.subtype

@[expose] def fusionIsTwoComponent (L K : Subgroup G) : Prop :=
  L ≤ K ∧ IsSubnormal L K ∧ commutator L = ⊤ ∧ IsQuasisimple (L ⧸ fusionOddCore L)

@[expose] def fusionTwoLayer (K : Subgroup G) : Subgroup G :=
  ⨆ (L : Subgroup G) (_ : fusionIsTwoComponent L K), L

@[expose] def fusionIsSylowIn (p : ℕ) (S H : Subgroup G) : Prop :=
  S ≤ H ∧ IsPGroup p S ∧ ∀ P : Subgroup G, P ≤ H → IsPGroup p P → S ≤ P → P = S

end TwoComponents

@[expose] def fusionHeGenARows : List String :=
  ["05013603600543001063022326066652164332464206420040",
   "05541324304632030063012231330304026263534603036232",
   "30102325066332002322406400022403531652663213045023",
   "40355550004505201541051151122305403453560263554435",
   "64555123624623622522206426202641442162300155640524",
   "25253514046226563360146121415604256435013344256415",
   "06153212020330140301304624544206062451620240426635",
   "35022335351312666061505505222025260166100133324156",
   "04355315356656523130012264066026462401210124514536",
   "03346524551560104063522350526553161032043425203210",
   "34230653124206343341246225544124050163536535444155",
   "45425462440053344532566021105152325111610325104230",
   "53462264404321156130301434265514330444003526500361",
   "50625533241421203426643126112603652266432063610604",
   "26353056433120010113523103250435314623464012415440",
   "02020310031364222601366623501516633520634502660210",
   "21205211151644634515224302651333141443430436110150",
   "45516162421420623306465245144350636452045540330324",
   "31223556240544553316016345164121450061466325356325",
   "06162564655330202452641061500224054450526602366543",
   "45363635500331156036510600413125255432110142533426",
   "63450014355505022414046460253113155051122516152546",
   "03355041531225236125235453036210524233350436311042",
   "04141221142140003560013304033035033456564416433150",
   "56615014365320226045552466231630456362645155034235",
   "06452322442565024146452320056665462506214234552633",
   "66122032115454323126431310211511004404455652420636",
   "60013640031162625365624506465532122651412664256060",
   "43554361030602560512230233520102466603631451300434",
   "11621403342632406215244362612361210042052526545035",
   "54304063130225115655514104445111465330550412310404",
   "03110656253044622653121006362552030460632041503342",
   "44416603135332663256552466012516430624611334243034",
   "03410011532165341352015306202454666314404520141413",
   "31404143346324601546213326401354523410356023330043",
   "46514501256330400361005224522505406052601334303633",
   "26223243352402026005663321364131610141145433352434",
   "53345045440103463512551416352601124212515122544413",
   "43664433555502064032056665503102524543366323232146",
   "44146042542203041512024466653342400325541416456214",
   "22563326344354635642050101121430145105254663064656",
   "04104100535435355011652252366024120124451540051162",
   "30421111326366012231025435521622334311224366621306",
   "63424136261514235131401256603325615622451523311236",
   "65221163531033541062665650410552002421641441350505",
   "64353040022521106436530354034512055523442616632133",
   "33403031204601562555422361322321066600251552322300",
   "60221662354535446662456033403100322302302463410554",
   "35014402516515212323303111164630250446546261102366",
   "13356434516005306644225163525314532412346245016453"]

@[expose] def fusionHeGenBRows : List String :=
  ["22000526625062360306330414642226365040523321111225",
   "42410241020330611025515551421003631605255566506231",
   "34425453055464033144324456306532344041106335515534",
   "04315433034065025221503100554552515361606556456562",
   "22660051016111104035120444243400024651223215306550",
   "10504451361652131246252443622055641136106352556104",
   "45565355632331263553535125020536414605010625434655",
   "41660516563443054343035541133562346204461250114232",
   "61223111635355520353126344234441361445523551052540",
   "45535364406204631425234110636315425101016652262523",
   "54564246411164654630621433022304400222003562206644",
   "60664405301635114105014226310320132104263401355520",
   "66104400663053311240655022554252235251524000636031",
   "63153051406325161543336040610311466022300306461460",
   "60653361401061465601042262436112113604404445323353",
   "56244611562100532563364624321112514046343030264166",
   "01610122246165461660341144150543032504306662035515",
   "34005134261221166600550040552226561363123125233456",
   "55206230625042461314621115601604021331164315552463",
   "65324155163226563425613430342544501155642236220355",
   "15306525153140152432444522452220511236210004360436",
   "24422101350114264346325266422600162025535505236330",
   "66543611613456601660324536164032560033603514625605",
   "22360614510434564213102361210260404246443636210542",
   "36540414500301623035152645655322216640064636446242",
   "54056056266634433265511346305113360416015210034330",
   "04031432646653612335134650553106556403165603450325",
   "06225202605541525536353006053020451413323550320134",
   "45044155251400351210433204634105364632314164622213",
   "55105656222405166053534646443404141014442162316540",
   "44242501033233332463143411453020355445101206302240",
   "22424506454651123045060154220600562003502556665063",
   "46263600132513315216065334253321065660056226265465",
   "14615220441426503062461110635123633356431612452530",
   "11260253156645626615565123130460546166341313626664",
   "34203203646120505001640400264544215103340045005204",
   "42245543633522264225644634026633643246005356563122",
   "44225062240064461160130452032620636516555241463266",
   "25250460336652404010134605030103154352353256042336",
   "20051026516032114032662224124610540444664102325251",
   "42015641556332452113044523223364643412156203301261",
   "62423226110562655452506345431520551151604564400122",
   "16103341243256246651652322414163214500444035526533",
   "63345320545143600655135451154403465344543220522633",
   "14542032056152366104022521524405101052514265016414",
   "06035042153046200342063243533213026022140621344211",
   "13614100614040620162531662365131661061312561101555",
   "54266443126131023021236051032241531305026242321010",
   "31661600330405625323035421544531355436500622136314",
   "55441302363401356132064161162650112405363261651013"]

@[expose] def fusionDigitMatrix (rows : List String) : Matrix (Fin 50) (Fin 50) (ZMod 7) :=
  Matrix.of fun i j =>
    ((((rows.getD i.val "").toList.getD j.val '0').toNat - '0'.toNat : ℕ) : ZMod 7)

@[expose] def fusionHe : Subgroup (GL (Fin 50) (ZMod 7)) :=
  Subgroup.closure {g |
    (g : Matrix (Fin 50) (Fin 50) (ZMod 7)) = fusionDigitMatrix fusionHeGenARows ∨
      (g : Matrix (Fin 50) (Fin 50) (ZMod 7)) = fusionDigitMatrix fusionHeGenBRows}

end CFSG.Open

end

namespace CFSG.Goldschmidt.G310
open CFSG.Open
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.Holt.H78.fusionIsSylowIn_of_le_of_le {p : ℕ} {S Y Z : Subgroup X} (hS : fusionIsSylowIn p S Y)
    (hSZ : S ≤ Z) (hZY : Z ≤ Y) : fusionIsSylowIn p S Z :=
  ⟨hSZ, hS.2.1, fun Q hQZ hQ hSQ => hS.2.2 Q (hQZ.trans hZY) hQ hSQ⟩

end CFSG.Goldschmidt.G310

namespace CFSG.RankThree.PartTwo.Sec15.Proof1424Steps

public theorem sylow_of_fusionIsSylowIn {X : Type} [Group X] {p : ℕ} [Fact p.Prime] {T U : Subgroup X}
    (h : CFSG.Open.fusionIsSylowIn p T U) :
    ∃ P : Sylow p ↥U, (P : Subgroup ↥U) = T.subgroupOf U := by
  obtain ⟨hTU, hT, hmax⟩ := h
  refine ⟨⟨T.subgroupOf U, hT.comap_subtype, fun {Q} hQ hTQ => ?_⟩, rfl⟩
  have h1 := hmax (Q.map U.subtype) (Subgroup.map_subtype_le Q) (hQ.map U.subtype) fun s hs =>
    ⟨⟨s, hTU hs⟩, hTQ (show (⟨s, hTU hs⟩ : U) ∈ T.subgroupOf U from hs), rfl⟩
  rw [← h1]
  exact Subgroup.le_comap_map (f := U.subtype) Q

end CFSG.RankThree.PartTwo.Sec15.Proof1424Steps

namespace CFSG.EvenSporadicStandard.M24Std.KForm.Mod

public theorem fusionOddCore_eq_pPrimeCore (X : Type*) [Group X] :
    CFSG.Open.fusionOddCore X = CFSG.pPrimeCore 2 X := by
  unfold CFSG.Open.fusionOddCore CFSG.pPrimeCore
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, Nat.coprime_two_left]

end CFSG.EvenSporadicStandard.M24Std.KForm.Mod

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem max65_fusionIsSylowIn_map_conj {f : ℕ} {D S : Subgroup G}
    (hS : fusionIsSylowIn f S D) {g : G} (hg : g ∈ normalizer (D : Set G)) :
    fusionIsSylowIn f (S.map (MulAut.conj g).toMonoidHom) D := by
  obtain ⟨hSD, hSp, hmax⟩ := hS
  have hg' : g⁻¹ ∈ normalizer (D : Set G) := inv_mem hg
  refine ⟨?_, hSp.map _, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_normalizer_iff.mp hg y).mp (hSD hy)
  · intro Q hQD hQp hSQ
    have h1 : Q.map (MulAut.conj g⁻¹).toMonoidHom = S := by
      refine hmax _ ?_ (hQp.map _) ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact (mem_normalizer_iff.mp hg' y).mp (hQD hy)
      · intro x hx
        refine ⟨g * x * g⁻¹, hSQ ⟨x, hx, rfl⟩, ?_⟩
        simp [mul_assoc]
    rw [← h1, map_map]
    have : ((MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom) = MonoidHom.id G := by
      ext x; simp [mul_assoc]
    rw [this, map_id]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.EvenSporadicStandard.Fin76b
open Subgroup
open CFSG.Open

public theorem fusionOddCoreOf_le {K : Type*} [Group K] (D : Subgroup K) : fusionOddCoreOf D ≤ D := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

end CFSG.EvenSporadicStandard.Fin76b

namespace CFSG.ComponentClassification.GrSLit
open CFSG
open Subgroup

public theorem center_le_fusionZStar (H : Type*) [Group H] : center H ≤ Open.fusionZStar H := by
  intro x hx
  show QuotientGroup.mk' _ x ∈ center _
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx y]

end CFSG.ComponentClassification.GrSLit

namespace CFSG.EvenSporadicStandard.Fin76b
open Subgroup
open CFSG.Open

public theorem _root_.CFSG.EvenSporadicStandard.M23Std.le_fusionOddCore_of_odd {X : Type*} [Group X] {N : Subgroup X} [N.Normal]
    (hN : Odd (Nat.card N)) : N ≤ fusionOddCore X :=
  le_sSup ⟨inferInstance, hN⟩

end CFSG.EvenSporadicStandard.Fin76b

namespace CFSG.ComponentClassification.GSThmB.CorC
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem fusionZStar_ne_top {K : Type*} [Group K]
    (h : Nat.card (K ⧸ Open.fusionZStar K) ≠ 1) : Open.fusionZStar K ≠ ⊤ := by
  intro htop
  apply h
  rw [htop]
  exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, inferInstance⟩

end CFSG.ComponentClassification.GSThmB.CorC

namespace CFSG.OddStandard.GH71
open Subgroup
open CFSG
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.p65_fusionIsSylowIn_conj {p : ℕ} {P N : Subgroup G} (hP : Open.fusionIsSylowIn p P N)
    {g : G} (hg : g ∈ normalizer (N : Set G)) :
    Open.fusionIsSylowIn p (P.map (MulAut.conj g).toMonoidHom) N := by
  obtain ⟨hPN, hPp, hmax⟩ := hP
  have hg' : g⁻¹ ∈ normalizer (N : Set G) := inv_mem hg
  refine ⟨?_, hPp.map _, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_normalizer_iff.mp hg y).mp (hPN hy)
  · intro Q hQN hQp hPQ
    have h1 : Q.map (MulAut.conj g⁻¹).toMonoidHom = P := by
      refine (hmax _ ?_ (hQp.map _) ?_).symm.symm
      · rintro _ ⟨y, hy, rfl⟩
        exact (mem_normalizer_iff.mp hg' y).mp (hQN hy)
      · intro x hx
        refine ⟨g * x * g⁻¹, hPQ ⟨x, hx, rfl⟩, ?_⟩
        simp [mul_assoc]
    rw [← h1, map_map]
    have : ((MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom) = MonoidHom.id G := by
      ext x; simp [mul_assoc]
    rw [this, map_id]

end CFSG.OddStandard.GH71

namespace CFSG.Goldschmidt.G310
open CFSG.Open
variable {X : Type*} [Group X]

public theorem fusionIsSylowIn_subgroupOf {p : ℕ} {T L N : Subgroup X} (h : fusionIsSylowIn p T L)
    (hLN : L ≤ N) : fusionIsSylowIn p (T.subgroupOf N) (L.subgroupOf N) := by
  obtain ⟨hTL, hT, hmax⟩ := h
  refine ⟨fun x hx => hTL hx, hT.comap_subtype, fun Q hQ hQp hTQ => ?_⟩
  have hQL : Q.map N.subtype ≤ L := by
    rintro _ ⟨q, hq, rfl⟩
    exact hQ hq
  have hTQ' : T ≤ Q.map N.subtype := fun t ht =>
    ⟨⟨t, hLN (hTL ht)⟩, hTQ (show (⟨t, hLN (hTL ht)⟩ : N) ∈ T.subgroupOf N from ht), rfl⟩
  have h1 := hmax _ hQL (hQp.map _) hTQ'
  rw [← h1]
  exact (Subgroup.comap_map_eq_self_of_injective N.subtype_injective Q).symm

end CFSG.Goldschmidt.G310

namespace CFSG.EvenSporadicStandard.M24Std.GenX
open Subgroup
open CFSG.Open

public theorem fusionZStar_eq_bot_of {Y : Type} [Group Y] (hO : fusionOddCore Y = ⊥)
    (hZ : ∀ y : Y, (∀ g : Y, g * y = y * g) → y = 1) : fusionZStar Y = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  rw [mem_bot]
  refine hZ y fun g => ?_
  have h1 : QuotientGroup.mk' (fusionOddCore Y) y ∈ center (Y ⧸ fusionOddCore Y) := hy
  rw [mem_center_iff] at h1
  have h2 := h1 (QuotientGroup.mk' (fusionOddCore Y) g)
  rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq, hO, mem_bot, inv_mul_eq_one] at h2
  exact h2

end CFSG.EvenSporadicStandard.M24Std.GenX

namespace CFSG.ShultStronglyClosedTI
open CFSG.Open
open scoped commutatorElement

public theorem central_lift_model_transport {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hmodel : fusionIsBenderGroup B) : fusionIsBenderGroup A := by
  rcases hmodel with ⟨f, hf, ⟨m⟩⟩ | ⟨f, hf, ⟨m⟩⟩ | ⟨a, ha, ⟨m⟩⟩
  · exact Or.inl ⟨f, hf, ⟨e.trans m⟩⟩
  · exact Or.inr (Or.inl ⟨f, hf, ⟨e.trans m⟩⟩)
  · exact Or.inr (Or.inr ⟨a, ha, ⟨e.trans m⟩⟩)

end CFSG.ShultStronglyClosedTI

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
open CFSG.Open

public theorem eq_bot_of_normal_odd_of_zStar {D : Type} [Group D] (hZ : fusionZStar D = ⊥)
    (N : Subgroup D) (hN : N.Normal) (hodd : Odd (Nat.card N)) : N = ⊥ := by
  have h1 : N ≤ fusionOddCore D :=
    le_sSup (show N ∈ {N : Subgroup D | N.Normal ∧ Odd (Nat.card N)} from ⟨hN, hodd⟩)
  have h2 : fusionOddCore D ≤ fusionZStar D := by
    intro x hx
    show QuotientGroup.mk' (fusionOddCore D) x ∈ Subgroup.center (D ⧸ fusionOddCore D)
    rw [show QuotientGroup.mk' (fusionOddCore D) x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem _
  exact le_bot_iff.1 (h1.trans (h2.trans hZ.le))

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG.Goldschmidt.TICrit
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_fusionIsSylowIn {U X : Subgroup G} (hU : IsPGroup 2 U) (hUX : U ≤ X) :
    ∃ T : Subgroup G, U ≤ T ∧ fusionIsSylowIn 2 T X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := (hU.comap_subtype (K := X)).exists_le_sylow
  refine ⟨(P : Subgroup X).map X.subtype,
    fun u hu => ⟨⟨u, hUX hu⟩, hP (show (⟨u, hUX hu⟩ : X) ∈ U.comap X.subtype from hu), rfl⟩,
    Subgroup.map_subtype_le _, P.isPGroup.map _, fun Q hQX hQ hPQ => ?_⟩
  have h1 : (Q.subgroupOf X : Subgroup X) = ↑P :=
    (P.maximal_isPGroup.eq_of_ge hQ.comap_subtype (fun x hx => hPQ ⟨x, hx, rfl⟩))
  refine le_antisymm (fun q hq => ⟨⟨q, hQX hq⟩, ?_, rfl⟩) hPQ
  rw [← h1]
  exact hq

end CFSG.Goldschmidt.TICrit

namespace CFSG.Holt.General

public theorem _root_.CFSG.QuasithinUnique.RankOneRecog.fusionIsBenderGroup_of_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : CFSG.Open.fusionIsBenderGroup X) : CFSG.Open.fusionIsBenderGroup Y := by
  rcases h with ⟨f, hf, ⟨e'⟩⟩ | ⟨f, hf, ⟨e'⟩⟩ | ⟨a, ha, ⟨e'⟩⟩
  · exact Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩)
  · exact Or.inr (Or.inr ⟨a, ha, ⟨e.symm.trans e'⟩⟩)

end CFSG.Holt.General

namespace CFSG.Quasithin.E2
open CFSG.Open

public theorem stronglyEmbedded_inf {Y : Type*} [Group Y] [Finite Y] {B H : Subgroup Y}
    (hB : fusionStronglyEmbedded B) (hHB : ¬ H ≤ B) (hev : ∃ u ∈ H ⊓ B, orderOf u = 2) :
    fusionStronglyEmbedded ((H ⊓ B).subgroupOf H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hHB (htop.trans inf_le_right)
  · obtain ⟨u, hu, hu2⟩ := hev
    have hmem : (⟨u, hu.1⟩ : H) ∈ (H ⊓ B).subgroupOf H := hu
    have hdvd := Subgroup.orderOf_dvd_natCard _ hmem
    rw [Subgroup.orderOf_mk, hu2] at hdvd
    exact even_iff_two_dvd.mpr hdvd
  · intro g hg
    have hgB : (g : Y) ∉ B := fun hgB => hg ⟨g.2, hgB⟩
    have hodd := hB.2.2 (g : Y) hgB
    have hle : ((((H ⊓ B).subgroupOf H) ⊓
        ((H ⊓ B).subgroupOf H).map (MulAut.conj g⁻¹).toMonoidHom).map H.subtype) ≤
        B ⊓ B.map (MulAut.conj (g : Y)⁻¹).toMonoidHom := by
      rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨hy1.2, ?_⟩
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy2
      refine Subgroup.mem_map.mpr ⟨(z : Y), hz.2, ?_⟩
      simp
    have hdvd : Nat.card ↥(((H ⊓ B).subgroupOf H ⊓
        ((H ⊓ B).subgroupOf H).map (MulAut.conj g⁻¹).toMonoidHom).map H.subtype) ∣
        Nat.card ↥(B ⊓ B.map (MulAut.conj (g : Y)⁻¹).toMonoidHom) :=
      Subgroup.card_dvd_of_le hle
    rw [Subgroup.card_map_of_injective H.subtype_injective] at hdvd
    exact hodd.of_dvd_nat hdvd

end CFSG.Quasithin.E2

namespace CFSG.Goldschmidt.SStarTransport
open CFSG.Open
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Holt.exists_sylow_eq_subgroupOf_of_fusionIsSylowIn {p : ℕ} {T X : Subgroup G} (h : fusionIsSylowIn p T X) :
    ∃ P : Sylow p X, (P : Subgroup X) = T.subgroupOf X := by
  obtain ⟨hTX, hT, hmax⟩ := h
  refine ⟨⟨T.subgroupOf X, hT.comap_subtype, fun {Q} hQ hTQ => ?_⟩, rfl⟩
  have h1 := hmax (Q.map X.subtype) (Subgroup.map_subtype_le Q) (hQ.map X.subtype) fun s hs =>
    ⟨⟨s, hTX hs⟩, hTQ (show (⟨s, hTX hs⟩ : X) ∈ T.subgroupOf X from hs), rfl⟩
  rw [← h1]
  exact Subgroup.le_comap_map (f := X.subtype) Q

end CFSG.Goldschmidt.SStarTransport

namespace CFSG.Quasithin.GoldS146R
open CFSG.Open

public theorem _root_.CFSG.LargeExtraspecial.Asc22.fusionIsBenderGroup_transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : fusionIsBenderGroup X) : fusionIsBenderGroup Y := by
  rcases h with ⟨f, hf, ⟨e'⟩⟩ | ⟨f, hf, ⟨e'⟩⟩ | ⟨a, ha, ⟨e'⟩⟩
  · exact Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨f, hf, ⟨e.symm.trans e'⟩⟩)
  · exact Or.inr (Or.inr ⟨a, ha, ⟨e.symm.trans e'⟩⟩)

end CFSG.Quasithin.GoldS146R

namespace CFSG.ComponentClassification.HarrisLit.T1.F3
open CFSG
open Subgroup
open scoped MatrixGroups

public theorem mem_fusionZStar_of_mem_center {X : Type*} [Group X] {x : X} (hx : x ∈ center X) :
    x ∈ Open.fusionZStar X := by
  unfold Open.fusionZStar
  rw [mem_comap, mem_center_iff]
  intro g
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g
  rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    mem_center_iff.mp hx g₀]

end CFSG.ComponentClassification.HarrisLit.T1.F3

namespace CFSG.LocalAnalysis.EvenBN.Tits.I21.Excl
open Subgroup
open CFSG.Open

public theorem _root_.CFSG.Goldschmidt.G3a.exists_sylow_of_fusionIsSylowIn {G : Type} [Group G] {M L : Subgroup G} (h : fusionIsSylowIn 2 M L) :
    ∃ P : Sylow 2 L, (P : Subgroup L) = M.subgroupOf L := by
  obtain ⟨hML, hM, hmax⟩ := h
  refine ⟨⟨M.subgroupOf L, hM.comap_subtype, fun {Q} hQ hMQ => ?_⟩, rfl⟩
  have h1 := hmax (Q.map L.subtype) (Subgroup.map_subtype_le Q) (hQ.map L.subtype)
    fun s hs => ⟨⟨s, hML hs⟩, hMQ (show (⟨s, hML hs⟩ : L) ∈ M.subgroupOf L from hs), rfl⟩
  rw [← h1]
  exact le_of_eq (Subgroup.comap_map_eq_self_of_injective L.subtype_injective Q).symm

end CFSG.LocalAnalysis.EvenBN.Tits.I21.Excl
