module
public import BandCore947
@[expose] public section

set_option autoImplicit false
namespace A393032.Grid.Early.Meet.Radius.GroupsProof
noncomputable section
open Finset
open A393032Pure.Upper (phase phase_norm chord)
set_option maxHeartbeats 2800000
open Laws
open Minor (sumList Covers)
namespace Bands
namespace R32
def a0 (xs : List Step) : List Step := ⟨1,956710,(16,17399726776471235845895252)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,954841,(17,17009320823116042227409798)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,953082,(18,16641622941100807275398459)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,951422,(19,16292721941437207280549498)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,949849,(20,15963068126387563195217917)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,948355,(21,15649863029811461366988122)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,946933,(22,15351301339486708092543441)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,945576,(23,15064966505046765786624000)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,944279,(24,14791993853180850009841435)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,943036,(25,14530372569540085950157260)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,941844,(26,14277881354722905098747737)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,940698,(27,14036053122724345223906551)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,939595,(28,13802905446414844932937910)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,938532,(29,13577132878668265229825691)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,937506,(30,13360013442422927244203594)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,936515,(31,13149158785957433182224037)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,935556,(32,12945819355420888002637125)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,934628,(33,12748657483256394379527939)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,933728,(34,12556505879740321121356495)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,932856,(35,12370903370300765824078617)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,932008,(36,12189439225612933025226094)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,931185,(37,12014056305365369915872778)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,930384,(38,11842166342544502528493456)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,929605,(39,11675663603452933994817278)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,928846,(40,11512457200930011980634579)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,928107,(41,11354191485146990636123212)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,927385,(42,11198778021352993956860560)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,925995,(44,10899549105534707359966941)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,924668,(46,10613453066599474073848466)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,923399,(48,10339379120659304696313617)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,922184,(50,10076209091528957020554489)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,921018,(52,9823244731994888433114192)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,920452,(53,9699893644685613131808305)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,919353,(55,9460717144373897471350450)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,918819,(56,9343823063440017447549745)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,917779,(58,9116858256448499387497069)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,916288,(61,8797268564417803255389328)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,914870,(64,8499629221155168424681061)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,913962,(66,8312341055594723986479071)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,913082,(68,8134129255255508386121375)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,911812,(71,7879387879127012074475565)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,910995,(73,7720022950760601771505056)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,910201,(75,7564613486044438986168249)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,909429,(77,7417753529600903603004022)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,907944,(81,7138885153718378653742176)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,906879,(84,6943196148256736652551481)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,905520,(88,6698602103055698780531400)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,904541,(91,6526009431257335376677778)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,903287,(95,6309829851491677418688344)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,902381,(98,6157634102999295069933869)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,901504,(101,6012358043398525411447292)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,900100,(106,5784867269220949056386968)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,899290,(109,5656419825849289554185036)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,897737,(115,5416663416543915860670497)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,896265,(121,5196978491254478874785154)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,895325,(125,5060272735479074780496851)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,893972,(131,4867634809876895337450407)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,892264,(139,4633431220020939860940302)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,890851,(146,4446058718328362489742954)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,890075,(150,4345896232094808095378342)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,888584,(158,4157934676860627584044050)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,887692,(163,4048413889256595841754205)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,886154,(172,3865228782107476280239743)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,884697,(181,3697947867502294680222347)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,883164,(191,3528652834541549931165853)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,881711,(201,3373969641355154737719173)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,880875,(207,3286911171699779149952913)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,879405,(218,3138918252057355412630333)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,877157,(236,2922962337581457951126235)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,874859,(256,2714388631228078919584280)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,872637,(277,2523931086057237509530587)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,870394,(300,2343090495257432604067476)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,868150,(325,2172979962337238361904616)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,866641,(343,2064326690158730894137829)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,864375,(372,1909616538315181563268873)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,862916,(392,1814986086152136080663614)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,861398,(414,1720530493547555298037496)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,859207,(448,1591988082066266116454391)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,857704,(473,1508155352362530279394448)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,856224,(499,1429414973791540499336044)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,853292,(555,1283401075149434175199057)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,850382,(617,1151145971704207408529926)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,847479,(686,1030905540112569025922169)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,843836,(784,895400660884730959756741)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨2,840209,(448,1591988082066266116454391)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨2,837292,(499,1429414973791540499336044)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,834424,(555,1283401075149434175199057)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨2,831579,(617,1151145971704207408529926)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨2,828740,(686,1030905540112569025922169)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨2,824441,(806,869404879049692576576192)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨3,820773,(617,1151145971704207408529926)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨3,815832,(744,946561823071672442364102)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨3,812334,(850,821434105377773257143497)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨4,806932,(784,895400660884730959756741)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨4,803463,(896,776097565674548406134661)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨5,797889,(896,776097565674548406134661)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,845263,(744,946561823071672442364102)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,876331,(243,2846083397542143123677318)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,878635,(224,3063504187002904626833586)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,917274,(59,9006975801951699464695120)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,854770,(526,1355344765347374041720239)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,926682,(43,11047837596776543733016978)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,908677,(79,7275231250025748261731254)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,893105,(135,4747560285487559183379403)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,925324,(45,10755507206858170178962466)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,915807,(62,8695779725776163757320815)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,874098,(263,2647815244656072789602399)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,851844,(585,1216138805995066387194687)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,898503,(112,5533960928309609948336019)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,871836,(285,2458263844881296682845521)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,869565,(309,2278994314616869985229023)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,848912,(651,1088891669401829397251514)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨2,826573,(744,946561823071672442364102)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,906191,(86,6818862177673179228465799)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,896991,(118,5304393514651240026087659)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,922785,(49,10206008540698553964396241)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,865838,(353,2008289068714549375103526)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨3,817971,(686,1030905540112569025922169)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,900934,(103,5918478352068566167883744)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨2,841639,(425,1676917402380883963840466)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,912652,(69,8047500609512414640922243)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,889320,(154,4249582118106084812721383)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,886998,(167,3964707373178441160486091)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,903907,(93,6416415046705488855537341)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,891650,(142,4551227050979065760220480)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,883920,(186,3611648545414090591799562)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,894641,(128,4961856824376049109914556)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,859960,(436,1635270260361580573422345)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,885497,(176,3789043270333765598226020)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨2,838739,(473,1508155352362530279394448)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨3,810263,(920,754195422990605111879865)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,882428,(196,3448885238725473115097552)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,880197,(212,3218148696422630582436954)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,877886,(230,2991471925619851917627932)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨2,835870,(526,1355344765347374041720239)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨4,800700,(997,691082686860634174034783)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,875642,(249,2783888913297967652285495)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨2,833008,(585,1216138805995066387194687)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,873357,(270,2584603838081561396268180)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨2,830141,(651,1088891669401829397251514)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,846732,(705,1001808473852354997579208)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,871057,(293,2395639625125247600488747)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,867385,(334,2117337942204954171171257)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨3,822184,(585,1216138805995066387194687)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,868848,(317,2224715008627547029498575)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,865136,(362,1960540187516938669347704)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,862146,(403,1766808664201744459646322)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,863636,(382,1860968862475512809803174)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨3,814455,(784,895400660884730959756741)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,858475,(460,1550590635770307848850894)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,860669,(425,1676917402380883963840466)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,857011,(485,1470834401715568143608172)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨3,819354,(651,1088891669401829397251514)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,855514,(512,1392867028336962060251445)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,854046,(540,1319804949792101964551644)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,852558,(570,1248910967141665318671195)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨4,804831,(850,821434105377773257143497)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,851103,(601,1182758426126780132573048)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,843083,(806,869404879049692576576192)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,849636,(634,1119203607478561733281215)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,848206,(668,1059935899728791757485202)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨2,828010,(705,1001808473852354997579208)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,846006,(724,974150145929175205995034)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨4,808296,(744,946561823071672442364102)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨2,825178,(784,895400660884730959756741)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,844540,(764,920286313202003288262761)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨2,839493,(460,1550590635770307848850894)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨2,840945,(436,1635270260361580573422345)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨4,802085,(945,732650187650713636132986)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨2,838061,(485,1470834401715568143608172)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨3,817250,(705,1001808473852354997579208)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨2,836598,(512,1392867028336962060251445)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨2,835162,(540,1319804949792101964551644)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨3,822873,(570,1248910967141665318671195)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,833707,(570,1248910967141665318671195)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨3,813728,(806,869404879049692576576192)⟩ :: xs
def a176 (xs : List Step) : List Step := a68 (a97 xs)
def a177 (xs : List Step) : List Step := a65 (a66 xs)
def a178 (xs : List Step) : List Step := a67 (a98 xs)
def a179 (xs : List Step) : List Step := a60 (a61 xs)
def a180 (xs : List Step) : List Step := a69 (a106 xs)
def a181 (xs : List Step) : List Step := a58 (a59 xs)
def a182 (xs : List Step) : List Step := a96 (a83 xs)
def a183 (xs : List Step) : List Step := a70 (a109 xs)
def a184 (xs : List Step) : List Step := a71 (a110 xs)
def a185 (xs : List Step) : List Step := a54 (a55 xs)
def a186 (xs : List Step) : List Step := a51 (a52 xs)
def a187 (xs : List Step) : List Step := a103 (a57 xs)
def a188 (xs : List Step) : List Step := a49 (a50 xs)
def a189 (xs : List Step) : List Step := a93 (a94 xs)
def a190 (xs : List Step) : List Step := a73 (a116 xs)
def a191 (xs : List Step) : List Step := a46 (a47 xs)
def a192 (xs : List Step) : List Step := a44 (a45 xs)
def a193 (xs : List Step) : List Step := a78 (a79 xs)
def a194 (xs : List Step) : List Step := a42 (a43 xs)
def a195 (xs : List Step) : List Step := a100 (a80 xs)
def a196 (xs : List Step) : List Step := a40 (a41 xs)
def a197 (xs : List Step) : List Step := a91 (a92 xs)
def a198 (xs : List Step) : List Step := a38 (a39 xs)
def a199 (xs : List Step) : List Step := a112 (a89 xs)
def a200 (xs : List Step) : List Step := a74 (a75 xs)
def a201 (xs : List Step) : List Step := a108 (a53 xs)
def a202 (xs : List Step) : List Step := a107 (a81 xs)
def a203 (xs : List Step) : List Step := a111 (a82 xs)
def a204 (xs : List Step) : List Step := a33 (a34 xs)
def a205 (xs : List Step) : List Step := a119 (a84 xs)
def a206 (xs : List Step) : List Step := a127 (a77 xs)
def a207 (xs : List Step) : List Step := a31 (a32 xs)
def a208 (xs : List Step) : List Step := a35 (a99 xs)
def a209 (xs : List Step) : List Step := a122 (a62 xs)
def a210 (xs : List Step) : List Step := a28 (a29 xs)
def a211 (xs : List Step) : List Step := a87 (a88 xs)
def a212 (xs : List Step) : List Step := a125 (a64 xs)
def a213 (xs : List Step) : List Step := a36 (a105 xs)
def a214 (xs : List Step) : List Step := a25 (a26 xs)
def a215 (xs : List Step) : List Step := a23 (a24 xs)
def a216 (xs : List Step) : List Step := a21 (a22 xs)
def a217 (xs : List Step) : List Step := a128 (a63 xs)
def a218 (xs : List Step) : List Step := a129 (a85 xs)
def a219 (xs : List Step) : List Step := a135 (a95 xs)
def a220 (xs : List Step) : List Step := a19 (a20 xs)
def a221 (xs : List Step) : List Step := a101 (a27 xs)
def a222 (xs : List Step) : List Step := a134 (a86 xs)
def a223 (xs : List Step) : List Step := a17 (a18 xs)
def a224 (xs : List Step) : List Step := a15 (a16 xs)
def a225 (xs : List Step) : List Step := a90 (a117 xs)
def a226 (xs : List Step) : List Step := a126 (a56 xs)
def a227 (xs : List Step) : List Step := a13 (a14 xs)
def a228 (xs : List Step) : List Step := a11 (a12 xs)
def a229 (xs : List Step) : List Step := a72 (a142 xs)
def a230 (xs : List Step) : List Step := a9 (a10 xs)
def a231 (xs : List Step) : List Step := a123 (a48 xs)
def a232 (xs : List Step) : List Step := a7 (a8 xs)
def a233 (xs : List Step) : List Step := a146 (a76 xs)
def a234 (xs : List Step) : List Step := a5 (a6 xs)
def a235 (xs : List Step) : List Step := a115 (a30 xs)
def a236 (xs : List Step) : List Step := a3 (a4 xs)
def a237 (xs : List Step) : List Step := a1 (a2 xs)
def a238 (xs : List Step) : List Step := a140 (a162 xs)
def a239 (xs : List Step) : List Step := a130 (a163 xs)
def a240 (xs : List Step) : List Step := a196 (a194 xs)
def a241 (xs : List Step) : List Step := a37 (a198 xs)
def a242 (xs : List Step) : List Step := a193 (a195 xs)
def a243 (xs : List Step) : List Step := a200 (a76 xs)
def a244 (xs : List Step) : List Step := a102 (a192 xs)
def a245 (xs : List Step) : List Step := a186 (a201 xs)
def a246 (xs : List Step) : List Step := a207 (a204 xs)
def a247 (xs : List Step) : List Step := a202 (a203 xs)
def a248 (xs : List Step) : List Step := a114 (a185 xs)
def a249 (xs : List Step) : List Step := a121 (a179 xs)
def a250 (xs : List Step) : List Step := a208 (a213 xs)
def a251 (xs : List Step) : List Step := a215 (a214 xs)
def a252 (xs : List Step) : List Step := a113 (a191 xs)
def a253 (xs : List Step) : List Step := a133 (a176 xs)
def a254 (xs : List Step) : List Step := a189 (a95 xs)
def a255 (xs : List Step) : List Step := a124 (a181 xs)
def a256 (xs : List Step) : List Step := a217 (a212 xs)
def a257 (xs : List Step) : List Step := a132 (a178 xs)
def a258 (xs : List Step) : List Step := a131 (a177 xs)
def a259 (xs : List Step) : List Step := a220 (a216 xs)
def a260 (xs : List Step) : List Step := a86 (a211 xs)
def a261 (xs : List Step) : List Step := a182 (a205 xs)
def a262 (xs : List Step) : List Step := a136 (a180 xs)
def a263 (xs : List Step) : List Step := a188 (a118 xs)
def a264 (xs : List Step) : List Step := a104 (a210 xs)
def a265 (xs : List Step) : List Step := a138 (a183 xs)
def a266 (xs : List Step) : List Step := a224 (a223 xs)
def a267 (xs : List Step) : List Step := a137 (a87 xs)
def a268 (xs : List Step) : List Step := a139 (a88 xs)
def a269 (xs : List Step) : List Step := a226 (a187 xs)
def a270 (xs : List Step) : List Step := a218 (a222 xs)
def a271 (xs : List Step) : List Step := a141 (a184 xs)
def a272 (xs : List Step) : List Step := a228 (a227 xs)
def a273 (xs : List Step) : List Step := a229 (a190 xs)
def a274 (xs : List Step) : List Step := a225 (a197 xs)
def a275 (xs : List Step) : List Step := a63 (a64 xs)
def a276 (xs : List Step) : List Step := a232 (a230 xs)
def a277 (xs : List Step) : List Step := a145 (a74 xs)
def a278 (xs : List Step) : List Step := a147 (a75 xs)
def a279 (xs : List Step) : List Step := a91 (a148 xs)
def a280 (xs : List Step) : List Step := a236 (a234 xs)
def a281 (xs : List Step) : List Step := a206 (a149 xs)
def a282 (xs : List Step) : List Step := a233 (a150 xs)
def a283 (xs : List Step) : List Step := a84 (a85 xs)
def a284 (xs : List Step) : List Step := a78 (a151 xs)
def a285 (xs : List Step) : List Step := a143 (a90 xs)
def a286 (xs : List Step) : List Step := a152 (a117 xs)
def a287 (xs : List Step) : List Step := a0 (a237 xs)
def a288 (xs : List Step) : List Step := a79 (a153 xs)
def a289 (xs : List Step) : List Step := a100 (a154 xs)
def a290 (xs : List Step) : List Step := a72 (a73 xs)
def a291 (xs : List Step) : List Step := a80 (a155 xs)
def a292 (xs : List Step) : List Step := a93 (a156 xs)
def a293 (xs : List Step) : List Step := a107 (a157 xs)
def a294 (xs : List Step) : List Step := a81 (a159 xs)
def a295 (xs : List Step) : List Step := a111 (a160 xs)
def a296 (xs : List Step) : List Step := a92 (a130 xs)
def a297 (xs : List Step) : List Step := a82 (a238 xs)
def a298 (xs : List Step) : List Step := a70 (a71 xs)
def a299 (xs : List Step) : List Step := a94 (a219 xs)
def a300 (xs : List Step) : List Step := a161 (a112 xs)
def a301 (xs : List Step) : List Step := a164 (a89 xs)
def a302 (xs : List Step) : List Step := a96 (a165 xs)
def a303 (xs : List Step) : List Step := a83 (a158 xs)
def a304 (xs : List Step) : List Step := a119 (a167 xs)
def a305 (xs : List Step) : List Step := a56 (a57 xs)
def a306 (xs : List Step) : List Step := a166 (a129 xs)
def a307 (xs : List Step) : List Step := a171 (a134 xs)
def a308 (xs : List Step) : List Step := a240 (a244 xs)
def a309 (xs : List Step) : List Step := a245 (a248 xs)
def a310 (xs : List Step) : List Step := a249 (a209 xs)
def a311 (xs : List Step) : List Step := a250 (a241 xs)
def a312 (xs : List Step) : List Step := a242 (a247 xs)
def a313 (xs : List Step) : List Step := a259 (a251 xs)
def a314 (xs : List Step) : List Step := a257 (a253 xs)
def a315 (xs : List Step) : List Step := a256 (a258 xs)
def a316 (xs : List Step) : List Step := a262 (a265 xs)
def a317 (xs : List Step) : List Step := a221 (a264 xs)
def a318 (xs : List Step) : List Step := a267 (a268 xs)
def a319 (xs : List Step) : List Step := a178 (a176 xs)
def a320 (xs : List Step) : List Step := a269 (a255 xs)
def a321 (xs : List Step) : List Step := a272 (a266 xs)
def a322 (xs : List Step) : List Step := a243 (a77 xs)
def a323 (xs : List Step) : List Step := a231 (a263 xs)
def a324 (xs : List Step) : List Step := a271 (a144 xs)
def a325 (xs : List Step) : List Step := a275 (a177 xs)
def a326 (xs : List Step) : List Step := a183 (a184 xs)
def a327 (xs : List Step) : List Step := a273 (a277 xs)
def a328 (xs : List Step) : List Step := a235 (a246 xs)
def a329 (xs : List Step) : List Step := a72 (a190 xs)
def a330 (xs : List Step) : List Step := a199 (a274 xs)
def a331 (xs : List Step) : List Step := a280 (a276 xs)
def a332 (xs : List Step) : List Step := a181 (a179 xs)
def a333 (xs : List Step) : List Step := a56 (a187 xs)
def a334 (xs : List Step) : List Step := a278 (a282 xs)
def a335 (xs : List Step) : List Step := a283 (a260 xs)
def a336 (xs : List Step) : List Step := a261 (a270 xs)
def a337 (xs : List Step) : List Step := a281 (a284 xs)
def a338 (xs : List Step) : List Step := a48 (a188 xs)
def a339 (xs : List Step) : List Step := a285 (a286 xs)
def a340 (xs : List Step) : List Step := a90 (a197 xs)
def a341 (xs : List Step) : List Step := a288 (a289 xs)
def a342 (xs : List Step) : List Step := a189 (a219 xs)
def a343 (xs : List Step) : List Step := a291 (a293 xs)
def a344 (xs : List Step) : List Step := a294 (a295 xs)
def a345 (xs : List Step) : List Step := a82 (a182 xs)
def a346 (xs : List Step) : List Step := a279 (a296 xs)
def a347 (xs : List Step) : List Step := a298 (a290 xs)
def a348 (xs : List Step) : List Step := a292 (a299 xs)
def a349 (xs : List Step) : List Step := a92 (a239 xs)
def a350 (xs : List Step) : List Step := a186 (a53 xs)
def a351 (xs : List Step) : List Step := a300 (a301 xs)
def a352 (xs : List Step) : List Step := a297 (a302 xs)
def a353 (xs : List Step) : List Step := a303 (a304 xs)
def a354 (xs : List Step) : List Step := a210 (a30 xs)
def a355 (xs : List Step) : List Step := a158 (a205 xs)
def a356 (xs : List Step) : List Step := a94 (a168 xs)
def a357 (xs : List Step) : List Step := a185 (a305 xs)
def a358 (xs : List Step) : List Step := a84 (a306 xs)
def a359 (xs : List Step) : List Step := a169 (a85 xs)
def a360 (xs : List Step) : List Step := a192 (a191 xs)
def a361 (xs : List Step) : List Step := a208 (a36 xs)
def a362 (xs : List Step) : List Step := a130 (a254 xs)
def a363 (xs : List Step) : List Step := a193 (a80 xs)
def a364 (xs : List Step) : List Step := a63 (a212 xs)
def a365 (xs : List Step) : List Step := a143 (a225 xs)
def a366 (xs : List Step) : List Step := a233 (a206 xs)
def a367 (xs : List Step) : List Step := a307 (a172 xs)
def a368 (xs : List Step) : List Step := a308 (a252 xs)
def a369 (xs : List Step) : List Step := a320 (a310 xs)
def a370 (xs : List Step) : List Step := a315 (a314 xs)
def a371 (xs : List Step) : List Step := a321 (a313 xs)
def a372 (xs : List Step) : List Step := a323 (a309 xs)
def a373 (xs : List Step) : List Step := a316 (a324 xs)
def a374 (xs : List Step) : List Step := a325 (a319 xs)
def a375 (xs : List Step) : List Step := a180 (a326 xs)
def a376 (xs : List Step) : List Step := a328 (a311 xs)
def a377 (xs : List Step) : List Step := a332 (a62 xs)
def a378 (xs : List Step) : List Step := a327 (a334 xs)
def a379 (xs : List Step) : List Step := a287 (a331 xs)
def a380 (xs : List Step) : List Step := a340 (a254 xs)
def a381 (xs : List Step) : List Step := a337 (a341 xs)
def a382 (xs : List Step) : List Step := a243 (a206 xs)
def a383 (xs : List Step) : List Step := a336 (a318 xs)
def a384 (xs : List Step) : List Step := a322 (a312 xs)
def a385 (xs : List Step) : List Step := a335 (a89 xs)
def a386 (xs : List Step) : List Step := a343 (a344 xs)
def a387 (xs : List Step) : List Step := a260 (a330 xs)
def a388 (xs : List Step) : List Step := a30 (a246 xs)
def a389 (xs : List Step) : List Step := a130 (a342 xs)
def a390 (xs : List Step) : List Step := a185 (a333 xs)
def a391 (xs : List Step) : List Step := a191 (a338 xs)
def a392 (xs : List Step) : List Step := a199 (a339 xs)
def a393 (xs : List Step) : List Step := a279 (a349 xs)
def a394 (xs : List Step) : List Step := a81 (a345 xs)
def a395 (xs : List Step) : List Step := a261 (a85 xs)
def a396 (xs : List Step) : List Step := a69 (a347 xs)
def a397 (xs : List Step) : List Step := a352 (a353 xs)
def a398 (xs : List Step) : List Step := a346 (a348 xs)
def a399 (xs : List Step) : List Step := a182 (a355 xs)
def a400 (xs : List Step) : List Step := a292 (a356 xs)
def a401 (xs : List Step) : List Step := a350 (a357 xs)
def a402 (xs : List Step) : List Step := a247 (a140 xs)
def a403 (xs : List Step) : List Step := a358 (a359 xs)
def a404 (xs : List Step) : List Step := a241 (a240 xs)
def a405 (xs : List Step) : List Step := a48 (a263 xs)
def a406 (xs : List Step) : List Step := a242 (a202 xs)
def a407 (xs : List Step) : List Step := a143 (a274 xs)
def a408 (xs : List Step) : List Step := a27 (a354 xs)
def a409 (xs : List Step) : List Step := a364 (a177 xs)
def a410 (xs : List Step) : List Step := a166 (a270 xs)
def a411 (xs : List Step) : List Step := a367 (a86 xs)
def a412 (xs : List Step) : List Step := a372 (a369 xs)
def a413 (xs : List Step) : List Step := a120 (a368 xs)
def a414 (xs : List Step) : List Step := a371 (a317 xs)
def a415 (xs : List Step) : List Step := a373 (a378 xs)
def a416 (xs : List Step) : List Step := a377 (a374 xs)
def a417 (xs : List Step) : List Step := a375 (a329 xs)
def a418 (xs : List Step) : List Step := a382 (a312 xs)
def a419 (xs : List Step) : List Step := a385 (a380 xs)
def a420 (xs : List Step) : List Step := a381 (a386 xs)
def a421 (xs : List Step) : List Step := a308 (a391 xs)
def a422 (xs : List Step) : List Step := a388 (a311 xs)
def a423 (xs : List Step) : List Step := a140 (a383 xs)
def a424 (xs : List Step) : List Step := a387 (a254 xs)
def a425 (xs : List Step) : List Step := a318 (a351 xs)
def a426 (xs : List Step) : List Step := a396 (a322 xs)
def a427 (xs : List Step) : List Step := a309 (a333 xs)
def a428 (xs : List Step) : List Step := a384 (a182 xs)
def a429 (xs : List Step) : List Step := a330 (a389 xs)
def a430 (xs : List Step) : List Step := a346 (a342 xs)
def a431 (xs : List Step) : List Step := a245 (a390 xs)
def a432 (xs : List Step) : List Step := a392 (a398 xs)
def a433 (xs : List Step) : List Step := a399 (a270 xs)
def a434 (xs : List Step) : List Step := a400 (a219 xs)
def a435 (xs : List Step) : List Step := a242 (a394 xs)
def a436 (xs : List Step) : List Step := a397 (a403 xs)
def a437 (xs : List Step) : List Step := a404 (a360 xs)
def a438 (xs : List Step) : List Step := a338 (a401 xs)
def a439 (xs : List Step) : List Step := a335 (a199 xs)
def a440 (xs : List Step) : List Step := a370 (a316 xs)
def a441 (xs : List Step) : List Step := a339 (a393 xs)
def a442 (xs : List Step) : List Step := a406 (a345 xs)
def a443 (xs : List Step) : List Step := a255 (a310 xs)
def a444 (xs : List Step) : List Step := a261 (a218 xs)
def a445 (xs : List Step) : List Step := a408 (a246 xs)
def a446 (xs : List Step) : List Step := a180 (a347 xs)
def a447 (xs : List Step) : List Step := a409 (a319 xs)
def a448 (xs : List Step) : List Step := a336 (a211 xs)
def a449 (xs : List Step) : List Step := a413 (a412 xs)
def a450 (xs : List Step) : List Step := a370 (a415 xs)
def a451 (xs : List Step) : List Step := a379 (a414 xs)
def a452 (xs : List Step) : List Step := a395 (a424 xs)
def a453 (xs : List Step) : List Step := a317 (a376 xs)
def a454 (xs : List Step) : List Step := a422 (a421 xs)
def a455 (xs : List Step) : List Step := a417 (a418 xs)
def a456 (xs : List Step) : List Step := a423 (a199 xs)
def a457 (xs : List Step) : List Step := a416 (a426 xs)
def a458 (xs : List Step) : List Step := a435 (a419 xs)
def a459 (xs : List Step) : List Step := a375 (a290 xs)
def a460 (xs : List Step) : List Step := a402 (a383 xs)
def a461 (xs : List Step) : List Step := a433 (a318 xs)
def a462 (xs : List Step) : List Step := a420 (a436 xs)
def a463 (xs : List Step) : List Step := a437 (a438 xs)
def a464 (xs : List Step) : List Step := a350 (a390 xs)
def a465 (xs : List Step) : List Step := a428 (a439 xs)
def a466 (xs : List Step) : List Step := a368 (a338 xs)
def a467 (xs : List Step) : List Step := a425 (a441 xs)
def a468 (xs : List Step) : List Step := a339 (a170 xs)
def a469 (xs : List Step) : List Step := a322 (a442 xs)
def a470 (xs : List Step) : List Step := a405 (a427 xs)
def a471 (xs : List Step) : List Step := a407 (a389 xs)
def a472 (xs : List Step) : List Step := a393 (a434 xs)
def a473 (xs : List Step) : List Step := a371 (a445 xs)
def a474 (xs : List Step) : List Step := a444 (a387 xs)
def a475 (xs : List Step) : List Step := a365 (a430 xs)
def a476 (xs : List Step) : List Step := a363 (a394 xs)
def a477 (xs : List Step) : List Step := a372 (a333 xs)
def a478 (xs : List Step) : List Step := a373 (a273 xs)
def a479 (xs : List Step) : List Step := a366 (a312 xs)
def a480 (xs : List Step) : List Step := a414 (a376 xs)
def a481 (xs : List Step) : List Step := a453 (a449 xs)
def a482 (xs : List Step) : List Step := a451 (a454 xs)
def a483 (xs : List Step) : List Step := a450 (a420 xs)
def a484 (xs : List Step) : List Step := a417 (a384 xs)
def a485 (xs : List Step) : List Step := a431 (a416 xs)
def a486 (xs : List Step) : List Step := a329 (a418 xs)
def a487 (xs : List Step) : List Step := a415 (a462 xs)
def a488 (xs : List Step) : List Step := a457 (a458 xs)
def a489 (xs : List Step) : List Step := a465 (a380 xs)
def a490 (xs : List Step) : List Step := a469 (a419 xs)
def a491 (xs : List Step) : List Step := a456 (a471 xs)
def a492 (xs : List Step) : List Step := a468 (a472 xs)
def a493 (xs : List Step) : List Step := a379 (a473 xs)
def a494 (xs : List Step) : List Step := a466 (a427 xs)
def a495 (xs : List Step) : List Step := a252 (a412 xs)
def a496 (xs : List Step) : List Step := a319 (a455 xs)
def a497 (xs : List Step) : List Step := a474 (a362 xs)
def a498 (xs : List Step) : List Step := a460 (a392 xs)
def a499 (xs : List Step) : List Step := a140 (a461 xs)
def a500 (xs : List Step) : List Step := a467 (a348 xs)
def a501 (xs : List Step) : List Step := a413 (a477 xs)
def a502 (xs : List Step) : List Step := a423 (a429 xs)
def a503 (xs : List Step) : List Step := a370 (a478 xs)
def a504 (xs : List Step) : List Step := a484 (a452 xs)
def a505 (xs : List Step) : List Step := a482 (a485 xs)
def a506 (xs : List Step) : List Step := a450 (a381 xs)
def a507 (xs : List Step) : List Step := a313 (a481 xs)
def a508 (xs : List Step) : List Step := a449 (a440 xs)
def a509 (xs : List Step) : List Step := a459 (a489 xs)
def a510 (xs : List Step) : List Step := a494 (a416 xs)
def a511 (xs : List Step) : List Step := a331 (a480 xs)
def a512 (xs : List Step) : List Step := a498 (a430 xs)
def a513 (xs : List Step) : List Step := a476 (a419 xs)
def a514 (xs : List Step) : List Step := a464 (a488 xs)
def a515 (xs : List Step) : List Step := a483 (a297 xs)
def a516 (xs : List Step) : List Step := a314 (a487 xs)
def a517 (xs : List Step) : List Step := a425 (a492 xs)
def a518 (xs : List Step) : List Step := a369 (a506 xs)
def a519 (xs : List Step) : List Step := a374 (a504 xs)
def a520 (xs : List Step) : List Step := a481 (a370 xs)
def a521 (xs : List Step) : List Step := a276 (a480 xs)
def a522 (xs : List Step) : List Step := a449 (a503 xs)
def a523 (xs : List Step) : List Step := a495 (a450 xs)
end R32
open R32 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row32 : Row := ⟨32, 8, 1063, 795537, [⟨(16,155430907355250418012028156315),1000000,a493 (a35 (a36 (a463 (a377 (a325 (a67 (a68 (a426 (a363 (a81 (a82 (a83 (a419 [])))))))))))))⟩,
  ⟨(17,152492990980179169768694702299),998305,a493 (a35 (a36 (a463 (a377 (a325 (a67 (a68 (a426 (a513 [])))))))))⟩,
  ⟨(18,149368000051124935810771915039),996509,a493 (a35 (a36 (a463 (a377 (a325 (a67 (a68 (a426 (a513 [])))))))))⟩,
  ⟨(19,146426144404855308790981575714),994812,a493 (a35 (a36 (a463 (a377 (a325 (a67 (a176 (a426 (a513 [])))))))))⟩,
  ⟨(20,143639090061604185460991085219),993204,a493 (a35 (a36 (a463 (a457 (a513 [])))))⟩,
  ⟨(21,140991002025654842382308233210),991676,a493 (a361 (a463 (a457 (a513 []))))⟩,
  ⟨(22,138459341779678277566730474044),990221,a493 (a361 (a463 (a457 (a513 []))))⟩,
  ⟨(23,136051240370303556240743213878),988831,a493 (a361 (a463 (a488 [])))⟩,
  ⟨(24,133749241362644830093849152489),987502,a379 (a371 (a221 (a354 (a246 (a361 (a463 (a488 [])))))))⟩,
  ⟨(25,131534256144000041770666686909),986229,a379 (a371 (a221 (a354 (a246 (a361 (a463 (a488 [])))))))⟩,
  ⟨(26,129416522785679923821234476255),985006,a379 (a371 (a221 (a354 (a246 (a361 (a241 (a421 (a401 (a488 [])))))))))⟩,
  ⟨(27,127380209906742862381012664677),983830,a379 (a371 (a221 (a354 (a246 (a361 (a241 (a421 (a514 []))))))))⟩,
  ⟨(28,125410560835646318483257322150),982698,a379 (a371 (a221 (a354 (a246 (a361 (a241 (a421 (a514 []))))))))⟩,
  ⟨(29,123521782477144665161123299557),981607,a451 (a388 (a361 (a241 (a421 (a514 [])))))⟩,
  ⟨(30,121687851274904596902965939996),980553,a451 (a388 (a361 (a241 (a421 (a514 [])))))⟩,
  ⟨(31,119924253955654447845769185985),979534,a482 (a514 [])⟩,
  ⟨(32,118208640895494383991363914138),978548,a482 (a514 [])⟩,
  ⟨(33,116556394572810752332894382465),977593,a482 (a464 (a416 (a446 (a322 (a458 [])))))⟩,
  ⟨(34,114943439900631868769979892604),976666,a482 (a464 (a416 (a446 (a322 (a458 [])))))⟩,
  ⟨(35,113390355398510068171129156368),975768,a482 (a464 (a416 (a446 (a490 []))))⟩,
  ⟨(36,111869619278246482158197911343),974894,a482 (a464 (a416 (a446 (a490 []))))⟩,
  ⟨(37,110401613789100034359580681029),974045,a505 (a446 (a490 []))⟩,
  ⟨(38,108964396357363510278709733214),973219,a505 (a446 (a490 []))⟩,
  ⟨(39,107574683709840094429409876358),972415,a505 (a180 (a183 (a71 (a290 (a490 [])))))⟩,
  ⟨(40,106212285103242396662676278126),971632,a505 (a180 (a183 (a71 (a290 (a490 [])))))⟩,
  ⟨(41,104882945977519994244049880874),970868,a505 (a180 (a183 (a71 (a290 (a490 [])))))⟩,
  ⟨(42,103593714949799221511519688415),970122,a505 (a459 (a490 []))⟩,
  ⟨(43,102328754813149762665523103594),969395,a505 (a459 (a490 []))⟩,
  ⟨(44,101100158200348179071465364892),968684,a505 (a459 (a428 (a419 [])))⟩,
  ⟨(45,99890877189383428180175644878),967989,a505 (a459 (a428 (a419 [])))⟩,
  ⟨(46,98717795696145812784697477316),967310,a505 (a509 [])⟩,
  ⟨(48,96429731625039845270962251678),965995,a505 (a509 [])⟩,
  ⟨(49,95331382895189957325981200302),965359,a451 (a422 (a466 (a485 (a509 []))))⟩,
  ⟨(50,94245639944338152209197336577),964735,a451 (a422 (a466 (a485 (a509 []))))⟩,
  ⟨(52,92146546192452883930146588433),963524,a451 (a422 (a510 (a509 [])))⟩,
  ⟨(53,91123442257996375262407947615),962936,a451 (a422 (a510 (a509 [])))⟩,
  ⟨(55,89142623173624726257574003884),961793,a451 (a376 (a510 (a509 [])))⟩,
  ⟨(56,88175198364852925544542227873),961237,a451 (a376 (a510 (a509 [])))⟩,
  ⟨(58,86300471331829807061306684243),960155,a451 (a376 (a510 (a417 (a489 []))))⟩,
  ⟨(59,85383505730709772932228004462),959628,a451 (a376 (a510 (a417 (a489 []))))⟩,
  ⟨(61,83634015735536148495853197549),958651,a237 (a511 (a510 (a417 (a428 (a335 (a330 (a254 [])))))))⟩,
  ⟨(62,82783549694380346384482707649),958151,a237 (a511 (a510 (a417 (a428 (a335 (a330 (a254 [])))))))⟩,
  ⟨(64,81140746046708878427575822457),957222,a2 (a511 (a368 (a470 (a416 (a417 (a428 (a335 (a330 (a254 [])))))))))⟩,
  ⟨(66,79566448516480742059323128236),956276,a2 (a511 (a368 (a470 (a416 (a417 (a428 (a335 (a330 (a254 [])))))))))⟩,
  ⟨(68,78059656692607896133471158212),955405,a511 (a368 (a470 (a416 (a504 []))))⟩,
  ⟨(69,77329742749631509247302540701),954957,a511 (a368 (a470 (a416 (a504 []))))⟩,
  ⟨(71,75908099882774038479155556881),954080,a511 (a413 (a470 (a416 (a504 []))))⟩,
  ⟨(73,74553087199785696218129903787),953272,a4 (a234 (a521 (a413 (a470 (a181 (a249 (a62 (a519 []))))))))⟩,
  ⟨(75,73231345158920805985565860259),952444,a4 (a234 (a521 (a413 (a470 (a181 (a249 (a62 (a519 []))))))))⟩,
  ⟨(77,71977619832005963544963211027),951681,a234 (a521 (a413 (a470 (a181 (a310 (a519 []))))))⟩,
  ⟨(79,70749105584165763827654643450),950896,a234 (a521 (a413 (a470 (a181 (a310 (a519 []))))))⟩,
  ⟨(81,69582607696312768833043149774),950172,a6 (a521 (a501 (a181 (a310 (a519 [])))))⟩,
  ⟨(84,67888367676544444789726243026),949100,a521 (a501 (a181 (a310 (a519 []))))⟩,
  ⟨(86,66813160417106840187053959922),948382,a521 (a501 (a443 (a519 [])))⟩,
  ⟨(88,65767215628768862730365807249),947718,a8 (a230 (a480 (a501 (a443 (a519 [])))))⟩,
  ⟨(91,64263401823093894353692235925),946697,a8 (a230 (a480 (a501 (a443 (a447 (a504 []))))))⟩,
  ⟨(93,63301393235453616419110115444),946070,a230 (a480 (a501 (a443 (a447 (a504 [])))))⟩,
  ⟨(95,62367722915996114976171488514),945423,a230 (a480 (a449 (a447 (a504 []))))⟩,
  ⟨(98,61018614622253911685718317991),944512,a10 (a480 (a449 (a447 (a504 []))))⟩,
  ⟨(101,59732310135706347690159126407),943629,a480 (a449 (a447 (a455 (a452 []))))⟩,
  ⟨(103,58897164974904249149336686623),943034,a480 (a449 (a447 (a455 (a452 []))))⟩,
  ⟨(106,57701589373382547397267128745),942195,a12 (a227 (a266 (a507 (a256 (a177 (a496 (a452 [])))))))⟩,
  ⟨(109,56552759187949324612475948283),941380,a227 (a266 (a507 (a256 (a177 (a496 (a444 (a424 [])))))))⟩,
  ⟨(112,55441687085837911118607692377),940587,a14 (a266 (a507 (a256 (a177 (a496 (a444 (a424 [])))))))⟩,
  ⟨(115,54379927266604797059244526684),939788,a14 (a266 (a507 (a256 (a177 (a496 (a497 []))))))⟩,
  ⟨(118,53355541229872201363826818587),939038,a266 (a507 (a256 (a177 (a496 (a497 [])))))⟩,
  ⟨(121,52372977498110749787637270015),938307,a16 (a223 (a507 (a315 (a496 (a497 [])))))⟩,
  ⟨(125,51110515319015481901539981188),937352,a223 (a507 (a315 (a496 (a497 []))))⟩,
  ⟨(128,50207439966373427175956543117),936663,a18 (a507 (a315 (a257 (a176 (a455 (a497 []))))))⟩,
  ⟨(131,49330995855967552761685859766),935965,a18 (a507 (a315 (a257 (a176 (a455 (a497 []))))))⟩,
  ⟨(135,48214698573606597246686672789),935085,a507 (a370 (a455 (a497 [])))⟩,
  ⟨(139,47146922774730262207524948387),934231,a20 (a216 (a251 (a520 (a455 (a448 (a330 (a362 [])))))))⟩,
  ⟨(142,46373715903696095121576542596),933613,a216 (a251 (a520 (a455 (a448 (a330 (a362 []))))))⟩,
  ⟨(146,45384515850116165831405903177),932802,a22 (a251 (a520 (a455 (a448 (a429 [])))))⟩,
  ⟨(150,44432044933344281269622774267),932014,a251 (a520 (a455 (a448 (a429 []))))⟩,
  ⟨(154,43522188301835584023017627994),931247,a24 (a214 (a520 (a262 (a326 (a486 (a448 (a429 [])))))))⟩,
  ⟨(158,42643474894727652201280886186),930500,a214 (a520 (a262 (a326 (a486 (a448 (a429 []))))))⟩,
  ⟨(163,41596867524665535048141059619),929588,a26 (a520 (a262 (a326 (a486 (a336 (a137 (a211 (a429 []))))))))⟩,
  ⟨(167,40792947320068812965637450158),928884,a520 (a262 (a326 (a486 (a336 (a137 (a211 (a429 [])))))))⟩,
  ⟨(172,39832223911913316206491293735),928022,a27 (a264 (a376 (a508 (a184 (a486 (a336 (a137 (a211 (a429 [])))))))))⟩,
  ⟨(176,39092409542290009392906775166),927355,a264 (a376 (a508 (a184 (a486 (a336 (a137 (a211 (a429 []))))))))⟩,
  ⟨(181,38207290189920310174277374263),926538,a210 (a376 (a508 (a184 (a486 (a383 (a429 []))))))⟩,
  ⟨(186,37371754935844972872061567402),925763,a29 (a376 (a508 (a184 (a486 (a502 [])))))⟩,
  ⟨(191,36558595581840621750384598339),924991,a376 (a508 (a184 (a486 (a502 []))))⟩,
  ⟨(196,35782429813160798087287091632),924239,a422 (a508 (a271 (a486 (a502 []))))⟩,
  ⟨(201,35039982244749545987353987592),923524,a246 (a311 (a508 (a271 (a486 (a502 [])))))⟩,
  ⟨(207,34187646964386170364096117296),922667,a32 (a204 (a311 (a508 (a271 (a273 (a418 (a502 [])))))))⟩,
  ⟨(212,33505428889462707484634345387),921990,a204 (a311 (a508 (a271 (a273 (a418 (a502 []))))))⟩,
  ⟨(218,32725952121572069964177406396),921162,a204 (a311 (a508 (a271 (a273 (a418 (a491 []))))))⟩,
  ⟨(224,31979541972647168994030230243),920403,a311 (a522 (a418 (a491 [])))⟩,
  ⟨(230,31265691971167251491989209741),919620,a311 (a522 (a418 (a491 [])))⟩,
  ⟨(236,30583228691446993214677049989),918902,a213 (a241 (a522 (a145 (a418 (a491 [])))))⟩,
  ⟨(243,29823144687481295013411412050),918038,a213 (a241 (a522 (a145 (a418 (a491 [])))))⟩,
  ⟨(249,29202061527271249723248833844),917359,a241 (a522 (a145 (a200 (a479 (a491 [])))))⟩,
  ⟨(256,28505941894058641429267454948),916540,a241 (a522 (a145 (a200 (a479 (a491 [])))))⟩,
  ⟨(263,27847653285530248970433754903),915771,a198 (a449 (a370 (a373 (a327 (a278 (a479 (a491 [])))))))⟩,
  ⟨(270,27215364395516225127047060474),915023,a39 (a449 (a370 (a373 (a327 (a278 (a479 (a491 [])))))))⟩,
  ⟨(277,26609903330542240048660446127),914307,a368 (a412 (a370 (a373 (a327 (a278 (a479 (a456 (a475 []))))))))⟩,
  ⟨(285,25949227911234968385447838152),913493,a41 (a194 (a244 (a495 (a370 (a373 (a327 (a278 (a479 (a456 (a475 []))))))))))⟩,
  ⟨(293,25323924305788504719331538441),912679,a41 (a194 (a244 (a495 (a370 (a373 (a327 (a278 (a233 (a281 (a312 (a456 (a475 []))))))))))))⟩,
  ⟨(300,24801270271618540368252227304),912009,a194 (a244 (a523 (a281 (a312 (a456 (a475 []))))))⟩,
  ⟨(309,24154825624283831395222399954),911164,a43 (a244 (a523 (a281 (a312 (a456 (a475 []))))))⟩,
  ⟨(317,23610035316216181482384749719),910436,a244 (a523 (a337 (a79 (a195 (a460 (a199 (a475 [])))))))⟩,
  ⟨(325,23086318349353251905796162756),909727,a192 (a523 (a337 (a79 (a195 (a460 (a199 (a475 [])))))))⟩,
  ⟨(334,22530136842224399192551386069),908959,a45 (a523 (a337 (a79 (a195 (a512 [])))))⟩,
  ⟨(343,21993935767752028697589867951),908202,a523 (a337 (a79 (a195 (a512 []))))⟩,
  ⟨(353,21428116950440695466278985768),907381,a191 (a412 (a450 (a337 (a288 (a195 (a512 []))))))⟩,
  ⟨(362,20946015016657357948939197242),906675,a47 (a412 (a506 (a80 (a512 []))))⟩,
  ⟨(372,20429227082805327676948740137),905898,a412 (a506 (a80 (a512 [])))⟩,
  ⟨(382,19939032707917263678234097426),905143,a405 (a309 (a518 (a291 (a512 []))))⟩,
  ⟨(392,19470899725150014597625738485),904417,a263 (a309 (a518 (a291 (a512 []))))⟩,
  ⟨(403,18981572198557088564050326023),903637,a50 (a118 (a309 (a518 (a291 (a460 (a432 []))))))⟩,
  ⟨(414,18512608008436514849218831994),902871,a118 (a309 (a518 (a291 (a460 (a432 [])))))⟩,
  ⟨(425,18068431442992837783273139634),902133,a309 (a518 (a343 (a81 (a203 (a423 (a432 []))))))⟩,
  ⟨(436,17642228876656938492788008423),901415,a52 (a201 (a248 (a518 (a343 (a81 (a203 (a423 (a432 []))))))))⟩,
  ⟨(448,17201502054231673824249542158),900651,a201 (a248 (a518 (a343 (a81 (a203 (a499 (a432 [])))))))⟩,
  ⟨(460,16781085347630545707716583943),899907,a53 (a248 (a518 (a343 (a294 (a203 (a499 (a432 [])))))))⟩,
  ⟨(473,16345608692436113266223814730),899122,a248 (a518 (a343 (a294 (a203 (a499 (a432 []))))))⟩,
  ⟨(485,15963953255563167736178146005),898418,a185 (a369 (a483 (a82 (a499 (a432 [])))))⟩,
  ⟨(499,15538659009940712711278812297),897623,a55 (a369 (a483 (a82 (a499 (a432 [])))))⟩,
  ⟨(512,15164697248448112368353247637),896880,a55 (a369 (a483 (a82 (a499 (a161 (a432 []))))))⟩,
  ⟨(526,14777640102897726685673842585),896141,a333 (a443 (a483 (a82 (a499 (a161 (a432 []))))))⟩,
  ⟨(540,14411725345913995190629130873),895409,a187 (a443 (a515 (a461 (a161 (a432 [])))))⟩,
  ⟨(555,14036804117335402724334117896),894645,a57 (a443 (a515 (a461 (a161 (a432 [])))))⟩,
  ⟨(570,13682407493752565993958457397),893876,a57 (a443 (a515 (a461 (a161 (a392 (a393 (a348 [])))))))⟩,
  ⟨(585,13341238341588893834170732072),893147,a443 (a515 (a461 (a161 (a392 (a393 (a348 []))))))⟩,
  ⟨(601,12997466396599224752955857540),892394,a181 (a310 (a515 (a433 (a500 []))))⟩,
  ⟨(617,12669037622083341240502225680),891663,a59 (a310 (a515 (a433 (a500 []))))⟩,
  ⟨(634,12337954145881151052824950396),890905,a310 (a483 (a352 (a303 (a205 (a270 (a500 []))))))⟩,
  ⟨(651,12022818216061534762296938432),890168,a179 (a209 (a483 (a352 (a303 (a205 (a410 (a500 [])))))))⟩,
  ⟨(668,11722374549573619235798772790),889456,a61 (a209 (a483 (a352 (a303 (a205 (a410 (a500 [])))))))⟩,
  ⟨(686,11419263072703749895642131842),888715,a209 (a483 (a397 (a84 (a410 (a500 [])))))⟩,
  ⟨(705,11114263923323604195101837180),887958,a62 (a483 (a397 (a84 (a410 (a500 [])))))⟩,
  ⟨(724,10825146369591582433450267035),887218,a483 (a397 (a84 (a410 (a467 (a434 [])))))⟩,
  ⟨(744,10534558612865298172654609002),886463,a364 (a258 (a314 (a415 (a420 (a397 (a84 (a410 (a467 (a434 [])))))))))⟩,
  ⟨(764,10259686502298683137082370935),885729,a212 (a258 (a516 (a222 (a467 (a434 [])))))⟩,
  ⟨(784,9997958370398204598911388217),885015,a64 (a258 (a516 (a222 (a517 []))))⟩,
  ⟨(806,9722415894168542189698321554),884248,a258 (a516 (a222 (a517 [])))⟩,
  ⟨(827,9473717818098604748318151003),883537,a177 (a516 (a171 (a222 (a517 []))))⟩,
  ⟨(850,9213754090204862849943223872),882782,a66 (a516 (a171 (a222 (a517 []))))⟩,
  ⟨(873,8967342953804382400411393406),882043,a516 (a411 (a517 []))⟩,
  ⟨(896,8732011096493057297415108955),881328,a178 (a253 (a487 (a411 (a517 []))))⟩,
  ⟨(920,8499538505592834118135937941),880601,a98 (a253 (a487 (a411 (a425 (a173 (a492 []))))))⟩,
  ⟨(945,8267994493943242629479316159),879863,a253 (a487 (a411 (a425 (a173 (a492 [])))))⟩,
  ⟨(971,8040502207907672003846877981),879116,a176 (a487 (a411 (a174 (a425 (a173 (a492 []))))))⟩,
  ⟨(997,7824448416424166387709467226),878393,a97 (a487 (a411 (a174 (a425 (a173 (a468 (a279 (a175 (a349 (a434 []))))))))))⟩]⟩

namespace R33
def a0 (xs : List Step) : List Step := ⟨1,978072,(16,17207651620564564305358970)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,976220,(17,16772363504647735760667251)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974478,(18,16362112172505119665678371)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972833,(19,15974239117994224070330044)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971275,(20,15606104046912929037667196)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,969795,(21,15255859775357150424743108)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968387,(22,14921821541700740912505703)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967042,(23,14602812750583292326338030)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,965757,(24,14296010566403879122463231)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,964526,(25,14002734837331190125544083)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,963344,(26,13721127757546320094282018)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,962209,(27,13449778125313168789466917)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,961116,(28,13189314565824980334376869)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,960063,(29,12941865676982835888538620)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,959046,(30,12704185024116333963954831)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,958064,(31,12476405713681393616060515)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,957114,(32,12258880223862554698904188)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,956194,(33,12049228203119749887800753)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,955302,(34,11848902106310860056375592)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,954437,(35,11655762925687411718332385)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,953597,(36,11469847368002656672562484)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,952781,(37,11290506388996606051142282)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,951987,(38,11117475766520765541172544)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,951215,(39,10950558429071559337404379)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,950463,(40,10789411488297316170543562)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,949730,(41,10632527001423600287120596)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,949015,(42,10482488570738763382531422)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,948317,(43,10335559141655408159765109)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,947636,(44,10194658614491417113089717)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,946971,(45,10056703193561063560570510)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,946321,(46,9923049288404053150823115)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,945063,(48,9667943879335789539660534)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,943858,(50,9426925178037732312011931)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,942702,(52,9198808959208907920046132)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,942141,(53,9088937881923227426430218)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,941051,(55,8878079352977601627747224)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,940521,(56,8775665600799367721195231)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,939490,(58,8580027696416091270340562)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,938989,(59,8485441613969718001467413)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,938011,(61,8302308759829514505088698)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,936605,(64,8043308962541312982987728)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,935704,(66,7880417255892230775018190)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,934832,(68,7723417729655454232988374)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,933572,(71,7500424632284965283346635)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,932761,(73,7359417333756606589039814)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,931974,(75,7222739061198636474584259)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,931208,(77,7092013748023321009823729)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,930462,(79,6965330495961231090139274)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,929735,(81,6843153479178490625456654)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,928679,(84,6668514610563819541355825)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,927330,(88,6449876628624387108446522)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,926359,(91,6293648282957806911370236)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,925115,(95,6098273628501004728142835)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,924216,(98,5959350178626556586171440)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,923346,(101,5826160470503645361545904)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,921953,(106,5616655187823800447116314)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,921149,(109,5498505299616609251542665)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,919608,(115,5274439257432526499086318)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,918147,(121,5067870883026942181433677)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,917215,(125,4938828768928030698248549)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,915872,(131,4756255488512570488982529)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,915011,(135,4641103653581393744751600)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,914177,(139,4531849306009200166468853)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,912774,(146,4351348482744468769093976)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,912004,(150,4253858785210768325411524)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,910524,(158,4071218732175309158484680)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,909638,(163,3964006586419410407946253)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,908112,(172,3784090672358594010381836)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,906665,(181,3618901936360783272223344)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,905143,(191,3450424559600417483393764)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,903701,(201,3295871853147718193375676)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,902870,(207,3209448501183596010692999)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,901411,(218,3061183654950685609030500)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,900646,(224,2985362476062659027252967)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,899179,(236,2844153108272705566475528)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,898358,(243,2767433653154778133010705)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,896896,(256,2634902747265770000622368)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,896140,(263,2568649015498238435505557)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,894689,(277,2444673348643207590781331)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,893893,(285,2378485935568696282960669)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,892461,(300,2263375741196291085141824)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,891637,(309,2199388770925465228879356)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,890232,(325,2093080128617814426445529)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,888733,(343,1984551750864492615154871)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,886482,(372,1830025764108004698887874)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,885033,(392,1735732855523249699777382)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,883524,(414,1641819624557899778810521)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,882095,(436,1556720474626525247096326)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,880619,(460,1472553666223775106967327)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,879164,(485,1393295327574607870530581)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,877677,(512,1315847085355421189637812)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,876218,(540,1243350477427864282710102)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,874739,(570,1172974317573632389513642)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,873292,(601,1107517803420472514278421)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,870413,(334,2037595670961810174320575)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,868909,(353,1928615913600717503594545)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨2,866068,(392,1735732855523249699777382)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨2,863194,(436,1556720474626525247096326)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨2,860326,(485,1393295327574607870530581)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨2,857442,(540,1243350477427864282710102)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,854579,(601,1107517803420472514278421)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨3,851603,(448,1513447290176126947753534)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨3,848056,(512,1315847085355421189637812)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨3,845217,(570,1172974317573632389513642)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨3,842411,(634,1044661105274098034029585)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨4,839069,(540,1243350477427864282710102)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨4,835581,(617,1076293953928050179284127)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨4,830020,(764,848317267865902179472422)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨5,824936,(744,874253841974654157395386)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨6,818908,(784,823687559589550787966837)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨7,810908,(920,684341103306774818606363)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨8,805506,(997,621671866461217709500597)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨13,793377,(997,621671866461217709500597)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨21,781575,(997,621671866461217709500597)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,920368,(112,5384070496145478239342251)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,937534,(62,8214472398531257792887065)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,887936,(353,1928615913600717503594545)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨4,832818,(686,957372759689694785518488)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,918868,(118,5169286830603292515042428)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,927997,(86,6556682516514255695806012)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,944454,(49,9546364964700118937409761)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,922780,(103,5740868528555432397106813)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,908949,(167,3882358858145866138045250)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,911254,(154,4160841183753579095046160)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨2,867487,(372,1830025764108004698887874)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨6,814824,(920,684341103306774818606363)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,905894,(186,3532785329167324207395587)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,934406,(69,7648055286417222329393676)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,864592,(414,1641819624557899778810521)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,913567,(142,4452629266024581382877069)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,916535,(128,4845810669321750019480048)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,925730,(93,6194462997589688254774393)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,907459,(176,3709405256756007131780660)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨2,861750,(460,1472553666223775106967327)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,904412,(196,3371865463684625682481928)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨3,849493,(485,1393295327574607870530581)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨11,797529,(997,621671866461217709500597)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,902197,(212,3140283639210288188380494)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨2,858870,(512,1315847085355421189637812)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,899903,(230,2912881647516594324877631)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨5,822214,(827,774848506115084768082082)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,897673,(249,2705009495641781631546276)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,855995,(570,1172974317573632389513642)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨2,871835,(317,2144859006754515168727943)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,895405,(270,2505008910702877797842651)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,893120,(293,2315963263053961754004748)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,889472,(334,2037595670961810174320575)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨5,827031,(686,957372759689694785518488)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,890925,(317,2144859006754515168727943)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,887237,(362,1880599419627797072537529)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,884268,(403,1687360516555268675262349)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨4,836973,(585,1140573698117159393092002)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,885748,(382,1781600641038354951897322)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨3,846647,(540,1243350477427864282710102)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,881347,(448,1513447290176126947753534)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,882800,(425,1598072424436720261067088)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨9,802546,(997,621671866461217709500597)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨17,786754,(997,621671866461217709500597)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨3,843820,(601,1107517803420472514278421)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,879853,(473,1430220575994778881765920)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,878383,(499,1352024485439911122259564)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨3,853006,(425,1598072424436720261067088)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,876938,(526,1278571059313972609660856)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,875468,(555,1207250519026624451529564)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨3,841037,(668,986163065113313183975727)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,874029,(585,1140573698117159393092002)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨6,816842,(850,750642088714516193000511)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨7,808874,(997,621671866461217709500597)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨2,869690,(343,1984551750864492615154871)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨4,834182,(651,1014787846019885467073687)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨2,871156,(325,2093080128617814426445529)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨4,831416,(724,901403755296663483283324)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨3,850899,(460,1472553666223775106967327)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨2,868226,(362,1880599419627797072537529)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,865320,(403,1687360516555268675262349)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,866768,(382,1781600641038354951897322)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨2,862462,(448,1513447290176126947753534)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,863883,(425,1598072424436720261067088)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,860999,(473,1430220575994778881765920)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨2,859561,(499,1352024485439911122259564)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,823587,(784,823687559589550787966837)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,858147,(526,1278571059313972609660856)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨2,856709,(555,1207250519026624451529564)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨7,812916,(850,750642088714516193000511)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨5,828385,(651,1014787846019885467073687)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨4,838351,(555,1207250519026624451529564)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨6,820249,(744,874253841974654157395386)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨10,799908,(997,621671866461217709500597)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨15,789837,(997,621671866461217709500597)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,855300,(585,1140573698117159393092002)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨3,852325,(436,1556720474626525247096326)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨3,850159,(473,1430220575994778881765920)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨3,848738,(499,1352024485439911122259564)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨3,847342,(526,1278571059313972609660856)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨3,845922,(555,1207250519026624451529564)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨5,826325,(705,928747738472749601552795)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨3,844531,(585,1140573698117159393092002)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨8,806855,(945,662904531693845407678869)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨3,843127,(617,1076293953928050179284127)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨3,841715,(651,1014787846019885467073687)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨12,795364,(997,621671866461217709500597)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨4,839758,(526,1278571059313972609660856)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,837653,(570,1172974317573632389513642)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨1,872576,(617,1076293953928050179284127)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨1,871835,(634,1044661105274098034029585)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨6,818200,(806,798116944708034209284676)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨1,871114,(651,1014787846019885467073687)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨1,870413,(668,986163065113313183975727)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨4,836268,(601,1107517803420472514278421)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨4,834872,(634,1044661105274098034029585)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨1,869690,(686,957372759689694785518488)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨1,868948,(705,928747738472749601552795)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨6,816160,(873,727844565397492547395737)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨1,868226,(724,901403755296663483283324)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨1,867487,(744,874253841974654157395386)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨1,866768,(764,848317267865902179472422)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨1,866068,(784,823687559589550787966837)⟩ :: xs
def a217 (xs : List Step) : List Step := ⟨1,865320,(806,798116944708034209284676)⟩ :: xs
def a218 (xs : List Step) : List Step := ⟨1,864624,(827,774848506115084768082082)⟩ :: xs
def a219 (xs : List Step) : List Step := ⟨2,853878,(617,1076293953928050179284127)⟩ :: xs
def a220 (xs : List Step) : List Step := ⟨2,853153,(634,1044661105274098034029585)⟩ :: xs
def a221 (xs : List Step) : List Step := ⟨4,833510,(668,986163065113313183975727)⟩ :: xs
def a222 (xs : List Step) : List Step := ⟨4,832107,(705,928747738472749601552795)⟩ :: xs
def a223 (xs : List Step) : List Step := a83 (a116 xs)
def a224 (xs : List Step) : List Step := a80 (a81 xs)
def a225 (xs : List Step) : List Step := a78 (a79 xs)
def a226 (xs : List Step) : List Step := a76 (a77 xs)
def a227 (xs : List Step) : List Step := a74 (a75 xs)
def a228 (xs : List Step) : List Step := a72 (a73 xs)
def a229 (xs : List Step) : List Step := a70 (a71 xs)
def a230 (xs : List Step) : List Step := a65 (a66 xs)
def a231 (xs : List Step) : List Step := a63 (a64 xs)
def a232 (xs : List Step) : List Step := a61 (a62 xs)
def a233 (xs : List Step) : List Step := a122 (a67 xs)
def a234 (xs : List Step) : List Step := a126 (a69 xs)
def a235 (xs : List Step) : List Step := a58 (a59 xs)
def a236 (xs : List Step) : List Step := a136 (a112 xs)
def a237 (xs : List Step) : List Step := a114 (a57 xs)
def a238 (xs : List Step) : List Step := a55 (a56 xs)
def a239 (xs : List Step) : List Step := a125 (a110 xs)
def a240 (xs : List Step) : List Step := a93 (a143 xs)
def a241 (xs : List Step) : List Step := a53 (a54 xs)
def a242 (xs : List Step) : List Step := a135 (a102 xs)
def a243 (xs : List Step) : List Step := a132 (a68 xs)
def a244 (xs : List Step) : List Step := a82 (a146 xs)
def a245 (xs : List Step) : List Step := a149 (a84 xs)
def a246 (xs : List Step) : List Step := a85 (a150 xs)
def a247 (xs : List Step) : List Step := a94 (a95 xs)
def a248 (xs : List Step) : List Step := a117 (a107 xs)
def a249 (xs : List Step) : List Step := a50 (a51 xs)
def a250 (xs : List Step) : List Step := a124 (a96 xs)
def a251 (xs : List Step) : List Step := a151 (a106 xs)
def a252 (xs : List Step) : List Step := a48 (a49 xs)
def a253 (xs : List Step) : List Step := a154 (a88 xs)
def a254 (xs : List Step) : List Step := a128 (a97 xs)
def a255 (xs : List Step) : List Step := a46 (a47 xs)
def a256 (xs : List Step) : List Step := a130 (a60 xs)
def a257 (xs : List Step) : List Step := a104 (a105 xs)
def a258 (xs : List Step) : List Step := a86 (a155 xs)
def a259 (xs : List Step) : List Step := a111 (a156 xs)
def a260 (xs : List Step) : List Step := a44 (a45 xs)
def a261 (xs : List Step) : List Step := a91 (a92 xs)
def a262 (xs : List Step) : List Step := a157 (a113 xs)
def a263 (xs : List Step) : List Step := a100 (a101 xs)
def a264 (xs : List Step) : List Step := a133 (a98 xs)
def a265 (xs : List Step) : List Step := a147 (a108 xs)
def a266 (xs : List Step) : List Step := a41 (a42 xs)
def a267 (xs : List Step) : List Step := a159 (a89 xs)
def a268 (xs : List Step) : List Step := a140 (a109 xs)
def a269 (xs : List Step) : List Step := a160 (a90 xs)
def a270 (xs : List Step) : List Step := a38 (a39 xs)
def a271 (xs : List Step) : List Step := a115 (a40 xs)
def a272 (xs : List Step) : List Step := a138 (a99 xs)
def a273 (xs : List Step) : List Step := a36 (a37 xs)
def a274 (xs : List Step) : List Step := a34 (a35 xs)
def a275 (xs : List Step) : List Step := a131 (a52 xs)
def a276 (xs : List Step) : List Step := a32 (a33 xs)
def a277 (xs : List Step) : List Step := a153 (a103 xs)
def a278 (xs : List Step) : List Step := a30 (a31 xs)
def a279 (xs : List Step) : List Step := a127 (a43 xs)
def a280 (xs : List Step) : List Step := a28 (a29 xs)
def a281 (xs : List Step) : List Step := a26 (a27 xs)
def a282 (xs : List Step) : List Step := a24 (a25 xs)
def a283 (xs : List Step) : List Step := a21 (a22 xs)
def a284 (xs : List Step) : List Step := a19 (a20 xs)
def a285 (xs : List Step) : List Step := a17 (a18 xs)
def a286 (xs : List Step) : List Step := a15 (a16 xs)
def a287 (xs : List Step) : List Step := a13 (a14 xs)
def a288 (xs : List Step) : List Step := a182 (a142 xs)
def a289 (xs : List Step) : List Step := a11 (a12 xs)
def a290 (xs : List Step) : List Step := a9 (a10 xs)
def a291 (xs : List Step) : List Step := a7 (a8 xs)
def a292 (xs : List Step) : List Step := a5 (a6 xs)
def a293 (xs : List Step) : List Step := a161 (a190 xs)
def a294 (xs : List Step) : List Step := a172 (a191 xs)
def a295 (xs : List Step) : List Step := a3 (a4 xs)
def a296 (xs : List Step) : List Step := a196 (a158 xs)
def a297 (xs : List Step) : List Step := a1 (a2 xs)
def a298 (xs : List Step) : List Step := a167 (a197 xs)
def a299 (xs : List Step) : List Step := a199 (a164 xs)
def a300 (xs : List Step) : List Step := a185 (a202 xs)
def a301 (xs : List Step) : List Step := a230 (a233 xs)
def a302 (xs : List Step) : List Step := a231 (a123 xs)
def a303 (xs : List Step) : List Step := a238 (a237 xs)
def a304 (xs : List Step) : List Step := a118 (a235 xs)
def a305 (xs : List Step) : List Step := a243 (a234 xs)
def a306 (xs : List Step) : List Step := a134 (a229 xs)
def a307 (xs : List Step) : List Step := a244 (a223 xs)
def a308 (xs : List Step) : List Step := a137 (a228 xs)
def a309 (xs : List Step) : List Step := a139 (a227 xs)
def a310 (xs : List Step) : List Step := a141 (a226 xs)
def a311 (xs : List Step) : List Step := a145 (a224 xs)
def a312 (xs : List Step) : List Step := a144 (a225 xs)
def a313 (xs : List Step) : List Step := a232 (a129 xs)
def a314 (xs : List Step) : List Step := a152 (a246 xs)
def a315 (xs : List Step) : List Step := a241 (a121 xs)
def a316 (xs : List Step) : List Step := a87 (a253 xs)
def a317 (xs : List Step) : List Step := a255 (a252 xs)
def a318 (xs : List Step) : List Step := a119 (a249 xs)
def a319 (xs : List Step) : List Step := a250 (a254 xs)
def a320 (xs : List Step) : List Step := a90 (a261 xs)
def a321 (xs : List Step) : List Step := a267 (a269 xs)
def a322 (xs : List Step) : List Step := a271 (a266 xs)
def a323 (xs : List Step) : List Step := a273 (a270 xs)
def a324 (xs : List Step) : List Step := a162 (a91 xs)
def a325 (xs : List Step) : List Step := a163 (a92 xs)
def a326 (xs : List Step) : List Step := a264 (a272 xs)
def a327 (xs : List Step) : List Step := a88 (a89 xs)
def a328 (xs : List Step) : List Step := a276 (a274 xs)
def a329 (xs : List Step) : List Step := a103 (a257 xs)
def a330 (xs : List Step) : List Step := a242 (a277 xs)
def a331 (xs : List Step) : List Step := a279 (a260 xs)
def a332 (xs : List Step) : List Step := a165 (a240 xs)
def a333 (xs : List Step) : List Step := a280 (a278 xs)
def a334 (xs : List Step) : List Step := a85 (a86 xs)
def a335 (xs : List Step) : List Step := a94 (a168 xs)
def a336 (xs : List Step) : List Step := a171 (a107 xs)
def a337 (xs : List Step) : List Step := a106 (a248 xs)
def a338 (xs : List Step) : List Step := a251 (a169 xs)
def a339 (xs : List Step) : List Step := a282 (a281 xs)
def a340 (xs : List Step) : List Step := a239 (a111 xs)
def a341 (xs : List Step) : List Step := a265 (a268 xs)
def a342 (xs : List Step) : List Step := a104 (a164 xs)
def a343 (xs : List Step) : List Step := a283 (a23 xs)
def a344 (xs : List Step) : List Step := a95 (a173 xs)
def a345 (xs : List Step) : List Step := a259 (a236 xs)
def a346 (xs : List Step) : List Step := a124 (a175 xs)
def a347 (xs : List Step) : List Step := a96 (a174 xs)
def a348 (xs : List Step) : List Step := a285 (a284 xs)
def a349 (xs : List Step) : List Step := a93 (a247 xs)
def a350 (xs : List Step) : List Step := a128 (a177 xs)
def a351 (xs : List Step) : List Step := a97 (a176 xs)
def a352 (xs : List Step) : List Step := a100 (a161 xs)
def a353 (xs : List Step) : List Step := a133 (a178 xs)
def a354 (xs : List Step) : List Step := a98 (a179 xs)
def a355 (xs : List Step) : List Step := a287 (a286 xs)
def a356 (xs : List Step) : List Step := a108 (a109 xs)
def a357 (xs : List Step) : List Step := a138 (a181 xs)
def a358 (xs : List Step) : List Step := a99 (a288 xs)
def a359 (xs : List Step) : List Step := a125 (a183 xs)
def a360 (xs : List Step) : List Step := a290 (a289 xs)
def a361 (xs : List Step) : List Step := a112 (a113 xs)
def a362 (xs : List Step) : List Step := a180 (a140 xs)
def a363 (xs : List Step) : List Step := a142 (a263 xs)
def a364 (xs : List Step) : List Step := a188 (a262 xs)
def a365 (xs : List Step) : List Step := a101 (a172 xs)
def a366 (xs : List Step) : List Step := a292 (a291 xs)
def a367 (xs : List Step) : List Step := a105 (a185 xs)
def a368 (xs : List Step) : List Step := a294 (a135 xs)
def a369 (xs : List Step) : List Step := a192 (a102 xs)
def a370 (xs : List Step) : List Step := a193 (a153 xs)
def a371 (xs : List Step) : List Step := a110 (a167 xs)
def a372 (xs : List Step) : List Step := a184 (a147 xs)
def a373 (xs : List Step) : List Step := a297 (a295 xs)
def a374 (xs : List Step) : List Step := a296 (a198 xs)
def a375 (xs : List Step) : List Step := a68 (a69 xs)
def a376 (xs : List Step) : List Step := a187 (a136 xs)
def a377 (xs : List Step) : List Step := a299 (a201 xs)
def a378 (xs : List Step) : List Step := a302 (a301 xs)
def a379 (xs : List Step) : List Step := a303 (a304 xs)
def a380 (xs : List Step) : List Step := a305 (a306 xs)
def a381 (xs : List Step) : List Step := a308 (a309 xs)
def a382 (xs : List Step) : List Step := a148 (a307 xs)
def a383 (xs : List Step) : List Step := a312 (a311 xs)
def a384 (xs : List Step) : List Step := a245 (a314 xs)
def a385 (xs : List Step) : List Step := a256 (a313 xs)
def a386 (xs : List Step) : List Step := a258 (a316 xs)
def a387 (xs : List Step) : List Step := a317 (a318 xs)
def a388 (xs : List Step) : List Step := a321 (a324 xs)
def a389 (xs : List Step) : List Step := a323 (a322 xs)
def a390 (xs : List Step) : List Step := a275 (a315 xs)
def a391 (xs : List Step) : List Step := a87 (a327 xs)
def a392 (xs : List Step) : List Step := a319 (a326 xs)
def a393 (xs : List Step) : List Step := a325 (a332 xs)
def a394 (xs : List Step) : List Step := a84 (a334 xs)
def a395 (xs : List Step) : List Step := a120 (a328 xs)
def a396 (xs : List Step) : List Step := a329 (a337 xs)
def a397 (xs : List Step) : List Step := a117 (a336 xs)
def a398 (xs : List Step) : List Step := a339 (a333 xs)
def a399 (xs : List Step) : List Step := a330 (a158 xs)
def a400 (xs : List Step) : List Step := a170 (a335 xs)
def a401 (xs : List Step) : List Step := a224 (a82 xs)
def a402 (xs : List Step) : List Step := a346 (a347 xs)
def a403 (xs : List Step) : List Step := a345 (a262 xs)
def a404 (xs : List Step) : List Step := a348 (a343 xs)
def a405 (xs : List Step) : List Step := a320 (a349 xs)
def a406 (xs : List Step) : List Step := a350 (a351 xs)
def a407 (xs : List Step) : List Step := a353 (a354 xs)
def a408 (xs : List Step) : List Step := a226 (a225 xs)
def a409 (xs : List Step) : List Step := a357 (a358 xs)
def a410 (xs : List Step) : List Step := a99 (a263 xs)
def a411 (xs : List Step) : List Step := a240 (a247 xs)
def a412 (xs : List Step) : List Step := a166 (a359 xs)
def a413 (xs : List Step) : List Step := a228 (a227 xs)
def a414 (xs : List Step) : List Step := a360 (a355 xs)
def a415 (xs : List Step) : List Step := a340 (a236 xs)
def a416 (xs : List Step) : List Step := a248 (a341 xs)
def a417 (xs : List Step) : List Step := a362 (a186 xs)
def a418 (xs : List Step) : List Step := a142 (a352 xs)
def a419 (xs : List Step) : List Step := a342 (a105 xs)
def a420 (xs : List Step) : List Step := a189 (a100 xs)
def a421 (xs : List Step) : List Step := a367 (a338 xs)
def a422 (xs : List Step) : List Step := a293 (a101 xs)
def a423 (xs : List Step) : List Step := a239 (a167 xs)
def a424 (xs : List Step) : List Step := a368 (a369 xs)
def a425 (xs : List Step) : List Step := a370 (a194 xs)
def a426 (xs : List Step) : List Step := a60 (a232 xs)
def a427 (xs : List Step) : List Step := a363 (a242 xs)
def a428 (xs : List Step) : List Step := a372 (a195 xs)
def a429 (xs : List Step) : List Step := a43 (a260 xs)
def a430 (xs : List Step) : List Step := a97 (a98 xs)
def a431 (xs : List Step) : List Step := a259 (a187 xs)
def a432 (xs : List Step) : List Step := a373 (a366 xs)
def a433 (xs : List Step) : List Step := a257 (a251 xs)
def a434 (xs : List Step) : List Step := a184 (a265 xs)
def a435 (xs : List Step) : List Step := a110 (a298 xs)
def a436 (xs : List Step) : List Step := a103 (a374 xs)
def a437 (xs : List Step) : List Step := a375 (a229 xs)
def a438 (xs : List Step) : List Step := a111 (a361 xs)
def a439 (xs : List Step) : List Step := a376 (a200 xs)
def a440 (xs : List Step) : List Step := a112 (a364 xs)
def a441 (xs : List Step) : List Step := a108 (a268 xs)
def a442 (xs : List Step) : List Step := a68 (a234 xs)
def a443 (xs : List Step) : List Step := a104 (a377 xs)
def a444 (xs : List Step) : List Step := a231 (a230 xs)
def a445 (xs : List Step) : List Step := a52 (a241 xs)
def a446 (xs : List Step) : List Step := a165 (a93 xs)
def a447 (xs : List Step) : List Step := a381 (a310 xs)
def a448 (xs : List Step) : List Step := a385 (a378 xs)
def a449 (xs : List Step) : List Step := a383 (a382 xs)
def a450 (xs : List Step) : List Step := a384 (a386 xs)
def a451 (xs : List Step) : List Step := a390 (a379 xs)
def a452 (xs : List Step) : List Step := a331 (a387 xs)
def a453 (xs : List Step) : List Step := a388 (a393 xs)
def a454 (xs : List Step) : List Step := a394 (a391 xs)
def a455 (xs : List Step) : List Step := a395 (a389 xs)
def a456 (xs : List Step) : List Step := a344 (a402 xs)
def a457 (xs : List Step) : List Step := a404 (a398 xs)
def a458 (xs : List Step) : List Step := a401 (a223 xs)
def a459 (xs : List Step) : List Step := a406 (a407 xs)
def a460 (xs : List Step) : List Step := a411 (a392 xs)
def a461 (xs : List Step) : List Step := a396 (a356 xs)
def a462 (xs : List Step) : List Step := a413 (a408 xs)
def a463 (xs : List Step) : List Step := a415 (a113 xs)
def a464 (xs : List Step) : List Step := a417 (a109 xs)
def a465 (xs : List Step) : List Step := a399 (a419 xs)
def a466 (xs : List Step) : List Step := a410 (a102 xs)
def a467 (xs : List Step) : List Step := a409 (a420 xs)
def a468 (xs : List Step) : List Step := a421 (a397 xs)
def a469 (xs : List Step) : List Step := a166 (a423 xs)
def a470 (xs : List Step) : List Step := a422 (a424 xs)
def a471 (xs : List Step) : List Step := a412 (a371 xs)
def a472 (xs : List Step) : List Step := a340 (a361 xs)
def a473 (xs : List Step) : List Step := a428 (a108 xs)
def a474 (xs : List Step) : List Step := a405 (a319 xs)
def a475 (xs : List Step) : List Step := a431 (a236 xs)
def a476 (xs : List Step) : List Step := a432 (a414 xs)
def a477 (xs : List Step) : List Step := a433 (a416 xs)
def a478 (xs : List Step) : List Step := a239 (a403 xs)
def a479 (xs : List Step) : List Step := a418 (a101 xs)
def a480 (xs : List Step) : List Step := a425 (a436 xs)
def a481 (xs : List Step) : List Step := a52 (a315 xs)
def a482 (xs : List Step) : List Step := a110 (a438 xs)
def a483 (xs : List Step) : List Step := a96 (a430 xs)
def a484 (xs : List Step) : List Step := a435 (a259 xs)
def a485 (xs : List Step) : List Step := a439 (a440 xs)
def a486 (xs : List Step) : List Step := a352 (a365 xs)
def a487 (xs : List Step) : List Step := a426 (a444 xs)
def a488 (xs : List Step) : List Step := a67 (a437 xs)
def a489 (xs : List Step) : List Step := a442 (a229 xs)
def a490 (xs : List Step) : List Step := a89 (a320 xs)
def a491 (xs : List Step) : List Step := a180 (a268 xs)
def a492 (xs : List Step) : List Step := a443 (a105 xs)
def a493 (xs : List Step) : List Step := a363 (a330 xs)
def a494 (xs : List Step) : List Step := a429 (a317 xs)
def a495 (xs : List Step) : List Step := a249 (a445 xs)
def a496 (xs : List Step) : List Step := a263 (a242 xs)
def a497 (xs : List Step) : List Step := a325 (a446 xs)
def a498 (xs : List Step) : List Step := a380 (a447 xs)
def a499 (xs : List Step) : List Step := a449 (a450 xs)
def a500 (xs : List Step) : List Step := a451 (a448 xs)
def a501 (xs : List Step) : List Step := a453 (a400 xs)
def a502 (xs : List Step) : List Step := a458 (a454 xs)
def a503 (xs : List Step) : List Step := a455 (a452 xs)
def a504 (xs : List Step) : List Step := a456 (a459 xs)
def a505 (xs : List Step) : List Step := a466 (a461 xs)
def a506 (xs : List Step) : List Step := a338 (a397 xs)
def a507 (xs : List Step) : List Step := a469 (a403 xs)
def a508 (xs : List Step) : List Step := a467 (a470 xs)
def a509 (xs : List Step) : List Step := a342 (a468 xs)
def a510 (xs : List Step) : List Step := a320 (a460 xs)
def a511 (xs : List Step) : List Step := a473 (a464 xs)
def a512 (xs : List Step) : List Step := a476 (a457 xs)
def a513 (xs : List Step) : List Step := a475 (a364 xs)
def a514 (xs : List Step) : List Step := a481 (a379 xs)
def a515 (xs : List Step) : List Step := a427 (a396 xs)
def a516 (xs : List Step) : List Step := a418 (a365 xs)
def a517 (xs : List Step) : List Step := a405 (a483 xs)
def a518 (xs : List Step) : List Step := a251 (a416 xs)
def a519 (xs : List Step) : List Step := a479 (a465 xs)
def a520 (xs : List Step) : List Step := a484 (a485 xs)
def a521 (xs : List Step) : List Step := a429 (a387 xs)
def a522 (xs : List Step) : List Step := a441 (a463 xs)
def a523 (xs : List Step) : List Step := a477 (a478 xs)
def a524 (xs : List Step) : List Step := a409 (a486 xs)
def a525 (xs : List Step) : List Step := a487 (a488 xs)
def a526 (xs : List Step) : List Step := a489 (a462 xs)
def a527 (xs : List Step) : List Step := a474 (a264 xs)
def a528 (xs : List Step) : List Step := a366 (a414 xs)
def a529 (xs : List Step) : List Step := a480 (a492 xs)
def a530 (xs : List Step) : List Step := a426 (a378 xs)
def a531 (xs : List Step) : List Step := a95 (a392 xs)
def a532 (xs : List Step) : List Step := a494 (a495 xs)
def a533 (xs : List Step) : List Step := a86 (a391 xs)
def a534 (xs : List Step) : List Step := a388 (a497 xs)
def a535 (xs : List Step) : List Step := a498 (a499 xs)
def a536 (xs : List Step) : List Step := a503 (a500 xs)
def a537 (xs : List Step) : List Step := a501 (a504 xs)
def a538 (xs : List Step) : List Step := a462 (a502 xs)
def a539 (xs : List Step) : List Step := a465 (a506 xs)
def a540 (xs : List Step) : List Step := a505 (a472 xs)
def a541 (xs : List Step) : List Step := a0 (a512 xs)
def a542 (xs : List Step) : List Step := a509 (a434 xs)
def a543 (xs : List Step) : List Step := a464 (a471 xs)
def a544 (xs : List Step) : List Step := a510 (a515 xs)
def a545 (xs : List Step) : List Step := a341 (a507 xs)
def a546 (xs : List Step) : List Step := a511 (a412 xs)
def a547 (xs : List Step) : List Step := a455 (a521 xs)
def a548 (xs : List Step) : List Step := a399 (a523 xs)
def a549 (xs : List Step) : List Step := a528 (a457 xs)
def a550 (xs : List Step) : List Step := a474 (a98 xs)
def a551 (xs : List Step) : List Step := a405 (a392 xs)
def a552 (xs : List Step) : List Step := a490 (a460 xs)
def a553 (xs : List Step) : List Step := a519 (a518 xs)
def a554 (xs : List Step) : List Step := a529 (a300 xs)
def a555 (xs : List Step) : List Step := a514 (a530 xs)
def a556 (xs : List Step) : List Step := a508 (a480 xs)
def a557 (xs : List Step) : List Step := a461 (a463 xs)
def a558 (xs : List Step) : List Step := a326 (a516 xs)
def a559 (xs : List Step) : List Step := a382 (a450 xs)
def a560 (xs : List Step) : List Step := a534 (a203 xs)
def a561 (xs : List Step) : List Step := a500 (a535 xs)
def a562 (xs : List Step) : List Step := a536 (a498 xs)
def a563 (xs : List Step) : List Step := a499 (a537 xs)
def a564 (xs : List Step) : List Step := a542 (a543 xs)
def a565 (xs : List Step) : List Step := a539 (a545 xs)
def a566 (xs : List Step) : List Step := a538 (a517 xs)
def a567 (xs : List Step) : List Step := a505 (a482 xs)
def a568 (xs : List Step) : List Step := a526 (a502 xs)
def a569 (xs : List Step) : List Step := a550 (a540 xs)
def a570 (xs : List Step) : List Step := a541 (a328 xs)
def a571 (xs : List Step) : List Step := a414 (a457 xs)
def a572 (xs : List Step) : List Step := a454 (a544 xs)
def a573 (xs : List Step) : List Step := a546 (a520 xs)
def a574 (xs : List Step) : List Step := a508 (a554 xs)
def a575 (xs : List Step) : List Step := a551 (a496 xs)
def a576 (xs : List Step) : List Step := a341 (a463 xs)
def a577 (xs : List Step) : List Step := a552 (a493 xs)
def a578 (xs : List Step) : List Step := a501 (a456 xs)
def a579 (xs : List Step) : List Step := a524 (a399 xs)
def a580 (xs : List Step) : List Step := a448 (a535 xs)
def a581 (xs : List Step) : List Step := a536 (a380 xs)
def a582 (xs : List Step) : List Step := a452 (a561 xs)
def a583 (xs : List Step) : List Step := a564 (a513 xs)
def a584 (xs : List Step) : List Step := a566 (a567 xs)
def a585 (xs : List Step) : List Step := a562 (a449 xs)
def a586 (xs : List Step) : List Step := a447 (a563 xs)
def a587 (xs : List Step) : List Step := a541 (a547 xs)
def a588 (xs : List Step) : List Step := a538 (a527 xs)
def a589 (xs : List Step) : List Step := a568 (a569 xs)
def a590 (xs : List Step) : List Step := a355 (a457 xs)
def a591 (xs : List Step) : List Step := a408 (a502 xs)
def a592 (xs : List Step) : List Step := a558 (a565 xs)
def a593 (xs : List Step) : List Step := a559 (a537 xs)
def a594 (xs : List Step) : List Step := a535 (a537 xs)
def a595 (xs : List Step) : List Step := a398 (a562 xs)
def a596 (xs : List Step) : List Step := a580 (a501 xs)
def a597 (xs : List Step) : List Step := a590 (a581 xs)
def a598 (xs : List Step) : List Step := a561 (a453 xs)
def a599 (xs : List Step) : List Step := a310 (a563 xs)
def a600 (xs : List Step) : List Step := a599 (a508 xs)
end R33
open R33 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row33 : Row := ⟨33, 16, 846, 730776, [⟨(16,113726210160354842258631571759),999857,a570 (a323 (a40 (a266 (a532 (a238 (a57 (a235 (a525 (a462 (a401 (a83 (a454 (a517 (a466 (a329 (a106 (a107 (a356 (a482 [])))))))))))))))))))⟩,
  ⟨(17,110513499976728637351582360943),997985,a570 (a323 (a40 (a266 (a532 (a303 (a235 (a525 (a462 (a401 (a83 (a454 (a517 (a466 (a329 (a106 (a107 (a356 (a482 []))))))))))))))))))⟩,
  ⟨(18,107487955491919825031979772907),996222,a570 (a389 (a532 (a303 (a235 (a525 (a462 (a401 (a83 (a454 (a517 (a466 (a329 (a106 (a107 (a356 (a482 []))))))))))))))))⟩,
  ⟨(19,104625576836524224916381018389),994554,a570 (a389 (a532 (a303 (a235 (a525 (a566 (a466 (a329 (a106 (a107 (a356 (a482 []))))))))))))⟩,
  ⟨(20,101912580123410695773966397379),992973,a570 (a389 (a532 (a303 (a235 (a525 (a584 []))))))⟩,
  ⟨(21,99333774864960491683557991762),991470,a570 (a389 (a532 (a379 (a525 (a584 [])))))⟩,
  ⟨(22,96875202549287678656257968579),990037,a570 (a389 (a521 (a445 (a379 (a525 (a584 []))))))⟩,
  ⟨(23,94526748925440129148341053433),988668,a587 (a445 (a379 (a525 (a584 []))))⟩,
  ⟨(24,92277856273069525136277954710),987357,a587 (a514 (a525 (a584 [])))⟩,
  ⟨(25,90121625142365302452690341405),986100,a587 (a514 (a426 (a231 (a301 (a437 (a584 []))))))⟩,
  ⟨(26,88044661591763159541033513726),984893,a587 (a514 (a426 (a231 (a301 (a437 (a584 []))))))⟩,
  ⟨(27,86050133392159870957562376515),983730,a587 (a555 (a437 (a584 [])))⟩,
  ⟨(28,84131301401619072292229463754),982611,a587 (a555 (a437 (a538 (a405 (a250 (a430 (a567 [])))))))⟩,
  ⟨(29,82277808663973911625008702767),981530,a587 (a555 (a437 (a538 (a405 (a250 (a430 (a540 [])))))))⟩,
  ⟨(30,80515670673353630882709345122),980550,a512 (a547 (a555 (a568 (a405 (a250 (a430 (a540 [])))))))⟩,
  ⟨(31,78825016432085139118034086221),979542,a512 (a547 (a555 (a568 (a405 (a250 (a430 (a540 [])))))))⟩,
  ⟨(32,77220497063044469562463115424),978626,a2 (a295 (a549 (a503 (a555 (a568 (a405 (a250 (a430 (a540 [])))))))))⟩,
  ⟨(33,75682193991224921706463584719),977682,a2 (a295 (a549 (a503 (a555 (a589 [])))))⟩,
  ⟨(34,74214834391495910682311763122),976823,a295 (a549 (a503 (a514 (a60 (a313 (a378 (a589 [])))))))⟩,
  ⟨(35,72796321957818023584866455214),975935,a295 (a549 (a503 (a514 (a60 (a313 (a378 (a589 [])))))))⟩,
  ⟨(36,71449000395980943364577932306),975127,a4 (a549 (a503 (a514 (a448 (a589 [])))))⟩,
  ⟨(37,70147259188165318105046546279),974289,a4 (a549 (a536 (a589 [])))⟩,
  ⟨(38,68896847893930516037769841357),973525,a549 (a536 (a589 []))⟩,
  ⟨(39,67692968080566502127116805628),972732,a549 (a536 (a305 (a229 (a538 (a569 [])))))⟩,
  ⟨(40,66534263384113521762621534317),972008,a6 (a291 (a571 (a536 (a305 (a229 (a538 (a569 [])))))))⟩,
  ⟨(41,65416372674073925846380587942),971255,a6 (a291 (a571 (a536 (a305 (a229 (a588 (a540 [])))))))⟩,
  ⟨(42,64339061383006881327225079800),970567,a291 (a571 (a536 (a305 (a229 (a588 (a540 []))))))⟩,
  ⟨(43,63299055122995365534112943873),969851,a291 (a571 (a581 (a588 (a540 []))))⟩,
  ⟨(44,62294618214155387876232792894),969196,a8 (a571 (a581 (a588 (a540 []))))⟩,
  ⟨(45,61322218284449445340812432647),968512,a8 (a571 (a581 (a588 (a410 (a242 (a461 (a472 [])))))))⟩,
  ⟨(46,60384983248154914782967868177),967888,a571 (a581 (a588 (a410 (a242 (a461 (a472 []))))))⟩,
  ⟨(48,58595831465693063928079992689),966637,a10 (a289 (a597 (a588 (a410 (a242 (a557 []))))))⟩,
  ⟨(49,57742212297011335543768192959),966011,a10 (a289 (a597 (a308 (a227 (a591 (a527 (a410 (a242 (a557 [])))))))))⟩,
  ⟨(50,56915208275821233355119531142),965438,a289 (a597 (a308 (a227 (a591 (a527 (a410 (a242 (a557 []))))))))⟩,
  ⟨(52,55335004997842669646768077764),964288,a12 (a597 (a308 (a227 (a591 (a575 (a557 []))))))⟩,
  ⟨(53,54580407009316971714257246363),963712,a12 (a597 (a381 (a591 (a575 (a557 [])))))⟩,
  ⟨(55,53127895677209069315364958848),962628,a597 (a381 (a591 (a575 (a557 []))))⟩,
  ⟨(56,52440420104152595459739835740),962120,a14 (a286 (a457 (a581 (a381 (a591 (a575 (a396 (a522 []))))))))⟩,
  ⟨(58,51109833604922770943371236044),961095,a286 (a457 (a562 (a225 (a502 (a575 (a396 (a522 [])))))))⟩,
  ⟨(59,50466051070096811032782513470),960579,a286 (a457 (a562 (a225 (a502 (a575 (a396 (a522 [])))))))⟩,
  ⟨(61,49237372146866466972848987156),959607,a16 (a457 (a562 (a225 (a502 (a551 (a515 (a522 [])))))))⟩,
  ⟨(62,48646846950580491225690358821),959150,a457 (a562 (a225 (a502 (a551 (a515 (a522 []))))))⟩,
  ⟨(64,47509276019258627590742111030),958226,a18 (a284 (a343 (a595 (a225 (a502 (a544 (a522 [])))))))⟩,
  ⟨(66,46425460849997204839216559920),957331,a284 (a343 (a595 (a312 (a502 (a544 (a522 []))))))⟩,
  ⟨(68,45387062053181454536752723000),956463,a20 (a343 (a595 (a312 (a502 (a544 (a522 []))))))⟩,
  ⟨(69,44888545581368976724138139382),956054,a343 (a595 (a383 (a82 (a223 (a572 (a522 []))))))⟩,
  ⟨(71,43919820133193067924950131586),955196,a343 (a595 (a383 (a82 (a223 (a572 (a522 []))))))⟩,
  ⟨(73,42997733899259444215535394487),954419,a23 (a595 (a383 (a307 (a572 (a522 [])))))⟩,
  ⟨(75,42114801906558685135934323010),953636,a595 (a383 (a307 (a572 (a576 []))))⟩,
  ⟨(77,41264096034159131583691428256),952874,a25 (a281 (a333 (a562 (a383 (a307 (a572 (a576 [])))))))⟩,
  ⟨(79,40451677475270356804407110750),952132,a281 (a333 (a585 (a572 (a576 []))))⟩,
  ⟨(81,39667587330179097303393760384),951384,a281 (a333 (a585 (a572 (a576 []))))⟩,
  ⟨(84,38552925783674694493783592964),950347,a333 (a585 (a245 (a334 (a391 (a544 (a576 []))))))⟩,
  ⟨(86,37844313194127484861653260263),949668,a29 (a278 (a585 (a245 (a246 (a533 (a544 (a576 [])))))))⟩,
  ⟨(88,37162628298581254674305947756),949006,a278 (a585 (a245 (a246 (a533 (a510 (a427 (a329 (a518 (a463 [])))))))))⟩,
  ⟨(91,36186887801993977365247081764),948052,a31 (a585 (a245 (a246 (a533 (a510 (a427 (a329 (a518 (a463 [])))))))))⟩,
  ⟨(93,35564452264621816229651273917),947427,a585 (a384 (a533 (a510 (a427 (a329 (a518 (a463 [])))))))⟩,
  ⟨(95,34959212725859828689019495070),946793,a585 (a384 (a533 (a510 (a427 (a329 (a518 (a463 [])))))))⟩,
  ⟨(98,34096152666862815992180146949),945932,a33 (a274 (a389 (a452 (a500 (a498 (a449 (a384 (a533 (a510 (a493 (a477 (a463 []))))))))))))⟩,
  ⟨(101,33274078346293412869442817193),945035,a33 (a274 (a389 (a452 (a500 (a498 (a449 (a384 (a86 (a316 (a577 (a477 (a463 []))))))))))))⟩,
  ⟨(103,32744140677485911591423696914),944473,a274 (a389 (a452 (a500 (a498 (a449 (a384 (a86 (a316 (a577 (a477 (a463 [])))))))))))⟩,
  ⟨(106,31989524394239418982924301861),943661,a35 (a389 (a582 (a577 (a477 (a463 [])))))⟩,
  ⟨(109,31262748659465496500993283197),942853,a389 (a582 (a577 (a477 (a239 (a345 (a113 []))))))⟩,
  ⟨(112,30573566864821762746058702499),942086,a37 (a270 (a322 (a582 (a577 (a523 [])))))⟩,
  ⟨(115,29905466228348013422890306243),941321,a270 (a322 (a582 (a577 (a523 []))))⟩,
  ⟨(118,29273762512445663365787017930),940595,a39 (a322 (a582 (a552 (a363 (a548 [])))))⟩,
  ⟨(121,28660707622101085248473919176),939870,a322 (a582 (a552 (a363 (a548 []))))⟩,
  ⟨(125,27888857949867684249719013069),938944,a40 (a266 (a582 (a267 (a510 (a363 (a548 []))))))⟩,
  ⟨(128,27337586373084755414539405556),938277,a266 (a582 (a321 (a261 (a460 (a363 (a548 []))))))⟩,
  ⟨(131,26803674832594146932498951036),937626,a42 (a582 (a321 (a261 (a460 (a363 (a548 []))))))⟩,
  ⟨(135,26123697011662686396012874052),936755,a582 (a321 (a261 (a460 (a479 (a548 [])))))⟩,
  ⟨(139,25477811343494013921537420579),935925,a521 (a561 (a321 (a162 (a261 (a460 (a479 (a548 [])))))))⟩,
  ⟨(142,25012872934280083321819680004),935327,a260 (a387 (a561 (a321 (a162 (a261 (a460 (a479 (a548 []))))))))⟩,
  ⟨(146,24419298078717944586675944037),934539,a45 (a387 (a561 (a388 (a325 (a460 (a479 (a548 [])))))))⟩,
  ⟨(150,23852702044611399021360495063),933773,a387 (a561 (a388 (a325 (a460 (a553 (a478 []))))))⟩,
  ⟨(154,23308777858346546224178943854),933028,a47 (a252 (a318 (a561 (a388 (a325 (a460 (a553 (a478 []))))))))⟩,
  ⟨(158,22790866440999167709812026213),932303,a252 (a318 (a598 (a247 (a392 (a553 (a478 []))))))⟩,
  ⟨(163,22175795412642134433890466935),931429,a49 (a318 (a598 (a247 (a392 (a553 (a166 (a478 [])))))))⟩,
  ⟨(167,21702518296220538135761238157),930744,a318 (a598 (a247 (a392 (a553 (a166 (a478 []))))))⟩,
  ⟨(172,21140604475426482375421881907),929905,a249 (a598 (a247 (a392 (a553 (a507 [])))))⟩,
  ⟨(176,20709332999384021703165745272),929269,a51 (a598 (a247 (a392 (a553 (a507 [])))))⟩,
  ⟨(181,20195905285526862787407428728),928450,a51 (a598 (a335 (a531 (a553 (a507 [])))))⟩,
  ⟨(186,19705796497227368447032388595),927701,a514 (a580 (a453 (a335 (a531 (a519 (a338 (a416 (a507 []))))))))⟩,
  ⟨(191,19238377347975571511205299923),926960,a315 (a379 (a596 (a531 (a519 (a338 (a416 (a507 [])))))))⟩,
  ⟨(196,18789638279524991800266590491),926207,a315 (a379 (a596 (a531 (a519 (a338 (a416 (a507 [])))))))⟩,
  ⟨(201,18363856157151376947942874249),925505,a54 (a121 (a379 (a596 (a531 (a519 (a506 (a545 [])))))))⟩,
  ⟨(207,17874256452353416484180303073),924701,a379 (a596 (a531 (a516 (a565 []))))⟩,
  ⟨(212,17484460582318444733150430882),924007,a379 (a596 (a531 (a516 (a565 []))))⟩,
  ⟨(218,17039469275629585950980406393),923226,a56 (a237 (a304 (a596 (a344 (a392 (a516 (a565 [])))))))⟩,
  ⟨(224,16614978324859436333557923843),922466,a237 (a304 (a596 (a344 (a250 (a174 (a254 (a592 [])))))))⟩,
  ⟨(230,16210852408298995746577574752),921728,a57 (a304 (a580 (a578 (a254 (a592 [])))))⟩,
  ⟨(236,15823103053127537366632495504),921009,a304 (a580 (a578 (a254 (a592 []))))⟩,
  ⟨(243,15393315043309459111421268935),920189,a235 (a580 (a578 (a254 (a176 (a592 [])))))⟩,
  ⟨(249,15044661762324277275833297535),919518,a59 (a580 (a578 (a406 (a592 []))))⟩,
  ⟨(256,14652217728596043334103833361),918741,a580 (a578 (a406 (a592 [])))⟩,
  ⟨(263,14280043968790901994271011274),917986,a60 (a313 (a378 (a535 (a578 (a406 (a353 (a98 (a272 (a516 (a565 []))))))))))⟩,
  ⟨(270,13926946195192698414868104305),917260,a313 (a378 (a594 (a272 (a516 (a565 [])))))⟩,
  ⟨(277,13589747936892276099890588907),916553,a62 (a129 (a378 (a594 (a272 (a516 (a539 (a265 (a491 (a507 [])))))))))⟩,
  ⟨(285,13220287475423252935013734185),915755,a129 (a378 (a594 (a272 (a516 (a539 (a265 (a491 (a507 []))))))))⟩,
  ⟨(293,12871202762497959652802234312),914987,a378 (a594 (a357 (a99 (a516 (a539 (a265 (a491 (a507 []))))))))⟩,
  ⟨(300,12579720110754493313817521108),914336,a64 (a123 (a301 (a594 (a524 (a539 (a265 (a491 (a507 []))))))))⟩,
  ⟨(309,12222752144974697505971682447),913514,a123 (a301 (a594 (a524 (a539 (a265 (a491 (a471 (a403 []))))))))⟩,
  ⟨(317,11921157949752820822550021994),912807,a301 (a594 (a524 (a539 (a434 (a491 (a471 (a403 [])))))))⟩,
  ⟨(325,11632276182258103569500742784),912124,a66 (a233 (a594 (a524 (a539 (a434 (a491 (a471 (a403 []))))))))⟩,
  ⟨(334,11323718120352579126381326639),911366,a233 (a594 (a579 (a542 (a491 (a471 (a403 []))))))⟩,
  ⟨(343,11030315438017204860764833422),910635,a67 (a594 (a579 (a564 (a403 []))))⟩,
  ⟨(353,10719875799826542046681275652),909837,a594 (a579 (a564 (a403 [])))⟩,
  ⟨(362,10454793747913866280130092655),909146,a442 (a306 (a586 (a579 (a564 (a475 (a262 []))))))⟩,
  ⟨(372,10174355384569617617430538128),908395,a234 (a306 (a586 (a579 (a583 []))))⟩,
  ⟨(382,9906743621025925679871936419),907665,a69 (a306 (a586 (a579 (a583 []))))⟩,
  ⟨(392,9653320234026919740647022683),906955,a306 (a586 (a409 (a189 (a486 (a399 (a583 []))))))⟩,
  ⟨(403,9387993685899716475430648232),906192,a229 (a586 (a467 (a293 (a365 (a399 (a583 []))))))⟩,
  ⟨(414,9136268805151152129125323540),905456,a71 (a586 (a467 (a422 (a294 (a399 (a583 []))))))⟩,
  ⟨(425,8896202057262619147525487214),904708,a71 (a586 (a467 (a422 (a294 (a399 (a583 []))))))⟩,
  ⟨(436,8667725838164075794622476182),904005,a586 (a508 (a277 (a158 (a583 []))))⟩,
  ⟨(448,8431797923629549772432255327),903263,a228 (a309 (a600 (a193 (a277 (a158 (a583 []))))))⟩,
  ⟨(460,8207223632959953398739588918),902540,a73 (a309 (a600 (a425 (a103 (a158 (a583 []))))))⟩,
  ⟨(473,7975526631239518548798566349),901777,a309 (a600 (a425 (a103 (a158 (a583 [])))))⟩,
  ⟨(485,7772938254602398993604386810),901093,a227 (a600 (a425 (a103 (a158 (a509 (a511 (a471 (a513 []))))))))⟩,
  ⟨(499,7548791424289793162934215075),900317,a75 (a600 (a425 (a103 (a296 (a509 (a511 (a471 (a513 []))))))))⟩,
  ⟨(512,7351096230795537273384929270),899615,a600 (a425 (a103 (a296 (a509 (a546 (a435 (a513 [])))))))⟩,
  ⟨(526,7148690291985705959259207670),898880,a226 (a563 (a556 (a509 (a546 (a435 (a513 []))))))⟩,
  ⟨(540,6956059717083659829721342867),898166,a77 (a563 (a556 (a509 (a546 (a435 (a513 []))))))⟩,
  ⟨(555,6760467396647647307686797686),897419,a563 (a556 (a104 (a299 (a468 (a546 (a435 (a513 [])))))))⟩,
  ⟨(570,6575025705279409726203931726),896693,a225 (a311 (a593 (a556 (a104 (a299 (a468 (a573 [])))))))⟩,
  ⟨(585,6398465972071499925361927402),895990,a79 (a311 (a593 (a556 (a104 (a299 (a468 (a573 [])))))))⟩,
  ⟨(601,6220359025964230154484780259),895259,a311 (a593 (a556 (a443 (a468 (a573 [])))))⟩,
  ⟨(617,6050160861535276142821855910),894543,a224 (a593 (a556 (a443 (a468 (a573 [])))))⟩,
  ⟨(634,5879750765180085598695543291),893809,a81 (a593 (a574 (a506 (a573 []))))⟩,
  ⟨(651,5717343308918740081327863642),893092,a593 (a574 (a506 (a573 [])))⟩,
  ⟨(668,5562974446349414218169548569),892394,a307 (a450 (a560 (a400 (a504 (a574 (a506 (a573 [])))))))⟩,
  ⟨(686,5408135447426532873643332648),891676,a146 (a223 (a450 (a560 (a204 (a335 (a504 (a574 (a506 (a511 (a205 (a412 (a520 []))))))))))))⟩,
  ⟨(724,5105174644887310576151973932),890222,a116 (a450 (a560 (a204 (a206 (a207 (a504 (a574 (a151 (a208 (a106 (a169 (a397 (a511 (a205 (a412 (a520 []))))))))))))))))⟩,
  ⟨(744,4958165031017136604876284567),889457,a116 (a450 (a560 (a204 (a206 (a207 (a504 (a574 (a151 (a208 (a106 (a209 (a169 (a397 (a511 (a205 (a412 (a520 [])))))))))))))))))⟩,
  ⟨(784,4685776164772993118712767660),888047,a84 (a314 (a386 (a560 (a204 (a206 (a207 (a210 (a211 (a402 (a459 (a574 (a151 (a208 (a106 (a209 (a169 (a397 (a511 (a205 (a166 (a212 (a359 (a520 [])))))))))))))))))))))))⟩,
  ⟨(945,3817416645726684452260578632),883034,a253 (a560 (a204 (a206 (a207 (a210 (a211 (a213 (a214 (a215 (a216 (a217 (a218 (a176 (a407 (a467 (a219 (a220 (a101 (a424 (a554 (a151 (a208 (a106 (a209 (a169 (a221 (a117 (a222 (a336 (a511 (a205 (a166 (a212 (a359 (a520 [])))))))))))))))))))))))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step32 : link row32 state32 state33 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step33 : link row33 state33 state34 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step32
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step33
