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
namespace R36
def a0 (xs : List Step) : List Step := ⟨1,939539,(16,259481492800971405)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,937913,(17,251421076039844030)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,936382,(18,243799226006430735)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,934937,(19,236562187999974121)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,933568,(20,229676309014729682)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,932267,(21,223097907801554893)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,931029,(22,216803524100751614)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,929847,(23,210768577398323713)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,928717,(24,204969419615042556)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,927635,(25,199405319533697152)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,926596,(26,194209298068083505)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,925597,(27,189237951985650129)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,924636,(28,184553208868024062)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,923709,(29,180106161202608928)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,922815,(30,175857569250129069)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,921951,(31,171847741352730820)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,921115,(32,167982227796416694)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,920306,(33,164332664106446598)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,919521,(34,160824238901252332)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,918760,(35,157468569904453199)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,918020,(36,154278383409372533)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,916603,(38,148249061610520750)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,915261,(40,142681747265998279)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,913986,(42,137523741404287309)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,912772,(44,132745602771343836)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,911614,(46,128289326780268250)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,910506,(48,124119078301433472)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,909444,(50,120193583491251296)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,908426,(52,116521281598066299)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,906971,(55,111407639854572480)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,905596,(58,106728362145427779)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,904292,(61,102399666737619410)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,903052,(64,98407092662895896)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,901490,(68,93515817308725091)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,900378,(71,90146619709272117)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,899664,(73,88017396186187704)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,898294,(77,84040955756767647)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,896995,(81,80411765450173594)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,896063,(84,77859939857046893)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,894873,(88,74705763385008532)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,894016,(91,72481151691851727)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,892918,(95,69693717149570740)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,891357,(101,65873050747633602)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,889418,(109,61333516240440060)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,888057,(115,58290025070599794)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,886768,(121,55496084893168864)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,884758,(131,51345497026639310)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,883261,(139,48395065136938084)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,881341,(150,44798979167645956)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,880034,(158,42471683085601048)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,877902,(172,38849665466689662)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,876623,(181,36793903493330370)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,875277,(191,34723380371314995)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,874002,(201,32839091941126916)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,871977,(218,30009838125210108)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,870003,(236,27431905031838514)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨2,865941,(139,48395065136938084)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨2,862777,(158,42471683085601048)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨2,859433,(181,36793903493330370)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨2,856864,(201,32839091941126916)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨2,854878,(218,30009838125210108)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨2,852943,(236,27431905031838514)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨2,849048,(277,22761423154609684)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨3,845032,(218,30009838125210108)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨3,841161,(256,24970415587345128)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨3,837500,(300,20686005736108046)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨2,836214,(473,11456312397829018)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,834929,(997,3517509253168085)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨2,864059,(150,44798979167645956)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨2,850963,(256,24970415587345128)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨2,860687,(172,38849665466689662)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,917302,(37,151184012102221752)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,890128,(106,62966344674756894)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,885944,(125,53766633410604452)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,902259,(66,95893247915018385)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,915923,(39,145406108265633823)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,879251,(163,41110785695531550)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,869277,(243,26525364431738411)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,907932,(53,114776393126164511)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,914616,(41,140058212993387814)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨3,843119,(236,27431905031838514)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,882022,(146,46054449986145498)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,892126,(98,67740522803723807)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,913372,(43,135090266145938469)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,906504,(56,109805217128947756)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,898970,(75,85993039490308987)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨3,839269,(277,22761423154609684)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,873268,(207,31791028805072319)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,912186,(45,130469497928385219)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,905154,(59,105239178037760979)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨2,858114,(191,34723380371314995)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,897636,(79,82203919466256925)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,871301,(224,29108336264517755)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,903872,(62,101034149354121233)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,883998,(135,49829230368848057)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,909969,(49,122119823275984861)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,888728,(112,59774216079013366)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,867983,(256,24970415587345128)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,895461,(86,76257133661523010)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,887404,(118,56853028319774874)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨3,846283,(207,31791028805072319)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨2,862009,(163,41110785695531550)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,890858,(103,64680614437323038)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,901114,(69,92365769750794362)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,893461,(93,71068950967838314)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,864726,(146,46054449986145498)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,880679,(154,43607277711265727)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,878642,(167,40082611843123307)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,885344,(128,52528541737158817)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,882722,(142,47366847834532934)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,875941,(186,35735504011145773)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,877325,(176,37919886679892260)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨2,856144,(207,31791028805072319)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,874632,(196,33761767449604921)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,872673,(212,30961127917786149)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨2,854215,(224,29108336264517755)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨2,852231,(243,26525364431738411)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,870643,(230,28246953854731718)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,868671,(249,25790248213856180)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨2,850307,(263,24196824534135710)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨2,838115,(436,12812732741426223)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,836192,(945,3850223864410228)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨2,863409,(154,43607277711265727)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨2,861412,(167,40082611843123307)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨3,844377,(224,29108336264517755)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨3,842415,(243,26525364431738411)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨2,865413,(142,47366847834532934)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨2,858764,(186,35735504011145773)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,860121,(176,37919886679892260)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨3,840513,(263,24196824534135710)⟩ :: xs
def a130 (xs : List Step) : List Step := a70 (a58 xs)
def a131 (xs : List Step) : List Step := a39 (a40 xs)
def a132 (xs : List Step) : List Step := a72 (a43 xs)
def a133 (xs : List Step) : List Step := a45 (a73 xs)
def a134 (xs : List Step) : List Step := a37 (a38 xs)
def a135 (xs : List Step) : List Step := a34 (a35 xs)
def a136 (xs : List Step) : List Step := a68 (a57 xs)
def a137 (xs : List Step) : List Step := a66 (a67 xs)
def a138 (xs : List Step) : List Step := a49 (a76 xs)
def a139 (xs : List Step) : List Step := a55 (a77 xs)
def a140 (xs : List Step) : List Step := a69 (a62 xs)
def a141 (xs : List Step) : List Step := a27 (a28 xs)
def a142 (xs : List Step) : List Step := a60 (a61 xs)
def a143 (xs : List Step) : List Step := a25 (a26 xs)
def a144 (xs : List Step) : List Step := a74 (a33 xs)
def a145 (xs : List Step) : List Step := a81 (a48 xs)
def a146 (xs : List Step) : List Step := a52 (a53 xs)
def a147 (xs : List Step) : List Step := a50 (a51 xs)
def a148 (xs : List Step) : List Step := a80 (a64 xs)
def a149 (xs : List Step) : List Step := a82 (a42 xs)
def a150 (xs : List Step) : List Step := a19 (a20 xs)
def a151 (xs : List Step) : List Step := a17 (a18 xs)
def a152 (xs : List Step) : List Step := a86 (a65 xs)
def a153 (xs : List Step) : List Step := a15 (a16 xs)
def a154 (xs : List Step) : List Step := a71 (a21 xs)
def a155 (xs : List Step) : List Step := a13 (a14 xs)
def a156 (xs : List Step) : List Step := a11 (a12 xs)
def a157 (xs : List Step) : List Step := a78 (a29 xs)
def a158 (xs : List Step) : List Step := a90 (a59 xs)
def a159 (xs : List Step) : List Step := a9 (a10 xs)
def a160 (xs : List Step) : List Step := a75 (a22 xs)
def a161 (xs : List Step) : List Step := a7 (a8 xs)
def a162 (xs : List Step) : List Step := a54 (a92 xs)
def a163 (xs : List Step) : List Step := a85 (a36 xs)
def a164 (xs : List Step) : List Step := a5 (a6 xs)
def a165 (xs : List Step) : List Step := a46 (a94 xs)
def a166 (xs : List Step) : List Step := a3 (a4 xs)
def a167 (xs : List Step) : List Step := a79 (a23 xs)
def a168 (xs : List Step) : List Step := a84 (a30 xs)
def a169 (xs : List Step) : List Step := a96 (a44 xs)
def a170 (xs : List Step) : List Step := a97 (a56 xs)
def a171 (xs : List Step) : List Step := a1 (a2 xs)
def a172 (xs : List Step) : List Step := a31 (a32 xs)
def a173 (xs : List Step) : List Step := a100 (a63 xs)
def a174 (xs : List Step) : List Step := a83 (a24 xs)
def a175 (xs : List Step) : List Step := a104 (a41 xs)
def a176 (xs : List Step) : List Step := a47 (a109 xs)
def a177 (xs : List Step) : List Step := a87 (a114 xs)
def a178 (xs : List Step) : List Step := a101 (a123 xs)
def a179 (xs : List Step) : List Step := a126 (a105 xs)
def a180 (xs : List Step) : List Step := a142 (a140 xs)
def a181 (xs : List Step) : List Step := a147 (a146 xs)
def a182 (xs : List Step) : List Step := a151 (a150 xs)
def a183 (xs : List Step) : List Step := a155 (a153 xs)
def a184 (xs : List Step) : List Step := a131 (a41 xs)
def a185 (xs : List Step) : List Step := a159 (a156 xs)
def a186 (xs : List Step) : List Step := a141 (a157 xs)
def a187 (xs : List Step) : List Step := a148 (a152 xs)
def a188 (xs : List Step) : List Step := a154 (a160 xs)
def a189 (xs : List Step) : List Step := a130 (a158 xs)
def a190 (xs : List Step) : List Step := a135 (a163 xs)
def a191 (xs : List Step) : List Step := a164 (a161 xs)
def a192 (xs : List Step) : List Step := a56 (a136 xs)
def a193 (xs : List Step) : List Step := a132 (a169 xs)
def a194 (xs : List Step) : List Step := a91 (a134 xs)
def a195 (xs : List Step) : List Step := a171 (a166 xs)
def a196 (xs : List Step) : List Step := a46 (a47 xs)
def a197 (xs : List Step) : List Step := a99 (a133 xs)
def a198 (xs : List Step) : List Step := a167 (a174 xs)
def a199 (xs : List Step) : List Step := a168 (a89 xs)
def a200 (xs : List Step) : List Step := a32 (a144 xs)
def a201 (xs : List Step) : List Step := a149 (a102 xs)
def a202 (xs : List Step) : List Step := a145 (a138 xs)
def a203 (xs : List Step) : List Step := a31 (a93 xs)
def a204 (xs : List Step) : List Step := a88 (a143 xs)
def a205 (xs : List Step) : List Step := a162 (a139 xs)
def a206 (xs : List Step) : List Step := a65 (a137 xs)
def a207 (xs : List Step) : List Step := a108 (a165 xs)
def a208 (xs : List Step) : List Step := a170 (a105 xs)
def a209 (xs : List Step) : List Step := a30 (a172 xs)
def a210 (xs : List Step) : List Step := a107 (a50 xs)
def a211 (xs : List Step) : List Step := a111 (a51 xs)
def a212 (xs : List Step) : List Step := a110 (a52 xs)
def a213 (xs : List Step) : List Step := a113 (a53 xs)
def a214 (xs : List Step) : List Step := a63 (a64 xs)
def a215 (xs : List Step) : List Step := a112 (a60 xs)
def a216 (xs : List Step) : List Step := a115 (a61 xs)
def a217 (xs : List Step) : List Step := a23 (a24 xs)
def a218 (xs : List Step) : List Step := a54 (a55 xs)
def a219 (xs : List Step) : List Step := a116 (a69 xs)
def a220 (xs : List Step) : List Step := a119 (a62 xs)
def a221 (xs : List Step) : List Step := a48 (a49 xs)
def a222 (xs : List Step) : List Step := a120 (a66 xs)
def a223 (xs : List Step) : List Step := a121 (a67 xs)
def a224 (xs : List Step) : List Step := a68 (a122 xs)
def a225 (xs : List Step) : List Step := a57 (a178 xs)
def a226 (xs : List Step) : List Step := a44 (a45 xs)
def a227 (xs : List Step) : List Step := a173 (a124 xs)
def a228 (xs : List Step) : List Step := a80 (a125 xs)
def a229 (xs : List Step) : List Step := a42 (a43 xs)
def a230 (xs : List Step) : List Step := a21 (a22 xs)
def a231 (xs : List Step) : List Step := a183 (a182 xs)
def a232 (xs : List Step) : List Step := a191 (a185 xs)
def a233 (xs : List Step) : List Step := a187 (a137 xs)
def a234 (xs : List Step) : List Step := a0 (a195 xs)
def a235 (xs : List Step) : List Step := a190 (a194 xs)
def a236 (xs : List Step) : List Step := a193 (a197 xs)
def a237 (xs : List Step) : List Step := a134 (a184 xs)
def a238 (xs : List Step) : List Step := a132 (a44 xs)
def a239 (xs : List Step) : List Step := a188 (a198 xs)
def a240 (xs : List Step) : List Step := a59 (a180 xs)
def a241 (xs : List Step) : List Step := a133 (a196 xs)
def a242 (xs : List Step) : List Step := a202 (a181 xs)
def a243 (xs : List Step) : List Step := a186 (a199 xs)
def a244 (xs : List Step) : List Step := a203 (a200 xs)
def a245 (xs : List Step) : List Step := a192 (a130 xs)
def a246 (xs : List Step) : List Step := a145 (a106 xs)
def a247 (xs : List Step) : List Step := a101 (a189 xs)
def a248 (xs : List Step) : List Step := a175 (a201 xs)
def a249 (xs : List Step) : List Step := a135 (a36 xs)
def a250 (xs : List Step) : List Step := a207 (a176 xs)
def a251 (xs : List Step) : List Step := a87 (a205 xs)
def a252 (xs : List Step) : List Step := a98 (a131 xs)
def a253 (xs : List Step) : List Step := a138 (a210 xs)
def a254 (xs : List Step) : List Step := a54 (a139 xs)
def a255 (xs : List Step) : List Step := a204 (a95 xs)
def a256 (xs : List Step) : List Step := a208 (a136 xs)
def a257 (xs : List Step) : List Step := a211 (a212 xs)
def a258 (xs : List Step) : List Step := a213 (a177 xs)
def a259 (xs : List Step) : List Step := a214 (a206 xs)
def a260 (xs : List Step) : List Step := a215 (a216 xs)
def a261 (xs : List Step) : List Step := a217 (a143 xs)
def a262 (xs : List Step) : List Step := a209 (a144 xs)
def a263 (xs : List Step) : List Step := a162 (a117 xs)
def a264 (xs : List Step) : List Step := a141 (a29 xs)
def a265 (xs : List Step) : List Step := a165 (a47 xs)
def a266 (xs : List Step) : List Step := a219 (a220 xs)
def a267 (xs : List Step) : List Step := a222 (a223 xs)
def a268 (xs : List Step) : List Step := a63 (a148 xs)
def a269 (xs : List Step) : List Step := a224 (a225 xs)
def a270 (xs : List Step) : List Step := a168 (a172 xs)
def a271 (xs : List Step) : List Step := a154 (a22 xs)
def a272 (xs : List Step) : List Step := a167 (a24 xs)
def a273 (xs : List Step) : List Step := a140 (a173 xs)
def a274 (xs : List Step) : List Step := a227 (a228 xs)
def a275 (xs : List Step) : List Step := a229 (a226 xs)
def a276 (xs : List Step) : List Step := a64 (a152 xs)
def a277 (xs : List Step) : List Step := a118 (a170 xs)
def a278 (xs : List Step) : List Step := a110 (a146 xs)
def a279 (xs : List Step) : List Step := a232 (a231 xs)
def a280 (xs : List Step) : List Step := a238 (a241 xs)
def a281 (xs : List Step) : List Step := a245 (a240 xs)
def a282 (xs : List Step) : List Step := a248 (a236 xs)
def a283 (xs : List Step) : List Step := a249 (a237 xs)
def a284 (xs : List Step) : List Step := a243 (a244 xs)
def a285 (xs : List Step) : List Step := a250 (a246 xs)
def a286 (xs : List Step) : List Step := a103 (a235 xs)
def a287 (xs : List Step) : List Step := a256 (a247 xs)
def a288 (xs : List Step) : List Step := a253 (a257 xs)
def a289 (xs : List Step) : List Step := a173 (a233 xs)
def a290 (xs : List Step) : List Step := a239 (a255 xs)
def a291 (xs : List Step) : List Step := a242 (a251 xs)
def a292 (xs : List Step) : List Step := a258 (a263 xs)
def a293 (xs : List Step) : List Step := a261 (a264 xs)
def a294 (xs : List Step) : List Step := a181 (a218 xs)
def a295 (xs : List Step) : List Step := a143 (a186 xs)
def a296 (xs : List Step) : List Step := a260 (a266 xs)
def a297 (xs : List Step) : List Step := a189 (a180 xs)
def a298 (xs : List Step) : List Step := a184 (a149 xs)
def a299 (xs : List Step) : List Step := a139 (a118 xs)
def a300 (xs : List Step) : List Step := a268 (a206 xs)
def a301 (xs : List Step) : List Step := a170 (a136 xs)
def a302 (xs : List Step) : List Step := a209 (a33 xs)
def a303 (xs : List Step) : List Step := a48 (a138 xs)
def a304 (xs : List Step) : List Step := a144 (a190 xs)
def a305 (xs : List Step) : List Step := a196 (a221 xs)
def a306 (xs : List Step) : List Step := a188 (a272 xs)
def a307 (xs : List Step) : List Step := a87 (a254 xs)
def a308 (xs : List Step) : List Step := a133 (a265 xs)
def a309 (xs : List Step) : List Step := a187 (a267 xs)
def a310 (xs : List Step) : List Step := a274 (a276 xs)
def a311 (xs : List Step) : List Step := a277 (a179 xs)
def a312 (xs : List Step) : List Step := a116 (a273 xs)
def a313 (xs : List Step) : List Step := a208 (a269 xs)
def a314 (xs : List Step) : List Step := a234 (a279 xs)
def a315 (xs : List Step) : List Step := a252 (a282 xs)
def a316 (xs : List Step) : List Step := a285 (a288 xs)
def a317 (xs : List Step) : List Step := a290 (a284 xs)
def a318 (xs : List Step) : List Step := a283 (a42 xs)
def a319 (xs : List Step) : List Step := a63 (a233 xs)
def a320 (xs : List Step) : List Step := a180 (a289 xs)
def a321 (xs : List Step) : List Step := a281 (a259 xs)
def a322 (xs : List Step) : List Step := a280 (a242 xs)
def a323 (xs : List Step) : List Step := a292 (a299 xs)
def a324 (xs : List Step) : List Step := a251 (a287 xs)
def a325 (xs : List Step) : List Step := a291 (a301 xs)
def a326 (xs : List Step) : List Step := a293 (a302 xs)
def a327 (xs : List Step) : List Step := a239 (a204 xs)
def a328 (xs : List Step) : List Step := a192 (a297 xs)
def a329 (xs : List Step) : List Step := a235 (a298 xs)
def a330 (xs : List Step) : List Step := a295 (a262 xs)
def a331 (xs : List Step) : List Step := a304 (a237 xs)
def a332 (xs : List Step) : List Step := a305 (a294 xs)
def a333 (xs : List Step) : List Step := a303 (a181 xs)
def a334 (xs : List Step) : List Step := a236 (a265 xs)
def a335 (xs : List Step) : List Step := a138 (a107 xs)
def a336 (xs : List Step) : List Step := a296 (a173 xs)
def a337 (xs : List Step) : List Step := a310 (a267 xs)
def a338 (xs : List Step) : List Step := a243 (a172 xs)
def a339 (xs : List Step) : List Step := a244 (a286 xs)
def a340 (xs : List Step) : List Step := a139 (a311 xs)
def a341 (xs : List Step) : List Step := a185 (a231 xs)
def a342 (xs : List Step) : List Step := a258 (a205 xs)
def a343 (xs : List Step) : List Step := a260 (a312 xs)
def a344 (xs : List Step) : List Step := a193 (a308 xs)
def a345 (xs : List Step) : List Step := a313 (a189 xs)
def a346 (xs : List Step) : List Step := a286 (a315 xs)
def a347 (xs : List Step) : List Step := a318 (a280 xs)
def a348 (xs : List Step) : List Step := a149 (a322 xs)
def a349 (xs : List Step) : List Step := a254 (a281 xs)
def a350 (xs : List Step) : List Step := a316 (a323 xs)
def a351 (xs : List Step) : List Step := a328 (a319 xs)
def a352 (xs : List Step) : List Step := a314 (a188 xs)
def a353 (xs : List Step) : List Step := a324 (a320 xs)
def a354 (xs : List Step) : List Step := a294 (a321 xs)
def a355 (xs : List Step) : List Step := a293 (a262 xs)
def a356 (xs : List Step) : List Step := a306 (a330 xs)
def a357 (xs : List Step) : List Step := a239 (a295 xs)
def a358 (xs : List Step) : List Step := a317 (a235 xs)
def a359 (xs : List Step) : List Step := a334 (a325 xs)
def a360 (xs : List Step) : List Step := a326 (a283 xs)
def a361 (xs : List Step) : List Step := a275 (a332 xs)
def a362 (xs : List Step) : List Step := a270 (a331 xs)
def a363 (xs : List Step) : List Step := a296 (a337 xs)
def a364 (xs : List Step) : List Step := a327 (a338 xs)
def a365 (xs : List Step) : List Step := a98 (a298 xs)
def a366 (xs : List Step) : List Step := a255 (a284 xs)
def a367 (xs : List Step) : List Step := a292 (a340 xs)
def a368 (xs : List Step) : List Step := a342 (a287 xs)
def a369 (xs : List Step) : List Step := a343 (a233 xs)
def a370 (xs : List Step) : List Step := a336 (a309 xs)
def a371 (xs : List Step) : List Step := a335 (a181 xs)
def a372 (xs : List Step) : List Step := a349 (a300 xs)
def a373 (xs : List Step) : List Step := a355 (a347 xs)
def a374 (xs : List Step) : List Step := a317 (a346 xs)
def a375 (xs : List Step) : List Step := a314 (a271 xs)
def a376 (xs : List Step) : List Step := a291 (a351 xs)
def a377 (xs : List Step) : List Step := a315 (a350 xs)
def a378 (xs : List Step) : List Step := a360 (a361 xs)
def a379 (xs : List Step) : List Step := a221 (a354 xs)
def a380 (xs : List Step) : List Step := a333 (a254 xs)
def a381 (xs : List Step) : List Step := a283 (a348 xs)
def a382 (xs : List Step) : List Step := a358 (a365 xs)
def a383 (xs : List Step) : List Step := a247 (a320 xs)
def a384 (xs : List Step) : List Step := a316 (a367 xs)
def a385 (xs : List Step) : List Step := a357 (a362 xs)
def a386 (xs : List Step) : List Step := a307 (a281 xs)
def a387 (xs : List Step) : List Step := a297 (a319 xs)
def a388 (xs : List Step) : List Step := a371 (a353 xs)
def a389 (xs : List Step) : List Step := a314 (a356 xs)
def a390 (xs : List Step) : List Step := a352 (a373 xs)
def a391 (xs : List Step) : List Step := a380 (a321 xs)
def a392 (xs : List Step) : List Step := a381 (a372 xs)
def a393 (xs : List Step) : List Step := a374 (a265 xs)
def a394 (xs : List Step) : List Step := a366 (a346 xs)
def a395 (xs : List Step) : List Step := a384 (a269 xs)
def a396 (xs : List Step) : List Step := a230 (a378 xs)
def a397 (xs : List Step) : List Step := a385 (a348 xs)
def a398 (xs : List Step) : List Step := a386 (a319 xs)
def a399 (xs : List Step) : List Step := a316 (a368 xs)
def a400 (xs : List Step) : List Step := a375 (a326 xs)
def a401 (xs : List Step) : List Step := a279 (a317 xs)
def a402 (xs : List Step) : List Step := a341 (a382 xs)
def a403 (xs : List Step) : List Step := a359 (a383 xs)
def a404 (xs : List Step) : List Step := a112 (a320 xs)
def a405 (xs : List Step) : List Step := a339 (a315 xs)
def a406 (xs : List Step) : List Step := a314 (a364 xs)
def a407 (xs : List Step) : List Step := a394 (a285 xs)
def a408 (xs : List Step) : List Step := a347 (a391 xs)
def a409 (xs : List Step) : List Step := a401 (a329 xs)
def a410 (xs : List Step) : List Step := a236 (a395 xs)
def a411 (xs : List Step) : List Step := a314 (a396 xs)
def a412 (xs : List Step) : List Step := a314 (a397 xs)
end R36
open R36 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row36 : Row := ⟨36, 4, 389, 833643, [⟨(16,2385709052717054462479),1000000,a411 (a56 (a57 (a58 (a59 (a142 (a62 (a259 [])))))))⟩,
  ⟨(17,2344696442072300532067),998411,a411 (a192 (a58 (a59 (a142 (a62 (a259 []))))))⟩,
  ⟨(18,2303127506925584912986),996809,a411 (a192 (a58 (a59 (a142 (a62 (a259 []))))))⟩,
  ⟨(19,2264060699166358651225),995295,a411 (a192 (a58 (a240 (a259 []))))⟩,
  ⟨(20,2226825104949419254607),993860,a411 (a192 (a58 (a240 (a259 []))))⟩,
  ⟨(21,2191646656457582800979),992496,a411 (a321 [])⟩,
  ⟨(22,2157940010542736615470),991197,a411 (a321 [])⟩,
  ⟨(23,2125949086731440196053),989956,a375 (a378 (a321 []))⟩,
  ⟨(24,2095122685386684793139),988768,a375 (a378 (a321 []))⟩,
  ⟨(25,2065794366120511786149),987630,a400 (a318 (a132 (a226 (a332 (a321 [])))))⟩,
  ⟨(26,2037407090808085514442),986536,a400 (a318 (a132 (a226 (a332 (a321 [])))))⟩,
  ⟨(27,2010135585914703419776),985485,a400 (a318 (a132 (a226 (a332 (a321 [])))))⟩,
  ⟨(28,1984049612332003744150),984472,a400 (a347 (a379 []))⟩,
  ⟨(29,1958698270485348837882),983495,a400 (a347 (a379 []))⟩,
  ⟨(30,1934203217564937137250),982551,a400 (a347 (a379 []))⟩,
  ⟨(31,1910727035668567603328),981639,a375 (a373 (a379 []))⟩,
  ⟨(32,1887788871704961731126),980755,a375 (a373 (a379 []))⟩,
  ⟨(33,1865603204070478675999),979900,a375 (a373 (a379 []))⟩,
  ⟨(34,1844251496715973266376),979070,a390 (a379 [])⟩,
  ⟨(35,1823337288396214971133),978264,a390 (a379 [])⟩,
  ⟨(36,1803019887509898910121),977481,a390 (a379 [])⟩,
  ⟨(37,1783424443472383208891),976719,a390 (a303 (a354 []))⟩,
  ⟨(38,1764196864855831227780),975978,a390 (a303 (a354 []))⟩,
  ⟨(39,1745462301075601092339),975256,a390 (a303 (a354 []))⟩,
  ⟨(40,1727389752724966158757),974553,a390 (a391 [])⟩,
  ⟨(41,1709589322318819520374),973867,a390 (a391 [])⟩,
  ⟨(42,1692204062301154436239),973197,a390 (a391 [])⟩,
  ⟨(43,1675400389083587552683),972543,a352 (a261 (a186 (a262 (a408 []))))⟩,
  ⟨(44,1658845469842885577044),971905,a352 (a261 (a186 (a262 (a408 []))))⟩,
  ⟨(45,1642627876542824864232),971280,a352 (a261 (a186 (a262 (a408 []))))⟩,
  ⟨(46,1626799505481965608527),970670,a352 (a261 (a186 (a262 (a408 []))))⟩,
  ⟨(48,1596266318301107673888),969487,a389 (a408 [])⟩,
  ⟨(49,1581398028763612012381),968914,a389 (a408 [])⟩,
  ⟨(50,1566998077994388044744),968353,a389 (a347 (a333 (a372 [])))⟩,
  ⟨(52,1538688647129802064459),967262,a389 (a347 (a333 (a372 [])))⟩,
  ⟨(53,1524962076160630677134),966733,a389 (a347 (a333 (a372 [])))⟩,
  ⟨(55,1498391035236542715673),965703,a389 (a318 (a322 (a372 [])))⟩,
  ⟨(56,1485391012447214048283),965202,a389 (a318 (a322 (a372 [])))⟩,
  ⟨(58,1460213522536681583391),964226,a389 (a392 [])⟩,
  ⟨(59,1447862203479355344513),963750,a389 (a392 [])⟩,
  ⟨(61,1423782320947425198129),962822,a389 (a392 [])⟩,
  ⟨(62,1412053757472821290623),962370,a389 (a392 [])⟩,
  ⟨(64,1389259555840415528887),961486,a314 (a239 (a330 (a392 [])))⟩,
  ⟨(66,1366996043758092182338),960628,a314 (a239 (a330 (a392 [])))⟩,
  ⟨(68,1345550872684781744368),959796,a314 (a357 (a270 (a144 (a392 []))))⟩,
  ⟨(69,1334989975927782208184),959389,a314 (a357 (a270 (a144 (a392 []))))⟩,
  ⟨(71,1314309300951544787206),958592,a314 (a357 (a270 (a144 (a392 []))))⟩,
  ⟨(73,1294334959870577272314),957817,a412 (a372 [])⟩,
  ⟨(75,1274744107164103931237),957062,a412 (a372 [])⟩,
  ⟨(77,1255803107101759369669),956327,a412 (a349 (a319 []))⟩,
  ⟨(79,1237198284067929719930),955610,a412 (a349 (a319 []))⟩,
  ⟨(81,1219191267117043705008),954911,a412 (a398 [])⟩,
  ⟨(84,1192776051149904815979),953893,a412 (a398 [])⟩,
  ⟨(86,1175650272625040703249),953233,a412 (a398 [])⟩,
  ⟨(88,1159067422517937799151),952589,a314 (a327 (a186 (a362 (a348 (a398 [])))))⟩,
  ⟨(91,1134650214045366389940),951648,a314 (a327 (a186 (a362 (a348 (a398 [])))))⟩,
  ⟨(93,1118921401234693294444),951037,a406 (a331 (a348 (a398 [])))⟩,
  ⟨(95,1103404407965195204425),950439,a406 (a331 (a348 (a398 [])))⟩,
  ⟨(98,1080849994316361207373),949565,a406 (a331 (a348 (a307 (a351 []))))⟩,
  ⟨(101,1058794067428278637948),948715,a406 (a331 (a348 (a307 (a351 []))))⟩,
  ⟨(103,1044562664610643202431),948162,a406 (a144 (a329 (a322 (a307 (a351 [])))))⟩,
  ⟨(106,1023544663693764518626),947352,a406 (a144 (a329 (a322 (a307 (a351 [])))))⟩,
  ⟨(109,1003210848812377088603),946564,a406 (a144 (a329 (a280 (a376 []))))⟩,
  ⟨(112,983256722015982387559),945795,a406 (a144 (a329 (a280 (a376 []))))⟩,
  ⟨(115,963957842735501190619),945047,a314 (a327 (a284 (a329 (a280 (a376 [])))))⟩,
  ⟨(118,945368375476157603571),944443,a195 (a279 (a327 (a284 (a329 (a280 (a376 []))))))⟩,
  ⟨(121,927517479077328677441),943733,a195 (a279 (a327 (a284 (a329 (a280 (a376 []))))))⟩,
  ⟨(125,904617533230590176788),942931,a2 (a166 (a279 (a327 (a284 (a329 (a238 (a308 (a376 []))))))))⟩,
  ⟨(128,888410804087200153057),942262,a2 (a166 (a409 (a238 (a308 (a376 [])))))⟩,
  ⟨(131,872441954783778939915),941607,a2 (a166 (a409 (a238 (a308 (a376 [])))))⟩,
  ⟨(135,852282245108863457588),940871,a166 (a409 (a344 (a376 [])))⟩,
  ⟨(139,832789520817665590018),940047,a166 (a409 (a344 (a376 [])))⟩,
  ⟨(142,818886944842316356622),939552,a4 (a409 (a344 (a325 (a387 []))))⟩,
  ⟨(146,800903289846463022521),938769,a4 (a409 (a344 (a325 (a387 []))))⟩,
  ⟨(150,783718656597178373516),938110,a279 (a382 (a344 (a325 (a387 []))))⟩,
  ⟨(154,767209411419863311434),937370,a279 (a382 (a344 (a325 (a387 []))))⟩,
  ⟨(158,751366502667389098563),936746,a6 (a161 (a402 (a359 (a387 []))))⟩,
  ⟨(163,732374513956163257177),935870,a6 (a161 (a402 (a359 (a387 []))))⟩,
  ⟨(167,717944432323028968351),935283,a161 (a402 (a359 (a297 (a289 []))))⟩,
  ⟨(172,700471717256707932544),934454,a161 (a402 (a359 (a297 (a289 []))))⟩,
  ⟨(176,687256462525373041749),933899,a8 (a402 (a403 []))⟩,
  ⟨(181,671149893986856248178),933200,a402 (a403 [])⟩,
  ⟨(186,656000869635633836351),932436,a341 (a358 (a98 (a184 (a201 (a403 [])))))⟩,
  ⟨(191,641356315140482972351),931776,a10 (a156 (a231 (a358 (a98 (a184 (a201 (a403 [])))))))⟩,
  ⟨(196,627379002001914963001),931052,a10 (a156 (a231 (a317 (a286 (a98 (a184 (a201 (a403 []))))))))⟩,
  ⟨(201,613994312482705508827),930428,a156 (a231 (a317 (a286 (a98 (a184 (a201 (a403 [])))))))⟩,
  ⟨(207,598660376570500715268),929683,a12 (a231 (a393 (a325 (a383 []))))⟩,
  ⟨(212,586332222218116707926),929015,a12 (a231 (a393 (a325 (a383 []))))⟩,
  ⟨(218,572353256105985832555),928311,a231 (a393 (a291 (a287 (a320 []))))⟩,
  ⟨(224,558897902106422284510),927626,a14 (a153 (a182 (a393 (a291 (a287 (a320 []))))))⟩,
  ⟨(230,546079923190207954080),926958,a153 (a182 (a393 (a246 (a138 (a181 (a353 []))))))⟩,
  ⟨(236,533741255361081881204),926240,a153 (a182 (a393 (a246 (a138 (a181 (a353 []))))))⟩,
  ⟨(243,520123801479690635296),925494,a16 (a182 (a393 (a246 (a388 []))))⟩,
  ⟨(249,508921160820098003158),924881,a182 (a393 (a246 (a388 [])))⟩,
  ⟨(256,496451637253698664682),924173,a18 (a150 (a374 (a207 (a47 (a246 (a388 []))))))⟩,
  ⟨(263,484488062349429082804),923485,a150 (a374 (a207 (a47 (a246 (a388 [])))))⟩,
  ⟨(270,473140263302475462395),922816,a20 (a374 (a285 (a388 [])))⟩,
  ⟨(277,462196739335677282527),922164,a374 (a285 (a388 []))⟩,
  ⟨(285,450349380016589446010),921431,a21 (a160 (a198 (a407 (a335 (a147 (a278 (a353 [])))))))⟩,
  ⟨(293,438989305400888164855),920719,a160 (a198 (a407 (a335 (a147 (a278 (a353 []))))))⟩,
  ⟨(300,429471971965188863784),920119,a22 (a198 (a407 (a335 (a147 (a278 (a353 []))))))⟩,
  ⟨(309,417871184332260835595),919353,a198 (a407 (a253 (a211 (a278 (a353 [])))))⟩,
  ⟨(317,407988567634962761236),918698,a23 (a174 (a407 (a253 (a211 (a278 (a353 []))))))⟩,
  ⟨(325,398586554973902374643),918059,a174 (a407 (a253 (a211 (a278 (a324 (a404 []))))))⟩,
  ⟨(334,388417142308274104975),917353,a24 (a407 (a253 (a211 (a278 (a324 (a404 []))))))⟩,
  ⟨(343,378776322155229588520),916667,a394 (a316 (a213 (a324 (a404 []))))⟩,
  ⟨(353,368509231339949973673),915921,a143 (a95 (a284 (a346 (a316 (a213 (a324 (a404 [])))))))⟩,
  ⟨(362,359821348296574891689),915318,a26 (a95 (a284 (a346 (a399 (a404 [])))))⟩,
  ⟨(372,350500005516137237941),914567,a26 (a95 (a284 (a346 (a399 (a404 [])))))⟩,
  ⟨(382,341634111589091363946),913924,a284 (a346 (a399 (a260 (a273 (a233 [])))))⟩,
  ⟨(392,333155054222944314075),913297,a28 (a157 (a199 (a405 (a399 (a260 (a273 (a233 [])))))))⟩,
  ⟨(403,324276132565171662091),912535,a28 (a157 (a199 (a405 (a399 (a260 (a273 (a233 [])))))))⟩,
  ⟨(414,315825024462770759449),911916,a29 (a199 (a405 (a399 (a369 []))))⟩,
  ⟨(425,307792533629256083641),911195,a29 (a199 (a405 (a399 (a369 []))))⟩,
  ⟨(436,300095181518163568700),910532,a199 (a405 (a316 (a292 (a139 (a287 (a369 []))))))⟩,
  ⟨(448,292111179548969258691),909863,a30 (a89 (a405 (a316 (a292 (a139 (a287 (a369 [])))))))⟩,
  ⟨(460,284476382937428171892),909175,a89 (a339 (a377 (a287 (a369 []))))⟩,
  ⟨(473,276613534250917465702),908483,a339 (a377 (a287 (a369 [])))⟩,
  ⟨(485,269639439165740367273),907832,a93 (a200 (a346 (a350 (a287 (a369 [])))))⟩,
  ⟨(499,261996970257368330657),907122,a200 (a346 (a350 (a287 (a296 (a289 [])))))⟩,
  ⟨(512,255188551844296477980),906485,a144 (a346 (a350 (a287 (a296 (a289 [])))))⟩,
  ⟨(526,248250632705438500280),905813,a33 (a346 (a350 (a287 (a336 (a187 (a120 (a137 [])))))))⟩,
  ⟨(540,241555759787135747115),905126,a346 (a350 (a287 (a336 (a187 (a120 (a137 []))))))⟩,
  ⟨(555,234810113819301470428),904440,a235 (a377 (a287 (a370 [])))⟩,
  ⟨(570,228348142014683550057),903773,a35 (a163 (a194 (a377 (a287 (a370 [])))))⟩,
  ⟨(585,222223893196255568289),903123,a163 (a194 (a377 (a208 (a224 (a57 (a247 (a370 [])))))))⟩,
  ⟨(601,215966126527003576585),902445,a36 (a194 (a377 (a208 (a224 (a57 (a247 (a370 [])))))))⟩,
  ⟨(617,210014236994557706494),901785,a194 (a377 (a208 (a224 (a57 (a247 (a370 []))))))⟩,
  ⟨(634,204029623795927487217),901100,a134 (a377 (a345 (a370 [])))⟩,
  ⟨(651,198327061387314774919),900460,a38 (a377 (a345 (a370 [])))⟩,
  ⟨(668,192908212117561779795),899810,a377 (a345 (a296 (a227 (a309 []))))⟩,
  ⟨(686,187412698804693532713),899138,a131 (a282 (a350 (a345 (a296 (a227 (a309 []))))))⟩,
  ⟨(705,181937342141910725904),898469,a40 (a282 (a350 (a345 (a363 []))))⟩,
  ⟨(724,176711451104928216387),897748,a40 (a282 (a350 (a345 (a363 []))))⟩,
  ⟨(744,171492539678728531786),897103,a41 (a201 (a410 (a189 (a363 []))))⟩,
  ⟨(764,166516273068290113035),896452,a201 (a410 (a189 (a363 [])))⟩,
  ⟨(784,161774436472029446545),895752,a201 (a410 (a189 (a363 [])))⟩,
  ⟨(806,156872052242829229326),895069,a42 (a102 (a410 (a130 (a127 (a158 (a363 []))))))⟩,
  ⟨(827,152372435791850378071),894480,a410 (a130 (a127 (a158 (a363 []))))⟩,
  ⟨(850,147732198341163118023),893738,a410 (a70 (a128 (a58 (a127 (a158 (a363 []))))))⟩,
  ⟨(873,143304610324597835035),893078,a43 (a169 (a197 (a395 (a70 (a128 (a58 (a127 (a158 (a363 [])))))))))⟩,
  ⟨(920,134950266032765401792),891781,a44 (a197 (a395 (a70 (a128 (a58 (a127 (a158 (a296 (a274 (a64 (a129 (a152 (a267 [])))))))))))))⟩]⟩

namespace R37
def a0 (xs : List Step) : List Step := ⟨1,977373,(16,376101513015135092)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,975729,(17,366313005650651574)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974181,(18,357060998829580388)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972719,(19,348264957914357195)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971334,(20,339918465436060196)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970018,(21,331957956805620892)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968766,(22,324348441128786942)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967570,(23,317056247371660682)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,966427,(24,310101726270693475)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,965332,(25,303523353417863912)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,964281,(26,297303109304690433)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,963270,(27,291359247150642727)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,962298,(28,285692683398858840)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,961360,(29,280298641982417266)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,960455,(30,275121065934915142)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,959581,(31,270177684628400671)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,958735,(32,265443197318252636)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,957916,(33,260876439180107515)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,957122,(34,256520941683727365)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,956351,(35,252286051406295936)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,955603,(36,248254044702785969)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,954876,(37,244335972485064453)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,954169,(38,240574354450598524)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,953481,(39,236930320900267611)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,952811,(40,233413321637336936)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,952157,(41,230005435383664270)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,951520,(42,226706339010127219)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,950898,(43,223523586585501420)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,950291,(44,220422634183829069)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,949119,(46,214511786316381750)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,947997,(48,208933626282260724)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,946923,(50,203645967009967607)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,945892,(52,198661048888157553)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,945391,(53,196254831459522707)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,944419,(55,191637367497474202)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,943947,(56,189413700773684027)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,943027,(58,185128472056752600)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,942579,(59,183049011674230752)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,941707,(61,179060137955685770)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,940452,(64,173368527402360055)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,939648,(66,169797868021292108)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,938869,(68,166355119499966819)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,937744,(71,161467067928548654)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,937021,(73,158373402289537816)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,936318,(75,155377648156297339)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,935633,(77,152509737719353707)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,934318,(81,147065224749790944)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,933375,(84,143244257870986949)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,932169,(88,138430545693669486)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,931302,(91,135007422537809224)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,930190,(95,130715693712774501)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,929387,(98,127638275542211818)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,928608,(101,124730375609349319)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,927363,(106,120129685589230127)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,926644,(109,117517414072510058)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,925266,(115,112602848749246282)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,923960,(121,108061046613331866)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,923125,(125,105209082673779737)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,921924,(131,101199733808669587)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,921154,(135,98668902982787565)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,920407,(139,96263853745488006)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,919152,(146,92289090766480667)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,918462,(150,90161146895184181)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,917137,(158,86140129513557818)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,916344,(163,83802466867939870)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,914977,(172,79867876074645701)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,913682,(181,76245849112755226)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,912318,(191,72573794879888499)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,911026,(201,69208615098326853)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,910281,(207,67311172086576009)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,908973,(218,64077077554534832)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,908288,(224,62419315789230102)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,906972,(236,59329919248712040)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,906236,(243,57645673757807215)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,904925,(256,54733137641884908)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,904247,(263,53263086402700993)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,902946,(277,50528291357710040)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,902232,(285,49065298239282894)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,900947,(300,46521024156793332)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,898946,(325,42736457769020106)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,897601,(343,40321340366961298)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,895580,(372,36870522937937170)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,894278,(392,34764074347747114)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,892923,(414,32666273012027023)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,891639,(436,30760091079199749)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,890313,(460,28884443553284143)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,887003,(263,53263086402700993)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨2,885726,(277,50528291357710040)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨2,883766,(300,46521024156793332)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨2,881803,(325,42736457769020106)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨2,880484,(343,40321340366961298)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,878501,(372,36870522937937170)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,875895,(414,32666273012027023)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,873335,(460,28884443553284143)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,871363,(499,26198001853878432)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,869454,(540,23773667147313889)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,864840,(436,30760091079199749)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,862285,(485,27118088620934119)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨3,860344,(526,24564905112420368)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨3,857807,(585,21481647746897893)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨3,855263,(651,18663902572182456)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨4,849721,(617,20047591484622854)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨4,847223,(686,17384843646646482)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨5,841349,(705,16739140022500344)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨5,835151,(920,11283825050756443)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨6,829079,(997,9901530456976909)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨12,813268,(997,9901530456976909)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,934967,(79,149747687167391257)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,900208,(309,45093761587945846)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,949698,(45,217427605093662038)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,925946,(112,115002120392561833)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,941282,(62,177116441145629094)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,896885,(353,39070454195940941)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨5,838870,(784,14389607840439573)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,924604,(118,110283850285774097)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨8,822480,(997,9901530456976909)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,932765,(86,140785483800686624)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,947454,(49,206262921174860131)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,928103,(103,122838709266687418)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨2,877224,(392,34764074347747114)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,915727,(167,82002460234763910)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,917791,(154,88102882860762019)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,912990,(186,74378446871678809)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,938489,(69,164704234848224825)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,919861,(142,94529517448483167)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,922517,(128,103159236331536334)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,930739,(93,132812913329463460)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨2,874636,(436,30760091079199749)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨3,866085,(414,32666273012027023)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,914393,(176,78226022938327997)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨4,852224,(555,22971755106731643)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,911663,(196,70849770549044764)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,909678,(212,65797375897615579)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨4,845315,(744,15520131325164592)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,907621,(230,60832741630591045)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,905622,(249,56261631302117069)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,889624,(473,27939352935080466)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨2,885026,(285,49065298239282894)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,903588,(270,51860303629488317)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨2,883041,(309,45093761587945846)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,901538,(293,47677184778077327)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,898264,(334,41495376313999736)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,879781,(353,39070454195940941)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨3,863554,(460,28884443553284143)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,899569,(317,43892188045407802)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,896258,(362,38005061013650919)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,893591,(403,33685323471463886)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,894920,(382,35795508223414282)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨3,859062,(555,22971755106731643)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,890967,(448,29803484035862694)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨6,830932,(920,11283825050756443)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,892272,(425,31690035789652760)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨2,872052,(485,27118088620934119)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨3,856539,(617,20047591484622854)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨5,836989,(850,12757731347122156)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨2,870088,(526,24564905112420368)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨4,850979,(585,21481647746897893)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨2,886356,(270,51860303629488317)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨4,848456,(651,18663902572182456)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨3,866733,(403,33685323471463886)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨2,884346,(293,47677184778077327)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨2,881135,(334,41495376313999736)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨3,861604,(499,26198001853878432)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨2,882414,(317,43892188045407802)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨7,825536,(997,9901530456976909)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨2,879166,(362,38005061013650919)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨2,876550,(403,33685323471463886)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨2,877854,(382,35795508223414282)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨10,817398,(997,9901530456976909)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨2,887668,(256,54733137641884908)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,844086,(784,14389607840439573)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨2,873976,(448,29803484035862694)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨2,875257,(425,31690035789652760)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨5,840091,(744,15520131325164592)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,872659,(473,27939352935080466)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,870741,(512,25393271280273180)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨6,832143,(873,12247973118924493)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨3,864188,(448,29803484035862694)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨4,846580,(705,16739140022500344)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨3,865454,(425,31690035789652760)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨3,867399,(392,34764074347747114)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨3,862885,(473,27939352935080466)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,889005,(485,27118088620934119)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,888303,(499,26198001853878432)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨4,852873,(540,23773667147313889)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨1,887668,(512,25393271280273180)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨1,887003,(526,24564905112420368)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨1,886356,(540,23773667147313889)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,860989,(512,25393271280273180)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨1,885682,(555,22971755106731643)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨3,859716,(540,23773667147313889)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨1,885026,(570,22206432273670381)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨3,858426,(570,22206432273670381)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨3,857164,(601,20744027364309741)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨1,884388,(585,21481647746897893)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨1,883725,(601,20744027364309741)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨1,883081,(617,20047591484622854)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨3,855892,(634,19342599588598614)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨1,882414,(634,19342599588598614)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨1,881766,(651,18663902572182456)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨5,838226,(806,13815437951894347)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨5,836368,(873,12247973118924493)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨9,819793,(997,9901530456976909)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨1,881135,(668,18029166429867730)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨1,880484,(686,17384843646646482)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨1,879816,(705,16739140022500344)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨2,868792,(555,22971755106731643)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨2,868149,(570,22206432273670381)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨1,879166,(724,16130354643010463)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨2,867523,(585,21481647746897893)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨4,851593,(570,22206432273670381)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨4,850342,(601,20744027364309741)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨4,849080,(634,19342599588598614)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨1,878501,(744,15520131325164592)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨2,866873,(601,20744027364309741)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨1,877854,(764,14940399632893210)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨2,866240,(617,20047591484622854)⟩ :: xs
def a217 (xs : List Step) : List Step := ⟨1,877224,(784,14389607840439573)⟩ :: xs
def a218 (xs : List Step) : List Step := ⟨2,865586,(634,19342599588598614)⟩ :: xs
def a219 (xs : List Step) : List Step := a78 (a108 xs)
def a220 (xs : List Step) : List Step := a80 (a112 xs)
def a221 (xs : List Step) : List Step := a76 (a77 xs)
def a222 (xs : List Step) : List Step := a74 (a75 xs)
def a223 (xs : List Step) : List Step := a72 (a73 xs)
def a224 (xs : List Step) : List Step := a70 (a71 xs)
def a225 (xs : List Step) : List Step := a68 (a69 xs)
def a226 (xs : List Step) : List Step := a63 (a64 xs)
def a227 (xs : List Step) : List Step := a61 (a62 xs)
def a228 (xs : List Step) : List Step := a103 (a113 xs)
def a229 (xs : List Step) : List Step := a59 (a60 xs)
def a230 (xs : List Step) : List Step := a85 (a136 xs)
def a231 (xs : List Step) : List Step := a56 (a57 xs)
def a232 (xs : List Step) : List Step := a100 (a130 xs)
def a233 (xs : List Step) : List Step := a122 (a67 xs)
def a234 (xs : List Step) : List Step := a115 (a106 xs)
def a235 (xs : List Step) : List Step := a120 (a65 xs)
def a236 (xs : List Step) : List Step := a97 (a98 xs)
def a237 (xs : List Step) : List Step := a128 (a96 xs)
def a238 (xs : List Step) : List Step := a89 (a90 xs)
def a239 (xs : List Step) : List Step := a53 (a54 xs)
def a240 (xs : List Step) : List Step := a110 (a55 xs)
def a241 (xs : List Step) : List Step := a51 (a52 xs)
def a242 (xs : List Step) : List Step := a101 (a102 xs)
def a243 (xs : List Step) : List Step := a91 (a119 xs)
def a244 (xs : List Step) : List Step := a86 (a87 xs)
def a245 (xs : List Step) : List Step := a48 (a49 xs)
def a246 (xs : List Step) : List Step := a88 (a139 xs)
def a247 (xs : List Step) : List Step := a92 (a127 xs)
def a248 (xs : List Step) : List Step := a79 (a141 xs)
def a249 (xs : List Step) : List Step := a94 (a95 xs)
def a250 (xs : List Step) : List Step := a46 (a47 xs)
def a251 (xs : List Step) : List Step := a129 (a66 xs)
def a252 (xs : List Step) : List Step := a45 (a107 xs)
def a253 (xs : List Step) : List Step := a145 (a81 xs)
def a254 (xs : List Step) : List Step := a82 (a146 xs)
def a255 (xs : List Step) : List Step := a150 (a105 xs)
def a256 (xs : List Step) : List Step := a43 (a44 xs)
def a257 (xs : List Step) : List Step := a83 (a84 xs)
def a258 (xs : List Step) : List Step := a125 (a58 xs)
def a259 (xs : List Step) : List Step := a40 (a41 xs)
def a260 (xs : List Step) : List Step := a148 (a99 xs)
def a261 (xs : List Step) : List Step := a37 (a38 xs)
def a262 (xs : List Step) : List Step := a35 (a36 xs)
def a263 (xs : List Step) : List Step := a111 (a39 xs)
def a264 (xs : List Step) : List Step := a33 (a34 xs)
def a265 (xs : List Step) : List Step := a154 (a104 xs)
def a266 (xs : List Step) : List Step := a31 (a32 xs)
def a267 (xs : List Step) : List Step := a126 (a50 xs)
def a268 (xs : List Step) : List Step := a29 (a30 xs)
def a269 (xs : List Step) : List Step := a27 (a28 xs)
def a270 (xs : List Step) : List Step := a25 (a26 xs)
def a271 (xs : List Step) : List Step := a123 (a42 xs)
def a272 (xs : List Step) : List Step := a23 (a24 xs)
def a273 (xs : List Step) : List Step := a21 (a22 xs)
def a274 (xs : List Step) : List Step := a19 (a20 xs)
def a275 (xs : List Step) : List Step := a137 (a160 xs)
def a276 (xs : List Step) : List Step := a17 (a18 xs)
def a277 (xs : List Step) : List Step := a142 (a165 xs)
def a278 (xs : List Step) : List Step := a133 (a170 xs)
def a279 (xs : List Step) : List Step := a15 (a16 xs)
def a280 (xs : List Step) : List Step := a93 (a152 xs)
def a281 (xs : List Step) : List Step := a13 (a14 xs)
def a282 (xs : List Step) : List Step := a11 (a12 xs)
def a283 (xs : List Step) : List Step := a175 (a155 xs)
def a284 (xs : List Step) : List Step := a9 (a10 xs)
def a285 (xs : List Step) : List Step := a7 (a8 xs)
def a286 (xs : List Step) : List Step := a177 (a143 xs)
def a287 (xs : List Step) : List Step := a5 (a6 xs)
def a288 (xs : List Step) : List Step := a3 (a4 xs)
def a289 (xs : List Step) : List Step := a182 (a183 xs)
def a290 (xs : List Step) : List Step := a180 (a159 xs)
def a291 (xs : List Step) : List Step := a185 (a186 xs)
def a292 (xs : List Step) : List Step := a1 (a2 xs)
def a293 (xs : List Step) : List Step := a162 (a188 xs)
def a294 (xs : List Step) : List Step := a187 (a189 xs)
def a295 (xs : List Step) : List Step := a193 (a153 xs)
def a296 (xs : List Step) : List Step := a191 (a194 xs)
def a297 (xs : List Step) : List Step := a195 (a196 xs)
def a298 (xs : List Step) : List Step := a198 (a199 xs)
def a299 (xs : List Step) : List Step := a202 (a168 xs)
def a300 (xs : List Step) : List Step := a226 (a235 xs)
def a301 (xs : List Step) : List Step := a239 (a240 xs)
def a302 (xs : List Step) : List Step := a114 (a231 xs)
def a303 (xs : List Step) : List Step := a227 (a121 xs)
def a304 (xs : List Step) : List Step := a135 (a222 xs)
def a305 (xs : List Step) : List Step := a248 (a220 xs)
def a306 (xs : List Step) : List Step := a132 (a224 xs)
def a307 (xs : List Step) : List Step := a131 (a225 xs)
def a308 (xs : List Step) : List Step := a134 (a223 xs)
def a309 (xs : List Step) : List Step := a138 (a221 xs)
def a310 (xs : List Step) : List Step := a140 (a219 xs)
def a311 (xs : List Step) : List Step := a229 (a124 xs)
def a312 (xs : List Step) : List Step := a251 (a233 xs)
def a313 (xs : List Step) : List Step := a252 (a250 xs)
def a314 (xs : List Step) : List Step := a93 (a249 xs)
def a315 (xs : List Step) : List Step := a147 (a254 xs)
def a316 (xs : List Step) : List Step := a149 (a230 xs)
def a317 (xs : List Step) : List Step := a241 (a118 xs)
def a318 (xs : List Step) : List Step := a228 (a104 xs)
def a319 (xs : List Step) : List Step := a116 (a245 xs)
def a320 (xs : List Step) : List Step := a243 (a247 xs)
def a321 (xs : List Step) : List Step := a83 (a151 xs)
def a322 (xs : List Step) : List Step := a236 (a99 xs)
def a323 (xs : List Step) : List Step := a82 (a257 xs)
def a324 (xs : List Step) : List Step := a262 (a261 xs)
def a325 (xs : List Step) : List Step := a263 (a259 xs)
def a326 (xs : List Step) : List Step := a105 (a234 xs)
def a327 (xs : List Step) : List Step := a237 (a143 xs)
def a328 (xs : List Step) : List Step := a158 (a102 xs)
def a329 (xs : List Step) : List Step := a266 (a264 xs)
def a330 (xs : List Step) : List Step := a260 (a153 xs)
def a331 (xs : List Step) : List Step := a156 (a101 xs)
def a332 (xs : List Step) : List Step := a270 (a269 xs)
def a333 (xs : List Step) : List Step := a88 (a238 xs)
def a334 (xs : List Step) : List Step := a109 (a268 xs)
def a335 (xs : List Step) : List Step := a271 (a256 xs)
def a336 (xs : List Step) : List Step := a255 (a164 xs)
def a337 (xs : List Step) : List Step := a232 (a242 xs)
def a338 (xs : List Step) : List Step := a273 (a272 xs)
def a339 (xs : List Step) : List Step := a85 (a244 xs)
def a340 (xs : List Step) : List Step := a157 (a87 xs)
def a341 (xs : List Step) : List Step := a89 (a161 xs)
def a342 (xs : List Step) : List Step := a275 (a246 xs)
def a343 (xs : List Step) : List Step := a276 (a274 xs)
def a344 (xs : List Step) : List Step := a97 (a162 xs)
def a345 (xs : List Step) : List Step := a90 (a277 xs)
def a346 (xs : List Step) : List Step := a167 (a119 xs)
def a347 (xs : List Step) : List Step := a115 (a168 xs)
def a348 (xs : List Step) : List Step := a281 (a279 xs)
def a349 (xs : List Step) : List Step := a95 (a159 xs)
def a350 (xs : List Step) : List Step := a94 (a155 xs)
def a351 (xs : List Step) : List Step := a278 (a103 xs)
def a352 (xs : List Step) : List Step := a173 (a113 xs)
def a353 (xs : List Step) : List Step := a127 (a171 xs)
def a354 (xs : List Step) : List Step := a174 (a152 xs)
def a355 (xs : List Step) : List Step := a92 (a172 xs)
def a356 (xs : List Step) : List Step := a284 (a282 xs)
def a357 (xs : List Step) : List Step := a287 (a285 xs)
def a358 (xs : List Step) : List Step := a169 (a86 xs)
def a359 (xs : List Step) : List Step := a265 (a176 xs)
def a360 (xs : List Step) : List Step := a96 (a286 xs)
def a361 (xs : List Step) : List Step := a66 (a67 xs)
def a362 (xs : List Step) : List Step := a128 (a179 xs)
def a363 (xs : List Step) : List Step := a100 (a184 xs)
def a364 (xs : List Step) : List Step := a289 (a291 xs)
def a365 (xs : List Step) : List Step := a292 (a288 xs)
def a366 (xs : List Step) : List Step := a293 (a98 xs)
def a367 (xs : List Step) : List Step := a190 (a148 xs)
def a368 (xs : List Step) : List Step := a294 (a296 xs)
def a369 (xs : List Step) : List Step := a295 (a197 xs)
def a370 (xs : List Step) : List Step := a297 (a298 xs)
def a371 (xs : List Step) : List Step := a79 (a80 xs)
def a372 (xs : List Step) : List Step := a200 (a154 xs)
def a373 (xs : List Step) : List Step := a299 (a106 xs)
def a374 (xs : List Step) : List Step := a303 (a300 xs)
def a375 (xs : List Step) : List Step := a301 (a302 xs)
def a376 (xs : List Step) : List Step := a307 (a306 xs)
def a377 (xs : List Step) : List Step := a308 (a304 xs)
def a378 (xs : List Step) : List Step := a309 (a310 xs)
def a379 (xs : List Step) : List Step := a144 (a305 xs)
def a380 (xs : List Step) : List Step := a258 (a311 xs)
def a381 (xs : List Step) : List Step := a253 (a315 xs)
def a382 (xs : List Step) : List Step := a84 (a316 xs)
def a383 (xs : List Step) : List Step := a313 (a319 xs)
def a384 (xs : List Step) : List Step := a81 (a323 xs)
def a385 (xs : List Step) : List Step := a318 (a326 xs)
def a386 (xs : List Step) : List Step := a329 (a324 xs)
def a387 (xs : List Step) : List Step := a267 (a317 xs)
def a388 (xs : List Step) : List Step := a331 (a328 xs)
def a389 (xs : List Step) : List Step := a79 (a220 xs)
def a390 (xs : List Step) : List Step := a221 (a219 xs)
def a391 (xs : List Step) : List Step := a332 (a334 xs)
def a392 (xs : List Step) : List Step := a325 (a335 xs)
def a393 (xs : List Step) : List Step := a320 (a314 xs)
def a394 (xs : List Step) : List Step := a330 (a232 xs)
def a395 (xs : List Step) : List Step := a339 (a333 xs)
def a396 (xs : List Step) : List Step := a223 (a222 xs)
def a397 (xs : List Step) : List Step := a337 (a133 xs)
def a398 (xs : List Step) : List Step := a343 (a338 xs)
def a399 (xs : List Step) : List Step := a163 (a341 xs)
def a400 (xs : List Step) : List Step := a340 (a342 xs)
def a401 (xs : List Step) : List Step := a344 (a98 xs)
def a402 (xs : List Step) : List Step := a346 (a166 xs)
def a403 (xs : List Step) : List Step := a137 (a246 xs)
def a404 (xs : List Step) : List Step := a345 (a91 xs)
def a405 (xs : List Step) : List Step := a336 (a347 xs)
def a406 (xs : List Step) : List Step := a225 (a224 xs)
def a407 (xs : List Step) : List Step := a238 (a142 xs)
def a408 (xs : List Step) : List Step := a351 (a352 xs)
def a409 (xs : List Step) : List Step := a322 (a100 xs)
def a410 (xs : List Step) : List Step := a280 (a350 xs)
def a411 (xs : List Step) : List Step := a228 (a265 xs)
def a412 (xs : List Step) : List Step := a349 (a327 xs)
def a413 (xs : List Step) : List Step := a355 (a353 xs)
def a414 (xs : List Step) : List Step := a93 (a354 xs)
def a415 (xs : List Step) : List Step := a94 (a283 xs)
def a416 (xs : List Step) : List Step := a356 (a348 xs)
def a417 (xs : List Step) : List Step := a230 (a244 xs)
def a418 (xs : List Step) : List Step := a255 (a234 xs)
def a419 (xs : List Step) : List Step := a42 (a256 xs)
def a420 (xs : List Step) : List Step := a58 (a229 xs)
def a421 (xs : List Step) : List Step := a362 (a360 xs)
def a422 (xs : List Step) : List Step := a95 (a290 xs)
def a423 (xs : List Step) : List Step := a363 (a130 xs)
def a424 (xs : List Step) : List Step := a227 (a226 xs)
def a425 (xs : List Step) : List Step := a65 (a361 xs)
def a426 (xs : List Step) : List Step := a66 (a233 xs)
def a427 (xs : List Step) : List Step := a365 (a357 xs)
def a428 (xs : List Step) : List Step := a50 (a241 xs)
def a429 (xs : List Step) : List Step := a243 (a92 xs)
def a430 (xs : List Step) : List Step := a181 (a97 xs)
def a431 (xs : List Step) : List Step := a366 (a367 xs)
def a432 (xs : List Step) : List Step := a192 (a99 xs)
def a433 (xs : List Step) : List Step := a105 (a106 xs)
def a434 (xs : List Step) : List Step := a236 (a260 xs)
def a435 (xs : List Step) : List Step := a364 (a368 xs)
def a436 (xs : List Step) : List Step := a242 (a103 xs)
def a437 (xs : List Step) : List Step := a39 (a259 xs)
def a438 (xs : List Step) : List Step := a372 (a201 xs)
def a439 (xs : List Step) : List Step := a104 (a176 xs)
def a440 (xs : List Step) : List Step := a115 (a373 xs)
def a441 (xs : List Step) : List Step := a380 (a374 xs)
def a442 (xs : List Step) : List Step := a312 (a376 xs)
def a443 (xs : List Step) : List Step := a379 (a381 xs)
def a444 (xs : List Step) : List Step := a377 (a378 xs)
def a445 (xs : List Step) : List Step := a321 (a382 xs)
def a446 (xs : List Step) : List Step := a387 (a375 xs)
def a447 (xs : List Step) : List Step := a389 (a384 xs)
def a448 (xs : List Step) : List Step := a117 (a386 xs)
def a449 (xs : List Step) : List Step := a392 (a383 xs)
def a450 (xs : List Step) : List Step := a394 (a388 xs)
def a451 (xs : List Step) : List Step := a396 (a390 xs)
def a452 (xs : List Step) : List Step := a398 (a391 xs)
def a453 (xs : List Step) : List Step := a404 (a402 xs)
def a454 (xs : List Step) : List Step := a405 (a106 xs)
def a455 (xs : List Step) : List Step := a400 (a399 xs)
def a456 (xs : List Step) : List Step := a403 (a407 xs)
def a457 (xs : List Step) : List Step := a96 (a409 xs)
def a458 (xs : List Step) : List Step := a397 (a385 xs)
def a459 (xs : List Step) : List Step := a414 (a415 xs)
def a460 (xs : List Step) : List Step := a393 (a237 xs)
def a461 (xs : List Step) : List Step := a412 (a401 xs)
def a462 (xs : List Step) : List Step := a178 (a408 xs)
def a463 (xs : List Step) : List Step := a133 (a411 xs)
def a464 (xs : List Step) : List Step := a320 (a410 xs)
def a465 (xs : List Step) : List Step := a422 (a421 xs)
def a466 (xs : List Step) : List Step := a420 (a424 xs)
def a467 (xs : List Step) : List Step := a425 (a406 xs)
def a468 (xs : List Step) : List Step := a325 (a419 xs)
def a469 (xs : List Step) : List Step := a395 (a91 xs)
def a470 (xs : List Step) : List Step := a92 (a314 xs)
def a471 (xs : List Step) : List Step := a427 (a416 xs)
def a472 (xs : List Step) : List Step := a50 (a317 xs)
def a473 (xs : List Step) : List Step := a245 (a428 xs)
def a474 (xs : List Step) : List Step := a327 (a236 xs)
def a475 (xs : List Step) : List Step := a430 (a431 xs)
def a476 (xs : List Step) : List Step := a318 (a418 xs)
def a477 (xs : List Step) : List Step := a432 (a369 xs)
def a478 (xs : List Step) : List Step := a436 (a104 xs)
def a479 (xs : List Step) : List Step := a336 (a234 xs)
def a480 (xs : List Step) : List Step := a435 (a370 xs)
def a481 (xs : List Step) : List Step := a322 (a337 xs)
def a482 (xs : List Step) : List Step := a90 (a142 xs)
def a483 (xs : List Step) : List Step := a330 (a423 xs)
def a484 (xs : List Step) : List Step := a438 (a439 xs)
def a485 (xs : List Step) : List Step := a443 (a445 xs)
def a486 (xs : List Step) : List Step := a441 (a442 xs)
def a487 (xs : List Step) : List Step := a449 (a446 xs)
def a488 (xs : List Step) : List Step := a451 (a447 xs)
def a489 (xs : List Step) : List Step := a452 (a448 xs)
def a490 (xs : List Step) : List Step := a455 (a453 xs)
def a491 (xs : List Step) : List Step := a322 (a458 xs)
def a492 (xs : List Step) : List Step := a461 (a450 xs)
def a493 (xs : List Step) : List Step := a413 (a459 xs)
def a494 (xs : List Step) : List Step := a242 (a385 xs)
def a495 (xs : List Step) : List Step := a359 (a454 xs)
def a496 (xs : List Step) : List Step := a456 (a393 xs)
def a497 (xs : List Step) : List Step := a466 (a467 xs)
def a498 (xs : List Step) : List Step := a469 (a470 xs)
def a499 (xs : List Step) : List Step := a395 (a460 xs)
def a500 (xs : List Step) : List Step := a472 (a375 xs)
def a501 (xs : List Step) : List Step := a429 (a314 xs)
def a502 (xs : List Step) : List Step := a426 (a406 xs)
def a503 (xs : List Step) : List Step := a463 (a418 xs)
def a504 (xs : List Step) : List Step := a388 (a462 xs)
def a505 (xs : List Step) : List Step := a0 (a471 xs)
def a506 (xs : List Step) : List Step := a468 (a383 xs)
def a507 (xs : List Step) : List Step := a313 (a473 xs)
def a508 (xs : List Step) : List Step := a327 (a434 xs)
def a509 (xs : List Step) : List Step := a357 (a416 xs)
def a510 (xs : List Step) : List Step := a397 (a476 xs)
def a511 (xs : List Step) : List Step := a247 (a410 xs)
def a512 (xs : List Step) : List Step := a475 (a477 xs)
def a513 (xs : List Step) : List Step := a457 (a478 xs)
def a514 (xs : List Step) : List Step := a384 (a417 xs)
def a515 (xs : List Step) : List Step := a464 (a95 xs)
def a516 (xs : List Step) : List Step := a408 (a265 xs)
def a517 (xs : List Step) : List Step := a465 (a181 xs)
def a518 (xs : List Step) : List Step := a484 (a336 xs)
def a519 (xs : List Step) : List Step := a444 (a485 xs)
def a520 (xs : List Step) : List Step := a487 (a486 xs)
def a521 (xs : List Step) : List Step := a358 (a490 xs)
def a522 (xs : List Step) : List Step := a457 (a494 xs)
def a523 (xs : List Step) : List Step := a488 (a395 xs)
def a524 (xs : List Step) : List Step := a460 (a491 xs)
def a525 (xs : List Step) : List Step := a492 (a463 xs)
def a526 (xs : List Step) : List Step := a493 (a465 xs)
def a527 (xs : List Step) : List Step := a489 (a506 xs)
def a528 (xs : List Step) : List Step := a391 (a448 xs)
def a529 (xs : List Step) : List Step := a447 (a417 xs)
def a530 (xs : List Step) : List Step := a496 (a327 xs)
def a531 (xs : List Step) : List Step := a383 (a446 xs)
def a532 (xs : List Step) : List Step := a401 (a450 xs)
def a533 (xs : List Step) : List Step := a504 (a495 xs)
def a534 (xs : List Step) : List Step := a231 (a497 xs)
def a535 (xs : List Step) : List Step := a505 (a452 xs)
def a536 (xs : List Step) : List Step := a441 (a502 xs)
def a537 (xs : List Step) : List Step := a244 (a456 xs)
def a538 (xs : List Step) : List Step := a512 (a423 xs)
def a539 (xs : List Step) : List Step := a498 (a513 xs)
def a540 (xs : List Step) : List Step := a443 (a257 xs)
def a541 (xs : List Step) : List Step := a515 (a474 xs)
def a542 (xs : List Step) : List Step := a371 (a384 xs)
def a543 (xs : List Step) : List Step := a500 (a420 xs)
def a544 (xs : List Step) : List Step := a499 (a481 xs)
def a545 (xs : List Step) : List Step := a508 (a510 xs)
def a546 (xs : List Step) : List Step := a482 (a464 xs)
def a547 (xs : List Step) : List Step := a86 (a455 xs)
def a548 (xs : List Step) : List Step := a374 (a442 xs)
def a549 (xs : List Step) : List Step := a516 (a454 xs)
def a550 (xs : List Step) : List Step := a399 (a453 xs)
def a551 (xs : List Step) : List Step := a518 (a440 xs)
def a552 (xs : List Step) : List Step := a486 (a519 xs)
def a553 (xs : List Step) : List Step := a520 (a444 xs)
def a554 (xs : List Step) : List Step := a523 (a501 xs)
def a555 (xs : List Step) : List Step := a489 (a487 xs)
def a556 (xs : List Step) : List Step := a530 (a491 xs)
def a557 (xs : List Step) : List Step := a521 (a493 xs)
def a558 (xs : List Step) : List Step := a535 (a386 xs)
def a559 (xs : List Step) : List Step := a532 (a462 xs)
def a560 (xs : List Step) : List Step := a539 (a433 xs)
def a561 (xs : List Step) : List Step := a488 (a498 xs)
def a562 (xs : List Step) : List Step := a509 (a527 xs)
def a563 (xs : List Step) : List Step := a525 (a479 xs)
def a564 (xs : List Step) : List Step := a378 (a485 xs)
def a565 (xs : List Step) : List Step := a544 (a385 xs)
def a566 (xs : List Step) : List Step := a450 (a503 xs)
def a567 (xs : List Step) : List Step := a492 (a549 xs)
def a568 (xs : List Step) : List Step := a483 (a533 xs)
def a569 (xs : List Step) : List Step := a554 (a522 xs)
def a570 (xs : List Step) : List Step := a552 (a86 xs)
def a571 (xs : List Step) : List Step := a519 (a521 xs)
def a572 (xs : List Step) : List Step := a528 (a520 xs)
def a573 (xs : List Step) : List Step := a559 (a495 xs)
def a574 (xs : List Step) : List Step := a542 (a560 xs)
def a575 (xs : List Step) : List Step := a497 (a561 xs)
def a576 (xs : List Step) : List Step := a555 (a536 xs)
def a577 (xs : List Step) : List Step := a488 (a565 xs)
def a578 (xs : List Step) : List Step := a552 (a537 xs)
def a579 (xs : List Step) : List Step := a572 (a377 xs)
def a580 (xs : List Step) : List Step := a548 (a519 xs)
def a581 (xs : List Step) : List Step := a442 (a571 xs)
def a582 (xs : List Step) : List Step := a446 (a578 xs)
def a583 (xs : List Step) : List Step := a519 (a557 xs)
end R37
open R37 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row37 : Row := ⟨37, 16, 325, 794160, [⟨(16,2226553922550095691442),999024,a505 (a398 (a332 (a268 (a386 (a437 (a419 (a45 (a250 (a473 (a239 (a55 (a534 (a396 (a221 (a78 (a574 []))))))))))))))))⟩,
  ⟨(17,2161930283854600095936),997301,a505 (a398 (a332 (a268 (a386 (a437 (a419 (a507 (a239 (a55 (a534 (a396 (a221 (a78 (a574 []))))))))))))))⟩,
  ⟨(18,2100950382590557742163),995675,a505 (a398 (a332 (a268 (a386 (a437 (a419 (a507 (a239 (a55 (a534 (a451 (a574 []))))))))))))⟩,
  ⟨(19,2043128437337116632055),994133,a558 (a437 (a419 (a507 (a239 (a55 (a534 (a451 (a574 []))))))))⟩,
  ⟨(20,1988197034841102766537),992668,a558 (a437 (a419 (a507 (a301 (a534 (a451 (a574 [])))))))⟩,
  ⟨(21,1935852549958278841851),991272,a558 (a468 (a507 (a301 (a534 (a451 (a574 []))))))⟩,
  ⟨(22,1885838123200132890582),989938,a558 (a468 (a507 (a301 (a534 (a488 (a560 []))))))⟩,
  ⟨(23,1837963944698812628919),988661,a558 (a468 (a507 (a301 (a534 (a561 (a457 (a242 (a318 (a433 [])))))))))⟩,
  ⟨(24,1792038658957574255841),987436,a558 (a468 (a507 (a375 (a575 (a457 (a242 (a318 (a433 []))))))))⟩,
  ⟨(25,1747916819008716445621),986259,a558 (a468 (a507 (a375 (a575 (a522 [])))))⟩,
  ⟨(26,1705410558657328171606),985125,a558 (a506 (a428 (a375 (a575 (a522 [])))))⟩,
  ⟨(27,1664597534431512723891),984173,a471 (a527 (a428 (a375 (a575 (a522 [])))))⟩,
  ⟨(28,1626098037537629243464),983122,a471 (a527 (a428 (a375 (a575 (a522 [])))))⟩,
  ⟨(29,1589361146258417059129),982241,a2 (a288 (a562 (a500 (a575 (a522 [])))))⟩,
  ⟨(30,1554574525188169825056),981263,a2 (a288 (a562 (a500 (a497 (a569 [])))))⟩,
  ⟨(31,1521272383369591254510),980443,a288 (a562 (a543 (a227 (a300 (a361 (a406 (a569 [])))))))⟩,
  ⟨(32,1489406139720427571167),979528,a288 (a562 (a543 (a227 (a300 (a361 (a406 (a569 [])))))))⟩,
  ⟨(33,1459101035055042181422),978762,a4 (a562 (a543 (a374 (a361 (a406 (a569 []))))))⟩,
  ⟨(34,1429992928945372894018),977902,a4 (a562 (a543 (a374 (a502 (a569 [])))))⟩,
  ⟨(35,1402121383418028417631),977183,a562 (a543 (a374 (a502 (a569 []))))⟩,
  ⟨(36,1375322605464040257788),976372,a509 (a489 (a449 (a543 (a374 (a502 (a569 []))))))⟩,
  ⟨(37,1349822151754911341869),975695,a6 (a285 (a416 (a489 (a449 (a500 (a58 (a311 (a374 (a502 (a569 []))))))))))⟩,
  ⟨(38,1324944626320333383418),974928,a6 (a285 (a416 (a489 (a449 (a500 (a58 (a311 (a374 (a502 (a569 []))))))))))⟩,
  ⟨(39,1301400590411431005806),974288,a285 (a416 (a489 (a449 (a500 (a536 (a569 []))))))⟩,
  ⟨(40,1278417111567108618110),973663,a8 (a416 (a489 (a449 (a500 (a536 (a569 []))))))⟩,
  ⟨(41,1256579982811563108472),972955,a8 (a416 (a576 (a569 [])))⟩,
  ⟨(42,1235268391182188632295),972361,a416 (a576 (a569 []))⟩,
  ⟨(43,1214898636838239205633),971686,a416 (a576 (a523 (a393 (a522 []))))⟩,
  ⟨(44,1195135358996740156501),971122,a10 (a282 (a348 (a576 (a523 (a393 (a522 []))))))⟩,
  ⟨(45,1176105350068942427528),970478,a10 (a282 (a348 (a576 (a488 (a499 (a409 (a494 [])))))))⟩,
  ⟨(46,1157661251526766440176),969940,a282 (a348 (a576 (a488 (a499 (a409 (a494 []))))))⟩,
  ⟨(48,1122585801470404971069),968810,a12 (a348 (a555 (a441 (a312 (a406 (a488 (a499 (a409 (a494 [])))))))))⟩,
  ⟨(49,1105857668305082688546),968305,a348 (a555 (a441 (a312 (a406 (a577 [])))))⟩,
  ⟨(50,1089684436662697212298),967728,a348 (a555 (a441 (a312 (a406 (a577 [])))))⟩,
  ⟨(52,1058733835434779864089),966690,a14 (a279 (a555 (a441 (a312 (a307 (a224 (a577 [])))))))⟩,
  ⟨(53,1043848895055949686527),966225,a279 (a555 (a441 (a312 (a307 (a224 (a577 []))))))⟩,
  ⟨(55,1015548529322817865745),965246,a16 (a489 (a520 (a577 [])))⟩,
  ⟨(56,1001904748980659680254),964732,a16 (a489 (a520 (a577 [])))⟩,
  ⟨(58,975839116357105093502),963807,a489 (a520 (a488 (a499 (a491 []))))⟩,
  ⟨(59,963323402334185872687),963393,a18 (a274 (a338 (a572 (a488 (a499 (a491 []))))))⟩,
  ⟨(61,939268747161750466783),962515,a274 (a338 (a572 (a308 (a222 (a390 (a447 (a499 (a491 []))))))))⟩,
  ⟨(62,927622517592034073946),962121,a20 (a338 (a572 (a308 (a222 (a390 (a447 (a499 (a491 []))))))))⟩,
  ⟨(64,905338860672697981770),961285,a338 (a579 (a390 (a447 (a499 (a491 [])))))⟩,
  ⟨(66,884134392956850254369),960476,a22 (a272 (a579 (a390 (a529 (a333 (a524 []))))))⟩,
  ⟨(68,863821384384280322684),959692,a272 (a579 (a390 (a529 (a333 (a524 [])))))⟩,
  ⟨(69,854077825659806351498),959277,a272 (a579 (a390 (a529 (a137 (a333 (a524 []))))))⟩,
  ⟨(71,835121133238220571762),958529,a24 (a579 (a390 (a529 (a137 (a333 (a524 []))))))⟩,
  ⟨(73,817063178527561055215),957802,a579 (a309 (a219 (a529 (a137 (a333 (a524 []))))))⟩,
  ⟨(75,799777412552996148142),957153,a269 (a334 (a448 (a520 (a377 (a309 (a219 (a529 (a403 (a238 (a524 []))))))))))⟩,
  ⟨(77,783127716930741554506),956464,a28 (a334 (a448 (a520 (a377 (a309 (a219 (a529 (a403 (a238 (a524 []))))))))))⟩,
  ⟨(79,767252247185402742208),955794,a334 (a448 (a553 (a529 (a403 (a238 (a524 []))))))⟩,
  ⟨(81,751915731916509917752),955141,a268 (a448 (a553 (a529 (a403 (a238 (a524 []))))))⟩,
  ⟨(84,730210237956485442695),954218,a30 (a448 (a553 (a305 (a514 (a403 (a238 (a524 [])))))))⟩,
  ⟨(86,716393479392433937065),953553,a30 (a448 (a553 (a305 (a514 (a456 (a524 []))))))⟩,
  ⟨(88,702985990657336392222),952955,a448 (a553 (a305 (a514 (a456 (a524 [])))))⟩,
  ⟨(91,683911720315428330895),952156,a32 (a264 (a324 (a553 (a305 (a514 (a556 []))))))⟩,
  ⟨(93,671733798018584272896),951543,a32 (a264 (a324 (a553 (a305 (a514 (a556 []))))))⟩,
  ⟨(95,659965190831325342729),950990,a264 (a324 (a553 (a379 (a514 (a556 [])))))⟩,
  ⟨(98,643065882218256792728),950206,a34 (a324 (a553 (a379 (a514 (a556 [])))))⟩,
  ⟨(101,626963422853233270900),949402,a324 (a553 (a379 (a253 (a323 (a417 (a556 []))))))⟩,
  ⟨(103,616676622593959170341),948937,a36 (a261 (a553 (a379 (a253 (a323 (a417 (a556 [])))))))⟩,
  ⟨(106,601852642764467279362),948173,a261 (a553 (a379 (a253 (a254 (a257 (a417 (a556 [])))))))⟩,
  ⟨(109,587732992637394259542),947471,a38 (a553 (a540 (a417 (a556 []))))⟩,
  ⟨(112,574123869023833428755),946749,a553 (a540 (a417 (a556 [])))⟩,
  ⟨(115,561220830582471085370),946086,a437 (a335 (a531 (a486 (a444 (a540 (a417 (a496 (a508 (a458 [])))))))))⟩,
  ⟨(118,548789511025473925700),945440,a259 (a335 (a531 (a486 (a444 (a540 (a417 (a496 (a508 (a458 [])))))))))⟩,
  ⟨(121,536923147204469113100),944811,a41 (a335 (a531 (a486 (a444 (a540 (a316 (a244 (a496 (a508 (a458 []))))))))))⟩,
  ⟨(125,521846308146361879746),943936,a335 (a531 (a486 (a444 (a540 (a316 (a244 (a496 (a545 []))))))))⟩,
  ⟨(128,511022198583794369239),943344,a419 (a531 (a486 (a444 (a540 (a316 (a244 (a496 (a545 []))))))))⟩,
  ⟨(131,500656413793882372660),942765,a256 (a531 (a552 (a244 (a496 (a545 [])))))⟩,
  ⟨(135,487370307903719394325),941991,a44 (a531 (a552 (a244 (a496 (a545 [])))))⟩,
  ⟨(139,474805352540295386431),941241,a531 (a578 (a320 (a280 (a249 (a545 [])))))⟩,
  ⟨(142,465700521198449970123),940644,a531 (a578 (a320 (a280 (a249 (a545 [])))))⟩,
  ⟨(146,454152811881440618023),939933,a107 (a250 (a319 (a582 (a320 (a280 (a249 (a474 (a330 (a510 [])))))))))⟩,
  ⟨(150,443066775828427744991),939332,a47 (a319 (a582 (a320 (a280 (a249 (a474 (a330 (a510 []))))))))⟩,
  ⟨(154,432622420081353679827),938599,a47 (a319 (a582 (a320 (a280 (a249 (a474 (a330 (a397 (a411 (a418 []))))))))))⟩,
  ⟨(158,422531143123871643305),937943,a319 (a582 (a541 (a330 (a397 (a411 (a418 []))))))⟩,
  ⟨(163,410461180141181269806),937133,a245 (a582 (a541 (a330 (a397 (a411 (a418 []))))))⟩,
  ⟨(167,401367773209715611692),936543,a49 (a582 (a541 (a394 (a156 (a242 (a503 []))))))⟩,
  ⟨(172,390424869170860686664),935777,a446 (a570 (a340 (a456 (a541 (a394 (a156 (a242 (a503 []))))))))⟩,
  ⟨(176,382030999448202504746),935191,a500 (a570 (a340 (a456 (a541 (a394 (a156 (a242 (a503 []))))))))⟩,
  ⟨(181,372071202520986690805),934491,a317 (a375 (a570 (a340 (a456 (a541 (a566 []))))))⟩,
  ⟨(186,362540241036697367153),933810,a52 (a118 (a375 (a570 (a340 (a456 (a541 (a566 [])))))))⟩,
  ⟨(191,353460655219479727684),933124,a118 (a375 (a570 (a340 (a456 (a464 (a412 (a236 (a566 []))))))))⟩,
  ⟨(196,344808172045101702324),932479,a375 (a570 (a400 (a407 (a464 (a412 (a236 (a566 [])))))))⟩,
  ⟨(201,336505280000450575772),931852,a54 (a240 (a302 (a570 (a400 (a407 (a464 (a412 (a236 (a566 [])))))))))⟩,
  ⟨(207,327042337929733084356),931106,a240 (a302 (a570 (a400 (a341 (a546 (a412 (a236 (a566 []))))))))⟩,
  ⟨(212,319521894556464367603),930512,a55 (a302 (a570 (a400 (a341 (a546 (a492 (a503 [])))))))⟩,
  ⟨(218,310854020356674389438),929804,a302 (a570 (a400 (a341 (a546 (a492 (a503 []))))))⟩,
  ⟨(224,302652570484593627624),929117,a231 (a552 (a547 (a546 (a492 (a503 [])))))⟩,
  ⟨(230,294838470661408517500),928469,a57 (a552 (a547 (a546 (a563 []))))⟩,
  ⟨(236,287358104883302778200),927758,a57 (a552 (a547 (a546 (a563 []))))⟩,
  ⟨(243,279070604062823316114),927070,a58 (a311 (a580 (a547 (a345 (a464 (a563 []))))))⟩,
  ⟨(249,272267063600349244116),926473,a311 (a580 (a547 (a345 (a464 (a563 [])))))⟩,
  ⟨(256,264763101412947296467),925709,a311 (a580 (a547 (a345 (a243 (a166 (a511 (a563 [])))))))⟩,
  ⟨(263,257630924130631195549),925040,a60 (a124 (a580 (a86 (a490 (a511 (a563 []))))))⟩,
  ⟨(270,250770202375695304999),924371,a124 (a580 (a86 (a490 (a511 (a563 [])))))⟩,
  ⟨(277,244286411499221733831),923737,a580 (a86 (a490 (a511 (a525 (a454 [])))))⟩,
  ⟨(285,237200619326115603861),923023,a62 (a121 (a300 (a442 (a519 (a86 (a490 (a511 (a525 (a454 [])))))))))⟩,
  ⟨(293,230494851181414066946),922329,a121 (a300 (a581 (a511 (a525 (a454 [])))))⟩,
  ⟨(300,224914818854372858159),921746,a300 (a581 (a511 (a492 (a278 (a411 (a454 []))))))⟩,
  ⟨(309,218062689973292493288),921014,a64 (a235 (a581 (a511 (a492 (a278 (a411 (a454 [])))))))⟩,
  ⟨(317,212289382099934684489),920375,a235 (a581 (a247 (a171 (a410 (a492 (a278 (a411 (a454 []))))))))⟩,
  ⟨(325,206769658080068391402),919767,a65 (a581 (a247 (a171 (a410 (a492 (a278 (a411 (a454 []))))))))⟩,
  ⟨(334,200867872871493754168),919077,a581 (a413 (a410 (a492 (a278 (a411 (a454 []))))))⟩,
  ⟨(343,195264093262774326925),918420,a426 (a376 (a571 (a413 (a410 (a567 [])))))⟩,
  ⟨(353,189333676092726244868),917703,a233 (a376 (a571 (a413 (a410 (a567 [])))))⟩,
  ⟨(362,184288965828228271389),917083,a67 (a376 (a571 (a413 (a414 (a350 (a567 []))))))⟩,
  ⟨(372,178922003326738589878),916404,a376 (a571 (a413 (a414 (a350 (a567 [])))))⟩,
  ⟨(382,173854410572840480121),915744,a225 (a306 (a583 (a567 [])))⟩,
  ⟨(392,169003776310733615600),915113,a69 (a306 (a583 (a567 [])))⟩,
  ⟨(403,163962478037458458266),914419,a306 (a583 (a492 (a408 (a495 []))))⟩,
  ⟨(414,159169643342444554389),913757,a224 (a583 (a492 (a408 (a495 []))))⟩,
  ⟨(425,154625538330257480251),913112,a71 (a583 (a349 (a237 (a286 (a532 (a408 (a495 [])))))))⟩,
  ⟨(436,150297479404473811099),912483,a583 (a349 (a237 (a286 (a573 []))))⟩,
  ⟨(448,145811040032256790549),911811,a223 (a304 (a564 (a557 (a349 (a237 (a286 (a573 [])))))))⟩,
  ⟨(460,141562326777190123990),911167,a73 (a304 (a564 (a557 (a349 (a421 (a573 []))))))⟩,
  ⟨(473,137211358583615623972),910409,a73 (a304 (a564 (a521 (a526 (a573 [])))))⟩,
  ⟨(485,133369758460953005952),909791,a304 (a564 (a521 (a526 (a573 []))))⟩,
  ⟨(499,129149203570316497386),909090,a222 (a564 (a557 (a517 (a573 []))))⟩,
  ⟨(512,125412267838404370223),908461,a75 (a564 (a182 (a86 (a490 (a493 (a517 (a573 [])))))))⟩,
  ⟨(526,121579714635433779014),907797,a564 (a289 (a490 (a493 (a517 (a573 [])))))⟩,
  ⟨(540,117949730574843231328),907151,a221 (a310 (a485 (a289 (a87 (a342 (a550 (a493 (a517 (a401 (a568 []))))))))))⟩,
  ⟨(555,114255830156787478726),906482,a77 (a310 (a485 (a289 (a185 (a342 (a550 (a493 (a517 (a401 (a568 []))))))))))⟩,
  ⟨(570,110752128808742537576),905832,a310 (a485 (a364 (a160 (a246 (a550 (a493 (a517 (a401 (a568 [])))))))))⟩,
  ⟨(585,107432416685178790006),905190,a219 (a485 (a364 (a187 (a246 (a550 (a526 (a430 (a366 (a568 [])))))))))⟩,
  ⟨(601,104072167548706298520),904537,a108 (a485 (a364 (a294 (a139 (a550 (a526 (a430 (a366 (a190 (a568 []))))))))))⟩,
  ⟨(617,100866001099803348870),903826,a108 (a485 (a364 (a294 (a139 (a550 (a526 (a430 (a366 (a190 (a568 []))))))))))⟩,
  ⟨(651,94588369871678073816),902508,a305 (a381 (a445 (a364 (a294 (a191 (a341 (a453 (a526 (a475 (a432 (a295 (a423 (a533 [])))))))))))))⟩,
  ⟨(686,88771042071551850212),901236,a220 (a381 (a445 (a435 (a195 (a453 (a526 (a475 (a432 (a295 (a423 (a533 [])))))))))))⟩,
  ⟨(705,85863474314888169445),900574,a112 (a381 (a445 (a435 (a297 (a277 (a91 (a402 (a526 (a538 (a533 []))))))))))⟩,
  ⟨(744,80338443872605119929),899261,a81 (a315 (a445 (a480 (a91 (a402 (a526 (a538 (a504 (a200 (a495 []))))))))))⟩,
  ⟨(784,75239748065201707055),897920,a315 (a445 (a480 (a402 (a526 (a538 (a504 (a551 [])))))))⟩,
  ⟨(850,67897246722074265121),895959,a445 (a480 (a203 (a204 (a205 (a493 (a95 (a206 (a207 (a421 (a538 (a504 (a551 []))))))))))))⟩,
  ⟨(896,63423099982418869157),894681,a382 (a480 (a203 (a204 (a205 (a208 (a353 (a459 (a95 (a206 (a207 (a209 (a360 (a538 (a210 (a156 (a211 (a101 (a212 (a328 (a462 (a551 [])))))))))))))))))))))⟩,
  ⟨(920,61259891882324816090),894044,a316 (a480 (a203 (a204 (a205 (a208 (a213 (a171 (a459 (a95 (a206 (a207 (a209 (a214 (a286 (a538 (a210 (a156 (a211 (a101 (a328 (a462 (a551 []))))))))))))))))))))))⟩,
  ⟨(945,59131697316390181697),893396,a230 (a480 (a203 (a204 (a205 (a208 (a213 (a215 (a459 (a95 (a206 (a207 (a209 (a214 (a216 (a143 (a538 (a210 (a156 (a211 (a101 (a328 (a462 (a551 [])))))))))))))))))))))))⟩,
  ⟨(997,55058558729182189664),892032,a136 (a480 (a203 (a204 (a205 (a208 (a213 (a215 (a217 (a354 (a415 (a95 (a206 (a207 (a209 (a214 (a216 (a218 (a538 (a210 (a156 (a211 (a101 (a212 (a328 (a462 (a551 []))))))))))))))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step36 : link row36 state36 state37 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step37 : link row37 state37 state38 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step36
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step37
