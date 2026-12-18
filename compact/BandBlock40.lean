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
namespace R40
def a0 (xs : List Step) : List Step := ⟨1,943017,(16,6667242064)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,941552,(17,6519968700)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,940173,(18,6380727615)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,938871,(19,6248961892)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,937637,(20,6124379537)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,936464,(21,6004973080)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,935348,(22,5891734097)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,934282,(23,5783075000)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,933263,(24,5678717858)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,932287,(25,5578538980)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,931350,(26,5482816482)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,930449,(27,5389800345)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,929582,(28,5299967647)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,928746,(29,5214016105)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,927939,(30,5130360832)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,926405,(32,4971554157)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,924966,(34,4821671455)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,923611,(36,4679300124)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,922331,(38,4545537608)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,921119,(40,4417362560)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,919968,(42,4296309725)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,918871,(44,4180664007)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,917824,(46,4069059088)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,916823,(48,3962853347)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,915864,(50,3860433733)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,914943,(52,3762204825)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,913628,(55,3620896318)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,912385,(58,3487509593)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,911206,(61,3361348377)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,910085,(64,3240232155)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,908671,(68,3088374638)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,907666,(71,2979267002)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,907020,(73,2910117314)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,905780,(77,2776593329)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,904605,(81,2650901898)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,903761,(84,2561097128)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,902684,(88,2445711416)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,901909,(91,2363413427)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,900914,(95,2258295590)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,899501,(101,2111677276)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,898387,(106,1997130485)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,897744,(109,1931069749)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,896512,(115,1807228309)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,895343,(121,1692826161)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,894597,(125,1620286553)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,892833,(135,1454000767)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,891677,(142,1349675196)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨2,886782,(88,2445711416)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨2,885044,(95,2258295590)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨2,883655,(101,2111677276)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨2,881930,(109,1931069749)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨2,879571,(121,1692826161)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨2,877782,(131,1517992638)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨2,876449,(139,1393686659)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨2,874539,(154,1185499811)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,874739,(300,268300776)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,871792,(343,185791370)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨2,880719,(115,1807228309)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,893522,(131,1517992638)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨2,887841,(84,2561097128)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,927159,(31,5050148435)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨2,875345,(146,1292477682)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,872945,(325,217188738)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,925674,(33,4895143053)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,909367,(66,3163058527)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,900196,(98,2183700389)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,875890,(285,304958275)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,924278,(35,4749222777)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,922962,(37,4611899843)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,914497,(53,3713984298)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,906391,(75,2842213858)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨2,886021,(91,2363413427)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,921717,(39,4480658880)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,897119,(112,1868108812)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨2,878838,(125,1620286553)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,913206,(56,3575503678)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,905185,(79,2713017150)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨2,882561,(106,1997130485)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,920536,(41,4356397104)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,895920,(118,1749005016)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,911985,(59,3444482735)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,919413,(43,4237601401)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,903216,(86,2502328817)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,899048,(103,2064753386)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,910826,(62,3320425707)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,892165,(139,1393686659)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,918342,(45,4124319776)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,894053,(128,1568235698)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,901406,(93,2310326842)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨2,884338,(98,2183700389)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,908331,(69,3051515591)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,874076,(309,248213725)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,877105,(135,1454000767)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,881316,(112,1868108812)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,876530,(277,327599250)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,880137,(118,1749005016)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,891042,(146,1292477682)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨2,887305,(86,2502328817)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,890425,(150,1237314290)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,889824,(154,1185499811)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,885527,(93,2310326842)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,889239,(158,1136844911)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,888529,(163,1078026250)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨2,883211,(103,2064753386)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,887977,(167,1032934911)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,887305,(172,979780089)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,886782,(176,939968566)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,886146,(181,891278922)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,885527,(186,845450562)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,884925,(191,801764195)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨2,874739,(150,1237314290)⟩ :: xs
def a111 (xs : List Step) : List Step := a40 (a41 xs)
def a112 (xs : List Step) : List Step := a43 (a44 xs)
def a113 (xs : List Step) : List Step := a58 (a45 xs)
def a114 (xs : List Step) : List Step := a57 (a51 xs)
def a115 (xs : List Step) : List Step := a36 (a37 xs)
def a116 (xs : List Step) : List Step := a53 (a61 xs)
def a117 (xs : List Step) : List Step := a34 (a35 xs)
def a118 (xs : List Step) : List Step := a62 (a56 xs)
def a119 (xs : List Step) : List Step := a46 (a59 xs)
def a120 (xs : List Step) : List Step := a31 (a32 xs)
def a121 (xs : List Step) : List Step := a65 (a39 xs)
def a122 (xs : List Step) : List Step := a66 (a55 xs)
def a123 (xs : List Step) : List Step := a24 (a25 xs)
def a124 (xs : List Step) : List Step := a48 (a49 xs)
def a125 (xs : List Step) : List Step := a22 (a23 xs)
def a126 (xs : List Step) : List Step := a64 (a30 xs)
def a127 (xs : List Step) : List Step := a28 (a29 xs)
def a128 (xs : List Step) : List Step := a73 (a42 xs)
def a129 (xs : List Step) : List Step := a13 (a14 xs)
def a130 (xs : List Step) : List Step := a47 (a71 xs)
def a131 (xs : List Step) : List Step := a74 (a52 xs)
def a132 (xs : List Step) : List Step := a11 (a12 xs)
def a133 (xs : List Step) : List Step := a20 (a21 xs)
def a134 (xs : List Step) : List Step := a70 (a33 xs)
def a135 (xs : List Step) : List Step := a9 (a10 xs)
def a136 (xs : List Step) : List Step := a60 (a15 xs)
def a137 (xs : List Step) : List Step := a7 (a8 xs)
def a138 (xs : List Step) : List Step := a77 (a50 xs)
def a139 (xs : List Step) : List Step := a5 (a6 xs)
def a140 (xs : List Step) : List Step := a63 (a16 xs)
def a141 (xs : List Step) : List Step := a3 (a4 xs)
def a142 (xs : List Step) : List Step := a69 (a26 xs)
def a143 (xs : List Step) : List Step := a1 (a2 xs)
def a144 (xs : List Step) : List Step := a18 (a19 xs)
def a145 (xs : List Step) : List Step := a67 (a17 xs)
def a146 (xs : List Step) : List Step := a75 (a27 xs)
def a147 (xs : List Step) : List Step := a88 (a38 xs)
def a148 (xs : List Step) : List Step := a54 (a94 xs)
def a149 (xs : List Step) : List Step := a96 (a98 xs)
def a150 (xs : List Step) : List Step := a99 (a101 xs)
def a151 (xs : List Step) : List Step := a116 (a54 xs)
def a152 (xs : List Step) : List Step := a125 (a123 xs)
def a153 (xs : List Step) : List Step := a115 (a38 xs)
def a154 (xs : List Step) : List Step := a112 (a113 xs)
def a155 (xs : List Step) : List Step := a126 (a120 xs)
def a156 (xs : List Step) : List Step := a111 (a128 xs)
def a157 (xs : List Step) : List Step := a122 (a118 xs)
def a158 (xs : List Step) : List Step := a132 (a129 xs)
def a159 (xs : List Step) : List Step := a119 (a130 xs)
def a160 (xs : List Step) : List Step := a114 (a131 xs)
def a161 (xs : List Step) : List Step := a137 (a135 xs)
def a162 (xs : List Step) : List Step := a124 (a50 xs)
def a163 (xs : List Step) : List Step := a141 (a139 xs)
def a164 (xs : List Step) : List Step := a136 (a140 xs)
def a165 (xs : List Step) : List Step := a27 (a127 xs)
def a166 (xs : List Step) : List Step := a76 (a117 xs)
def a167 (xs : List Step) : List Step := a0 (a143 xs)
def a168 (xs : List Step) : List Step := a144 (a133 xs)
def a169 (xs : List Step) : List Step := a121 (a83 xs)
def a170 (xs : List Step) : List Step := a145 (a68 xs)
def a171 (xs : List Step) : List Step := a142 (a146 xs)
def a172 (xs : List Step) : List Step := a72 (a19 xs)
def a173 (xs : List Step) : List Step := a49 (a138 xs)
def a174 (xs : List Step) : List Step := a48 (a89 xs)
def a175 (xs : List Step) : List Step := a84 (a29 xs)
def a176 (xs : List Step) : List Step := a80 (a28 xs)
def a177 (xs : List Step) : List Step := a16 (a17 xs)
def a178 (xs : List Step) : List Step := a81 (a21 xs)
def a179 (xs : List Step) : List Step := a78 (a20 xs)
def a180 (xs : List Step) : List Step := a55 (a56 xs)
def a181 (xs : List Step) : List Step := a52 (a53 xs)
def a182 (xs : List Step) : List Step := a85 (a46 xs)
def a183 (xs : List Step) : List Step := a149 (a150 xs)
def a184 (xs : List Step) : List Step := a151 (a157 xs)
def a185 (xs : List Step) : List Step := a161 (a158 xs)
def a186 (xs : List Step) : List Step := a156 (a79 xs)
def a187 (xs : List Step) : List Step := a117 (a153 xs)
def a188 (xs : List Step) : List Step := a155 (a134 xs)
def a189 (xs : List Step) : List Step := a167 (a163 xs)
def a190 (xs : List Step) : List Step := a162 (a114 xs)
def a191 (xs : List Step) : List Step := a111 (a42 xs)
def a192 (xs : List Step) : List Step := a168 (a152 xs)
def a193 (xs : List Step) : List Step := a164 (a170 xs)
def a194 (xs : List Step) : List Step := a26 (a165 xs)
def a195 (xs : List Step) : List Step := a154 (a119 xs)
def a196 (xs : List Step) : List Step := a166 (a82 xs)
def a197 (xs : List Step) : List Step := a112 (a87 xs)
def a198 (xs : List Step) : List Step := a18 (a172 xs)
def a199 (xs : List Step) : List Step := a159 (a124 xs)
def a200 (xs : List Step) : List Step := a138 (a160 xs)
def a201 (xs : List Step) : List Step := a147 (a169 xs)
def a202 (xs : List Step) : List Step := a113 (a85 xs)
def a203 (xs : List Step) : List Step := a174 (a173 xs)
def a204 (xs : List Step) : List Step := a122 (a91 xs)
def a205 (xs : List Step) : List Step := a30 (a120 xs)
def a206 (xs : List Step) : List Step := a176 (a175 xs)
def a207 (xs : List Step) : List Step := a179 (a178 xs)
def a208 (xs : List Step) : List Step := a92 (a116 xs)
def a209 (xs : List Step) : List Step := a55 (a118 xs)
def a210 (xs : List Step) : List Step := a171 (a127 xs)
def a211 (xs : List Step) : List Step := a181 (a54 xs)
def a212 (xs : List Step) : List Step := a136 (a177 xs)
def a213 (xs : List Step) : List Step := a78 (a133 xs)
def a214 (xs : List Step) : List Step := a126 (a90 xs)
def a215 (xs : List Step) : List Step := a46 (a47 xs)
def a216 (xs : List Step) : List Step := a182 (a183 xs)
def a217 (xs : List Step) : List Step := a189 (a185 xs)
def a218 (xs : List Step) : List Step := a33 (a187 xs)
def a219 (xs : List Step) : List Step := a190 (a52 xs)
def a220 (xs : List Step) : List Step := a192 (a194 xs)
def a221 (xs : List Step) : List Step := a191 (a195 xs)
def a222 (xs : List Step) : List Step := a186 (a197 xs)
def a223 (xs : List Step) : List Step := a199 (a200 xs)
def a224 (xs : List Step) : List Step := a193 (a198 xs)
def a225 (xs : List Step) : List Step := a115 (a201 xs)
def a226 (xs : List Step) : List Step := a188 (a196 xs)
def a227 (xs : List Step) : List Step := a152 (a171 xs)
def a228 (xs : List Step) : List Step := a204 (a118 xs)
def a229 (xs : List Step) : List Step := a202 (a159 xs)
def a230 (xs : List Step) : List Step := a153 (a121 xs)
def a231 (xs : List Step) : List Step := a142 (a165 xs)
def a232 (xs : List Step) : List Step := a156 (a154 xs)
def a233 (xs : List Step) : List Step := a151 (a209 xs)
def a234 (xs : List Step) : List Step := a164 (a17 xs)
def a235 (xs : List Step) : List Step := a160 (a184 xs)
def a236 (xs : List Step) : List Step := a208 (a148 xs)
def a237 (xs : List Step) : List Step := a203 (a93 xs)
def a238 (xs : List Step) : List Step := a211 (a180 xs)
def a239 (xs : List Step) : List Step := a80 (a127 xs)
def a240 (xs : List Step) : List Step := a120 (a134 xs)
def a241 (xs : List Step) : List Step := a15 (a177 xs)
def a242 (xs : List Step) : List Step := a113 (a216 xs)
def a243 (xs : List Step) : List Step := a221 (a47 xs)
def a244 (xs : List Step) : List Step := a223 (a184 xs)
def a245 (xs : List Step) : List Step := a225 (a222 xs)
def a246 (xs : List Step) : List Step := a218 (a39 xs)
def a247 (xs : List Step) : List Step := a220 (a205 xs)
def a248 (xs : List Step) : List Step := a186 (a154 xs)
def a249 (xs : List Step) : List Step := a206 (a226 xs)
def a250 (xs : List Step) : List Step := a188 (a187 xs)
def a251 (xs : List Step) : List Step := a166 (a230 xs)
def a252 (xs : List Step) : List Step := a219 (a233 xs)
def a253 (xs : List Step) : List Step := a217 (a234 xs)
def a254 (xs : List Step) : List Step := a224 (a133 xs)
def a255 (xs : List Step) : List Step := a236 (a228 xs)
def a256 (xs : List Step) : List Step := a207 (a227 xs)
def a257 (xs : List Step) : List Step := a153 (a169 xs)
def a258 (xs : List Step) : List Step := a152 (a210 xs)
def a259 (xs : List Step) : List Step := a229 (a203 xs)
def a260 (xs : List Step) : List Step := a237 (a160 xs)
def a261 (xs : List Step) : List Step := a190 (a238 xs)
def a262 (xs : List Step) : List Step := a232 (a159 xs)
def a263 (xs : List Step) : List Step := a240 (a196 xs)
def a264 (xs : List Step) : List Step := a193 (a192 xs)
def a265 (xs : List Step) : List Step := a162 (a235 xs)
def a266 (xs : List Step) : List Step := a163 (a185 xs)
def a267 (xs : List Step) : List Step := a92 (a151 xs)
def a268 (xs : List Step) : List Step := a219 (a184 xs)
def a269 (xs : List Step) : List Step := a247 (a246 xs)
def a270 (xs : List Step) : List Step := a121 (a243 xs)
def a271 (xs : List Step) : List Step := a220 (a155 xs)
def a272 (xs : List Step) : List Step := a248 (a244 xs)
def a273 (xs : List Step) : List Step := a188 (a251 xs)
def a274 (xs : List Step) : List Step := a231 (a250 xs)
def a275 (xs : List Step) : List Step := a245 (a259 xs)
def a276 (xs : List Step) : List Step := a249 (a257 xs)
def a277 (xs : List Step) : List Step := a217 (a212 xs)
def a278 (xs : List Step) : List Step := a260 (a255 xs)
def a279 (xs : List Step) : List Step := a224 (a213 xs)
def a280 (xs : List Step) : List Step := a256 (a239 xs)
def a281 (xs : List Step) : List Step := a191 (a154 xs)
def a282 (xs : List Step) : List Step := a254 (a152 xs)
def a283 (xs : List Step) : List Step := a262 (a265 xs)
def a284 (xs : List Step) : List Step := a86 (a227 xs)
def a285 (xs : List Step) : List Step := a214 (a263 xs)
def a286 (xs : List Step) : List Step := a267 (a228 xs)
def a287 (xs : List Step) : List Step := a269 (a243 xs)
def a288 (xs : List Step) : List Step := a218 (a270 xs)
def a289 (xs : List Step) : List Step := a253 (a271 xs)
def a290 (xs : List Step) : List Step := a274 (a121 xs)
def a291 (xs : List Step) : List Step := a258 (a273 xs)
def a292 (xs : List Step) : List Step := a217 (a241 xs)
def a293 (xs : List Step) : List Step := a245 (a229 xs)
def a294 (xs : List Step) : List Step := a202 (a244 xs)
def a295 (xs : List Step) : List Step := a275 (a235 xs)
def a296 (xs : List Step) : List Step := a158 (a279 xs)
def a297 (xs : List Step) : List Step := a224 (a280 xs)
def a298 (xs : List Step) : List Step := a198 (a256 xs)
def a299 (xs : List Step) : List Step := a276 (a248 xs)
def a300 (xs : List Step) : List Step := a171 (a249 xs)
def a301 (xs : List Step) : List Step := a288 (a268 xs)
def a302 (xs : List Step) : List Step := a277 (a287 xs)
def a303 (xs : List Step) : List Step := a217 (a264 xs)
def a304 (xs : List Step) : List Step := a282 (a290 xs)
def a305 (xs : List Step) : List Step := a292 (a269 xs)
def a306 (xs : List Step) : List Step := a291 (a232 xs)
def a307 (xs : List Step) : List Step := a273 (a272 xs)
def a308 (xs : List Step) : List Step := a299 (a85 xs)
def a309 (xs : List Step) : List Step := a275 (a160 xs)
def a310 (xs : List Step) : List Step := a271 (a301 xs)
def a311 (xs : List Step) : List Step := a306 (a244 xs)
def a312 (xs : List Step) : List Step := a308 (a244 xs)
end R40
open R40 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row40 : Row := ⟨40, 4, 182, 869044, [⟨(16,57716803905664),999804,a305 (a191 (a112 (a45 (a215 (a162 (a51 (a238 [])))))))⟩,
  ⟨(17,56690308435805),998254,a305 (a191 (a112 (a45 (a215 (a261 [])))))⟩,
  ⟨(18,55716891094461),996794,a305 (a191 (a112 (a45 (a215 (a261 [])))))⟩,
  ⟨(19,54802357367349),995412,a305 (a281 (a215 (a261 [])))⟩,
  ⟨(20,53928948656965),994102,a305 (a281 (a215 (a261 [])))⟩,
  ⟨(21,53097543571584),992855,a305 (a281 (a215 (a261 [])))⟩,
  ⟨(22,52311089784022),991666,a292 (a287 (a261 []))⟩,
  ⟨(23,51553024361345),990529,a292 (a287 (a261 []))⟩,
  ⟨(24,50827628424782),989441,a292 (a287 (a261 []))⟩,
  ⟨(25,50137031982778),988396,a302 (a261 [])⟩,
  ⟨(26,49467640879552),987392,a302 (a261 [])⟩,
  ⟨(27,48823585296170),986426,a302 (a261 [])⟩,
  ⟨(28,48208770238546),985495,a302 (a219 (a151 (a180 [])))⟩,
  ⟨(29,47608718452786),984595,a302 (a219 (a151 (a180 [])))⟩,
  ⟨(30,47029335117424),983726,a302 (a219 (a151 (a180 [])))⟩,
  ⟨(31,46468620059842),982885,a302 (a219 (a151 (a180 [])))⟩,
  ⟨(32,45930205795239),982069,a302 (a252 [])⟩,
  ⟨(33,45403493672183),981279,a302 (a252 [])⟩,
  ⟨(34,44892116205874),980512,a302 (a252 [])⟩,
  ⟨(35,44394739947900),979766,a302 (a252 [])⟩,
  ⟨(36,43916735672073),979041,a253 (a287 (a252 []))⟩,
  ⟨(37,43446028382355),978335,a253 (a287 (a252 []))⟩,
  ⟨(38,42987988852558),977648,a253 (a287 (a252 []))⟩,
  ⟨(39,42541283634270),976978,a253 (a287 (a252 []))⟩,
  ⟨(40,42110608306515),976324,a289 (a246 (a243 (a252 [])))⟩,
  ⟨(41,41685238262832),975686,a289 (a246 (a243 (a252 [])))⟩,
  ⟨(42,41269869082244),975063,a289 (a246 (a243 (a252 [])))⟩,
  ⟨(43,40863834040547),974454,a289 (a246 (a243 (a252 [])))⟩,
  ⟨(44,40471637673046),973858,a289 (a288 (a252 []))⟩,
  ⟨(45,40083604184921),973276,a289 (a288 (a252 []))⟩,
  ⟨(46,39703571387273),972706,a289 (a288 (a252 []))⟩,
  ⟨(48,38966174414995),971600,a289 (a288 (a252 []))⟩,
  ⟨(49,38613261829526),971063,a289 (a301 [])⟩,
  ⟨(50,38262564896960),970537,a289 (a301 [])⟩,
  ⟨(52,37580506033813),969514,a289 (a301 [])⟩,
  ⟨(53,37249144103232),969017,a289 (a301 [])⟩,
  ⟨(55,36607899025757),968048,a217 (a164 (a145 (a310 [])))⟩,
  ⟨(56,36293205200336),967576,a217 (a164 (a145 (a310 [])))⟩,
  ⟨(58,35679818930448),966656,a217 (a164 (a145 (a310 [])))⟩,
  ⟨(59,35384766670826),966207,a217 (a193 (a310 []))⟩,
  ⟨(61,34800049541813),965330,a217 (a193 (a310 []))⟩,
  ⟨(62,34514024857268),964901,a217 (a193 (a310 []))⟩,
  ⟨(64,33955309972304),964063,a217 (a193 (a310 []))⟩,
  ⟨(66,33416748192203),963249,a303 (a231 (a155 (a301 [])))⟩,
  ⟨(68,32889369344940),962458,a303 (a231 (a155 (a301 [])))⟩,
  ⟨(69,32630680352857),962070,a303 (a231 (a155 (a301 [])))⟩,
  ⟨(71,32128097487267),961310,a303 (a274 (a270 (a268 [])))⟩,
  ⟨(73,31634054850325),960569,a303 (a274 (a270 (a268 [])))⟩,
  ⟨(75,31152679973304),959847,a303 (a274 (a270 (a268 [])))⟩,
  ⟨(77,30686639141452),959142,a303 (a290 (a281 (a159 (a268 []))))⟩,
  ⟨(79,30227932887449),958454,a303 (a290 (a281 (a159 (a268 []))))⟩,
  ⟨(81,29779227496541),957781,a303 (a290 (a281 (a159 (a268 []))))⟩,
  ⟨(84,29128390719905),956799,a217 (a304 (a281 (a159 (a268 []))))⟩,
  ⟨(86,28703687400428),956162,a217 (a304 (a281 (a159 (a268 []))))⟩,
  ⟨(88,28291456527072),955538,a217 (a304 (a262 (a268 [])))⟩,
  ⟨(91,27683404050835),954626,a217 (a304 (a262 (a268 [])))⟩,
  ⟨(93,27299267335522),954237,a143 (a266 (a304 (a262 (a268 []))))⟩,
  ⟨(95,26926162216610),953659,a143 (a266 (a304 (a283 [])))⟩,
  ⟨(98,26377898421548),953004,a2 (a266 (a304 (a283 [])))⟩,
  ⟨(101,25855954902641),952186,a2 (a266 (a304 (a283 [])))⟩,
  ⟨(103,25519575471148),951653,a2 (a266 (a254 (a258 (a250 (a121 (a283 []))))))⟩,
  ⟨(106,25031444770642),951056,a266 (a254 (a258 (a250 (a121 (a283 [])))))⟩,
  ⟨(109,24558398355418),950299,a266 (a254 (a258 (a250 (a121 (a283 [])))))⟩,
  ⟨(112,24108532413434),949735,a4 (a139 (a185 (a254 (a291 (a283 [])))))⟩,
  ⟨(115,23670026838585),949019,a4 (a139 (a185 (a254 (a291 (a283 [])))))⟩,
  ⟨(118,23250470838026),948486,a139 (a185 (a254 (a311 [])))⟩,
  ⟨(121,22842132668586),947806,a139 (a185 (a254 (a311 [])))⟩,
  ⟨(125,22318834249569),947083,a6 (a185 (a254 (a311 [])))⟩,
  ⟨(128,21943498841328),946440,a6 (a185 (a279 (a311 [])))⟩,
  ⟨(131,21578129508710),945965,a185 (a279 (a311 []))⟩,
  ⟨(135,21107387203710),945151,a185 (a279 (a311 []))⟩,
  ⟨(139,20660247328736),944507,a8 (a135 (a296 (a291 (a272 []))))⟩,
  ⟨(142,20332017436544),943929,a8 (a135 (a296 (a291 (a272 []))))⟩,
  ⟨(146,19912397437269),943319,a135 (a296 (a291 (a272 [])))⟩,
  ⟨(150,19510191560677),942724,a10 (a296 (a227 (a239 (a307 []))))⟩,
  ⟨(154,19120363308807),942013,a10 (a296 (a227 (a239 (a307 []))))⟩,
  ⟨(158,18743827306326),941451,a296 (a227 (a239 (a307 [])))⟩,
  ⟨(163,18293885023230),940736,a12 (a129 (a297 (a307 [])))⟩,
  ⟨(167,17947267139117),940082,a12 (a129 (a297 (a307 [])))⟩,
  ⟨(172,17529206395529),939408,a129 (a297 (a307 []))⟩,
  ⟨(176,17209049931984),938907,a14 (a297 (a226 (a230 (a272 []))))⟩,
  ⟨(181,16820681617002),938150,a14 (a297 (a226 (a230 (a272 []))))⟩,
  ⟨(186,16448208923101),937531,a297 (a226 (a230 (a272 [])))⟩,
  ⟨(191,16091561374323),936928,a15 (a140 (a170 (a198 (a280 (a226 (a257 (a272 [])))))))⟩,
  ⟨(196,15745044049580),936231,a15 (a140 (a170 (a198 (a280 (a226 (a257 (a272 [])))))))⟩,
  ⟨(201,15411931406307),935661,a140 (a170 (a198 (a280 (a226 (a257 (a272 []))))))⟩,
  ⟨(207,15031020519493),934975,a16 (a170 (a298 (a276 (a272 []))))⟩,
  ⟨(212,14722427012969),934436,a170 (a298 (a276 (a272 [])))⟩,
  ⟨(218,14365986664034),933785,a17 (a68 (a298 (a276 (a272 []))))⟩,
  ⟨(224,14026936884526),933152,a68 (a298 (a312 []))⟩,
  ⟨(230,13698569615704),932440,a68 (a298 (a312 []))⟩,
  ⟨(236,13382534277415),931843,a298 (a312 [])⟩,
  ⟨(243,13031059087727),931150,a172 (a207 (a284 (a312 [])))⟩,
  ⟨(249,12739601519588),930586,a19 (a207 (a284 (a312 [])))⟩,
  ⟨(256,12412854624018),929930,a207 (a284 (a312 []))⟩,
  ⟨(263,12101974354871),929293,a20 (a178 (a284 (a276 (a222 (a294 [])))))⟩,
  ⟨(270,11800202456178),928672,a178 (a284 (a276 (a222 (a294 []))))⟩,
  ⟨(277,11511032224660),928069,a21 (a284 (a276 (a222 (a294 []))))⟩,
  ⟨(285,11195612116602),927386,a284 (a249 (a245 (a294 [])))⟩,
  ⟨(293,10891037240532),926723,a227 (a249 (a245 (a294 [])))⟩,
  ⟨(300,10637070333673),926247,a23 (a123 (a300 (a245 (a294 []))))⟩,
  ⟨(309,10324565908440),925452,a23 (a123 (a300 (a295 [])))⟩,
  ⟨(317,10055635702917),924918,a123 (a300 (a245 (a294 [])))⟩,
  ⟨(325,9796921901003),924395,a25 (a300 (a245 (a294 [])))⟩,
  ⟨(334,9523694703184),923662,a25 (a300 (a295 []))⟩,
  ⟨(343,9256089432859),923019,a300 (a295 [])⟩,
  ⟨(353,8973854919516),922388,a26 (a146 (a249 (a295 [])))⟩,
  ⟨(362,8729528399116),921781,a146 (a249 (a295 []))⟩,
  ⟨(372,8472151048769),921183,a27 (a206 (a285 (a295 [])))⟩,
  ⟨(382,8223491614788),920470,a27 (a206 (a285 (a295 [])))⟩,
  ⟨(392,7984757153207),919970,a28 (a175 (a285 (a295 [])))⟩,
  ⟨(403,7737065925434),919227,a28 (a175 (a285 (a309 (a151 (a228 [])))))⟩,
  ⟨(414,7496336246923),918567,a175 (a285 (a309 (a151 (a228 []))))⟩,
  ⟨(425,7268356148935),917987,a29 (a285 (a309 (a151 (a228 []))))⟩,
  ⟨(436,7051587614170),917421,a285 (a309 (a286 []))⟩,
  ⟨(448,6822946234047),916809,a30 (a90 (a263 (a309 (a286 []))))⟩,
  ⟨(460,6604117636879),916157,a90 (a263 (a309 (a286 [])))⟩,
  ⟨(473,6380109981435),915522,a263 (a293 (a260 (a286 [])))⟩,
  ⟨(485,6180943548797),914959,a32 (a134 (a196 (a293 (a260 (a286 [])))))⟩,
  ⟨(499,5959240561598),914303,a134 (a196 (a293 (a260 (a286 []))))⟩,
  ⟨(512,5764840035350),913613,a134 (a196 (a293 (a278 [])))⟩,
  ⟨(526,5563605380098),912994,a33 (a196 (a293 (a278 [])))⟩,
  ⟨(540,5371883875380),912392,a196 (a293 (a278 []))⟩,
  ⟨(555,5176114862600),911758,a117 (a82 (a293 (a278 [])))⟩,
  ⟨(570,4990822724146),911189,a35 (a82 (a293 (a278 [])))⟩,
  ⟨(585,4814205168747),910493,a35 (a82 (a293 (a237 (a57 (a95 (a51 (a131 (a255 []))))))))⟩,
  ⟨(601,4632697742174),909864,a82 (a245 (a113 (a182 (a96 (a97 (a130 (a278 [])))))))⟩,
  ⟨(617,4458377911711),909253,a245 (a113 (a182 (a96 (a130 (a278 [])))))⟩,
  ⟨(634,4284454151425),908662,a37 (a201 (a222 (a113 (a182 (a149 (a71 (a278 [])))))))⟩,
  ⟨(651,4118428546688),908041,a201 (a222 (a113 (a182 (a149 (a99 (a100 (a278 [])))))))⟩,
  ⟨(668,3958553929222),907349,a201 (a222 (a113 (a182 (a149 (a99 (a100 (a278 [])))))))⟩,
  ⟨(686,3797124458964),906853,a169 (a222 (a242 (a89 (a173 (a93 (a160 (a255 [])))))))⟩,
  ⟨(705,3638694025160),906120,a169 (a222 (a242 (a89 (a173 (a93 (a57 (a95 (a51 (a131 (a255 []))))))))))⟩,
  ⟨(724,3485677987895),905533,a39 (a83 (a222 (a242 (a102 (a173 (a93 (a57 (a95 (a51 (a131 (a255 [])))))))))))⟩,
  ⟨(744,3331138842274),904884,a83 (a222 (a242 (a102 (a103 (a138 (a93 (a160 (a255 []))))))))⟩,
  ⟨(764,3185426561894),904293,a222 (a242 (a102 (a104 (a138 (a93 (a160 (a255 [])))))))⟩,
  ⟨(997,1919559289592),898058,a242 (a102 (a104 (a105 (a106 (a107 (a108 (a109 (a52 (a208 (a110 (a148 (a228 []))))))))))))⟩]⟩

namespace R41
def a0 (xs : List Step) : List Step := ⟨1,977102,(16,8247655054)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,975622,(17,8100132304)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974229,(18,7961727322)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972913,(19,7829850478)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971666,(20,7705674985)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970482,(21,7586706856)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,969354,(22,7473257262)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,968277,(23,7364801048)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,967247,(24,7261844801)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,966261,(25,7162077069)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,965314,(26,7066778427)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,964403,(27,6974547981)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,963527,(28,6885711296)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,962682,(29,6800858809)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,961867,(30,6717911298)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,961078,(31,6637810338)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,960316,(32,6560204138)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,959577,(33,6484792458)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,958861,(34,6411675048)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,958167,(35,6341482797)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,957492,(36,6272355423)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,956837,(37,6205123317)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,956199,(38,6139862244)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,955578,(39,6076074404)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,954974,(40,6013881260)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,953809,(42,5894787717)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,952701,(44,5780495954)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,951643,(46,5671070502)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,950631,(48,5566909551)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,949661,(50,5465668229)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,948730,(52,5369688111)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,948279,(53,5322549142)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,947401,(55,5230757439)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,946144,(58,5099730570)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,944952,(61,4975361279)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,943818,(64,4855791317)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,943092,(66,4779586256)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,942389,(68,4705466340)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,941372,(71,4597997409)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,940719,(73,4529551702)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,940083,(75,4461963047)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,939465,(77,4395855492)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,938276,(81,4269856634)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,937424,(84,4178520562)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,936334,(88,4062143790)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,935550,(91,3977741374)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,934544,(95,3870713445)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,933818,(98,3792665785)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,933114,(101,3717382102)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,931988,(106,3596040581)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,931338,(109,3525584067)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,930706,(112,3456931598)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,930091,(115,3390607090)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,928909,(121,3263074347)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,928154,(125,3181989001)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,927067,(131,3064106513)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,926370,(135,2989435531)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,925694,(139,2915980214)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,924558,(146,2793472314)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,923933,(150,2726429669)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,923326,(154,2661019704)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,922734,(158,2597936250)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,922015,(163,2520731266)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,921457,(167,2462160847)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,920777,(172,2389689117)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,919604,(181,2265957285)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,918978,(186,2201099168)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,918369,(191,2137586421)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,917198,(201,2018114409)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,916523,(207,1949172020)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,915338,(218,1830971749)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,914717,(224,1769724191)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,913524,(236,1655452053)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,912857,(243,1592048535)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,911668,(256,1482619051)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,911054,(263,1426872718)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,909873,(277,1321702569)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,909226,(285,1266318596)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨2,904959,(172,2389689117)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨2,903806,(181,2265957285)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨2,902592,(191,2137586421)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨2,901441,(201,2018114409)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨2,900778,(207,1949172020)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨2,899613,(218,1830971749)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨2,897830,(236,1655452053)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨2,896006,(256,1482619051)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,894242,(277,1321702569)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨2,892461,(300,1169100461)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨2,890677,(325,1025651750)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨3,886372,(263,1426872718)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨3,885223,(277,1321702569)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨3,883460,(300,1169100461)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨3,881694,(325,1025651750)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨3,880506,(343,933639384)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨3,878722,(372,805988613)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨3,876965,(403,690151646)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,875241,(436,587155392)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨4,870680,(403,690151646)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨4,868379,(448,554273895)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨4,866042,(499,434428813)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨4,863742,(555,333905693)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨4,859178,(686,194025552)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨4,856315,(784,131011791)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨4,852100,(971,63582911)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,929492,(118,3326501762)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,938863,(79,4332557614)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,946974,(56,5186627345)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,920248,(176,2333901810)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,897175,(243,1592048535)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,954384,(41,5954090475)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,917776,(196,2076920592)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨2,899003,(224,1769724191)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,915977,(212,1894713349)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,925200,(142,2863272398)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨4,861458,(617,254048457)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,914113,(230,1711536654)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,945740,(59,5057324944)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,932657,(103,3667929068)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,912300,(249,1540059726)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,927604,(128,3122118639)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,936872,(86,4119856527)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨2,895402,(263,1426872718)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,953249,(43,5836780650)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨2,893606,(285,1266318596)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,910456,(270,1373239022)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,952166,(45,5725235603)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,944568,(62,4934842555)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,950141,(49,5515492328)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,891801,(309,1115133639)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,935041,(93,3923985624)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,942045,(69,4669148570)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨3,884593,(285,1266318596)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨2,903190,(186,2201099168)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨3,882807,(309,1115133639)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨4,869524,(425,619483665)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨2,904439,(176,2333901810)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨3,879874,(353,887419581)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨2,902009,(196,2076920592)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨2,900241,(212,1894713349)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨4,854016,(873,93126509)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨4,867201,(473,491512598)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,898409,(230,1711536654)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,905627,(167,2462160847)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨2,896628,(249,1540059726)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,894815,(270,1373239022)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨3,878139,(382,766534562)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨4,864902,(526,382820817)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨2,892988,(293,1213610308)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨3,876375,(414,653946348)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,891232,(317,1069024459)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨4,862606,(585,291223911)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨3,886970,(256,1482619051)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨3,885790,(270,1373239022)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,908597,(293,1213610308)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨4,857437,(744,153922379)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,908061,(300,1169100461)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,907390,(309,1115133639)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨3,883981,(293,1213610308)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,906810,(317,1069024459)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨3,881092,(334,978147595)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,906245,(325,1025651750)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨3,882243,(317,1069024459)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,905627,(334,978147595)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨4,860304,(651,221948189)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,905025,(343,933639384)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨3,879320,(362,847615898)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,904375,(353,887419581)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,903806,(362,847615898)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨4,871283,(392,728723246)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨3,877572,(392,728723246)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨3,875800,(425,619483665)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,903190,(372,805988613)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨1,902592,(382,766534562)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,902009,(392,728723246)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,890069,(334,978147595)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,889477,(343,933639384)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨4,870094,(414,653946348)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,901385,(403,690151646)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨4,855173,(827,110792588)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,900778,(414,653946348)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨2,888838,(353,887419581)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,900188,(425,619483665)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨2,888279,(362,847615898)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨2,887674,(372,805988613)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨4,868969,(436,587155392)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨1,899613,(436,587155392)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,887086,(382,766534562)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨4,867806,(460,523212413)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨1,899003,(448,554273895)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨1,898409,(460,523212413)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,886513,(392,728723246)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨4,866658,(485,464050801)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨4,852897,(920,77488410)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨1,897783,(473,491512598)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨2,885900,(403,690151646)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨2,885303,(414,653946348)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨1,897221,(485,464050801)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,884723,(425,619483665)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨4,858592,(705,179583596)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨1,896583,(499,434428813)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨2,884158,(436,587155392)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨4,865485,(512,409213306)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,864334,(540,358167276)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨4,863166,(570,311675514)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,862024,(601,271583029)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨4,860873,(634,237269809)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨2,883558,(448,554273895)⟩ :: xs
def a207 (xs : List Step) : List Step := a76 (a77 xs)
def a208 (xs : List Step) : List Step := a74 (a75 xs)
def a209 (xs : List Step) : List Step := a72 (a73 xs)
def a210 (xs : List Step) : List Step := a96 (a97 xs)
def a211 (xs : List Step) : List Step := a70 (a71 xs)
def a212 (xs : List Step) : List Step := a84 (a108 xs)
def a213 (xs : List Step) : List Step := a68 (a69 xs)
def a214 (xs : List Step) : List Step := a81 (a82 xs)
def a215 (xs : List Step) : List Step := a92 (a93 xs)
def a216 (xs : List Step) : List Step := a66 (a67 xs)
def a217 (xs : List Step) : List Step := a83 (a111 xs)
def a218 (xs : List Step) : List Step := a101 (a102 xs)
def a219 (xs : List Step) : List Step := a63 (a64 xs)
def a220 (xs : List Step) : List Step := a89 (a90 xs)
def a221 (xs : List Step) : List Step := a61 (a62 xs)
def a222 (xs : List Step) : List Step := a107 (a65 xs)
def a223 (xs : List Step) : List Step := a59 (a60 xs)
def a224 (xs : List Step) : List Step := a56 (a57 xs)
def a225 (xs : List Step) : List Step := a85 (a121 xs)
def a226 (xs : List Step) : List Step := a86 (a123 xs)
def a227 (xs : List Step) : List Step := a53 (a54 xs)
def a228 (xs : List Step) : List Step := a99 (a100 xs)
def a229 (xs : List Step) : List Step := a94 (a95 xs)
def a230 (xs : List Step) : List Step := a51 (a52 xs)
def a231 (xs : List Step) : List Step := a49 (a50 xs)
def a232 (xs : List Step) : List Step := a113 (a58 xs)
def a233 (xs : List Step) : List Step := a87 (a128 xs)
def a234 (xs : List Step) : List Step := a47 (a48 xs)
def a235 (xs : List Step) : List Step := a44 (a45 xs)
def a236 (xs : List Step) : List Step := a42 (a43 xs)
def a237 (xs : List Step) : List Step := a91 (a133 xs)
def a238 (xs : List Step) : List Step := a40 (a41 xs)
def a239 (xs : List Step) : List Step := a134 (a98 xs)
def a240 (xs : List Step) : List Step := a78 (a79 xs)
def a241 (xs : List Step) : List Step := a38 (a39 xs)
def a242 (xs : List Step) : List Step := a119 (a55 xs)
def a243 (xs : List Step) : List Step := a36 (a37 xs)
def a244 (xs : List Step) : List Step := a139 (a103 xs)
def a245 (xs : List Step) : List Step := a31 (a32 xs)
def a246 (xs : List Step) : List Step := a106 (a33 xs)
def a247 (xs : List Step) : List Step := a132 (a80 xs)
def a248 (xs : List Step) : List Step := a29 (a30 xs)
def a249 (xs : List Step) : List Step := a27 (a28 xs)
def a250 (xs : List Step) : List Step := a34 (a35 xs)
def a251 (xs : List Step) : List Step := a150 (a114 xs)
def a252 (xs : List Step) : List Step := a23 (a24 xs)
def a253 (xs : List Step) : List Step := a149 (a88 xs)
def a254 (xs : List Step) : List Step := a21 (a22 xs)
def a255 (xs : List Step) : List Step := a25 (a26 xs)
def a256 (xs : List Step) : List Step := a19 (a20 xs)
def a257 (xs : List Step) : List Step := a17 (a18 xs)
def a258 (xs : List Step) : List Step := a15 (a16 xs)
def a259 (xs : List Step) : List Step := a13 (a14 xs)
def a260 (xs : List Step) : List Step := a129 (a46 xs)
def a261 (xs : List Step) : List Step := a153 (a155 xs)
def a262 (xs : List Step) : List Step := a156 (a158 xs)
def a263 (xs : List Step) : List Step := a136 (a165 xs)
def a264 (xs : List Step) : List Step := a145 (a169 xs)
def a265 (xs : List Step) : List Step := a11 (a12 xs)
def a266 (xs : List Step) : List Step := a131 (a157 xs)
def a267 (xs : List Step) : List Step := a160 (a162 xs)
def a268 (xs : List Step) : List Step := a148 (a170 xs)
def a269 (xs : List Step) : List Step := a9 (a10 xs)
def a270 (xs : List Step) : List Step := a164 (a166 xs)
def a271 (xs : List Step) : List Step := a7 (a8 xs)
def a272 (xs : List Step) : List Step := a167 (a171 xs)
def a273 (xs : List Step) : List Step := a172 (a173 xs)
def a274 (xs : List Step) : List Step := a174 (a175 xs)
def a275 (xs : List Step) : List Step := a5 (a6 xs)
def a276 (xs : List Step) : List Step := a180 (a182 xs)
def a277 (xs : List Step) : List Step := a183 (a186 xs)
def a278 (xs : List Step) : List Step := a3 (a4 xs)
def a279 (xs : List Step) : List Step := a177 (a179 xs)
def a280 (xs : List Step) : List Step := a187 (a140 xs)
def a281 (xs : List Step) : List Step := a181 (a185 xs)
def a282 (xs : List Step) : List Step := a1 (a2 xs)
def a283 (xs : List Step) : List Step := a198 (a154 xs)
def a284 (xs : List Step) : List Step := a112 (a211 xs)
def a285 (xs : List Step) : List Step := a110 (a213 xs)
def a286 (xs : List Step) : List Step := a115 (a209 xs)
def a287 (xs : List Step) : List Step := a221 (a219 xs)
def a288 (xs : List Step) : List Step := a222 (a216 xs)
def a289 (xs : List Step) : List Step := a118 (a208 xs)
def a290 (xs : List Step) : List Step := a88 (a220 xs)
def a291 (xs : List Step) : List Step := a124 (a207 xs)
def a292 (xs : List Step) : List Step := a229 (a210 xs)
def a293 (xs : List Step) : List Step := a104 (a227 xs)
def a294 (xs : List Step) : List Step := a114 (a218 xs)
def a295 (xs : List Step) : List Step := a231 (a230 xs)
def a296 (xs : List Step) : List Step := a232 (a223 xs)
def a297 (xs : List Step) : List Step := a105 (a236 xs)
def a298 (xs : List Step) : List Step := a217 (a212 xs)
def a299 (xs : List Step) : List Step := a241 (a238 xs)
def a300 (xs : List Step) : List Step := a242 (a224 xs)
def a301 (xs : List Step) : List Step := a98 (a228 xs)
def a302 (xs : List Step) : List Step := a91 (a215 xs)
def a303 (xs : List Step) : List Step := a240 (a80 xs)
def a304 (xs : List Step) : List Step := a234 (a117 xs)
def a305 (xs : List Step) : List Step := a239 (a140 xs)
def a306 (xs : List Step) : List Step := a235 (a46 xs)
def a307 (xs : List Step) : List Step := a248 (a245 xs)
def a308 (xs : List Step) : List Step := a225 (a226 xs)
def a309 (xs : List Step) : List Step := a146 (a100 xs)
def a310 (xs : List Step) : List Step := a131 (a237 xs)
def a311 (xs : List Step) : List Step := a250 (a243 xs)
def a312 (xs : List Step) : List Step := a79 (a247 xs)
def a313 (xs : List Step) : List Step := a137 (a214 xs)
def a314 (xs : List Step) : List Step := a78 (a135 xs)
def a315 (xs : List Step) : List Step := a147 (a233 xs)
def a316 (xs : List Step) : List Step := a254 (a252 xs)
def a317 (xs : List Step) : List Step := a86 (a87 xs)
def a318 (xs : List Step) : List Step := a246 (a116 xs)
def a319 (xs : List Step) : List Step := a255 (a249 xs)
def a320 (xs : List Step) : List Step := a94 (a145 xs)
def a321 (xs : List Step) : List Step := a257 (a256 xs)
def a322 (xs : List Step) : List Step := a101 (a154 xs)
def a323 (xs : List Step) : List Step := a95 (a148 xs)
def a324 (xs : List Step) : List Step := a92 (a159 xs)
def a325 (xs : List Step) : List Step := a251 (a163 xs)
def a326 (xs : List Step) : List Step := a259 (a258 xs)
def a327 (xs : List Step) : List Step := a152 (a90 xs)
def a328 (xs : List Step) : List Step := a253 (a151 xs)
def a329 (xs : List Step) : List Step := a96 (a168 xs)
def a330 (xs : List Step) : List Step := a102 (a244 xs)
def a331 (xs : List Step) : List Step := a93 (a263 xs)
def a332 (xs : List Step) : List Step := a261 (a262 xs)
def a333 (xs : List Step) : List Step := a269 (a265 xs)
def a334 (xs : List Step) : List Step := a267 (a270 xs)
def a335 (xs : List Step) : List Step := a97 (a176 xs)
def a336 (xs : List Step) : List Step := a126 (a35 xs)
def a337 (xs : List Step) : List Step := a272 (a273 xs)
def a338 (xs : List Step) : List Step := a275 (a271 xs)
def a339 (xs : List Step) : List Step := a134 (a184 xs)
def a340 (xs : List Step) : List Step := a122 (a26 xs)
def a341 (xs : List Step) : List Step := a274 (a276 xs)
def a342 (xs : List Step) : List Step := a277 (a190 xs)
def a343 (xs : List Step) : List Step := a280 (a191 xs)
def a344 (xs : List Step) : List Step := a178 (a139 xs)
def a345 (xs : List Step) : List Step := a192 (a103 xs)
def a346 (xs : List Step) : List Step := a282 (a278 xs)
def a347 (xs : List Step) : List Step := a83 (a84 xs)
def a348 (xs : List Step) : List Step := a109 (a25 xs)
def a349 (xs : List Step) : List Step := a279 (a281 xs)
def a350 (xs : List Step) : List Step := a285 (a284 xs)
def a351 (xs : List Step) : List Step := a287 (a288 xs)
def a352 (xs : List Step) : List Step := a286 (a289 xs)
def a353 (xs : List Step) : List Step := a295 (a293 xs)
def a354 (xs : List Step) : List Step := a300 (a296 xs)
def a355 (xs : List Step) : List Step := a292 (a301 xs)
def a356 (xs : List Step) : List Step := a299 (a297 xs)
def a357 (xs : List Step) : List Step := a303 (a214 xs)
def a358 (xs : List Step) : List Step := a294 (a103 xs)
def a359 (xs : List Step) : List Step := a290 (a302 xs)
def a360 (xs : List Step) : List Step := a99 (a309 xs)
def a361 (xs : List Step) : List Step := a310 (a215 xs)
def a362 (xs : List Step) : List Step := a298 (a308 xs)
def a363 (xs : List Step) : List Step := a144 (a226 xs)
def a364 (xs : List Step) : List Step := a141 (a212 xs)
def a365 (xs : List Step) : List Step := a314 (a312 xs)
def a366 (xs : List Step) : List Step := a313 (a138 xs)
def a367 (xs : List Step) : List Step := a143 (a225 xs)
def a368 (xs : List Step) : List Step := a319 (a307 xs)
def a369 (xs : List Step) : List Step := a85 (a317 xs)
def a370 (xs : List Step) : List Step := a210 (a305 xs)
def a371 (xs : List Step) : List Step := a321 (a316 xs)
def a372 (xs : List Step) : List Step := a306 (a304 xs)
def a373 (xs : List Step) : List Step := a136 (a320 xs)
def a374 (xs : List Step) : List Step := a55 (a224 xs)
def a375 (xs : List Step) : List Step := a318 (a311 xs)
def a376 (xs : List Step) : List Step := a208 (a207 xs)
def a377 (xs : List Step) : List Step := a291 (a142 xs)
def a378 (xs : List Step) : List Step := a315 (a328 xs)
def a379 (xs : List Step) : List Step := a235 (a260 xs)
def a380 (xs : List Step) : List Step := a89 (a327 xs)
def a381 (xs : List Step) : List Step := a322 (a330 xs)
def a382 (xs : List Step) : List Step := a161 (a324 xs)
def a383 (xs : List Step) : List Step := a94 (a264 xs)
def a384 (xs : List Step) : List Step := a266 (a237 xs)
def a385 (xs : List Step) : List Step := a95 (a268 xs)
def a386 (xs : List Step) : List Step := a333 (a326 xs)
def a387 (xs : List Step) : List Step := a329 (a335 xs)
def a388 (xs : List Step) : List Step := a58 (a223 xs)
def a389 (xs : List Step) : List Step := a336 (a243 xs)
def a390 (xs : List Step) : List Step := a239 (a228 xs)
def a391 (xs : List Step) : List Step := a332 (a334 xs)
def a392 (xs : List Step) : List Step := a211 (a209 xs)
def a393 (xs : List Step) : List Step := a339 (a98 xs)
def a394 (xs : List Step) : List Step := a340 (a249 xs)
def a395 (xs : List Step) : List Step := a102 (a344 xs)
def a396 (xs : List Step) : List Step := a346 (a338 xs)
def a397 (xs : List Step) : List Step := a65 (a216 xs)
def a398 (xs : List Step) : List Step := a240 (a247 xs)
def a399 (xs : List Step) : List Step := a251 (a218 xs)
def a400 (xs : List Step) : List Step := a178 (a244 xs)
def a401 (xs : List Step) : List Step := a101 (a283 xs)
def a402 (xs : List Step) : List Step := a351 (a350 xs)
def a403 (xs : List Step) : List Step := a359 (a355 xs)
def a404 (xs : List Step) : List Step := a353 (a354 xs)
def a405 (xs : List Step) : List Step := a352 (a291 xs)
def a406 (xs : List Step) : List Step := a217 (a364 xs)
def a407 (xs : List Step) : List Step := a367 (a363 xs)
def a408 (xs : List Step) : List Step := a356 (a120 xs)
def a409 (xs : List Step) : List Step := a290 (a361 xs)
def a410 (xs : List Step) : List Step := a365 (a366 xs)
def a411 (xs : List Step) : List Step := a370 (a360 xs)
def a412 (xs : List Step) : List Step := a362 (a233 xs)
def a413 (xs : List Step) : List Step := a109 (a368 xs)
def a414 (xs : List Step) : List Step := a357 (a298 xs)
def a415 (xs : List Step) : List Step := a294 (a244 xs)
def a416 (xs : List Step) : List Step := a379 (a304 xs)
def a417 (xs : List Step) : List Step := a373 (a323 xs)
def a418 (xs : List Step) : List Step := a306 (a234 xs)
def a419 (xs : List Step) : List Step := a378 (a380 xs)
def a420 (xs : List Step) : List Step := a383 (a385 xs)
def a421 (xs : List Step) : List Step := a136 (a292 xs)
def a422 (xs : List Step) : List Step := a386 (a371 xs)
def a423 (xs : List Step) : List Step := a382 (a331 xs)
def a424 (xs : List Step) : List Step := a218 (a103 xs)
def a425 (xs : List Step) : List Step := a246 (a311 xs)
def a426 (xs : List Step) : List Step := a374 (a388 xs)
def a427 (xs : List Step) : List Step := a34 (a389 xs)
def a428 (xs : List Step) : List Step := a325 (a381 xs)
def a429 (xs : List Step) : List Step := a392 (a376 xs)
def a430 (xs : List Step) : List Step := a387 (a393 xs)
def a431 (xs : List Step) : List Step := a307 (a375 xs)
def a432 (xs : List Step) : List Step := a390 (a358 xs)
def a433 (xs : List Step) : List Step := a305 (a228 xs)
def a434 (xs : List Step) : List Step := a315 (a253 xs)
def a435 (xs : List Step) : List Step := a395 (a345 xs)
def a436 (xs : List Step) : List Step := a347 (a369 xs)
def a437 (xs : List Step) : List Step := a348 (a394 xs)
def a438 (xs : List Step) : List Step := a398 (a214 xs)
def a439 (xs : List Step) : List Step := a329 (a97 xs)
def a440 (xs : List Step) : List Step := a391 (a337 xs)
def a441 (xs : List Step) : List Step := a322 (a102 xs)
def a442 (xs : List Step) : List Step := a404 (a402 xs)
def a443 (xs : List Step) : List Step := a403 (a358 xs)
def a444 (xs : List Step) : List Step := a406 (a407 xs)
def a445 (xs : List Step) : List Step := a408 (a372 xs)
def a446 (xs : List Step) : List Step := a352 (a377 xs)
def a447 (xs : List Step) : List Step := a417 (a411 xs)
def a448 (xs : List Step) : List Step := a414 (a369 xs)
def a449 (xs : List Step) : List Step := a418 (a353 xs)
def a450 (xs : List Step) : List Step := a405 (a357 xs)
def a451 (xs : List Step) : List Step := a409 (a421 xs)
def a452 (xs : List Step) : List Step := a419 (a384 xs)
def a453 (xs : List Step) : List Step := a425 (a356 xs)
def a454 (xs : List Step) : List Step := a413 (a375 xs)
def a455 (xs : List Step) : List Step := a374 (a296 xs)
def a456 (xs : List Step) : List Step := a362 (a87 xs)
def a457 (xs : List Step) : List Step := a423 (a420 xs)
def a458 (xs : List Step) : List Step := a305 (a360 xs)
def a459 (xs : List Step) : List Step := a433 (a415 xs)
def a460 (xs : List Step) : List Step := a318 (a427 xs)
def a461 (xs : List Step) : List Step := a251 (a381 xs)
def a462 (xs : List Step) : List Step := a213 (a429 xs)
def a463 (xs : List Step) : List Step := a120 (a416 xs)
def a464 (xs : List Step) : List Step := a430 (a343 xs)
def a465 (xs : List Step) : List Step := a422 (a368 xs)
def a466 (xs : List Step) : List Step := a286 (a376 xs)
def a467 (xs : List Step) : List Step := a373 (a95 xs)
def a468 (xs : List Step) : List Step := a426 (a351 xs)
def a469 (xs : List Step) : List Step := a326 (a371 xs)
def a470 (xs : List Step) : List Step := a437 (a431 xs)
def a471 (xs : List Step) : List Step := a438 (a412 xs)
def a472 (xs : List Step) : List Step := a308 (a233 xs)
def a473 (xs : List Step) : List Step := a220 (a361 xs)
def a474 (xs : List Step) : List Step := a399 (a244 xs)
def a475 (xs : List Step) : List Step := a325 (a441 xs)
def a476 (xs : List Step) : List Step := a401 (a435 xs)
def a477 (xs : List Step) : List Step := a445 (a442 xs)
def a478 (xs : List Step) : List Step := a446 (a410 xs)
def a479 (xs : List Step) : List Step := a448 (a443 xs)
def a480 (xs : List Step) : List Step := a403 (a424 xs)
def a481 (xs : List Step) : List Step := a453 (a449 xs)
def a482 (xs : List Step) : List Step := a352 (a207 xs)
def a483 (xs : List Step) : List Step := a455 (a402 xs)
def a484 (xs : List Step) : List Step := a408 (a416 xs)
def a485 (xs : List Step) : List Step := a422 (a413 xs)
def a486 (xs : List Step) : List Step := a450 (a456 xs)
def a487 (xs : List Step) : List Step := a412 (a451 xs)
def a488 (xs : List Step) : List Step := a454 (a356 xs)
def a489 (xs : List Step) : List Step := a447 (a461 xs)
def a490 (xs : List Step) : List Step := a462 (a357 xs)
def a491 (xs : List Step) : List Step := a444 (a452 xs)
def a492 (xs : List Step) : List Step := a458 (a428 xs)
def a493 (xs : List Step) : List Step := a409 (a467 xs)
def a494 (xs : List Step) : List Step := a350 (a405 xs)
def a495 (xs : List Step) : List Step := a420 (a464 xs)
def a496 (xs : List Step) : List Step := a396 (a465 xs)
def a497 (xs : List Step) : List Step := a355 (a358 xs)
def a498 (xs : List Step) : List Step := a475 (a400 xs)
def a499 (xs : List Step) : List Step := a442 (a405 xs)
def a500 (xs : List Step) : List Step := a478 (a444 xs)
def a501 (xs : List Step) : List Step := a485 (a481 xs)
def a502 (xs : List Step) : List Step := a477 (a482 xs)
def a503 (xs : List Step) : List Step := a486 (a443 xs)
def a504 (xs : List Step) : List Step := a450 (a412 xs)
def a505 (xs : List Step) : List Step := a130 (a484 xs)
def a506 (xs : List Step) : List Step := a451 (a459 xs)
def a507 (xs : List Step) : List Step := a354 (a402 xs)
def a508 (xs : List Step) : List Step := a483 (a466 xs)
def a509 (xs : List Step) : List Step := a488 (a372 xs)
def a510 (xs : List Step) : List Step := a490 (a436 xs)
def a511 (xs : List Step) : List Step := a487 (a432 xs)
def a512 (xs : List Step) : List Step := a473 (a447 xs)
def a513 (xs : List Step) : List Step := a407 (a452 xs)
def a514 (xs : List Step) : List Step := a439 (a492 xs)
def a515 (xs : List Step) : List Step := a477 (a503 xs)
def a516 (xs : List Step) : List Step := a463 (a499 xs)
def a517 (xs : List Step) : List Step := a402 (a500 xs)
def a518 (xs : List Step) : List Step := a508 (a479 xs)
def a519 (xs : List Step) : List Step := a504 (a443 xs)
def a520 (xs : List Step) : List Step := a510 (a480 xs)
def a521 (xs : List Step) : List Step := a472 (a506 xs)
def a522 (xs : List Step) : List Step := a405 (a332 xs)
def a523 (xs : List Step) : List Step := a499 (a410 xs)
def a524 (xs : List Step) : List Step := a516 (a365 xs)
def a525 (xs : List Step) : List Step := a507 (a500 xs)
def a526 (xs : List Step) : List Step := a525 (a233 xs)
end R41
open R41 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row41 : Row := ⟨41, 16, 158, 839441, [⟨(16,48197083589265),997749,a0 (a496 (a33 (a311 (a299 (a236 (a418 (a295 (a227 (a426 (a287 (a397 (a520 []))))))))))))⟩,
  ⟨(17,46843318869535),996103,a0 (a496 (a33 (a311 (a299 (a236 (a449 (a426 (a287 (a397 (a520 []))))))))))⟩,
  ⟨(18,45560459280107),994543,a0 (a496 (a33 (a311 (a356 (a449 (a426 (a287 (a397 (a520 [])))))))))⟩,
  ⟨(19,44335682504588),993058,a0 (a496 (a33 (a311 (a356 (a449 (a426 (a287 (a397 (a520 [])))))))))⟩,
  ⟨(20,43171525041234),991642,a0 (a496 (a481 (a426 (a287 (a397 (a520 []))))))⟩,
  ⟨(21,42085510586469),990504,a496 (a481 (a468 (a520 [])))⟩,
  ⟨(22,41061479392892),989417,a2 (a278 (a338 (a465 (a481 (a468 (a490 (a83 (a212 (a369 (a480 []))))))))))⟩,
  ⟨(23,40092895418764),988378,a278 (a338 (a501 (a468 (a490 (a83 (a212 (a369 (a480 []))))))))⟩,
  ⟨(24,39177941164347),987205,a278 (a338 (a501 (a468 (a285 (a429 (a357 (a83 (a212 (a369 (a480 []))))))))))⟩,
  ⟨(25,38311579305757),986260,a4 (a338 (a501 (a468 (a285 (a429 (a357 (a83 (a212 (a369 (a480 []))))))))))⟩,
  ⟨(26,37488700336696),985350,a338 (a501 (a468 (a285 (a429 (a448 (a480 []))))))⟩,
  ⟨(27,36704000880073),984473,a6 (a271 (a501 (a426 (a402 (a209 (a376 (a448 (a480 []))))))))⟩,
  ⟨(28,35957422479599),983474,a6 (a271 (a501 (a426 (a402 (a209 (a376 (a448 (a480 []))))))))⟩,
  ⟨(29,35246976091611),982666,a271 (a501 (a483 (a209 (a376 (a448 (a480 []))))))⟩,
  ⟨(30,34566964483006),981884,a8 (a501 (a483 (a209 (a376 (a479 [])))))⟩,
  ⟨(31,33912672266436),980983,a8 (a501 (a483 (a209 (a376 (a479 [])))))⟩,
  ⟨(32,33289907883833),980256,a501 (a518 [])⟩,
  ⟨(33,32687780675509),979550,a10 (a265 (a469 (a413 (a481 (a518 [])))))⟩,
  ⟨(34,32112322854404),978731,a10 (a265 (a469 (a488 (a449 (a518 [])))))⟩,
  ⟨(35,31556746493462),978070,a265 (a469 (a488 (a449 (a518 []))))⟩,
  ⟨(36,31024668909725),977428,a12 (a469 (a509 (a353 (a518 []))))⟩,
  ⟨(37,30507833758951),976802,a469 (a509 (a353 (a518 [])))⟩,
  ⟨(38,30011371065894),976072,a469 (a509 (a353 (a518 [])))⟩,
  ⟨(39,29533396240022),975482,a14 (a258 (a371 (a509 (a353 (a483 (a482 (a479 [])))))))⟩,
  ⟨(40,29068013093610),974907,a258 (a371 (a509 (a353 (a483 (a482 (a479 []))))))⟩,
  ⟨(41,28621824000658),974230,a258 (a371 (a509 (a442 (a482 (a479 [])))))⟩,
  ⟨(42,28187440145361),973686,a16 (a371 (a509 (a442 (a482 (a479 [])))))⟩,
  ⟨(43,27768025489968),973153,a371 (a454 (a502 (a479 [])))⟩,
  ⟨(44,27360132044360),972524,a371 (a454 (a502 (a479 [])))⟩,
  ⟨(45,26964174597090),972018,a18 (a256 (a316 (a454 (a502 (a479 [])))))⟩,
  ⟨(46,26583308130186),971523,a256 (a316 (a454 (a502 (a414 (a225 (a317 (a443 [])))))))⟩,
  ⟨(48,25847360450358),970462,a20 (a316 (a454 (a502 (a414 (a225 (a317 (a443 [])))))))⟩,
  ⟨(49,25497291125186),969999,a316 (a470 (a502 (a414 (a225 (a317 (a443 []))))))⟩,
  ⟨(50,25154768318087),969447,a316 (a470 (a502 (a414 (a225 (a317 (a443 []))))))⟩,
  ⟨(52,24498418442264),968569,a252 (a470 (a502 (a357 (a456 (a443 [])))))⟩,
  ⟨(53,24182462573256),968049,a252 (a470 (a502 (a357 (a456 (a443 [])))))⟩,
  ⟨(55,23573519687928),967223,a470 (a502 (a357 (a456 (a443 []))))⟩,
  ⟨(56,23283064907400),966730,a470 (a515 [])⟩,
  ⟨(58,22716948844107),965862,a25 (a394 (a431 (a515 [])))⟩,
  ⟨(59,22444175606389),965483,a394 (a431 (a515 []))⟩,
  ⟨(61,21919785116003),964744,a125 (a249 (a431 (a515 [])))⟩,
  ⟨(62,21665584655229),964300,a125 (a249 (a431 (a515 [])))⟩,
  ⟨(64,21175992323655),963517,a249 (a307 (a460 (a515 [])))⟩,
  ⟨(66,20707837469146),962839,a28 (a307 (a460 (a515 [])))⟩,
  ⟨(68,20257839741919),962103,a127 (a307 (a460 (a515 [])))⟩,
  ⟨(69,20038559324481),961782,a307 (a460 (a515 []))⟩,
  ⟨(71,19614304927524),961152,a30 (a245 (a460 (a515 [])))⟩,
  ⟨(73,19210772439825),960395,a30 (a245 (a460 (a477 (a519 []))))⟩,
  ⟨(75,18817284964711),959731,a245 (a460 (a477 (a519 [])))⟩,
  ⟨(77,18443679190626),959157,a32 (a460 (a484 (a442 (a519 []))))⟩,
  ⟨(79,18079007549005),958527,a460 (a484 (a442 (a519 [])))⟩,
  ⟨(81,17728179368213),957982,a33 (a116 (a427 (a484 (a442 (a519 [])))))⟩,
  ⟨(84,17226549865166),957058,a116 (a427 (a505 (a442 (a519 []))))⟩,
  ⟨(86,16905480296433),956547,a427 (a505 (a442 (a519 [])))⟩,
  ⟨(88,16596024646211),955985,a389 (a505 (a442 (a504 (a290 (a131 (a302 (a497 [])))))))⟩,
  ⟨(91,16147666127432),955196,a35 (a243 (a505 (a442 (a504 (a290 (a131 (a302 (a497 []))))))))⟩,
  ⟨(93,15862159474104),954604,a35 (a243 (a505 (a499 (a471 (a290 (a131 (a302 (a497 []))))))))⟩,
  ⟨(95,15585175170418),954146,a243 (a505 (a499 (a471 (a290 (a131 (a302 (a497 [])))))))⟩,
  ⟨(98,15186088457834),953418,a37 (a505 (a499 (a471 (a409 (a497 [])))))⟩,
  ⟨(101,14801270518600),952655,a505 (a499 (a471 (a409 (a497 []))))⟩,
  ⟨(103,14557063998201),952235,a484 (a499 (a471 (a409 (a292 (a432 [])))))⟩,
  ⟨(106,14200891496514),951565,a39 (a238 (a297 (a516 (a471 (a409 (a292 (a432 [])))))))⟩,
  ⟨(109,13860266419491),950914,a238 (a297 (a524 (a214 (a412 (a409 (a292 (a432 [])))))))⟩,
  ⟨(112,13531327786368),950281,a41 (a297 (a524 (a214 (a412 (a409 (a292 (a432 [])))))))⟩,
  ⟨(115,13218158961372),949666,a297 (a524 (a214 (a511 [])))⟩,
  ⟨(118,12914446672631),948965,a297 (a524 (a214 (a511 [])))⟩,
  ⟨(121,12624156769078),948383,a236 (a524 (a313 (a511 [])))⟩,
  ⟨(125,12253208107998),947647,a43 (a524 (a313 (a511 [])))⟩,
  ⟨(128,11987331771683),947098,a516 (a410 (a511 []))⟩,
  ⟨(131,11729253558429),946563,a416 (a523 (a511 []))⟩,
  ⟨(135,11400839557397),945883,a45 (a260 (a304 (a523 (a487 (a390 (a415 []))))))⟩,
  ⟨(139,11086056466284),945179,a260 (a304 (a523 (a487 (a390 (a415 [])))))⟩,
  ⟨(142,10859762360307),944686,a46 (a304 (a523 (a487 (a459 []))))⟩,
  ⟨(146,10567884171977),944060,a304 (a523 (a487 (a459 [])))⟩,
  ⟨(150,10291168216037),943326,a304 (a523 (a406 (a521 [])))⟩,
  ⟨(154,10024086896539),942736,a48 (a117 (a523 (a406 (a521 []))))⟩,
  ⟨(158,9768516278680),942122,a117 (a442 (a478 (a406 (a521 []))))⟩,
  ⟨(163,9462150800757),941396,a442 (a478 (a406 (a521 [])))⟩,
  ⟨(167,9228998582039),940855,a50 (a230 (a293 (a507 (a478 (a406 (a143 (a521 [])))))))⟩,
  ⟨(172,8947896291383),940168,a230 (a293 (a507 (a478 (a406 (a143 (a521 []))))))⟩,
  ⟨(176,8733703261476),939655,a52 (a293 (a526 (a506 [])))⟩,
  ⟨(181,8476124157273),939004,a293 (a526 (a506 []))⟩,
  ⟨(186,8231447401552),938264,a293 (a526 (a493 (a370 (a228 (a415 [])))))⟩,
  ⟨(191,7995854382415),937651,a227 (a526 (a493 (a370 (a228 (a415 [])))))⟩,
  ⟨(196,7773195791740),937089,a54 (a526 (a493 (a411 (a415 []))))⟩,
  ⟨(201,7556940635592),936507,a526 (a493 (a411 (a415 [])))⟩,
  ⟨(207,7310845016580),935808,a483 (a500 (a315 (a493 (a411 (a415 [])))))⟩,
  ⟨(212,7114352408303),935290,a224 (a296 (a517 (a315 (a493 (a411 (a415 []))))))⟩,
  ⟨(218,6888368865538),934660,a57 (a296 (a517 (a315 (a493 (a411 (a415 []))))))⟩,
  ⟨(224,6674709539357),934016,a296 (a517 (a315 (a409 (a447 (a415 [])))))⟩,
  ⟨(230,6469126581181),933298,a296 (a517 (a315 (a409 (a447 (a415 [])))))⟩,
  ⟨(236,6274741708359),932721,a388 (a517 (a434 (a512 (a415 []))))⟩,
  ⟨(243,6057196821487),932046,a223 (a517 (a434 (a512 (a415 []))))⟩,
  ⟨(249,5880593179894),931500,a60 (a517 (a434 (a512 (a474 []))))⟩,
  ⟨(256,5682983756574),930861,a517 (a434 (a512 (a474 [])))⟩,
  ⟨(263,5496199832639),930268,a62 (a219 (a288 (a350 (a500 (a378 (a512 (a474 [])))))))⟩,
  ⟨(270,5317435877317),929663,a219 (a288 (a350 (a500 (a378 (a512 (a474 []))))))⟩,
  ⟨(277,5147069289515),928967,a219 (a288 (a350 (a500 (a419 (a361 (a447 (a474 [])))))))⟩,
  ⟨(285,4962243132316),928327,a64 (a288 (a494 (a153 (a410 (a444 (a419 (a361 (a447 (a474 [])))))))))⟩,
  ⟨(293,4786217667080),927679,a288 (a494 (a153 (a135 (a312 (a366 (a444 (a419 (a361 (a489 [])))))))))⟩,
  ⟨(300,4639320496748),927165,a397 (a494 (a261 (a312 (a366 (a444 (a419 (a361 (a489 []))))))))⟩,
  ⟨(309,4459013857502),926487,a216 (a494 (a261 (a156 (a247 (a366 (a444 (a419 (a361 (a489 [])))))))))⟩,
  ⟨(317,4306725356308),925791,a216 (a494 (a261 (a156 (a247 (a366 (a491 (a215 (a489 []))))))))⟩,
  ⟨(325,4161415095702),925235,a67 (a494 (a261 (a156 (a80 (a366 (a491 (a215 (a489 []))))))))⟩,
  ⟨(334,4007278975930),924612,a494 (a332 (a366 (a491 (a324 (a93 (a489 []))))))⟩,
  ⟨(343,3859516830957),924006,a213 (a284 (a522 (a160 (a214 (a138 (a491 (a324 (a93 (a489 [])))))))))⟩,
  ⟨(353,3704035437193),923362,a69 (a284 (a522 (a160 (a82 (a138 (a491 (a382 (a93 (a489 [])))))))))⟩,
  ⟨(362,3571091313252),922789,a284 (a522 (a267 (a138 (a491 (a382 (a93 (a489 [])))))))⟩,
  ⟨(372,3431119679470),922046,a284 (a522 (a267 (a138 (a491 (a382 (a93 (a447 (a428 []))))))))⟩,
  ⟨(382,3298591886268),921456,a211 (a522 (a267 (a164 (a491 (a382 (a93 (a447 (a428 []))))))))⟩,
  ⟨(392,3172806797596),920882,a71 (a522 (a267 (a164 (a111 (a364 (a513 (a423 (a320 (a323 (a411 (a428 [])))))))))))⟩,
  ⟨(403,3041607409724),920254,a405 (a391 (a364 (a513 (a423 (a320 (a323 (a411 (a428 []))))))))⟩,
  ⟨(414,2917972524486),919644,a209 (a289 (a291 (a391 (a167 (a212 (a513 (a423 (a320 (a323 (a514 []))))))))))⟩,
  ⟨(425,2799825829122),919071,a73 (a289 (a291 (a391 (a167 (a108 (a513 (a423 (a383 (a323 (a514 []))))))))))⟩,
  ⟨(436,2689320466611),918373,a73 (a289 (a291 (a391 (a167 (a108 (a513 (a457 (a514 []))))))))⟩,
  ⟨(448,2574042507020),917752,a289 (a291 (a391 (a272 (a513 (a423 (a383 (a323 (a514 []))))))))⟩,
  ⟨(460,2466392314625),917166,a208 (a291 (a391 (a272 (a172 (a225 (a363 (a452 (a457 (a514 [])))))))))⟩,
  ⟨(473,2355083645932),916539,a75 (a291 (a440 (a121 (a363 (a434 (a174 (a380 (a384 (a457 (a514 []))))))))))⟩,
  ⟨(485,2257419387768),915985,a291 (a440 (a363 (a434 (a274 (a327 (a384 (a457 (a387 (a492 [])))))))))⟩,
  ⟨(499,2150444067954),915206,a291 (a440 (a363 (a434 (a274 (a327 (a384 (a457 (a387 (a492 [])))))))))⟩,
  ⟨(512,2057327412726),914631,a207 (a440 (a177 (a226 (a434 (a274 (a90 (a384 (a457 (a387 (a458 (a498 [])))))))))))⟩,
  ⟨(526,1962896855878),914037,a77 (a440 (a279 (a123 (a434 (a274 (a180 (a384 (a457 (a387 (a458 (a498 [])))))))))))⟩,
  ⟨(540,1873437801990),913459,a440 (a279 (a181 (a434 (a341 (a157 (a237 (a457 (a387 (a458 (a498 []))))))))))⟩,
  ⟨(555,1782827213302),912829,a155 (a262 (a334 (a337 (a279 (a181 (a233 (a253 (a341 (a183 (a237 (a457 (a430 (a140 (a360 (a498 [])))))))))))))))⟩,
  ⟨(570,1697901191862),912251,a262 (a334 (a337 (a349 (a128 (a253 (a341 (a277 (a133 (a457 (a430 (a140 (a360 (a498 [])))))))))))))⟩,
  ⟨(585,1618846263265),911538,a262 (a334 (a337 (a349 (a128 (a253 (a341 (a277 (a133 (a457 (a430 (a280 (a360 (a498 [])))))))))))))⟩,
  ⟨(617,1463715377746),910340,a334 (a337 (a349 (a188 (a189 (a88 (a341 (a342 (a324 (a331 (a495 (a360 (a325 (a322 (a435 []))))))))))))))⟩,
  ⟨(651,1317622704688),909151,a270 (a337 (a349 (a188 (a189 (a193 (a175 (a276 (a342 (a194 (a195 (a331 (a495 (a360 (a325 (a322 (a435 []))))))))))))))))⟩,
  ⟨(686,1186898518885),907864,a166 (a337 (a349 (a188 (a189 (a193 (a196 (a276 (a342 (a194 (a195 (a197 (a263 (a495 (a360 (a325 (a476 []))))))))))))))))⟩,
  ⟨(724,1062047163625),906513,a171 (a273 (a349 (a188 (a189 (a193 (a196 (a199 (a182 (a342 (a194 (a195 (a197 (a200 (a165 (a495 (a99 (a201 (a309 (a325 (a476 []))))))))))))))))))))⟩,
  ⟨(764,950985683285),904319,a179 (a281 (a188 (a189 (a88 (a341 (a342 (a324 (a331 (a495 (a99 (a201 (a146 (a202 (a100 (a203 (a325 (a476 [])))))))))))))))))⟩,
  ⟨(806,855579380924),902571,a188 (a253 (a341 (a342 (a457 (a464 (a99 (a201 (a146 (a202 (a100 (a203 (a325 (a476 [])))))))))))))⟩,
  ⟨(850,771566984641),901182,a88 (a341 (a342 (a324 (a331 (a495 (a99 (a201 (a146 (a202 (a100 (a203 (a150 (a204 (a114 (a205 (a163 (a476 [])))))))))))))))))⟩,
  ⟨(997,555936526609),897487,a342 (a194 (a195 (a197 (a200 (a206 (a495 (a99 (a201 (a146 (a202 (a100 (a203 (a150 (a204 (a114 (a205 (a163 (a476 []))))))))))))))))))⟩]⟩

namespace R42
def a0 (xs : List Step) : List Step := ⟨1,940644,(38,999359)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,936271,(46,993106)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,934369,(50,984859)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,933042,(53,975852)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,931790,(56,964096)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,930604,(59,949661)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,929479,(62,932426)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,928063,(66,905927)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,927387,(68,891267)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,926411,(71,868629)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,925174,(75,835012)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,924002,(79,800955)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,923439,(81,782964)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,922620,(84,757423)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,921574,(88,721271)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,920821,(91,695360)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,919855,(95,661767)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,919158,(98,636648)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,918482,(101,610502)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,917400,(106,571892)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,916776,(109,548318)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,916169,(112,526620)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,915579,(115,504549)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,915004,(118,484676)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,914444,(121,464672)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,913719,(125,439575)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,913190,(128,422031)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨2,908512,(79,800955)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨2,907153,(84,757423)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨2,906125,(88,721271)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨2,905384,(91,695360)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨2,904435,(95,661767)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨2,903085,(101,610502)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨2,902021,(106,571892)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨2,901407,(109,548318)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨2,900230,(115,504549)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨2,899114,(121,464672)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨2,898401,(125,439575)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨2,897374,(131,404508)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨2,896078,(139,361757)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨3,891371,(115,504549)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨3,890266,(121,464672)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨3,888544,(131,404508)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨3,886798,(142,349107)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨3,885045,(154,295269)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨2,886900,(212,132108)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨2,885709,(224,112817)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨2,883427,(249,78040)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨2,881149,(277,47436)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,940048,(39,999067)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,925784,(73,851994)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,924580,(77,817918)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,939468,(40,998676)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,937286,(44,995682)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,935299,(48,989585)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,918043,(103,594806)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,938902,(41,998165)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,928760,(64,919692)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,938351,(42,997509)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,922091,(86,738854)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,937812,(43,996685)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨2,884583,(236,94156)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨2,903749,(98,636648)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨2,882249,(263,62436)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,936773,(45,994493)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨2,888053,(201,154198)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨3,889560,(125,439575)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,934829,(49,987417)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,933475,(52,979268)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,932199,(55,968241)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,930992,(58,954805)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,929848,(61,938450)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,920333,(93,677863)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨3,887892,(135,381912)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨2,907958,(81,782964)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨3,886197,(146,328714)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨2,896716,(135,381912)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨2,900811,(112,526620)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨2,899665,(118,484676)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,927057,(69,883760)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨2,902653,(103,594806)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨2,906633,(86,738854)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,912674,(131,404508)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨2,897881,(128,422031)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,912005,(135,381912)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,911356,(139,361757)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,904904,(93,677863)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,910881,(142,349107)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨3,890811,(118,484676)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,910264,(146,328714)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨3,885613,(150,310749)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,909664,(150,310749)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,909081,(154,295269)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨3,889046,(128,422031)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,908512,(158,279720)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,895611,(142,349107)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,907822,(163,259027)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,887260,(139,361757)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨2,887416,(207,140859)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,907286,(167,246204)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,895005,(146,328714)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,906633,(172,228405)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨2,894415,(150,310749)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨2,893841,(154,295269)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,886296,(218,121311)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,906125,(176,215842)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,893282,(158,279720)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,905506,(181,203488)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,904904,(186,188992)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨2,892604,(163,259027)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨2,892076,(167,246204)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨2,885139,(230,102378)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,904319,(191,177155)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨2,891434,(172,228405)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,903749,(196,165554)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨2,882829,(256,70165)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,903194,(201,154198)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨2,890935,(176,215842)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨2,881684,(270,54855)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨2,890326,(181,203488)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨3,884937,(158,279720)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨2,889734,(186,188992)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨2,889159,(191,177155)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨2,888599,(196,165554)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨2,883952,(243,84027)⟩ :: xs
def a125 (xs : List Step) : List Step := a25 (a26 xs)
def a126 (xs : List Step) : List Step := a45 (a46 xs)
def a127 (xs : List Step) : List Step := a36 (a37 xs)
def a128 (xs : List Step) : List Step := a23 (a24 xs)
def a129 (xs : List Step) : List Step := a61 (a47 xs)
def a130 (xs : List Step) : List Step := a21 (a22 xs)
def a131 (xs : List Step) : List Step := a19 (a20 xs)
def a132 (xs : List Step) : List Step := a33 (a34 xs)
def a133 (xs : List Step) : List Step := a39 (a40 xs)
def a134 (xs : List Step) : List Step := a17 (a18 xs)
def a135 (xs : List Step) : List Step := a14 (a15 xs)
def a136 (xs : List Step) : List Step := a29 (a30 xs)
def a137 (xs : List Step) : List Step := a12 (a13 xs)
def a138 (xs : List Step) : List Step := a63 (a48 xs)
def a139 (xs : List Step) : List Step := a44 (a65 xs)
def a140 (xs : List Step) : List Step := a51 (a11 xs)
def a141 (xs : List Step) : List Step := a50 (a10 xs)
def a142 (xs : List Step) : List Step := a8 (a9 xs)
def a143 (xs : List Step) : List Step := a62 (a32 xs)
def a144 (xs : List Step) : List Step := a57 (a7 xs)
def a145 (xs : List Step) : List Step := a41 (a66 xs)
def a146 (xs : List Step) : List Step := a42 (a73 xs)
def a147 (xs : List Step) : List Step := a43 (a75 xs)
def a148 (xs : List Step) : List Step := a5 (a6 xs)
def a149 (xs : List Step) : List Step := a27 (a28 xs)
def a150 (xs : List Step) : List Step := a3 (a4 xs)
def a151 (xs : List Step) : List Step := a72 (a16 xs)
def a152 (xs : List Step) : List Step := a38 (a76 xs)
def a153 (xs : List Step) : List Step := a77 (a35 xs)
def a154 (xs : List Step) : List Step := a1 (a2 xs)
def a155 (xs : List Step) : List Step := a82 (a84 xs)
def a156 (xs : List Step) : List Step := a85 (a87 xs)
def a157 (xs : List Step) : List Step := a89 (a91 xs)
def a158 (xs : List Step) : List Step := a92 (a94 xs)
def a159 (xs : List Step) : List Step := a100 (a102 xs)
def a160 (xs : List Step) : List Step := a103 (a106 xs)
def a161 (xs : List Step) : List Step := a70 (a71 xs)
def a162 (xs : List Step) : List Step := a96 (a99 xs)
def a163 (xs : List Step) : List Step := a109 (a110 xs)
def a164 (xs : List Step) : List Step := a101 (a105 xs)
def a165 (xs : List Step) : List Step := a53 (a54 xs)
def a166 (xs : List Step) : List Step := a68 (a69 xs)
def a167 (xs : List Step) : List Step := a107 (a108 xs)
def a168 (xs : List Step) : List Step := a128 (a125 xs)
def a169 (xs : List Step) : List Step := a131 (a130 xs)
def a170 (xs : List Step) : List Step := a136 (a31 xs)
def a171 (xs : List Step) : List Step := a134 (a55 xs)
def a172 (xs : List Step) : List Step := a126 (a129 xs)
def a173 (xs : List Step) : List Step := a140 (a137 xs)
def a174 (xs : List Step) : List Step := a142 (a141 xs)
def a175 (xs : List Step) : List Step := a132 (a35 xs)
def a176 (xs : List Step) : List Step := a59 (a135 xs)
def a177 (xs : List Step) : List Step := a127 (a38 xs)
def a178 (xs : List Step) : List Step := a42 (a43 xs)
def a179 (xs : List Step) : List Step := a150 (a148 xs)
def a180 (xs : List Step) : List Step := a133 (a145 xs)
def a181 (xs : List Step) : List Step := a146 (a147 xs)
def a182 (xs : List Step) : List Step := a74 (a28 xs)
def a183 (xs : List Step) : List Step := a153 (a78 xs)
def a184 (xs : List Step) : List Step := a90 (a139 xs)
def a185 (xs : List Step) : List Step := a47 (a48 xs)
def a186 (xs : List Step) : List Step := a83 (a152 xs)
def a187 (xs : List Step) : List Step := a98 (a45 xs)
def a188 (xs : List Step) : List Step := a104 (a46 xs)
def a189 (xs : List Step) : List Step := a155 (a156 xs)
def a190 (xs : List Step) : List Step := a143 (a80 xs)
def a191 (xs : List Step) : List Step := a157 (a158 xs)
def a192 (xs : List Step) : List Step := a161 (a144 xs)
def a193 (xs : List Step) : List Step := a39 (a95 xs)
def a194 (xs : List Step) : List Step := a159 (a160 xs)
def a195 (xs : List Step) : List Step := a115 (a63 xs)
def a196 (xs : List Step) : List Step := a162 (a164 xs)
def a197 (xs : List Step) : List Step := a58 (a154 xs)
def a198 (xs : List Step) : List Step := a54 (a2 xs)
def a199 (xs : List Step) : List Step := a163 (a113 xs)
def a200 (xs : List Step) : List Step := a169 (a168 xs)
def a201 (xs : List Step) : List Step := a172 (a138 xs)
def a202 (xs : List Step) : List Step := a174 (a173 xs)
def a203 (xs : List Step) : List Step := a175 (a177 xs)
def a204 (xs : List Step) : List Step := a149 (a170 xs)
def a205 (xs : List Step) : List Step := a151 (a171 xs)
def a206 (xs : List Step) : List Step := a133 (a41 xs)
def a207 (xs : List Step) : List Step := a179 (a144 xs)
def a208 (xs : List Step) : List Step := a178 (a44 xs)
def a209 (xs : List Step) : List Step := a181 (a139 xs)
def a210 (xs : List Step) : List Step := a27 (a182 xs)
def a211 (xs : List Step) : List Step := a176 (a16 xs)
def a212 (xs : List Step) : List Step := a183 (a127 xs)
def a213 (xs : List Step) : List Step := a126 (a185 xs)
def a214 (xs : List Step) : List Step := a152 (a180 xs)
def a215 (xs : List Step) : List Step := a187 (a188 xs)
def a216 (xs : List Step) : List Step := a190 (a132 xs)
def a217 (xs : List Step) : List Step := a111 (a129 xs)
def a218 (xs : List Step) : List Step := a147 (a184 xs)
def a219 (xs : List Step) : List Step := a88 (a145 xs)
def a220 (xs : List Step) : List Step := a195 (a118 xs)
def a221 (xs : List Step) : List Step := a146 (a43 xs)
def a222 (xs : List Step) : List Step := a189 (a191 xs)
def a223 (xs : List Step) : List Step := a166 (a192 xs)
def a224 (xs : List Step) : List Step := a186 (a193 xs)
def a225 (xs : List Step) : List Step := a196 (a167 xs)
def a226 (xs : List Step) : List Step := a60 (a154 xs)
def a227 (xs : List Step) : List Step := a95 (a194 xs)
def a228 (xs : List Step) : List Step := a200 (a204 xs)
def a229 (xs : List Step) : List Step := a203 (a206 xs)
def a230 (xs : List Step) : List Step := a176 (a205 xs)
def a231 (xs : List Step) : List Step := a207 (a202 xs)
def a232 (xs : List Step) : List Step := a209 (a201 xs)
def a233 (xs : List Step) : List Step := a211 (a171 xs)
def a234 (xs : List Step) : List Step := a210 (a170 xs)
def a235 (xs : List Step) : List Step := a208 (a213 xs)
def a236 (xs : List Step) : List Step := a135 (a16 xs)
def a237 (xs : List Step) : List Step := a216 (a212 xs)
def a238 (xs : List Step) : List Step := a215 (a217 xs)
def a239 (xs : List Step) : List Step := a178 (a139 xs)
def a240 (xs : List Step) : List Step := a179 (a7 xs)
def a241 (xs : List Step) : List Step := a127 (a214 xs)
def a242 (xs : List Step) : List Step := a220 (a48 xs)
def a243 (xs : List Step) : List Step := a180 (a221 xs)
def a244 (xs : List Step) : List Step := a181 (a184 xs)
def a245 (xs : List Step) : List Step := a143 (a132 xs)
def a246 (xs : List Step) : List Step := a97 (a218 xs)
def a247 (xs : List Step) : List Step := a186 (a133 xs)
def a248 (xs : List Step) : List Step := a219 (a93 xs)
def a249 (xs : List Step) : List Step := a148 (a144 xs)
def a250 (xs : List Step) : List Step := a227 (a163 xs)
def a251 (xs : List Step) : List Step := a230 (a200 xs)
def a252 (xs : List Step) : List Step := a233 (a228 xs)
def a253 (xs : List Step) : List Step := a32 (a229 xs)
def a254 (xs : List Step) : List Step := a143 (a203 xs)
def a255 (xs : List Step) : List Step := a239 (a201 xs)
def a256 (xs : List Step) : List Step := a180 (a232 xs)
def a257 (xs : List Step) : List Step := a236 (a171 xs)
def a258 (xs : List Step) : List Step := a238 (a242 xs)
def a259 (xs : List Step) : List Step := a243 (a139 xs)
def a260 (xs : List Step) : List Step := a240 (a202 xs)
def a261 (xs : List Step) : List Step := a234 (a245 xs)
def a262 (xs : List Step) : List Step := a154 (a231 xs)
def a263 (xs : List Step) : List Step := a208 (a172 xs)
def a264 (xs : List Step) : List Step := a170 (a237 xs)
def a265 (xs : List Step) : List Step := a175 (a241 xs)
def a266 (xs : List Step) : List Step := a250 (a218 xs)
def a267 (xs : List Step) : List Step := a253 (a235 xs)
def a268 (xs : List Step) : List Step := a231 (a252 xs)
def a269 (xs : List Step) : List Step := a202 (a251 xs)
def a270 (xs : List Step) : List Step := a143 (a229 xs)
def a271 (xs : List Step) : List Step := a234 (a254 xs)
def a272 (xs : List Step) : List Step := a257 (a228 xs)
def a273 (xs : List Step) : List Step := a214 (a232 xs)
def a274 (xs : List Step) : List Step := a259 (a201 xs)
def a275 (xs : List Step) : List Step := a180 (a255 xs)
def a276 (xs : List Step) : List Step := a236 (a134 xs)
def a277 (xs : List Step) : List Step := a263 (a48 xs)
def a278 (xs : List Step) : List Step := a200 (a189 xs)
def a279 (xs : List Step) : List Step := a81 (a264 xs)
def a280 (xs : List Step) : List Step := a186 (a256 xs)
def a281 (xs : List Step) : List Step := a268 (a270 xs)
def a282 (xs : List Step) : List Step := a272 (a267 xs)
def a283 (xs : List Step) : List Step := a269 (a271 xs)
def a284 (xs : List Step) : List Step := a254 (a275 xs)
def a285 (xs : List Step) : List Step := a230 (a228 xs)
def a286 (xs : List Step) : List Step := a173 (a251 xs)
def a287 (xs : List Step) : List Step := a244 (a201 xs)
def a288 (xs : List Step) : List Step := a223 (a202 xs)
def a289 (xs : List Step) : List Step := a234 (a143 xs)
def a290 (xs : List Step) : List Step := a265 (a232 xs)
def a291 (xs : List Step) : List Step := a262 (a252 xs)
def a292 (xs : List Step) : List Step := a276 (a228 xs)
def a293 (xs : List Step) : List Step := a208 (a201 xs)
def a294 (xs : List Step) : List Step := a269 (a289 xs)
def a295 (xs : List Step) : List Step := a268 (a267 xs)
def a296 (xs : List Step) : List Step := a291 (a270 xs)
def a297 (xs : List Step) : List Step := a288 (a285 xs)
def a298 (xs : List Step) : List Step := a292 (a267 xs)
def a299 (xs : List Step) : List Step := a294 (a290 xs)
end R42
open R42 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row42 : Row := ⟨42, 8, 132, 873573, [⟨(16,8247655054),999727,a0 (a154 (a240 (a142 (a10 (a11 (a137 (a298 [])))))))⟩,
  ⟨(17,8100132304),998263,a49 (a154 (a240 (a142 (a10 (a11 (a137 (a298 [])))))))⟩,
  ⟨(18,7961727322),996867,a49 (a154 (a240 (a174 (a11 (a137 (a298 []))))))⟩,
  ⟨(19,7829850478),995547,a49 (a154 (a240 (a174 (a11 (a137 (a298 []))))))⟩,
  ⟨(20,7705674985),994294,a49 (a154 (a260 (a298 [])))⟩,
  ⟨(21,7586706856),993121,a52 (a165 (a260 (a298 [])))⟩,
  ⟨(22,7473257262),991985,a52 (a165 (a260 (a298 [])))⟩,
  ⟨(23,7364801048),990899,a52 (a165 (a260 (a298 [])))⟩,
  ⟨(24,7261844801),989858,a52 (a165 (a260 (a282 [])))⟩,
  ⟨(25,7162077069),988859,a52 (a165 (a260 (a282 [])))⟩,
  ⟨(26,7066778427),987923,a56 (a154 (a260 (a282 [])))⟩,
  ⟨(27,6974547981),986999,a56 (a154 (a260 (a282 [])))⟩,
  ⟨(28,6885711296),986109,a56 (a154 (a260 (a282 [])))⟩,
  ⟨(29,6800858809),985249,a56 (a262 (a282 []))⟩,
  ⟨(30,6717911298),984418,a56 (a262 (a282 []))⟩,
  ⟨(31,6637810338),983640,a197 (a231 (a282 []))⟩,
  ⟨(32,6560204138),982862,a197 (a231 (a282 []))⟩,
  ⟨(33,6484792458),982106,a197 (a231 (a282 []))⟩,
  ⟨(34,6411675048),981373,a197 (a231 (a282 []))⟩,
  ⟨(35,6341482797),980660,a197 (a295 [])⟩,
  ⟨(36,6272355423),979967,a197 (a295 [])⟩,
  ⟨(37,6205123317),979293,a197 (a295 [])⟩,
  ⟨(38,6139862244),978667,a226 (a295 [])⟩,
  ⟨(39,6076074404),978027,a226 (a295 [])⟩,
  ⟨(40,6013881260),977403,a226 (a295 [])⟩,
  ⟨(41,5954090475),976794,a226 (a268 (a253 (a277 [])))⟩,
  ⟨(42,5894787717),976199,a226 (a268 (a253 (a277 [])))⟩,
  ⟨(43,5836780650),975617,a226 (a268 (a253 (a277 [])))⟩,
  ⟨(44,5780495954),975083,a165 (a281 (a277 []))⟩,
  ⟨(45,5725235603),974528,a165 (a281 (a277 []))⟩,
  ⟨(46,5671070502),973984,a165 (a281 (a277 []))⟩,
  ⟨(48,5566909551),972929,a165 (a281 (a293 []))⟩,
  ⟨(49,5515492328),972455,a64 (a2 (a281 (a277 [])))⟩,
  ⟨(50,5465668229),971954,a64 (a2 (a281 (a277 [])))⟩,
  ⟨(52,5369688111),970980,a64 (a2 (a281 (a293 [])))⟩,
  ⟨(53,5322549142),970506,a64 (a2 (a281 (a293 [])))⟩,
  ⟨(55,5230757439),969583,a64 (a2 (a281 (a293 [])))⟩,
  ⟨(56,5186627345),969175,a296 (a293 [])⟩,
  ⟨(58,5099730570),968300,a296 (a293 [])⟩,
  ⟨(59,5057324944),967873,a296 (a293 [])⟩,
  ⟨(61,4975361279),967039,a296 (a255 [])⟩,
  ⟨(62,4934842555),966631,a296 (a255 [])⟩,
  ⟨(64,4855791317),965835,a296 (a255 [])⟩,
  ⟨(66,4779586256),965152,a198 (a281 (a255 []))⟩,
  ⟨(68,4705466340),964403,a198 (a281 (a255 []))⟩,
  ⟨(69,4669148570),964036,a198 (a281 (a255 []))⟩,
  ⟨(71,4597997409),963317,a198 (a281 (a255 []))⟩,
  ⟨(73,4529551702),962617,a198 (a268 (a284 []))⟩,
  ⟨(75,4461963047),961934,a198 (a268 (a284 []))⟩,
  ⟨(77,4395855492),961317,a67 (a288 (a252 (a284 [])))⟩,
  ⟨(79,4332557614),960668,a67 (a297 (a284 []))⟩,
  ⟨(81,4269856634),960033,a67 (a297 (a284 []))⟩,
  ⟨(84,4178520562),959108,a67 (a297 (a284 []))⟩,
  ⟨(86,4119856527),958562,a2 (a231 (a285 (a284 [])))⟩,
  ⟨(88,4062143790),957976,a2 (a231 (a285 (a284 [])))⟩,
  ⟨(91,3977741374),957119,a2 (a231 (a285 (a284 [])))⟩,
  ⟨(93,3923985624),956672,a297 (a254 (a274 []))⟩,
  ⟨(95,3870713445),956128,a297 (a254 (a274 []))⟩,
  ⟨(98,3792665785),955331,a297 (a254 (a274 []))⟩,
  ⟨(101,3717382102),954555,a223 (a283 (a274 []))⟩,
  ⟨(103,3667929068),954050,a223 (a283 (a274 []))⟩,
  ⟨(106,3596040581),953368,a231 (a251 (a271 (a274 [])))⟩,
  ⟨(109,3525584067),952646,a231 (a251 (a271 (a274 [])))⟩,
  ⟨(112,3456931598),952062,a69 (a192 (a283 (a274 [])))⟩,
  ⟨(115,3390607090),951377,a69 (a192 (a283 (a274 [])))⟩,
  ⟨(118,3326501762),950708,a69 (a192 (a283 (a256 [])))⟩,
  ⟨(121,3263074347),950116,a4 (a249 (a283 (a274 [])))⟩,
  ⟨(125,3181989001),949268,a4 (a249 (a283 (a256 [])))⟩,
  ⟨(128,3122118639),948647,a4 (a249 (a283 (a256 [])))⟩,
  ⟨(131,3064106513),948167,a192 (a283 (a256 []))⟩,
  ⟨(135,2989435531),947378,a192 (a299 [])⟩,
  ⟨(139,2915980214),946675,a249 (a283 (a256 []))⟩,
  ⟨(142,2863272398),946113,a249 (a299 [])⟩,
  ⟨(146,2793472314),945378,a249 (a299 [])⟩,
  ⟨(150,2726429669),944795,a71 (a144 (a299 []))⟩,
  ⟨(154,2661019704),944098,a71 (a144 (a299 []))⟩,
  ⟨(158,2597936250),943484,a6 (a144 (a299 []))⟩,
  ⟨(163,2520731266),942786,a144 (a299 [])⟩,
  ⟨(167,2462160847),942142,a144 (a269 (a261 (a153 (a241 (a232 [])))))⟩,
  ⟨(172,2389689117),941354,a144 (a269 (a261 (a153 (a241 (a232 [])))))⟩,
  ⟨(176,2333901810),940872,a7 (a269 (a261 (a153 (a241 (a232 [])))))⟩,
  ⟨(181,2265957285),940122,a7 (a269 (a261 (a153 (a241 (a232 [])))))⟩,
  ⟨(186,2201099168),939524,a269 (a261 (a212 (a273 [])))⟩,
  ⟨(191,2137586421),938877,a79 (a9 (a141 (a286 (a261 (a153 (a241 (a232 [])))))))⟩,
  ⟨(196,2076920592),938312,a9 (a141 (a286 (a261 (a212 (a273 [])))))⟩,
  ⟨(201,2018114409),937635,a9 (a141 (a286 (a261 (a212 (a273 [])))))⟩,
  ⟨(207,1949172020),936971,a141 (a286 (a261 (a212 (a273 []))))⟩,
  ⟨(212,1894713349),936326,a141 (a286 (a234 (a237 (a273 []))))⟩,
  ⟨(218,1830971749),935700,a10 (a286 (a234 (a237 (a273 []))))⟩,
  ⟨(224,1769724191),935092,a286 (a234 (a237 (a273 [])))⟩,
  ⟨(230,1711536654),934375,a286 (a210 (a279 (a273 [])))⟩,
  ⟨(236,1655452053),933802,a11 (a137 (a251 (a210 (a279 (a273 [])))))⟩,
  ⟨(243,1592048535),933132,a137 (a251 (a82 (a182 (a279 (a273 [])))))⟩,
  ⟨(249,1540059726),932468,a137 (a251 (a82 (a182 (a279 (a273 [])))))⟩,
  ⟨(256,1482619051),931896,a13 (a251 (a82 (a28 (a279 (a280 [])))))⟩,
  ⟨(263,1426872718),931160,a13 (a251 (a82 (a28 (a279 (a280 [])))))⟩,
  ⟨(270,1373239022),930564,a251 (a155 (a279 (a280 [])))⟩,
  ⟨(277,1321702569),929983,a135 (a205 (a200 (a155 (a264 (a280 [])))))⟩,
  ⟨(285,1266318596),929379,a15 (a205 (a200 (a155 (a85 (a30 (a86 (a31 (a237 (a280 [])))))))))⟩,
  ⟨(293,1213610308),928621,a15 (a205 (a200 (a155 (a85 (a30 (a86 (a31 (a237 (a280 [])))))))))⟩,
  ⟨(300,1169100461),928089,a205 (a278 (a86 (a31 (a237 (a280 [])))))⟩,
  ⟨(309,1115133639),927391,a16 (a171 (a278 (a31 (a237 (a247 (a219 (a232 [])))))))⟩,
  ⟨(317,1069024459),926857,a171 (a278 (a89 (a237 (a247 (a219 (a232 []))))))⟩,
  ⟨(325,1025651750),926171,a171 (a278 (a89 (a237 (a247 (a219 (a287 []))))))⟩,
  ⟨(334,978147595),925584,a18 (a55 (a278 (a157 (a32 (a80 (a132 (a212 (a247 (a219 (a287 []))))))))))⟩,
  ⟨(343,933639384),924960,a55 (a278 (a157 (a80 (a132 (a212 (a247 (a219 (a287 []))))))))⟩,
  ⟨(353,887419581),924327,a278 (a157 (a92 (a132 (a212 (a247 (a248 (a287 [])))))))⟩,
  ⟨(362,847615898),923631,a278 (a157 (a92 (a132 (a212 (a247 (a248 (a287 [])))))))⟩,
  ⟨(372,805988613),923036,a20 (a130 (a168 (a222 (a34 (a212 (a224 (a40 (a248 (a287 [])))))))))⟩,
  ⟨(382,766534562),922457,a130 (a168 (a222 (a212 (a224 (a40 (a248 (a287 [])))))))⟩,
  ⟨(392,728723246),921739,a130 (a168 (a222 (a212 (a224 (a40 (a248 (a287 [])))))))⟩,
  ⟨(403,690151646),921274,a168 (a222 (a96 (a78 (a127 (a224 (a248 (a146 (a246 (a98 (a201 []))))))))))⟩,
  ⟨(414,653946348),920527,a168 (a222 (a96 (a78 (a127 (a224 (a248 (a146 (a246 (a98 (a201 []))))))))))⟩,
  ⟨(425,619483665),919946,a24 (a125 (a222 (a162 (a127 (a224 (a100 (a145 (a93 (a244 (a98 (a201 [])))))))))))⟩,
  ⟨(436,587155392),919427,a125 (a222 (a162 (a101 (a37 (a224 (a159 (a66 (a93 (a244 (a98 (a201 [])))))))))))⟩,
  ⟨(448,554273895),918813,a26 (a222 (a162 (a101 (a224 (a159 (a103 (a93 (a146 (a246 (a215 (a129 (a138 []))))))))))))⟩,
  ⟨(460,523212413),918077,a26 (a222 (a162 (a101 (a224 (a159 (a103 (a93 (a146 (a246 (a215 (a129 (a138 []))))))))))))⟩,
  ⟨(473,491512598),917439,a222 (a196 (a152 (a193 (a194 (a146 (a246 (a215 (a129 (a138 [])))))))))⟩,
  ⟨(485,464050801),916923,a84 (a156 (a191 (a196 (a107 (a76 (a193 (a194 (a73 (a246 (a215 (a129 (a138 []))))))))))))⟩,
  ⟨(499,434428813),916306,a156 (a191 (a225 (a193 (a194 (a109 (a246 (a215 (a129 (a138 [])))))))))⟩,
  ⟨(512,409213306),915719,a87 (a191 (a225 (a266 (a238 (a138 [])))))⟩,
  ⟨(526,382820817),914963,a87 (a191 (a225 (a266 (a238 (a138 [])))))⟩,
  ⟨(540,358167276),914401,a191 (a225 (a112 (a194 (a199 (a75 (a184 (a238 (a138 []))))))))⟩,
  ⟨(555,333905693),913802,a91 (a158 (a225 (a112 (a114 (a102 (a160 (a199 (a184 (a238 (a115 (a138 [])))))))))))⟩,
  ⟨(570,311675514),913220,a158 (a225 (a112 (a114 (a116 (a160 (a199 (a117 (a139 (a238 (a115 (a138 [])))))))))))⟩,
  ⟨(585,291223911),911933,a225 (a266 (a238 (a115 (a138 []))))⟩,
  ⟨(601,271583029),911149,a164 (a167 (a266 (a258 [])))⟩,
  ⟨(617,254048457),910379,a105 (a167 (a266 (a258 [])))⟩,
  ⟨(634,237269809),909156,a76 (a193 (a194 (a73 (a246 (a258 [])))))⟩,
  ⟨(651,221948189),908606,a193 (a194 (a109 (a246 (a258 []))))⟩,
  ⟨(686,194025552),907203,a266 (a258 [])⟩,
  ⟨(705,179583596),906617,a194 (a199 (a75 (a184 (a258 []))))⟩,
  ⟨(744,153922379),905451,a160 (a199 (a117 (a119 (a139 (a258 [])))))⟩,
  ⟨(784,131011791),904080,a106 (a199 (a117 (a119 (a120 (a65 (a258 []))))))⟩,
  ⟨(827,110792588),903216,a113 (a117 (a119 (a121 (a122 (a123 (a65 (a258 [])))))))⟩,
  ⟨(873,93126509),902025,a119 (a121 (a122 (a123 (a65 (a258 [])))))⟩,
  ⟨(920,77488410),900912,a122 (a123 (a65 (a258 [])))⟩,
  ⟨(971,63582911),899502,a123 (a65 (a215 (a111 (a61 (a124 (a47 (a242 [])))))))⟩]⟩

namespace R43
def a0 (xs : List Step) : List Step := ⟨1,952810,(23,997984)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,950921,(25,994825)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,949180,(27,989005)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,947566,(29,980092)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,946063,(31,967439)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,944656,(33,950838)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,943333,(35,931352)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,942086,(37,907463)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,940906,(39,882028)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,940339,(40,868078)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,939786,(41,852877)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,938721,(43,823543)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,938207,(44,808220)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,937215,(46,776724)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,936266,(48,745957)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,935356,(50,712208)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,934483,(52,680487)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,934059,(53,665064)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,933236,(55,632748)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,932835,(56,618674)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,932056,(58,586215)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,931677,(59,570785)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,930938,(61,542025)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,930578,(62,525534)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,929874,(64,498518)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,929193,(66,467349)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,928533,(68,442649)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨2,922851,(44,808220)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨2,921874,(46,776724)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨2,920941,(48,745957)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨2,920046,(50,712208)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨2,918770,(53,665064)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨2,917567,(56,618674)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨2,916800,(58,586215)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨2,915700,(61,542025)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨2,914654,(64,498518)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨2,913984,(66,467349)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨2,913335,(68,442649)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨2,912397,(71,403354)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨2,911793,(73,381643)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨3,905867,(64,498518)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨3,904560,(68,442649)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨3,903631,(71,403354)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨3,902452,(75,356045)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨3,901336,(79,315593)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨3,900020,(84,267994)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨3,899024,(88,235398)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨3,897387,(95,181401)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨4,891713,(93,195779)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨4,890602,(98,163380)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨4,888940,(106,116238)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨4,887775,(112,83749)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨5,881447,(121,44622)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,951845,(24,996715)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,950033,(26,992352)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,948358,(28,985039)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,946802,(30,974091)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,945348,(32,959871)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,943984,(34,941471)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,942701,(36,919734)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨3,906552,(62,525534)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,928210,(69,428420)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,939247,(42,837937)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,937705,(45,791962)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,941488,(38,894796)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,935806,(49,728342)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨3,898307,(91,210162)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨2,919187,(52,680487)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨2,917960,(55,632748)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨3,905203,(66,467349)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨4,886673,(118,55227)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨2,916427,(59,570785)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨3,903033,(73,381643)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨2,915346,(62,525534)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨4,889963,(101,145295)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨3,900800,(81,293569)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨2,913017,(69,428420)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,927579,(71,403354)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨2,922357,(45,791962)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,926966,(73,381643)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨5,880268,(128,16558)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,926370,(75,356045)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨3,896723,(98,163380)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,925789,(77,333996)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,925224,(79,315593)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨3,901887,(77,333996)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨3,906903,(61,542025)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,924674,(81,293569)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,923873,(84,267994)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,923356,(86,249853)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,922851,(88,235398)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,911207,(75,356045)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,910636,(77,333996)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,910080,(79,315593)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨3,904246,(69,428420)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨3,899516,(86,249853)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,897842,(93,195779)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨4,891262,(95,181401)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨4,888349,(109,98129)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨4,887216,(115,69450)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,909538,(81,293569)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨4,889547,(103,130776)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨2,908751,(84,267994)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨2,908242,(86,249853)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨5,880765,(125,27060)⟩ :: xs
def a105 (xs : List Step) : List Step := a38 (a39 xs)
def a106 (xs : List Step) : List Step := a21 (a22 xs)
def a107 (xs : List Step) : List Step := a23 (a24 xs)
def a108 (xs : List Step) : List Step := a25 (a26 xs)
def a109 (xs : List Step) : List Step := a35 (a36 xs)
def a110 (xs : List Step) : List Step := a41 (a42 xs)
def a111 (xs : List Step) : List Step := a45 (a46 xs)
def a112 (xs : List Step) : List Step := a48 (a49 xs)
def a113 (xs : List Step) : List Step := a50 (a51 xs)
def a114 (xs : List Step) : List Step := a19 (a20 xs)
def a115 (xs : List Step) : List Step := a32 (a33 xs)
def a116 (xs : List Step) : List Step := a43 (a44 xs)
def a117 (xs : List Step) : List Step := a60 (a40 xs)
def a118 (xs : List Step) : List Step := a17 (a18 xs)
def a119 (xs : List Step) : List Step := a15 (a16 xs)
def a120 (xs : List Step) : List Step := a29 (a30 xs)
def a121 (xs : List Step) : List Step := a13 (a14 xs)
def a122 (xs : List Step) : List Step := a27 (a28 xs)
def a123 (xs : List Step) : List Step := a11 (a12 xs)
def a124 (xs : List Step) : List Step := a9 (a10 xs)
def a125 (xs : List Step) : List Step := a66 (a47 xs)
def a126 (xs : List Step) : List Step := a59 (a7 xs)
def a127 (xs : List Step) : List Step := a64 (a8 xs)
def a128 (xs : List Step) : List Step := a67 (a31 xs)
def a129 (xs : List Step) : List Step := a70 (a52 xs)
def a130 (xs : List Step) : List Step := a71 (a34 xs)
def a131 (xs : List Step) : List Step := a58 (a6 xs)
def a132 (xs : List Step) : List Step := a56 (a57 xs)
def a133 (xs : List Step) : List Step := a4 (a5 xs)
def a134 (xs : List Step) : List Step := a37 (a76 xs)
def a135 (xs : List Step) : List Step := a61 (a77 xs)
def a136 (xs : List Step) : List Step := a2 (a3 xs)
def a137 (xs : List Step) : List Step := a54 (a55 xs)
def a138 (xs : List Step) : List Step := a79 (a81 xs)
def a139 (xs : List Step) : List Step := a91 (a92 xs)
def a140 (xs : List Step) : List Step := a106 (a107 xs)
def a141 (xs : List Step) : List Step := a118 (a114 xs)
def a142 (xs : List Step) : List Step := a105 (a117 xs)
def a143 (xs : List Step) : List Step := a109 (a37 xs)
def a144 (xs : List Step) : List Step := a122 (a120 xs)
def a145 (xs : List Step) : List Step := a116 (a111 xs)
def a146 (xs : List Step) : List Step := a108 (a61 xs)
def a147 (xs : List Step) : List Step := a112 (a113 xs)
def a148 (xs : List Step) : List Step := a62 (a123 xs)
def a149 (xs : List Step) : List Step := a63 (a121 xs)
def a150 (xs : List Step) : List Step := a65 (a119 xs)
def a151 (xs : List Step) : List Step := a115 (a34 xs)
def a152 (xs : List Step) : List Step := a127 (a124 xs)
def a153 (xs : List Step) : List Step := a69 (a110 xs)
def a154 (xs : List Step) : List Step := a128 (a68 xs)
def a155 (xs : List Step) : List Step := a131 (a126 xs)
def a156 (xs : List Step) : List Step := a130 (a73 xs)
def a157 (xs : List Step) : List Step := a129 (a80 xs)
def a158 (xs : List Step) : List Step := a136 (a133 xs)
def a159 (xs : List Step) : List Step := a137 (a132 xs)
def a160 (xs : List Step) : List Step := a43 (a85 xs)
def a161 (xs : List Step) : List Step := a44 (a75 xs)
def a162 (xs : List Step) : List Step := a135 (a138 xs)
def a163 (xs : List Step) : List Step := a125 (a82 xs)
def a164 (xs : List Step) : List Step := a57 (a5 xs)
def a165 (xs : List Step) : List Step := a139 (a93 xs)
def a166 (xs : List Step) : List Step := a45 (a95 xs)
def a167 (xs : List Step) : List Step := a46 (a66 xs)
def a168 (xs : List Step) : List Step := a96 (a47 xs)
def a169 (xs : List Step) : List Step := a48 (a97 xs)
def a170 (xs : List Step) : List Step := a49 (a74 xs)
def a171 (xs : List Step) : List Step := a50 (a98 xs)
def a172 (xs : List Step) : List Step := a141 (a140 xs)
def a173 (xs : List Step) : List Step := a143 (a142 xs)
def a174 (xs : List Step) : List Step := a146 (a144 xs)
def a175 (xs : List Step) : List Step := a148 (a149 xs)
def a176 (xs : List Step) : List Step := a147 (a52 xs)
def a177 (xs : List Step) : List Step := a110 (a145 xs)
def a178 (xs : List Step) : List Step := a31 (a151 xs)
def a179 (xs : List Step) : List Step := a153 (a72 xs)
def a180 (xs : List Step) : List Step := a155 (a152 xs)
def a181 (xs : List Step) : List Step := a154 (a115 xs)
def a182 (xs : List Step) : List Step := a112 (a74 xs)
def a183 (xs : List Step) : List Step := a8 (a124 xs)
def a184 (xs : List Step) : List Step := a116 (a75 xs)
def a185 (xs : List Step) : List Step := a156 (a109 xs)
def a186 (xs : List Step) : List Step := a111 (a125 xs)
def a187 (xs : List Step) : List Step := a158 (a6 xs)
def a188 (xs : List Step) : List Step := a121 (a119 xs)
def a189 (xs : List Step) : List Step := a113 (a129 xs)
def a190 (xs : List Step) : List Step := a159 (a58 xs)
def a191 (xs : List Step) : List Step := a160 (a161 xs)
def a192 (xs : List Step) : List Step := a108 (a135 xs)
def a193 (xs : List Step) : List Step := a55 (a132 xs)
def a194 (xs : List Step) : List Step := a166 (a167 xs)
def a195 (xs : List Step) : List Step := a168 (a82 xs)
def a196 (xs : List Step) : List Step := a169 (a170 xs)
def a197 (xs : List Step) : List Step := a171 (a51 xs)
def a198 (xs : List Step) : List Step := a172 (a174 xs)
def a199 (xs : List Step) : List Step := a175 (a150 xs)
def a200 (xs : List Step) : List Step := a173 (a177 xs)
def a201 (xs : List Step) : List Step := a47 (a176 xs)
def a202 (xs : List Step) : List Step := a179 (a184 xs)
def a203 (xs : List Step) : List Step := a145 (a125 xs)
def a204 (xs : List Step) : List Step := a185 (a134 xs)
def a205 (xs : List Step) : List Step := a186 (a182 xs)
def a206 (xs : List Step) : List Step := a126 (a152 xs)
def a207 (xs : List Step) : List Step := a147 (a129 xs)
def a208 (xs : List Step) : List Step := a181 (a156 xs)
def a209 (xs : List Step) : List Step := a128 (a151 xs)
def a210 (xs : List Step) : List Step := a113 (a157 xs)
def a211 (xs : List Step) : List Step := a108 (a162 xs)
def a212 (xs : List Step) : List Step := a1 (a187 xs)
def a213 (xs : List Step) : List Step := a183 (a123 xs)
def a214 (xs : List Step) : List Step := a111 (a163 xs)
def a215 (xs : List Step) : List Step := a144 (a178 xs)
def a216 (xs : List Step) : List Step := a53 (a190 xs)
def a217 (xs : List Step) : List Step := a148 (a188 xs)
def a218 (xs : List Step) : List Step := a193 (a180 xs)
def a219 (xs : List Step) : List Step := a191 (a194 xs)
def a220 (xs : List Step) : List Step := a195 (a196 xs)
def a221 (xs : List Step) : List Step := a199 (a198 xs)
def a222 (xs : List Step) : List Step := a178 (a200 xs)
def a223 (xs : List Step) : List Step := a125 (a176 xs)
def a224 (xs : List Step) : List Step := a202 (a205 xs)
def a225 (xs : List Step) : List Step := a204 (a142 xs)
def a226 (xs : List Step) : List Step := a203 (a207 xs)
def a227 (xs : List Step) : List Step := a208 (a173 xs)
def a228 (xs : List Step) : List Step := a175 (a119 xs)
def a229 (xs : List Step) : List Step := a154 (a151 xs)
def a230 (xs : List Step) : List Step := a172 (a192 xs)
def a231 (xs : List Step) : List Step := a213 (a188 xs)
def a232 (xs : List Step) : List Step := a214 (a182 xs)
def a233 (xs : List Step) : List Step := a108 (a215 xs)
def a234 (xs : List Step) : List Step := a216 (a126 xs)
def a235 (xs : List Step) : List Step := a183 (a217 xs)
def a236 (xs : List Step) : List Step := a187 (a206 xs)
def a237 (xs : List Step) : List Step := a164 (a180 xs)
def a238 (xs : List Step) : List Step := a181 (a130 xs)
def a239 (xs : List Step) : List Step := a219 (a220 xs)
def a240 (xs : List Step) : List Step := a222 (a201 xs)
def a241 (xs : List Step) : List Step := a180 (a221 xs)
def a242 (xs : List Step) : List Step := a200 (a223 xs)
def a243 (xs : List Step) : List Step := a224 (a189 xs)
def a244 (xs : List Step) : List Step := a228 (a198 xs)
def a245 (xs : List Step) : List Step := a173 (a153 xs)
def a246 (xs : List Step) : List Step := a181 (a225 xs)
def a247 (xs : List Step) : List Step := a232 (a210 xs)
def a248 (xs : List Step) : List Step := a231 (a172 xs)
def a249 (xs : List Step) : List Step := a179 (a226 xs)
def a250 (xs : List Step) : List Step := a150 (a230 xs)
def a251 (xs : List Step) : List Step := a209 (a242 xs)
def a252 (xs : List Step) : List Step := a244 (a240 xs)
def a253 (xs : List Step) : List Step := a221 (a227 xs)
def a254 (xs : List Step) : List Step := a248 (a233 xs)
def a255 (xs : List Step) : List Step := a235 (a198 xs)
def a256 (xs : List Step) : List Step := a221 (a240 xs)
def a257 (xs : List Step) : List Step := a241 (a251 xs)
def a258 (xs : List Step) : List Step := a255 (a240 xs)
def a259 (xs : List Step) : List Step := a237 (a221 xs)
def a260 (xs : List Step) : List Step := a221 (a238 xs)
end R43
open R43 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row43 : Row := ⟨43, 8, 115, 836537, [⟨(16,6667242064),999181,a0 (a212 (a7 (a254 (a143 (a105 (a40 (a177 (a201 []))))))))⟩,
  ⟨(17,6519968700),997752,a234 (a254 (a143 (a105 (a40 (a177 (a201 []))))))⟩,
  ⟨(18,6380727615),996355,a234 (a254 (a143 (a105 (a40 (a177 (a201 []))))))⟩,
  ⟨(19,6248961892),995033,a234 (a254 (a143 (a105 (a40 (a177 (a201 []))))))⟩,
  ⟨(20,6124379537),993775,a234 (a254 (a200 (a201 [])))⟩,
  ⟨(21,6004973080),992577,a234 (a254 (a200 (a201 [])))⟩,
  ⟨(22,5891734097),991433,a234 (a231 (a198 (a240 [])))⟩,
  ⟨(23,5783075000),990403,a212 (a7 (a258 []))⟩,
  ⟨(24,5678717858),989354,a212 (a7 (a258 []))⟩,
  ⟨(25,5578538980),988347,a212 (a7 (a258 []))⟩,
  ⟨(26,5482816482),987377,a212 (a126 (a258 []))⟩,
  ⟨(27,5389800345),986442,a212 (a126 (a258 []))⟩,
  ⟨(28,5299967647),985539,a212 (a126 (a258 []))⟩,
  ⟨(29,5214016105),984743,a190 (a126 (a183 (a252 [])))⟩,
  ⟨(30,5130360832),983900,a190 (a126 (a183 (a252 [])))⟩,
  ⟨(31,5050148435),983084,a190 (a206 (a252 []))⟩,
  ⟨(32,4971554157),982292,a190 (a206 (a252 []))⟩,
  ⟨(33,4895143053),981522,a190 (a206 (a252 []))⟩,
  ⟨(34,4821671455),980774,a159 (a180 (a252 []))⟩,
  ⟨(35,4749222777),980133,a236 (a252 [])⟩,
  ⟨(36,4679300124),979426,a236 (a252 [])⟩,
  ⟨(37,4611899843),978737,a236 (a256 [])⟩,
  ⟨(38,4545537608),978066,a236 (a256 [])⟩,
  ⟨(39,4480658880),977410,a236 (a256 [])⟩,
  ⟨(40,4417362560),976770,a236 (a256 [])⟩,
  ⟨(41,4356397104),976239,a218 (a256 [])⟩,
  ⟨(42,4296309725),975629,a218 (a256 [])⟩,
  ⟨(43,4237601401),975033,a218 (a256 [])⟩,
  ⟨(44,4180664007),974448,a218 (a221 (a222 (a223 [])))⟩,
  ⟨(45,4124319776),973876,a218 (a221 (a222 (a223 [])))⟩,
  ⟨(46,4069059088),973315,a218 (a221 (a222 (a223 [])))⟩,
  ⟨(48,3962853347),972330,a3 (a133 (a241 (a222 (a223 []))))⟩,
  ⟨(50,3860433733),971285,a3 (a133 (a241 (a222 (a223 []))))⟩,
  ⟨(52,3762204825),970276,a3 (a133 (a257 []))⟩,
  ⟨(53,3713984298),969784,a3 (a133 (a257 []))⟩,
  ⟨(55,3620896318),968939,a132 (a257 [])⟩,
  ⟨(56,3575503678),968473,a132 (a257 [])⟩,
  ⟨(58,3487509593),967563,a132 (a5 (a257 []))⟩,
  ⟨(59,3444482735),967232,a133 (a257 [])⟩,
  ⟨(61,3361348377),966366,a4 (a259 (a251 []))⟩,
  ⟨(62,3320425707),965943,a4 (a259 (a251 []))⟩,
  ⟨(64,3240232155),965230,a259 (a251 [])⟩,
  ⟨(66,3163058527),964426,a259 (a251 [])⟩,
  ⟨(68,3088374638),963642,a259 (a229 (a242 []))⟩,
  ⟨(69,3051515591),963258,a259 (a229 (a242 []))⟩,
  ⟨(71,2979267002),962627,a5 (a241 (a229 (a242 [])))⟩,
  ⟨(73,2910117314),961894,a5 (a241 (a229 (a245 (a203 (a176 [])))))⟩,
  ⟨(75,2842213858),961301,a241 (a229 (a245 (a203 (a176 []))))⟩,
  ⟨(77,2776593329),960604,a241 (a229 (a245 (a203 (a176 []))))⟩,
  ⟨(79,2713017150),959923,a241 (a229 (a245 (a226 [])))⟩,
  ⟨(81,2650901898),959382,a6 (a206 (a221 (a229 (a245 (a226 [])))))⟩,
  ⟨(84,2561097128),958412,a6 (a206 (a260 (a245 (a226 []))))⟩,
  ⟨(86,2502328817),957781,a6 (a206 (a260 (a245 (a226 []))))⟩,
  ⟨(88,2445711416),957293,a206 (a260 (a245 (a226 [])))⟩,
  ⟨(91,2363413427),956519,a7 (a152 (a260 (a173 (a249 []))))⟩,
  ⟨(93,2310326842),955934,a7 (a152 (a260 (a173 (a249 []))))⟩,
  ⟨(95,2258295590),955487,a152 (a260 (a173 (a249 [])))⟩,
  ⟨(98,2183700389),954648,a152 (a253 (a249 []))⟩,
  ⟨(101,2111677276),953959,a183 (a253 (a249 []))⟩,
  ⟨(103,2064753386),953427,a183 (a253 (a249 []))⟩,
  ⟨(106,1997130485),952774,a124 (a253 (a179 (a203 (a182 (a189 [])))))⟩,
  ⟨(109,1931069749),952013,a124 (a253 (a179 (a203 (a182 (a189 [])))))⟩,
  ⟨(112,1868108812),951400,a10 (a253 (a243 []))⟩,
  ⟨(115,1807228309),950803,a253 (a243 [])⟩,
  ⟨(118,1749005016),950222,a123 (a149 (a150 (a198 (a227 (a243 [])))))⟩,
  ⟨(121,1692826161),949535,a123 (a149 (a150 (a198 (a246 (a243 [])))))⟩,
  ⟨(125,1620286553),948765,a12 (a149 (a150 (a198 (a227 (a243 [])))))⟩,
  ⟨(128,1568235698),948235,a149 (a250 (a78 (a28 (a120 (a227 (a243 []))))))⟩,
  ⟨(131,1517992638),947718,a121 (a250 (a28 (a120 (a227 (a243 [])))))⟩,
  ⟨(135,1454000767),946889,a121 (a250 (a28 (a120 (a246 (a243 [])))))⟩,
  ⟨(139,1393686659),946321,a14 (a250 (a79 (a120 (a246 (a243 [])))))⟩,
  ⟨(142,1349675196),945731,a14 (a250 (a79 (a120 (a246 (a243 [])))))⟩,
  ⟨(146,1292477682),944959,a14 (a250 (a79 (a120 (a246 (a224 (a210 []))))))⟩,
  ⟨(150,1237314290),944446,a119 (a230 (a79 (a30 (a246 (a243 [])))))⟩,
  ⟨(154,1185499811),943713,a119 (a230 (a79 (a30 (a246 (a224 (a210 []))))))⟩,
  ⟨(158,1136844911),943231,a16 (a172 (a211 (a246 (a224 (a210 [])))))⟩,
  ⟨(163,1078026250),942476,a172 (a211 (a31 (a68 (a115 (a225 (a202 (a247 [])))))))⟩,
  ⟨(167,1032934911),941798,a172 (a211 (a31 (a68 (a115 (a225 (a202 (a247 [])))))))⟩,
  ⟨(172,979780089),941198,a18 (a114 (a140 (a211 (a83 (a68 (a115 (a225 (a202 (a247 [])))))))))⟩,
  ⟨(176,939968566),940665,a114 (a140 (a211 (a83 (a84 (a115 (a225 (a179 (a191 (a247 [])))))))))⟩,
  ⟨(181,891278922),939878,a114 (a140 (a211 (a83 (a84 (a115 (a225 (a179 (a191 (a247 [])))))))))⟩,
  ⟨(186,845450562),939332,a20 (a140 (a211 (a83 (a84 (a33 (a204 (a105 (a86 (a117 (a179 (a191 (a247 []))))))))))))⟩,
  ⟨(191,801764195),938693,a140 (a211 (a83 (a84 (a87 (a204 (a105 (a86 (a117 (a179 (a191 (a247 [])))))))))))⟩,
  ⟨(277,327599250),928925,a88 (a89 (a90 (a134 (a105 (a165 (a41 (a94 (a42 (a72 (a239 (a197 (a157 []))))))))))))⟩,
  ⟨(285,304958275),928062,a89 (a90 (a134 (a105 (a165 (a41 (a94 (a42 (a72 (a239 (a197 (a99 (a157 []))))))))))))⟩,
  ⟨(300,268300776),926484,a134 (a105 (a165 (a41 (a94 (a42 (a72 (a239 (a197 (a99 (a157 []))))))))))⟩,
  ⟨(309,248213725),925703,a76 (a105 (a165 (a100 (a94 (a42 (a72 (a239 (a101 (a197 (a99 (a157 [])))))))))))⟩,
  ⟨(325,217188738),924674,a39 (a165 (a100 (a102 (a72 (a239 (a101 (a197 (a99 (a157 [])))))))))⟩,
  ⟨(343,185791370),923251,a165 (a100 (a102 (a103 (a239 (a101 (a197 (a99 (a129 (a104 (a80 []))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step40 : link row40 state40 state41 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step41 : link row41 state41 state42 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step42 : link row42 state42 state43 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step43 : link row43 state43 terminal := by decide +kernel



end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step40
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step41
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step42
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step43
