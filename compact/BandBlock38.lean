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
namespace R38
def a0 (xs : List Step) : List Step := ⟨1,977273,(16,57716803905664)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,975673,(17,56690308435805)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974167,(18,55716891094461)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972745,(19,54802357367349)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971397,(20,53928948656965)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970117,(21,53097543571584)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968898,(22,52311089784022)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967735,(23,51553024361345)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,966622,(24,50827628424782)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,965556,(25,50137031982778)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,964533,(26,49467640879552)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,963550,(27,48823585296170)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,962604,(28,48208770238546)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,961691,(29,47608718452786)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,960810,(30,47029335117424)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,959959,(31,46468620059842)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,959136,(32,45930205795239)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,958338,(33,45403493672183)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,957566,(34,44892116205874)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,956816,(35,44394739947900)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,956087,(36,43916735672073)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,955380,(37,43446028382355)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,954691,(38,42987988852558)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,953369,(40,42110608306515)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,952112,(42,41269869082244)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,950916,(44,40471637673046)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,949774,(46,39703571387273)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,948682,(48,38966174414995)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,947636,(50,38262564896960)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,946632,(52,37580506033813)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,946145,(53,37249144103232)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,945198,(55,36607899025757)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,943843,(58,35679818930448)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,942557,(61,34800049541813)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,941335,(64,33955309972304)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,940552,(66,33416748192203)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,939794,(68,32889369344940)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,938698,(71,32128097487267)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,937993,(73,31634054850325)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,937308,(75,31152679973304)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,936642,(77,30686639141452)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,935361,(81,29779227496541)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,934442,(84,29128390719905)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,933268,(88,28291456527072)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,932423,(91,27683404050835)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,931339,(95,26926162216610)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,930557,(98,26377898421548)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,929799,(101,25855954902641)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,928585,(106,25031444770642)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,927885,(109,24558398355418)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,927205,(112,24108532413434)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,926542,(115,23670026838585)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,925270,(121,22842132668586)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,924457,(125,22318834249569)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,923286,(131,21578129508710)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,922536,(135,21107387203710)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,921808,(139,20660247328736)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,920585,(146,19912397437269)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,919913,(150,19510191560677)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,918622,(158,18743827306326)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,917848,(163,18293885023230)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,916516,(172,17529206395529)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,915254,(181,16820681617002)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,913924,(191,16091561374323)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,912665,(201,15411931406307)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,911940,(207,15031020519493)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,910664,(218,14365986664034)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,909996,(224,14026936884526)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,908714,(236,13382534277415)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,907996,(243,13031059087727)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,906718,(256,12412854624018)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,906057,(263,12101974354871)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,904788,(277,11511032224660)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,904092,(285,11195612116602)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,902840,(300,10637070333673)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,902119,(309,10324565908440)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,900889,(325,9796921901003)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,899577,(343,9256089432859)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,898879,(353,8973854919516)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,897606,(372,8472151048769)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,896336,(392,7984757153207)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,895015,(414,7496336246923)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,893763,(436,7051587614170)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,892470,(460,6604117636879)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,891194,(485,6180943548797)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨2,887313,(285,11195612116602)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,886084,(300,10637070333673)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨2,884169,(325,9796921901003)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨2,882882,(343,9256089432859)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨2,880947,(372,8472151048769)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨2,879701,(392,7984757153207)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,878404,(414,7496336246923)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,875906,(460,6604117636879)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,873374,(512,5764840035350)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨3,868830,(414,7496336246923)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨3,866979,(448,6822946234047)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,864456,(499,5959240561598)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,861975,(555,5176114862600)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨3,859511,(617,4458377911711)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨3,857052,(686,3797124458964)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,857784,(997,1919559289592)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,935993,(79,30227932887449)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,954021,(39,42541283634270)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,944738,(56,36293205200336)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,877175,(436,7051587614170)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,952733,(41,41685238262832)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,925898,(118,23250470838026)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,874654,(485,6180943548797)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,943407,(59,35384766670826)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,917247,(167,17947267139117)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,890509,(499,5959240561598)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,919259,(154,19120363308807)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,933848,(86,28703687400428)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,929306,(103,25519575471148)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,914580,(186,16448208923101)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,951507,(43,40863834040547)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨2,872118,(540,5371883875380)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,942143,(62,34514024857268)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,921276,(142,20332017436544)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,915947,(176,17209049931984)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,950339,(45,40083604184921)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,923864,(128,21943498841328)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,913286,(196,15745044049580)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,911351,(212,14722427012969)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,909346,(230,13698569615704)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,931875,(93,27299267335522)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,907398,(249,12739601519588)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,948154,(49,38613261829526)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,885376,(309,10324565908440)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,939423,(69,32630680352857)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,905414,(270,11800202456178)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨3,865707,(473,6380109981435)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,900224,(334,9523694703184)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨2,882196,(353,8973854919516)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,903416,(293,10891037240532)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,895666,(403,7737065925434)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,901496,(317,10055635702917)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨3,863226,(526,5563605380098)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,898267,(362,8729528399116)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,896963,(382,8223491614788)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨3,860749,(585,4814205168747)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,893107,(448,6822946234047)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,894380,(425,7268356148935)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,891798,(473,6380109981435)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨3,858266,(651,4118428546688)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,889890,(512,5764840035350)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨3,867615,(436,7051587614170)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨2,883516,(334,9523694703184)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨2,886649,(293,10891037240532)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,879043,(403,7737065925434)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨2,884765,(317,10055635702917)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨2,881596,(362,8729528399116)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨2,880316,(382,8223491614788)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨2,876532,(448,6822946234047)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨2,877781,(425,7268356148935)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,889241,(526,5563605380098)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨2,875246,(473,6380109981435)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,888610,(540,5371883875380)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,887953,(555,5176114862600)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨2,873982,(499,5959240561598)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨2,872738,(526,5563605380098)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,887313,(570,4990822724146)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,886690,(585,4814205168747)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,886044,(601,4632697742174)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,885415,(617,4458377911711)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨2,871473,(555,5176114862600)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,884765,(634,4284454151425)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,884132,(651,4118428546688)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,883516,(668,3958553929222)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨3,866360,(460,6604117636879)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,882882,(686,3797124458964)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨3,868215,(425,7268356148935)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨1,882230,(705,3638694025160)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨2,870845,(570,4990822724146)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,881596,(724,3485677987895)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,870234,(585,4814205168747)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨2,869599,(601,4632697742174)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨3,865121,(485,6180943548797)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨1,880947,(744,3331138842274)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,880316,(764,3185426561894)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨2,868982,(617,4458377911711)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,868344,(634,4284454151425)⟩ :: xs
def a182 (xs : List Step) : List Step := a99 (a100 xs)
def a183 (xs : List Step) : List Step := a77 (a78 xs)
def a184 (xs : List Step) : List Step := a84 (a110 xs)
def a185 (xs : List Step) : List Step := a74 (a75 xs)
def a186 (xs : List Step) : List Step := a72 (a73 xs)
def a187 (xs : List Step) : List Step := a70 (a71 xs)
def a188 (xs : List Step) : List Step := a107 (a93 xs)
def a189 (xs : List Step) : List Step := a68 (a69 xs)
def a190 (xs : List Step) : List Step := a89 (a90 xs)
def a191 (xs : List Step) : List Step := a91 (a104 xs)
def a192 (xs : List Step) : List Step := a66 (a67 xs)
def a193 (xs : List Step) : List Step := a116 (a94 xs)
def a194 (xs : List Step) : List Step := a64 (a65 xs)
def a195 (xs : List Step) : List Step := a85 (a86 xs)
def a196 (xs : List Step) : List Step := a87 (a88 xs)
def a197 (xs : List Step) : List Step := a59 (a60 xs)
def a198 (xs : List Step) : List Step := a57 (a58 xs)
def a199 (xs : List Step) : List Step := a55 (a56 xs)
def a200 (xs : List Step) : List Step := a109 (a61 xs)
def a201 (xs : List Step) : List Step := a52 (a53 xs)
def a202 (xs : List Step) : List Step := a81 (a82 xs)
def a203 (xs : List Step) : List Step := a50 (a51 xs)
def a204 (xs : List Step) : List Step := a114 (a63 xs)
def a205 (xs : List Step) : List Step := a48 (a49 xs)
def a206 (xs : List Step) : List Step := a97 (a98 xs)
def a207 (xs : List Step) : List Step := a131 (a96 xs)
def a208 (xs : List Step) : List Step := a46 (a47 xs)
def a209 (xs : List Step) : List Step := a79 (a80 xs)
def a210 (xs : List Step) : List Step := a43 (a44 xs)
def a211 (xs : List Step) : List Step := a41 (a42 xs)
def a212 (xs : List Step) : List Step := a119 (a62 xs)
def a213 (xs : List Step) : List Step := a39 (a40 xs)
def a214 (xs : List Step) : List Step := a76 (a132 xs)
def a215 (xs : List Step) : List Step := a37 (a38 xs)
def a216 (xs : List Step) : List Step := a35 (a36 xs)
def a217 (xs : List Step) : List Step := a141 (a83 xs)
def a218 (xs : List Step) : List Step := a30 (a31 xs)
def a219 (xs : List Step) : List Step := a121 (a54 xs)
def a220 (xs : List Step) : List Step := a28 (a29 xs)
def a221 (xs : List Step) : List Step := a103 (a32 xs)
def a222 (xs : List Step) : List Step := a108 (a33 xs)
def a223 (xs : List Step) : List Step := a26 (a27 xs)
def a224 (xs : List Step) : List Step := a146 (a95 xs)
def a225 (xs : List Step) : List Step := a21 (a22 xs)
def a226 (xs : List Step) : List Step := a102 (a23 xs)
def a227 (xs : List Step) : List Step := a19 (a20 xs)
def a228 (xs : List Step) : List Step := a105 (a24 xs)
def a229 (xs : List Step) : List Step := a17 (a18 xs)
def a230 (xs : List Step) : List Step := a117 (a34 xs)
def a231 (xs : List Step) : List Step := a15 (a16 xs)
def a232 (xs : List Step) : List Step := a125 (a45 xs)
def a233 (xs : List Step) : List Step := a13 (a14 xs)
def a234 (xs : List Step) : List Step := a11 (a12 xs)
def a235 (xs : List Step) : List Step := a115 (a25 xs)
def a236 (xs : List Step) : List Step := a9 (a10 xs)
def a237 (xs : List Step) : List Step := a153 (a92 xs)
def a238 (xs : List Step) : List Step := a133 (a151 xs)
def a239 (xs : List Step) : List Step := a145 (a155 xs)
def a240 (xs : List Step) : List Step := a7 (a8 xs)
def a241 (xs : List Step) : List Step := a128 (a150 xs)
def a242 (xs : List Step) : List Step := a5 (a6 xs)
def a243 (xs : List Step) : List Step := a157 (a158 xs)
def a244 (xs : List Step) : List Step := a3 (a4 xs)
def a245 (xs : List Step) : List Step := a161 (a162 xs)
def a246 (xs : List Step) : List Step := a1 (a2 xs)
def a247 (xs : List Step) : List Step := a163 (a164 xs)
def a248 (xs : List Step) : List Step := a166 (a167 xs)
def a249 (xs : List Step) : List Step := a191 (a92 xs)
def a250 (xs : List Step) : List Step := a188 (a193 xs)
def a251 (xs : List Step) : List Step := a197 (a200 xs)
def a252 (xs : List Step) : List Step := a202 (a83 xs)
def a253 (xs : List Step) : List Step := a184 (a195 xs)
def a254 (xs : List Step) : List Step := a205 (a203 xs)
def a255 (xs : List Step) : List Step := a206 (a182 xs)
def a256 (xs : List Step) : List Step := a198 (a111 xs)
def a257 (xs : List Step) : List Step := a106 (a201 xs)
def a258 (xs : List Step) : List Step := a183 (a209 xs)
def a259 (xs : List Step) : List Step := a212 (a204 xs)
def a260 (xs : List Step) : List Step := a124 (a189 xs)
def a261 (xs : List Step) : List Step := a101 (a211 xs)
def a262 (xs : List Step) : List Step := a123 (a192 xs)
def a263 (xs : List Step) : List Step := a126 (a187 xs)
def a264 (xs : List Step) : List Step := a122 (a194 xs)
def a265 (xs : List Step) : List Step := a215 (a213 xs)
def a266 (xs : List Step) : List Step := a186 (a185 xs)
def a267 (xs : List Step) : List Step := a207 (a137 xs)
def a268 (xs : List Step) : List Step := a196 (a190 xs)
def a269 (xs : List Step) : List Step := a199 (a118 xs)
def a270 (xs : List Step) : List Step := a208 (a113 xs)
def a271 (xs : List Step) : List Step := a97 (a140 xs)
def a272 (xs : List Step) : List Step := a95 (a96 xs)
def a273 (xs : List Step) : List Step := a112 (a210 xs)
def a274 (xs : List Step) : List Step := a80 (a135 xs)
def a275 (xs : List Step) : List Step := a136 (a214 xs)
def a276 (xs : List Step) : List Step := a79 (a139 xs)
def a277 (xs : List Step) : List Step := a220 (a218 xs)
def a278 (xs : List Step) : List Step := a82 (a217 xs)
def a279 (xs : List Step) : List Step := a81 (a142 xs)
def a280 (xs : List Step) : List Step := a98 (a144 xs)
def a281 (xs : List Step) : List Step := a221 (a222 xs)
def a282 (xs : List Step) : List Step := a227 (a225 xs)
def a283 (xs : List Step) : List Step := a226 (a228 xs)
def a284 (xs : List Step) : List Step := a230 (a216 xs)
def a285 (xs : List Step) : List Step := a231 (a229 xs)
def a286 (xs : List Step) : List Step := a147 (a88 xs)
def a287 (xs : List Step) : List Step := a234 (a233 xs)
def a288 (xs : List Step) : List Step := a25 (a223 xs)
def a289 (xs : List Step) : List Step := a90 (a149 xs)
def a290 (xs : List Step) : List Step := a62 (a63 xs)
def a291 (xs : List Step) : List Step := a104 (a237 xs)
def a292 (xs : List Step) : List Step := a240 (a236 xs)
def a293 (xs : List Step) : List Step := a89 (a152 xs)
def a294 (xs : List Step) : List Step := a148 (a86 xs)
def a295 (xs : List Step) : List Step := a91 (a154 xs)
def a296 (xs : List Step) : List Step := a145 (a85 xs)
def a297 (xs : List Step) : List Step := a241 (a87 xs)
def a298 (xs : List Step) : List Step := a239 (a243 xs)
def a299 (xs : List Step) : List Step := a107 (a159 xs)
def a300 (xs : List Step) : List Step := a93 (a160 xs)
def a301 (xs : List Step) : List Step := a244 (a242 xs)
def a302 (xs : List Step) : List Step := a235 (a120 xs)
def a303 (xs : List Step) : List Step := a33 (a34 xs)
def a304 (xs : List Step) : List Step := a245 (a247 xs)
def a305 (xs : List Step) : List Step := a116 (a165 xs)
def a306 (xs : List Step) : List Step := a0 (a246 xs)
def a307 (xs : List Step) : List Step := a248 (a168 xs)
def a308 (xs : List Step) : List Step := a249 (a250 xs)
def a309 (xs : List Step) : List Step := a256 (a251 xs)
def a310 (xs : List Step) : List Step := a254 (a257 xs)
def a311 (xs : List Step) : List Step := a252 (a253 xs)
def a312 (xs : List Step) : List Step := a264 (a262 xs)
def a313 (xs : List Step) : List Step := a260 (a263 xs)
def a314 (xs : List Step) : List Step := a265 (a261 xs)
def a315 (xs : List Step) : List Step := a266 (a76 xs)
def a316 (xs : List Step) : List Step := a272 (a255 xs)
def a317 (xs : List Step) : List Step := a267 (a271 xs)
def a318 (xs : List Step) : List Step := a134 (a185 xs)
def a319 (xs : List Step) : List Step := a276 (a274 xs)
def a320 (xs : List Step) : List Step := a219 (a269 xs)
def a321 (xs : List Step) : List Step := a130 (a186 xs)
def a322 (xs : List Step) : List Step := a183 (a138 xs)
def a323 (xs : List Step) : List Step := a279 (a278 xs)
def a324 (xs : List Step) : List Step := a133 (a190 xs)
def a325 (xs : List Step) : List Step := a280 (a182 xs)
def a326 (xs : List Step) : List Step := a143 (a184 xs)
def a327 (xs : List Step) : List Step := a189 (a187 xs)
def a328 (xs : List Step) : List Step := a277 (a281 xs)
def a329 (xs : List Step) : List Step := a194 (a192 xs)
def a330 (xs : List Step) : List Step := a128 (a196 xs)
def a331 (xs : List Step) : List Step := a285 (a282 xs)
def a332 (xs : List Step) : List Step := a232 (a270 xs)
def a333 (xs : List Step) : List Step := a54 (a199 xs)
def a334 (xs : List Step) : List Step := a273 (a45 xs)
def a335 (xs : List Step) : List Step := a292 (a287 xs)
def a336 (xs : List Step) : List Step := a293 (a289 xs)
def a337 (xs : List Step) : List Step := a34 (a216 xs)
def a338 (xs : List Step) : List Step := a295 (a291 xs)
def a339 (xs : List Step) : List Step := a296 (a294 xs)
def a340 (xs : List Step) : List Step := a297 (a286 xs)
def a341 (xs : List Step) : List Step := a283 (a288 xs)
def a342 (xs : List Step) : List Step := a188 (a94 xs)
def a343 (xs : List Step) : List Step := a95 (a207 xs)
def a344 (xs : List Step) : List Step := a156 (a299 xs)
def a345 (xs : List Step) : List Step := a84 (a195 xs)
def a346 (xs : List Step) : List Step := a62 (a204 xs)
def a347 (xs : List Step) : List Step := a235 (a223 xs)
def a348 (xs : List Step) : List Step := a198 (a197 xs)
def a349 (xs : List Step) : List Step := a61 (a290 xs)
def a350 (xs : List Step) : List Step := a214 (a258 xs)
def a351 (xs : List Step) : List Step := a298 (a304 xs)
def a352 (xs : List Step) : List Step := a300 (a305 xs)
def a353 (xs : List Step) : List Step := a306 (a301 xs)
def a354 (xs : List Step) : List Step := a284 (a129 xs)
def a355 (xs : List Step) : List Step := a221 (a303 xs)
def a356 (xs : List Step) : List Step := a193 (a224 xs)
def a357 (xs : List Step) : List Step := a309 (a259 xs)
def a358 (xs : List Step) : List Step := a315 (a258 xs)
def a359 (xs : List Step) : List Step := a312 (a313 xs)
def a360 (xs : List Step) : List Step := a321 (a318 xs)
def a361 (xs : List Step) : List Step := a322 (a319 xs)
def a362 (xs : List Step) : List Step := a310 (a320 xs)
def a363 (xs : List Step) : List Step := a317 (a325 xs)
def a364 (xs : List Step) : List Step := a324 (a308 xs)
def a365 (xs : List Step) : List Step := a323 (a326 xs)
def a366 (xs : List Step) : List Step := a311 (a268 xs)
def a367 (xs : List Step) : List Step := a329 (a327 xs)
def a368 (xs : List Step) : List Step := a314 (a334 xs)
def a369 (xs : List Step) : List Step := a273 (a332 xs)
def a370 (xs : List Step) : List Step := a328 (a284 xs)
def a371 (xs : List Step) : List Step := a335 (a331 xs)
def a372 (xs : List Step) : List Step := a238 (a336 xs)
def a373 (xs : List Step) : List Step := a210 (a45 xs)
def a374 (xs : List Step) : List Step := a249 (a342 xs)
def a375 (xs : List Step) : List Step := a343 (a255 xs)
def a376 (xs : List Step) : List Step := a252 (a345 xs)
def a377 (xs : List Step) : List Step := a339 (a340 xs)
def a378 (xs : List Step) : List Step := a283 (a347 xs)
def a379 (xs : List Step) : List Step := a302 (a223 xs)
def a380 (xs : List Step) : List Step := a98 (a182 xs)
def a381 (xs : List Step) : List Step := a253 (a330 xs)
def a382 (xs : List Step) : List Step := a333 (a348 xs)
def a383 (xs : List Step) : List Step := a338 (a344 xs)
def a384 (xs : List Step) : List Step := a93 (a94 xs)
def a385 (xs : List Step) : List Step := a87 (a286 xs)
def a386 (xs : List Step) : List Step := a250 (a224 xs)
def a387 (xs : List Step) : List Step := a54 (a269 xs)
def a388 (xs : List Step) : List Step := a95 (a267 xs)
def a389 (xs : List Step) : List Step := a145 (a195 xs)
def a390 (xs : List Step) : List Step := a208 (a254 xs)
def a391 (xs : List Step) : List Step := a24 (a288 xs)
def a392 (xs : List Step) : List Step := a277 (a355 xs)
def a393 (xs : List Step) : List Step := a351 (a307 xs)
def a394 (xs : List Step) : List Step := a360 (a275 xs)
def a395 (xs : List Step) : List Step := a357 (a359 xs)
def a396 (xs : List Step) : List Step := a358 (a366 xs)
def a397 (xs : List Step) : List Step := a308 (a316 xs)
def a398 (xs : List Step) : List Step := a361 (a365 xs)
def a399 (xs : List Step) : List Step := a369 (a362 xs)
def a400 (xs : List Step) : List Step := a368 (a270 xs)
def a401 (xs : List Step) : List Step := a330 (a364 xs)
def a402 (xs : List Step) : List Step := a224 (a363 xs)
def a403 (xs : List Step) : List Step := a310 (a333 xs)
def a404 (xs : List Step) : List Step := a328 (a337 xs)
def a405 (xs : List Step) : List Step := a314 (a373 xs)
def a406 (xs : List Step) : List Step := a376 (a268 xs)
def a407 (xs : List Step) : List Step := a371 (a341 xs)
def a408 (xs : List Step) : List Step := a379 (a370 xs)
def a409 (xs : List Step) : List Step := a311 (a128 xs)
def a410 (xs : List Step) : List Step := a95 (a317 xs)
def a411 (xs : List Step) : List Step := a382 (a349 xs)
def a412 (xs : List Step) : List Step := a309 (a346 xs)
def a413 (xs : List Step) : List Step := a331 (a378 xs)
def a414 (xs : List Step) : List Step := a290 (a367 xs)
def a415 (xs : List Step) : List Step := a388 (a255 xs)
def a416 (xs : List Step) : List Step := a390 (a201 xs)
def a417 (xs : List Step) : List Step := a377 (a372 xs)
def a418 (xs : List Step) : List Step := a392 (a216 xs)
def a419 (xs : List Step) : List Step := a258 (a135 xs)
def a420 (xs : List Step) : List Step := a323 (a143 xs)
def a421 (xs : List Step) : List Step := a396 (a397 xs)
def a422 (xs : List Step) : List Step := a399 (a395 xs)
def a423 (xs : List Step) : List Step := a394 (a398 xs)
def a424 (xs : List Step) : List Step := a311 (a401 xs)
def a425 (xs : List Step) : List Step := a374 (a316 xs)
def a426 (xs : List Step) : List Step := a358 (a406 xs)
def a427 (xs : List Step) : List Step := a409 (a268 xs)
def a428 (xs : List Step) : List Step := a410 (a380 xs)
def a429 (xs : List Step) : List Step := a381 (a364 xs)
def a430 (xs : List Step) : List Step := a411 (a367 xs)
def a431 (xs : List Step) : List Step := a400 (a403 xs)
def a432 (xs : List Step) : List Step := a308 (a402 xs)
def a433 (xs : List Step) : List Step := a405 (a208 xs)
def a434 (xs : List Step) : List Step := a407 (a404 xs)
def a435 (xs : List Step) : List Step := a362 (a357 xs)
def a436 (xs : List Step) : List Step := a386 (a363 xs)
def a437 (xs : List Step) : List Step := a259 (a359 xs)
def a438 (xs : List Step) : List Step := a310 (a387 xs)
def a439 (xs : List Step) : List Step := a283 (a408 xs)
def a440 (xs : List Step) : List Step := a354 (a314 xs)
def a441 (xs : List Step) : List Step := a128 (a385 xs)
def a442 (xs : List Step) : List Step := a353 (a371 xs)
def a443 (xs : List Step) : List Step := a309 (a414 xs)
def a444 (xs : List Step) : List Step := a361 (a420 xs)
def a445 (xs : List Step) : List Step := a395 (a394 xs)
def a446 (xs : List Step) : List Step := a367 (a421 xs)
def a447 (xs : List Step) : List Step := a314 (a422 xs)
def a448 (xs : List Step) : List Step := a430 (a426 xs)
def a449 (xs : List Step) : List Step := a396 (a425 xs)
def a450 (xs : List Step) : List Step := a424 (a375 xs)
def a451 (xs : List Step) : List Step := a384 (a316 xs)
def a452 (xs : List Step) : List Step := a431 (a412 xs)
def a453 (xs : List Step) : List Step := a400 (a435 xs)
def a454 (xs : List Step) : List Step := a358 (a427 xs)
def a455 (xs : List Step) : List Step := a429 (a428 xs)
def a456 (xs : List Step) : List Step := a423 (a389 xs)
def a457 (xs : List Step) : List Step := a149 (a432 xs)
def a458 (xs : List Step) : List Step := a275 (a398 xs)
def a459 (xs : List Step) : List Step := a405 (a416 xs)
def a460 (xs : List Step) : List Step := a434 (a433 xs)
def a461 (xs : List Step) : List Step := a95 (a363 xs)
def a462 (xs : List Step) : List Step := a445 (a361 xs)
def a463 (xs : List Step) : List Step := a424 (a415 xs)
def a464 (xs : List Step) : List Step := a404 (a452 xs)
def a465 (xs : List Step) : List Step := a400 (a438 xs)
def a466 (xs : List Step) : List Step := a454 (a397 xs)
def a467 (xs : List Step) : List Step := a440 (a422 xs)
def a468 (xs : List Step) : List Step := a313 (a423 xs)
def a469 (xs : List Step) : List Step := a459 (a448 xs)
def a470 (xs : List Step) : List Step := a443 (a449 xs)
def a471 (xs : List Step) : List Step := a437 (a456 xs)
def a472 (xs : List Step) : List Step := a356 (a363 xs)
def a473 (xs : List Step) : List Step := a320 (a462 xs)
end R38
open R38 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row38 : Row := ⟨38, 16, 257, 851159, [⟨(16,376101513015135092),998687,a442 (a23 (a391 (a277 (a32 (a303 (a216 (a265 (a211 (a373 (a416 (a448 (a91 (a92 (a451 []))))))))))))))⟩,
  ⟨(17,366313005650651574),996986,a442 (a23 (a391 (a277 (a32 (a303 (a216 (a469 (a91 (a92 (a451 []))))))))))⟩,
  ⟨(18,357060998829580388),995378,a442 (a226 (a391 (a277 (a32 (a303 (a216 (a469 (a91 (a92 (a451 []))))))))))⟩,
  ⟨(19,348264957914357195),993854,a442 (a226 (a391 (a277 (a32 (a303 (a216 (a469 (a91 (a92 (a451 []))))))))))⟩,
  ⟨(20,339918465436060196),992403,a442 (a226 (a391 (a418 (a469 (a91 (a92 (a451 [])))))))⟩,
  ⟨(21,331957956805620892),991019,a442 (a226 (a391 (a418 (a469 (a249 (a451 []))))))⟩,
  ⟨(22,324348441128786942),989696,a353 (a407 (a418 (a469 (a249 (a451 [])))))⟩,
  ⟨(23,317056247371660682),988428,a353 (a407 (a418 (a433 (a310 (a448 (a249 (a451 [])))))))⟩,
  ⟨(24,310101726270693475),987368,a246 (a301 (a407 (a418 (a433 (a310 (a448 (a249 (a451 []))))))))⟩,
  ⟨(25,303523353417863912),986203,a246 (a301 (a407 (a418 (a433 (a310 (a448 (a425 [])))))))⟩,
  ⟨(26,297303109304690433),985232,a2 (a301 (a460 (a310 (a448 (a425 [])))))⟩,
  ⟨(27,291359247150642727),984295,a301 (a460 (a403 (a198 (a251 (a414 (a426 (a425 [])))))))⟩,
  ⟨(28,285692683398858840),983261,a301 (a460 (a403 (a198 (a251 (a414 (a426 (a425 [])))))))⟩,
  ⟨(29,280298641982417266),982395,a4 (a242 (a460 (a403 (a198 (a251 (a414 (a449 [])))))))⟩,
  ⟨(30,275121065934915142),981557,a242 (a460 (a403 (a470 [])))⟩,
  ⟨(31,270177684628400671),980626,a242 (a460 (a403 (a470 [])))⟩,
  ⟨(32,265443197318252636),979845,a6 (a434 (a368 (a208 (a403 (a470 [])))))⟩,
  ⟨(33,260876439180107515),978972,a6 (a434 (a368 (a208 (a403 (a470 [])))))⟩,
  ⟨(34,256520941683727365),978242,a434 (a431 (a470 []))⟩,
  ⟨(35,252286051406295936),977531,a8 (a236 (a287 (a331 (a341 (a404 (a431 (a470 [])))))))⟩,
  ⟨(36,248254044702785969),976733,a8 (a236 (a287 (a331 (a341 (a464 (a367 (a449 [])))))))⟩,
  ⟨(37,244335972485064453),976064,a236 (a287 (a331 (a341 (a464 (a367 (a449 []))))))⟩,
  ⟨(38,240574354450598524),975309,a236 (a287 (a413 (a464 (a367 (a449 [])))))⟩,
  ⟨(39,236930320900267611),974678,a10 (a287 (a413 (a464 (a367 (a449 [])))))⟩,
  ⟨(40,233413321637336936),974061,a287 (a413 (a464 (a446 [])))⟩,
  ⟨(41,230005435383664270),973363,a287 (a413 (a464 (a446 [])))⟩,
  ⟨(42,226706339010127219),972779,a12 (a233 (a413 (a464 (a446 []))))⟩,
  ⟨(43,223523586585501420),972114,a12 (a233 (a413 (a370 (a452 (a446 [])))))⟩,
  ⟨(44,220422634183829069),971558,a233 (a413 (a370 (a452 (a446 []))))⟩,
  ⟨(45,217427605093662038),971014,a14 (a413 (a370 (a465 (a412 (a446 [])))))⟩,
  ⟨(46,214511786316381750),970394,a14 (a413 (a370 (a465 (a412 (a446 [])))))⟩,
  ⟨(48,208933626282260724),969281,a413 (a370 (a465 (a357 (a446 []))))⟩,
  ⟨(49,206262921174860131),968786,a16 (a229 (a282 (a378 (a370 (a465 (a357 (a446 [])))))))⟩,
  ⟨(50,203645967009967607),968299,a229 (a282 (a378 (a370 (a465 (a357 (a446 []))))))⟩,
  ⟨(52,198661048888157553),967275,a18 (a282 (a439 (a465 (a357 (a446 [])))))⟩,
  ⟨(53,196254831459522707),966739,a18 (a282 (a439 (a465 (a357 (a446 [])))))⟩,
  ⟨(55,191637367497474202),965775,a282 (a439 (a453 (a446 [])))⟩,
  ⟨(56,189413700773684027),965345,a20 (a225 (a439 (a453 (a446 []))))⟩,
  ⟨(58,185128472056752600),964433,a225 (a439 (a453 (a264 (a192 (a327 (a421 []))))))⟩,
  ⟨(59,183049011674230752),964025,a22 (a439 (a453 (a264 (a192 (a327 (a421 []))))))⟩,
  ⟨(61,179060137955685770),963160,a439 (a453 (a312 (a327 (a421 []))))⟩,
  ⟨(62,177116441145629094),962772,a23 (a228 (a408 (a453 (a312 (a327 (a421 []))))))⟩,
  ⟨(64,173368527402360055),961949,a228 (a408 (a453 (a312 (a327 (a421 [])))))⟩,
  ⟨(66,169797868021292108),961152,a24 (a408 (a453 (a312 (a260 (a187 (a421 []))))))⟩,
  ⟨(68,166355119499966819),960380,a408 (a453 (a312 (a260 (a187 (a421 [])))))⟩,
  ⟨(69,164704234848224825),959971,a408 (a314 (a399 (a357 (a312 (a260 (a187 (a421 [])))))))⟩,
  ⟨(71,161467067928548654),959296,a120 (a223 (a370 (a314 (a399 (a357 (a312 (a260 (a187 (a421 [])))))))))⟩,
  ⟨(73,158373402289537816),958579,a223 (a370 (a447 (a421 [])))⟩,
  ⟨(75,155377648156297339),957940,a27 (a370 (a447 (a421 [])))⟩,
  ⟨(77,152509737719353707),957204,a27 (a370 (a447 (a421 [])))⟩,
  ⟨(79,149747687167391257),956544,a127 (a370 (a447 (a421 [])))⟩,
  ⟨(81,147065224749790944),955902,a370 (a447 (a421 []))⟩,
  ⟨(84,143244257870986949),954995,a29 (a218 (a281 (a284 (a447 (a466 [])))))⟩,
  ⟨(86,140785483800686624),954392,a218 (a281 (a284 (a447 (a466 []))))⟩,
  ⟨(88,138430545693669486),953854,a31 (a281 (a467 (a466 [])))⟩,
  ⟨(91,135007422537809224),952969,a281 (a467 (a466 []))⟩,
  ⟨(93,132812913329463460),952462,a32 (a222 (a467 (a466 [])))⟩,
  ⟨(95,130715693712774501),951869,a32 (a222 (a467 (a130 (a466 []))))⟩,
  ⟨(98,127638275542211818),951050,a222 (a467 (a130 (a466 [])))⟩,
  ⟨(101,124730375609349319),950305,a33 (a467 (a130 (a454 (a308 (a375 [])))))⟩,
  ⟨(103,122838709266687418),949805,a467 (a130 (a454 (a308 (a375 []))))⟩,
  ⟨(106,120129685589230127),949096,a337 (a129 (a447 (a130 (a266 (a350 (a427 (a308 (a375 []))))))))⟩,
  ⟨(109,117517414072510058),948408,a216 (a129 (a447 (a130 (a266 (a350 (a427 (a308 (a375 []))))))))⟩,
  ⟨(112,115002120392561833),947738,a36 (a129 (a447 (a130 (a266 (a350 (a427 (a308 (a375 []))))))))⟩,
  ⟨(115,112602848749246282),947045,a129 (a447 (a130 (a266 (a350 (a450 [])))))⟩,
  ⟨(118,110283850285774097),946412,a447 (a130 (a266 (a350 (a450 []))))⟩,
  ⟨(121,108061046613331866),945794,a38 (a213 (a261 (a422 (a360 (a350 (a450 []))))))⟩,
  ⟨(125,105209082673779737),944969,a213 (a261 (a422 (a360 (a350 (a450 [])))))⟩,
  ⟨(128,103159236331536334),944311,a213 (a261 (a422 (a360 (a350 (a450 [])))))⟩,
  ⟨(131,101199733808669587),943744,a40 (a261 (a422 (a360 (a350 (a135 (a450 []))))))⟩,
  ⟨(135,98668902982787565),942985,a261 (a422 (a360 (a350 (a135 (a450 [])))))⟩,
  ⟨(139,96263853745488006),942248,a211 (a422 (a394 (a419 (a450 []))))⟩,
  ⟨(142,94529517448483167),941763,a42 (a422 (a394 (a419 (a450 []))))⟩,
  ⟨(146,92289090766480667),941062,a422 (a394 (a419 (a450 [])))⟩,
  ⟨(150,90161146895184181),940381,a210 (a332 (a362 (a445 (a419 (a463 [])))))⟩,
  ⟨(154,88102882860762019),939751,a44 (a332 (a362 (a445 (a419 (a463 [])))))⟩,
  ⟨(158,86140129513557818),939042,a44 (a332 (a362 (a445 (a419 (a463 [])))))⟩,
  ⟨(163,83802466867939870),938307,a45 (a270 (a362 (a445 (a322 (a209 (a135 (a463 [])))))))⟩,
  ⟨(167,82002460234763910),937729,a270 (a362 (a445 (a322 (a209 (a135 (a463 []))))))⟩,
  ⟨(172,79867876074645701),937003,a47 (a113 (a362 (a462 (a463 []))))⟩,
  ⟨(176,78226022938327997),936368,a47 (a113 (a362 (a462 (a463 []))))⟩,
  ⟨(181,76245849112755226),935653,a113 (a362 (a462 (a463 [])))⟩,
  ⟨(186,74378446871678809),934987,a362 (a462 (a424 (a428 [])))⟩,
  ⟨(191,72573794879888499),934338,a49 (a203 (a257 (a473 (a424 (a428 [])))))⟩,
  ⟨(196,70849770549044764),933707,a203 (a257 (a473 (a424 (a428 []))))⟩,
  ⟨(201,69208615098326853),933092,a51 (a257 (a473 (a202 (a217 (a455 [])))))⟩,
  ⟨(207,67311172086576009),932359,a257 (a473 (a202 (a217 (a455 []))))⟩,
  ⟨(212,65797375897615579),931777,a201 (a473 (a202 (a217 (a455 []))))⟩,
  ⟨(218,64077077554534832),931107,a53 (a473 (a323 (a455 [])))⟩,
  ⟨(224,62419315789230102),930432,a473 (a323 (a455 []))⟩,
  ⟨(230,60832741630591045),929775,a387 (a462 (a323 (a455 [])))⟩,
  ⟨(236,59329919248712040),929158,a269 (a445 (a444 (a455 [])))⟩,
  ⟨(243,57645673757807215),928444,a56 (a118 (a445 (a444 (a455 []))))⟩,
  ⟨(249,56261631302117069),927839,a118 (a445 (a444 (a455 [])))⟩,
  ⟨(256,54733137641884908),927162,a445 (a444 (a429 (a461 [])))⟩,
  ⟨(263,53263086402700993),926504,a58 (a111 (a251 (a437 (a394 (a444 (a429 (a461 [])))))))⟩,
  ⟨(270,51860303629488317),925785,a58 (a111 (a251 (a437 (a394 (a444 (a429 (a461 [])))))))⟩,
  ⟨(277,50528291357710040),925163,a111 (a251 (a471 (a401 (a461 []))))⟩,
  ⟨(285,49065298239282894),924462,a251 (a471 (a401 (a461 [])))⟩,
  ⟨(293,47677184778077327),923799,a60 (a200 (a471 (a401 (a461 []))))⟩,
  ⟨(300,46521024156793332),923227,a200 (a471 (a401 (a402 [])))⟩,
  ⟨(309,45093761587945846),922509,a61 (a471 (a401 (a402 [])))⟩,
  ⟨(317,43892188045407802),921881,a471 (a441 (a364 (a402 [])))⟩,
  ⟨(325,42736457769020106),921286,a346 (a359 (a456 (a441 (a364 (a402 [])))))⟩,
  ⟨(334,41495376313999736),920624,a204 (a359 (a456 (a441 (a364 (a402 [])))))⟩,
  ⟨(343,40321340366961298),919980,a63 (a359 (a423 (a339 (a441 (a364 (a402 []))))))⟩,
  ⟨(353,39070454195940941),919276,a359 (a423 (a339 (a441 (a364 (a402 [])))))⟩,
  ⟨(362,38005061013650919),918667,a194 (a262 (a468 (a339 (a441 (a324 (a457 []))))))⟩,
  ⟨(372,36870522937937170),918015,a65 (a262 (a468 (a339 (a441 (a324 (a457 []))))))⟩,
  ⟨(382,35795508223414282),917366,a262 (a468 (a377 (a324 (a457 []))))⟩,
  ⟨(392,34764074347747114),916749,a192 (a468 (a377 (a324 (a457 []))))⟩,
  ⟨(403,33685323471463886),916080,a67 (a468 (a377 (a324 (a457 []))))⟩,
  ⟨(414,32666273012027023),915348,a67 (a468 (a377 (a238 (a190 (a457 [])))))⟩,
  ⟨(425,31690035789652760),914717,a468 (a377 (a238 (a190 (a457 []))))⟩,
  ⟨(436,30760091079199749),914103,a189 (a263 (a423 (a377 (a238 (a190 (a457 []))))))⟩,
  ⟨(448,29803484035862694),913456,a69 (a263 (a423 (a417 (a432 []))))⟩,
  ⟨(460,28884443553284143),912815,a263 (a423 (a417 (a432 [])))⟩,
  ⟨(473,27939352935080466),912145,a187 (a423 (a417 (a432 [])))⟩,
  ⟨(485,27118088620934119),911550,a71 (a423 (a417 (a191 (a237 (a436 [])))))⟩,
  ⟨(499,26198001853878432),910861,a423 (a417 (a191 (a237 (a436 []))))⟩,
  ⟨(512,25393271280273180),910244,a186 (a318 (a458 (a417 (a338 (a436 [])))))⟩,
  ⟨(526,24564905112420368),909603,a73 (a318 (a458 (a417 (a338 (a436 [])))))⟩,
  ⟨(540,23773667147313889),908978,a318 (a458 (a239 (a294 (a340 (a372 (a338 (a436 [])))))))⟩,
  ⟨(555,22971755106731643),908312,a185 (a458 (a239 (a86 (a340 (a372 (a338 (a156 (a436 []))))))))⟩,
  ⟨(570,22206432273670381),907683,a75 (a458 (a239 (a157 (a340 (a372 (a338 (a156 (a436 []))))))))⟩,
  ⟨(585,21481647746897893),906981,a75 (a458 (a239 (a157 (a340 (a372 (a338 (a156 (a436 []))))))))⟩,
  ⟨(601,20744027364309741),906333,a458 (a298 (a150 (a385 (a372 (a338 (a156 (a436 [])))))))⟩,
  ⟨(617,20047591484622854),905702,a214 (a398 (a298 (a385 (a372 (a383 (a300 (a472 [])))))))⟩,
  ⟨(634,19342599588598614),905055,a132 (a398 (a298 (a161 (a286 (a372 (a383 (a300 (a472 []))))))))⟩,
  ⟨(651,18663902572182456),904426,a398 (a298 (a245 (a88 (a372 (a383 (a93 (a472 [])))))))⟩,
  ⟨(668,18029166429867730),903822,a78 (a138 (a319 (a365 (a298 (a245 (a163 (a372 (a383 (a300 (a472 []))))))))))⟩,
  ⟨(686,17384843646646482),903104,a78 (a138 (a319 (a365 (a298 (a245 (a163 (a372 (a383 (a300 (a472 []))))))))))⟩,
  ⟨(705,16739140022500344),902448,a138 (a319 (a365 (a351 (a151 (a336 (a383 (a300 (a472 []))))))))⟩,
  ⟨(724,16130354643010463),901819,a319 (a365 (a351 (a336 (a383 (a352 (a94 (a402 [])))))))⟩,
  ⟨(744,15520131325164592),901170,a139 (a274 (a365 (a351 (a166 (a152 (a289 (a383 (a352 (a94 (a402 []))))))))))⟩,
  ⟨(764,14940399632893210),900539,a274 (a365 (a351 (a248 (a289 (a383 (a352 (a94 (a402 []))))))))⟩,
  ⟨(784,14389607840439573),899932,a135 (a365 (a393 (a149 (a383 (a352 (a94 (a402 [])))))))⟩,
  ⟨(806,13815437951894347),899275,a365 (a393 (a383 (a352 (a94 (a224 (a169 (a363 [])))))))⟩,
  ⟨(850,12757731347122156),897929,a142 (a278 (a326 (a393 (a170 (a154 (a291 (a344 (a352 (a171 (a224 (a169 (a363 []))))))))))))⟩,
  ⟨(873,12247973118924493),897294,a278 (a326 (a393 (a170 (a172 (a291 (a344 (a352 (a173 (a224 (a169 (a363 [])))))))))))⟩,
  ⟨(920,11283825050756443),896061,a83 (a326 (a393 (a170 (a172 (a174 (a92 (a344 (a352 (a173 (a175 (a176 (a169 (a131 (a177 (a96 (a137 (a271 (a325 []))))))))))))))))))⟩,
  ⟨(997,9901530456976909),894074,a184 (a393 (a170 (a172 (a174 (a178 (a179 (a299 (a352 (a173 (a175 (a176 (a180 (a181 (a177 (a96 (a137 (a271 (a325 []))))))))))))))))))⟩]⟩

namespace R39
def a0 (xs : List Step) : List Step := ⟨1,977197,(16,48197083589265)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,975639,(17,46843318869535)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974172,(18,45560459280107)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972787,(19,44335682504588)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971475,(20,43171525041234)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970229,(21,42085510586469)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,969041,(22,41061479392892)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967909,(23,40092895418764)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,966825,(24,39177941164347)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,965787,(25,38311579305757)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,964791,(26,37488700336696)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,963833,(27,36704000880073)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,962911,(28,35957422479599)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,962022,(29,35246976091611)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,961164,(30,34566964483006)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,960335,(31,33912672266436)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,959533,(32,33289907883833)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,958757,(33,32687780675509)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,958004,(34,32112322854404)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,957273,(35,31556746493462)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,956564,(36,31024668909725)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,955874,(37,30507833758951)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,955204,(38,30011371065894)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,954551,(39,29533396240022)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,953915,(40,29068013093610)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,953296,(41,28621824000658)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,952691,(42,28187440145361)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,952102,(43,27768025489968)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,951526,(44,27360132044360)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,950413,(46,26583308130186)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,949349,(48,25847360450358)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,948330,(50,25154768318087)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,947352,(52,24498418442264)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,946877,(53,24182462573256)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,945955,(55,23573519687928)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,945506,(56,23283064907400)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,944633,(58,22716948844107)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,943381,(61,21919785116003)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,942189,(64,21175992323655)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,941427,(66,20707837469146)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,940687,(68,20257839741919)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,939619,(71,19614304927524)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,938933,(73,19210772439825)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,938265,(75,18817284964711)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,937616,(77,18443679190626)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,936367,(81,17728179368213)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,935471,(84,17226549865166)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,934327,(88,16596024646211)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,933503,(91,16147666127432)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,932447,(95,15585175170418)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,931684,(98,15186088457834)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,930945,(101,14801270518600)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,929762,(106,14200891496514)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,929079,(109,13860266419491)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,927770,(115,13218158961372)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,926529,(121,12624156769078)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,925737,(125,12253208107998)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,924595,(131,11729253558429)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,923864,(135,11400839557397)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,923154,(139,11086056466284)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,921961,(146,10567884171977)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,921306,(150,10291168216037)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,920047,(158,9768516278680)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,919293,(163,9462150800757)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,917993,(172,8947896291383)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,916762,(181,8476124157273)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,915466,(191,7995854382415)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,914237,(201,7556940635592)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,913530,(207,7310845016580)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,912286,(218,6888368865538)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,911634,(224,6674709539357)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,910383,(236,6274741708359)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,909683,(243,6057196821487)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,908436,(256,5682983756574)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,907792,(263,5496199832639)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,906554,(277,5147069289515)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,905875,(285,4962243132316)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨2,902100,(167,9228998582039)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨2,900191,(181,8476124157273)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨2,898918,(191,7995854382415)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨2,897712,(201,7556940635592)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨2,895796,(218,6888368865538)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨2,893928,(236,6274741708359)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨2,892016,(256,5682983756574)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨2,890167,(277,5147069289515)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨2,888301,(300,4639320496748)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨2,886432,(325,4161415095702)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨2,885175,(343,3859516830957)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨3,880720,(277,5147069289515)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨3,878873,(300,4639320496748)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨3,875780,(343,3859516830957)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨3,872708,(392,3172806797596)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨3,870269,(436,2689320466611)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨4,864883,(414,2917972524486)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨4,862488,(460,2466392314625)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨4,859450,(526,1962896855878)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨5,852031,(585,1618846263265)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨5,847265,(724,1062047163625)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨4,845109,(997,555936526609)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,944209,(59,22444175606389)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,936983,(79,18079007549005)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,950963,(45,26964174597090)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,928416,(112,13531327786368)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,942977,(62,21665584655229)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨4,857049,(585,1618846263265)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨3,877024,(325,4161415095702)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,927142,(118,12914446672631)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,934892,(86,16905480296433)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,948834,(49,25497291125186)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,930465,(103,14557063998201)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨2,901400,(172,8947896291383)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,918706,(167,9228998582039)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,920668,(154,10024086896539)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨3,873912,(372,3431119679470)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,916105,(186,8231447401552)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,940326,(69,20038559324481)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,922635,(142,10859762360307)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,925159,(128,11987331771683)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,932969,(93,15862159474104)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨2,897017,(207,7310845016580)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,917438,(176,8733703261476)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,914843,(196,7773195791740)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,912956,(212,7114352408303)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨2,893240,(243,6057196821487)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨2,895156,(224,6674709539357)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,911000,(230,6469126581181)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨5,849638,(651,1317622704688)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨4,866126,(392,3172806797596)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,909100,(249,5880593179894)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,905215,(293,4786217667080)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨3,881923,(263,5496199832639)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨2,891383,(263,5496199832639)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨2,889501,(285,4962243132316)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,907164,(270,5317435877317)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨2,887610,(309,4459013857502)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨3,871455,(414,2917972524486)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨4,860643,(499,2150444067954)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨5,844876,(806,855579380924)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨2,899546,(186,8231447401552)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨3,880060,(285,4962243132316)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨2,900855,(176,8733703261476)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨3,878190,(309,4459013857502)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,898307,(196,7773195791740)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨4,863705,(436,2689320466611)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,896454,(212,7114352408303)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,894534,(230,6469126581181)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨3,875118,(353,3704035437193)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨2,892667,(249,5880593179894)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨2,890767,(270,5317435877317)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨5,853212,(555,1782827213302)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨4,858237,(555,1782827213302)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨2,888853,(293,4786217667080)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨2,885795,(334,4007278975930)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨2,887013,(317,4306725356308)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨4,867321,(372,3431119679470)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨5,850838,(617,1463715377746)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨3,881313,(270,5317435877317)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,904653,(300,4639320496748)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,903949,(309,4459013857502)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,903341,(317,4306725356308)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,902749,(325,4161415095702)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,902100,(334,4007278975930)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,901469,(343,3859516830957)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,900788,(353,3704035437193)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,900191,(362,3571091313252)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,899546,(372,3431119679470)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,898918,(382,3298591886268)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,879419,(293,4786217667080)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,877599,(317,4306725356308)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨3,876393,(334,4007278975930)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨3,874539,(362,3571091313252)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨3,873302,(382,3298591886268)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨3,872073,(403,3041607409724)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨4,861856,(473,2355083645932)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨5,848468,(686,1186898518885)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨1,898307,(392,3172806797596)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨1,897653,(403,3041607409724)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨5,846066,(764,950985683285)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨1,893878,(473,2355083645932)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,893289,(485,2257419387768)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨1,892620,(499,2150444067954)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,892016,(512,2057327412726)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,891383,(526,1962896855878)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,890767,(540,1873437801990)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨1,890125,(555,1782827213302)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨2,883287,(372,3431119679470)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,882670,(382,3298591886268)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,882070,(392,3172806797596)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,881428,(403,3041607409724)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,880804,(414,2917972524486)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,880196,(425,2799825829122)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,879604,(436,2689320466611)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨2,878976,(448,2574042507020)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨2,878365,(460,2466392314625)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨2,877721,(473,2355083645932)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,870854,(425,2799825829122)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨4,866716,(382,3298591886268)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨4,865496,(403,3041607409724)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨4,864286,(425,2799825829122)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨4,863088,(448,2574042507020)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨4,861288,(485,2257419387768)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨4,860061,(512,2057327412726)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,858856,(540,1873437801990)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨5,853828,(540,1873437801990)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨5,843695,(850,771566984641)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨2,884506,(353,3704035437193)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨2,883920,(362,3571091313252)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨4,857635,(570,1697901191862)⟩ :: xs
def a208 (xs : List Step) : List Step := a73 (a74 xs)
def a209 (xs : List Step) : List Step := a75 (a76 xs)
def a210 (xs : List Step) : List Step := a71 (a72 xs)
def a211 (xs : List Step) : List Step := a67 (a68 xs)
def a212 (xs : List Step) : List Step := a69 (a70 xs)
def a213 (xs : List Step) : List Step := a62 (a63 xs)
def a214 (xs : List Step) : List Step := a60 (a61 xs)
def a215 (xs : List Step) : List Step := a58 (a59 xs)
def a216 (xs : List Step) : List Step := a105 (a90 xs)
def a217 (xs : List Step) : List Step := a86 (a87 xs)
def a218 (xs : List Step) : List Step := a55 (a56 xs)
def a219 (xs : List Step) : List Step := a77 (a110 xs)
def a220 (xs : List Step) : List Step := a111 (a64 xs)
def a221 (xs : List Step) : List Step := a52 (a53 xs)
def a222 (xs : List Step) : List Step := a102 (a54 xs)
def a223 (xs : List Step) : List Step := a113 (a91 xs)
def a224 (xs : List Step) : List Step := a95 (a104 xs)
def a225 (xs : List Step) : List Step := a50 (a51 xs)
def a226 (xs : List Step) : List Step := a65 (a114 xs)
def a227 (xs : List Step) : List Step := a47 (a48 xs)
def a228 (xs : List Step) : List Step := a93 (a94 xs)
def a229 (xs : List Step) : List Step := a45 (a46 xs)
def a230 (xs : List Step) : List Step := a79 (a80 xs)
def a231 (xs : List Step) : List Step := a43 (a44 xs)
def a232 (xs : List Step) : List Step := a41 (a42 xs)
def a233 (xs : List Step) : List Step := a66 (a121 xs)
def a234 (xs : List Step) : List Step := a88 (a89 xs)
def a235 (xs : List Step) : List Step := a117 (a57 xs)
def a236 (xs : List Step) : List Step := a39 (a40 xs)
def a237 (xs : List Step) : List Step := a82 (a123 xs)
def a238 (xs : List Step) : List Step := a97 (a98 xs)
def a239 (xs : List Step) : List Step := a81 (a124 xs)
def a240 (xs : List Step) : List Step := a36 (a99 xs)
def a241 (xs : List Step) : List Step := a34 (a35 xs)
def a242 (xs : List Step) : List Step := a37 (a103 xs)
def a243 (xs : List Step) : List Step := a96 (a126 xs)
def a244 (xs : List Step) : List Step := a32 (a33 xs)
def a245 (xs : List Step) : List Step := a84 (a85 xs)
def a246 (xs : List Step) : List Step := a118 (a49 xs)
def a247 (xs : List Step) : List Step := a92 (a127 xs)
def a248 (xs : List Step) : List Step := a83 (a131 xs)
def a249 (xs : List Step) : List Step := a29 (a30 xs)
def a250 (xs : List Step) : List Step := a27 (a28 xs)
def a251 (xs : List Step) : List Step := a25 (a26 xs)
def a252 (xs : List Step) : List Step := a23 (a24 xs)
def a253 (xs : List Step) : List Step := a108 (a31 xs)
def a254 (xs : List Step) : List Step := a20 (a21 xs)
def a255 (xs : List Step) : List Step := a18 (a19 xs)
def a256 (xs : List Step) : List Step := a16 (a17 xs)
def a257 (xs : List Step) : List Step := a78 (a138 xs)
def a258 (xs : List Step) : List Step := a14 (a15 xs)
def a259 (xs : List Step) : List Step := a12 (a13 xs)
def a260 (xs : List Step) : List Step := a10 (a11 xs)
def a261 (xs : List Step) : List Step := a8 (a9 xs)
def a262 (xs : List Step) : List Step := a119 (a144 xs)
def a263 (xs : List Step) : List Step := a6 (a7 xs)
def a264 (xs : List Step) : List Step := a4 (a5 xs)
def a265 (xs : List Step) : List Step := a2 (a3 xs)
def a266 (xs : List Step) : List Step := a132 (a151 xs)
def a267 (xs : List Step) : List Step := a0 (a1 xs)
def a268 (xs : List Step) : List Step := a134 (a153 xs)
def a269 (xs : List Step) : List Step := a213 (a220 xs)
def a270 (xs : List Step) : List Step := a214 (a112 xs)
def a271 (xs : List Step) : List Step := a221 (a222 xs)
def a272 (xs : List Step) : List Step := a106 (a218 xs)
def a273 (xs : List Step) : List Step := a215 (a116 xs)
def a274 (xs : List Step) : List Step := a100 (a229 xs)
def a275 (xs : List Step) : List Step := a120 (a226 xs)
def a276 (xs : List Step) : List Step := a232 (a231 xs)
def a277 (xs : List Step) : List Step := a225 (a109 xs)
def a278 (xs : List Step) : List Step := a233 (a211 xs)
def a279 (xs : List Step) : List Step := a107 (a227 xs)
def a280 (xs : List Step) : List Step := a78 (a230 xs)
def a281 (xs : List Step) : List Step := a122 (a212 xs)
def a282 (xs : List Step) : List Step := a38 (a236 xs)
def a283 (xs : List Step) : List Step := a216 (a223 xs)
def a284 (xs : List Step) : List Step := a125 (a210 xs)
def a285 (xs : List Step) : List Step := a128 (a208 xs)
def a286 (xs : List Step) : List Step := a241 (a240 xs)
def a287 (xs : List Step) : List Step := a228 (a224 xs)
def a288 (xs : List Step) : List Step := a209 (a129 xs)
def a289 (xs : List Step) : List Step := a245 (a217 xs)
def a290 (xs : List Step) : List Step := a101 (a249 xs)
def a291 (xs : List Step) : List Step := a251 (a250 xs)
def a292 (xs : List Step) : List Step := a22 (a252 xs)
def a293 (xs : List Step) : List Step := a253 (a244 xs)
def a294 (xs : List Step) : List Step := a96 (a238 xs)
def a295 (xs : List Step) : List Step := a239 (a237 xs)
def a296 (xs : List Step) : List Step := a137 (a98 xs)
def a297 (xs : List Step) : List Step := a255 (a254 xs)
def a298 (xs : List Step) : List Step := a81 (a82 xs)
def a299 (xs : List Step) : List Step := a84 (a132 xs)
def a300 (xs : List Step) : List Step := a85 (a134 xs)
def a301 (xs : List Step) : List Step := a135 (a247 xs)
def a302 (xs : List Step) : List Step := a88 (a139 xs)
def a303 (xs : List Step) : List Step := a243 (a97 xs)
def a304 (xs : List Step) : List Step := a258 (a256 xs)
def a305 (xs : List Step) : List Step := a219 (a140 xs)
def a306 (xs : List Step) : List Step := a89 (a141 xs)
def a307 (xs : List Step) : List Step := a257 (a79 xs)
def a308 (xs : List Step) : List Step := a142 (a80 xs)
def a309 (xs : List Step) : List Step := a93 (a143 xs)
def a310 (xs : List Step) : List Step := a260 (a259 xs)
def a311 (xs : List Step) : List Step := a94 (a136 xs)
def a312 (xs : List Step) : List Step := a263 (a261 xs)
def a313 (xs : List Step) : List Step := a147 (a248 xs)
def a314 (xs : List Step) : List Step := a65 (a66 xs)
def a315 (xs : List Step) : List Step := a130 (a234 xs)
def a316 (xs : List Step) : List Step := a91 (a92 xs)
def a317 (xs : List Step) : List Step := a150 (a104 xs)
def a318 (xs : List Step) : List Step := a265 (a264 xs)
def a319 (xs : List Step) : List Step := a86 (a152 xs)
def a320 (xs : List Step) : List Step := a154 (a127 xs)
def a321 (xs : List Step) : List Step := a155 (a126 xs)
def a322 (xs : List Step) : List Step := a270 (a269 xs)
def a323 (xs : List Step) : List Step := a271 (a272 xs)
def a324 (xs : List Step) : List Step := a275 (a278 xs)
def a325 (xs : List Step) : List Step := a235 (a273 xs)
def a326 (xs : List Step) : List Step := a276 (a274 xs)
def a327 (xs : List Step) : List Step := a281 (a284 xs)
def a328 (xs : List Step) : List Step := a242 (a282 xs)
def a329 (xs : List Step) : List Step := a219 (a280 xs)
def a330 (xs : List Step) : List Step := a246 (a277 xs)
def a331 (xs : List Step) : List Step := a83 (a289 xs)
def a332 (xs : List Step) : List Step := a285 (a133 xs)
def a333 (xs : List Step) : List Step := a208 (a209 xs)
def a334 (xs : List Step) : List Step := a292 (a291 xs)
def a335 (xs : List Step) : List Step := a293 (a286 xs)
def a336 (xs : List Step) : List Step := a119 (a295 xs)
def a337 (xs : List Step) : List Step := a212 (a210 xs)
def a338 (xs : List Step) : List Step := a287 (a294 xs)
def a339 (xs : List Step) : List Step := a300 (a217 xs)
def a340 (xs : List Step) : List Step := a303 (a296 xs)
def a341 (xs : List Step) : List Step := a304 (a297 xs)
def a342 (xs : List Step) : List Step := a234 (a283 xs)
def a343 (xs : List Step) : List Step := a288 (a305 xs)
def a344 (xs : List Step) : List Step := a130 (a302 xs)
def a345 (xs : List Step) : List Step := a248 (a299 xs)
def a346 (xs : List Step) : List Step := a307 (a308 xs)
def a347 (xs : List Step) : List Step := a309 (a311 xs)
def a348 (xs : List Step) : List Step := a145 (a237 xs)
def a349 (xs : List Step) : List Step := a57 (a215 xs)
def a350 (xs : List Step) : List Step := a243 (a238 xs)
def a351 (xs : List Step) : List Step := a262 (a239 xs)
def a352 (xs : List Step) : List Step := a312 (a310 xs)
def a353 (xs : List Step) : List Step := a306 (a216 xs)
def a354 (xs : List Step) : List Step := a146 (a223 xs)
def a355 (xs : List Step) : List Step := a314 (a211 xs)
def a356 (xs : List Step) : List Step := a313 (a148 xs)
def a357 (xs : List Step) : List Step := a279 (a49 xs)
def a358 (xs : List Step) : List Step := a214 (a213 xs)
def a359 (xs : List Step) : List Step := a95 (a317 xs)
def a360 (xs : List Step) : List Step := a84 (a266 xs)
def a361 (xs : List Step) : List Step := a301 (a228 xs)
def a362 (xs : List Step) : List Step := a136 (a224 xs)
def a363 (xs : List Step) : List Step := a31 (a244 xs)
def a364 (xs : List Step) : List Step := a226 (a66 xs)
def a365 (xs : List Step) : List Step := a319 (a87 xs)
def a366 (xs : List Step) : List Step := a267 (a318 xs)
def a367 (xs : List Step) : List Step := a85 (a268 xs)
def a368 (xs : List Step) : List Step := a90 (a316 xs)
def a369 (xs : List Step) : List Step := a257 (a230 xs)
def a370 (xs : List Step) : List Step := a135 (a92 xs)
def a371 (xs : List Step) : List Step := a149 (a96 xs)
def a372 (xs : List Step) : List Step := a325 (a322 xs)
def a373 (xs : List Step) : List Step := a324 (a327 xs)
def a374 (xs : List Step) : List Step := a330 (a323 xs)
def a375 (xs : List Step) : List Step := a115 (a326 xs)
def a376 (xs : List Step) : List Step := a335 (a328 xs)
def a377 (xs : List Step) : List Step := a334 (a290 xs)
def a378 (xs : List Step) : List Step := a298 (a331 xs)
def a379 (xs : List Step) : List Step := a337 (a333 xs)
def a380 (xs : List Step) : List Step := a332 (a343 xs)
def a381 (xs : List Step) : List Step := a329 (a336 xs)
def a382 (xs : List Step) : List Step := a342 (a92 xs)
def a383 (xs : List Step) : List Step := a345 (a339 xs)
def a384 (xs : List Step) : List Step := a346 (a351 xs)
def a385 (xs : List Step) : List Step := a287 (a350 xs)
def a386 (xs : List Step) : List Step := a352 (a341 xs)
def a387 (xs : List Step) : List Step := a301 (a347 xs)
def a388 (xs : List Step) : List Step := a353 (a354 xs)
def a389 (xs : List Step) : List Step := a315 (a283 xs)
def a390 (xs : List Step) : List Step := a348 (a356 xs)
def a391 (xs : List Step) : List Step := a349 (a358 xs)
def a392 (xs : List Step) : List Step := a64 (a355 xs)
def a393 (xs : List Step) : List Step := a357 (a277 xs)
def a394 (xs : List Step) : List Step := a77 (a280 xs)
def a395 (xs : List Step) : List Step := a361 (a362 xs)
def a396 (xs : List Step) : List Step := a364 (a211 xs)
def a397 (xs : List Step) : List Step := a224 (a340 xs)
def a398 (xs : List Step) : List Step := a363 (a286 xs)
def a399 (xs : List Step) : List Step := a234 (a216 xs)
def a400 (xs : List Step) : List Step := a316 (a338 xs)
def a401 (xs : List Step) : List Step := a227 (a49 xs)
def a402 (xs : List Step) : List Step := a344 (a306 xs)
def a403 (xs : List Step) : List Step := a359 (a149 xs)
def a404 (xs : List Step) : List Step := a360 (a367 xs)
def a405 (xs : List Step) : List Step := a285 (a288 xs)
def a406 (xs : List Step) : List Step := a370 (a320 xs)
def a407 (xs : List Step) : List Step := a371 (a321 xs)
def a408 (xs : List Step) : List Step := a368 (a228 xs)
def a409 (xs : List Step) : List Step := a95 (a294 xs)
def a410 (xs : List Step) : List Step := a372 (a373 xs)
def a411 (xs : List Step) : List Step := a279 (a374 xs)
def a412 (xs : List Step) : List Step := a377 (a376 xs)
def a413 (xs : List Step) : List Step := a382 (a338 xs)
def a414 (xs : List Step) : List Step := a380 (a384 xs)
def a415 (xs : List Step) : List Step := a379 (a329 xs)
def a416 (xs : List Step) : List Step := a344 (a388 xs)
def a417 (xs : List Step) : List Step := a247 (a385 xs)
def a418 (xs : List Step) : List Step := a332 (a288 xs)
def a419 (xs : List Step) : List Step := a391 (a392 xs)
def a420 (xs : List Step) : List Step := a393 (a323 xs)
def a421 (xs : List Step) : List Step := a394 (a378 xs)
def a422 (xs : List Step) : List Step := a381 (a331 xs)
def a423 (xs : List Step) : List Step := a395 (a340 xs)
def a424 (xs : List Step) : List Step := a336 (a383 xs)
def a425 (xs : List Step) : List Step := a387 (a397 xs)
def a426 (xs : List Step) : List Step := a399 (a400 xs)
def a427 (xs : List Step) : List Step := a366 (a386 xs)
def a428 (xs : List Step) : List Step := a401 (a225 xs)
def a429 (xs : List Step) : List Step := a328 (a375 xs)
def a430 (xs : List Step) : List Step := a402 (a283 xs)
def a431 (xs : List Step) : List Step := a404 (a365 xs)
def a432 (xs : List Step) : List Step := a349 (a322 xs)
def a433 (xs : List Step) : List Step := a299 (a339 xs)
def a434 (xs : List Step) : List Step := a234 (a408 xs)
def a435 (xs : List Step) : List Step := a310 (a341 xs)
def a436 (xs : List Step) : List Step := a411 (a410 xs)
def a437 (xs : List Step) : List Step := a412 (a375 xs)
def a438 (xs : List Step) : List Step := a378 (a413 xs)
def a439 (xs : List Step) : List Step := a414 (a390 xs)
def a440 (xs : List Step) : List Step := a419 (a379 xs)
def a441 (xs : List Step) : List Step := a396 (a415 xs)
def a442 (xs : List Step) : List Step := a389 (a417 xs)
def a443 (xs : List Step) : List Step := a418 (a381 xs)
def a444 (xs : List Step) : List Step := a416 (a387 xs)
def a445 (xs : List Step) : List Step := a403 (a340 xs)
def a446 (xs : List Step) : List Step := a326 (a420 xs)
def a447 (xs : List Step) : List Step := a377 (a398 xs)
def a448 (xs : List Step) : List Step := a372 (a324 xs)
def a449 (xs : List Step) : List Step := a333 (a422 xs)
def a450 (xs : List Step) : List Step := a369 (a424 xs)
def a451 (xs : List Step) : List Step := a421 (a434 xs)
def a452 (xs : List Step) : List Step := a290 (a376 xs)
def a453 (xs : List Step) : List Step := a375 (a436 xs)
def a454 (xs : List Step) : List Step := a437 (a411 xs)
def a455 (xs : List Step) : List Step := a386 (a412 xs)
def a456 (xs : List Step) : List Step := a441 (a438 xs)
def a457 (xs : List Step) : List Step := a218 (a440 xs)
def a458 (xs : List Step) : List Step := a443 (a383 xs)
def a459 (xs : List Step) : List Step := a410 (a439 xs)
def a460 (xs : List Step) : List Step := a326 (a428 xs)
def a461 (xs : List Step) : List Step := a444 (a445 xs)
def a462 (xs : List Step) : List Step := a451 (a409 xs)
def a463 (xs : List Step) : List Step := a427 (a447 xs)
def a464 (xs : List Step) : List Step := a421 (a426 xs)
def a465 (xs : List Step) : List Step := a342 (a417 xs)
def a466 (xs : List Step) : List Step := a414 (a348 xs)
def a467 (xs : List Step) : List Step := a416 (a425 xs)
def a468 (xs : List Step) : List Step := a429 (a436 xs)
def a469 (xs : List Step) : List Step := a455 (a446 xs)
def a470 (xs : List Step) : List Step := a373 (a439 xs)
def a471 (xs : List Step) : List Step := a119 (a438 xs)
def a472 (xs : List Step) : List Step := a454 (a448 xs)
def a473 (xs : List Step) : List Step := a457 (a462 xs)
def a474 (xs : List Step) : List Step := a435 (a437 xs)
def a475 (xs : List Step) : List Step := a452 (a453 xs)
def a476 (xs : List Step) : List Step := a458 (a389 xs)
def a477 (xs : List Step) : List Step := a410 (a466 xs)
def a478 (xs : List Step) : List Step := a436 (a380 xs)
def a479 (xs : List Step) : List Step := a470 (a431 xs)
def a480 (xs : List Step) : List Step := a474 (a420 xs)
end R39
open R39 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row39 : Row := ⟨39, 16, 219, 832199, [⟨(16,259481492800971405),998424,a427 (a334 (a249 (a363 (a241 (a36 (a37 (a282 (a276 (a229 (a428 (a221 (a54 (a473 [])))))))))))))⟩,
  ⟨(17,251421076039844030),996747,a427 (a334 (a249 (a398 (a37 (a282 (a276 (a229 (a428 (a221 (a54 (a473 [])))))))))))⟩,
  ⟨(18,243799226006430735),995161,a427 (a334 (a249 (a398 (a37 (a282 (a460 (a221 (a54 (a473 [])))))))))⟩,
  ⟨(19,236562187999974121),993655,a463 (a37 (a282 (a460 (a221 (a54 (a473 []))))))⟩,
  ⟨(20,229676309014729682),992222,a463 (a37 (a282 (a460 (a271 (a473 [])))))⟩,
  ⟨(21,223097907801554893),990853,a463 (a328 (a460 (a271 (a473 []))))⟩,
  ⟨(22,216803524100751614),989543,a463 (a328 (a460 (a271 (a457 (a421 (a234 (a368 (a338 []))))))))⟩,
  ⟨(23,210768577398323713),988287,a463 (a328 (a460 (a271 (a457 (a464 [])))))⟩,
  ⟨(24,204969419615042556),987080,a463 (a328 (a460 (a323 (a440 (a464 [])))))⟩,
  ⟨(25,199405319533697152),986108,a1 (a318 (a386 (a447 (a328 (a326 (a357 (a225 (a323 (a440 (a464 []))))))))))⟩,
  ⟨(26,194209298068083505),984995,a1 (a318 (a455 (a326 (a357 (a225 (a323 (a440 (a464 []))))))))⟩,
  ⟨(27,189237951985650129),984103,a318 (a455 (a326 (a357 (a225 (a323 (a440 (a464 [])))))))⟩,
  ⟨(28,184553208868024062),983071,a318 (a469 (a440 (a464 [])))⟩,
  ⟨(29,180106161202608928),982247,a3 (a264 (a469 (a419 (a415 (a378 (a426 []))))))⟩,
  ⟨(30,175857569250129069),981285,a3 (a264 (a469 (a349 (a214 (a269 (a355 (a415 (a378 (a426 [])))))))))⟩,
  ⟨(31,171847741352730820),980520,a264 (a469 (a432 (a355 (a415 (a378 (a426 []))))))⟩,
  ⟨(32,167982227796416694),979776,a5 (a469 (a432 (a355 (a415 (a378 (a426 []))))))⟩,
  ⟨(33,164332664106446598),978905,a5 (a469 (a432 (a355 (a415 (a438 [])))))⟩,
  ⟨(34,160824238901252332),978210,a469 (a432 (a355 (a415 (a438 []))))⟩,
  ⟨(35,157468569904453199),977389,a469 (a432 (a456 []))⟩,
  ⟨(36,154278383409372533),976736,a7 (a261 (a480 (a432 (a456 []))))⟩,
  ⟨(37,151184012102221752),976099,a261 (a480 (a432 (a456 [])))⟩,
  ⟨(38,148249061610520750),975346,a261 (a480 (a57 (a273 (a322 (a456 [])))))⟩,
  ⟨(39,145406108265633823),974745,a9 (a480 (a57 (a273 (a322 (a456 [])))))⟩,
  ⟨(40,142681747265998279),974030,a9 (a480 (a372 (a456 [])))⟩,
  ⟨(41,140058212993387814),973461,a480 (a372 (a456 []))⟩,
  ⟨(42,137523741404287309),972903,a11 (a259 (a341 (a454 (a372 (a456 [])))))⟩,
  ⟨(43,135090266145938469),972240,a11 (a259 (a341 (a454 (a372 (a456 [])))))⟩,
  ⟨(44,132745602771343836),971711,a259 (a341 (a454 (a372 (a441 (a471 [])))))⟩,
  ⟨(45,130469497928385219),971078,a259 (a341 (a454 (a372 (a441 (a471 [])))))⟩,
  ⟨(46,128289326780268250),970574,a13 (a341 (a454 (a372 (a275 (a66 (a211 (a415 (a471 []))))))))⟩,
  ⟨(48,124119078301433472),969487,a341 (a472 (a415 (a471 [])))⟩,
  ⟨(49,122119823275984861),969014,a15 (a256 (a297 (a472 (a415 (a471 [])))))⟩,
  ⟨(50,120193583491251296),968446,a15 (a256 (a297 (a472 (a415 (a471 [])))))⟩,
  ⟨(52,116521281598066299),967448,a256 (a297 (a472 (a281 (a210 (a333 (a329 (a471 [])))))))⟩,
  ⟨(53,114776393126164511),967014,a17 (a297 (a472 (a281 (a210 (a333 (a329 (a119 (a81 (a237 (a331 (a413 [])))))))))))⟩,
  ⟨(55,111407639854572480),966072,a297 (a472 (a281 (a210 (a333 (a329 (a119 (a81 (a237 (a331 (a413 []))))))))))⟩,
  ⟨(56,109805217128947756),965662,a19 (a254 (a472 (a281 (a210 (a449 (a413 []))))))⟩,
  ⟨(58,106728362145427779),964771,a254 (a437 (a436 (a449 (a413 []))))⟩,
  ⟨(59,105239178037760979),964291,a254 (a437 (a436 (a449 (a413 []))))⟩,
  ⟨(61,102399666737619410),963536,a437 (a436 (a449 (a382 (a385 []))))⟩,
  ⟨(62,101034149354121233),963081,a437 (a436 (a449 (a382 (a385 []))))⟩,
  ⟨(64,98407092662895896),962278,a252 (a291 (a475 (a449 (a465 []))))⟩,
  ⟨(66,95893247915018385),961583,a291 (a475 (a449 (a465 [])))⟩,
  ⟨(68,93515817308725091),960828,a26 (a250 (a475 (a285 (a209 (a422 (a465 []))))))⟩,
  ⟨(69,92365769750794362),960420,a26 (a250 (a475 (a285 (a209 (a422 (a465 []))))))⟩,
  ⟨(71,90146619709272117),959699,a250 (a475 (a405 (a422 (a465 []))))⟩,
  ⟨(73,88017396186187704),959000,a28 (a475 (a405 (a422 (a465 []))))⟩,
  ⟨(75,85993039490308987),958394,a249 (a376 (a453 (a405 (a422 (a442 [])))))⟩,
  ⟨(77,84040955756767647),957801,a30 (a376 (a453 (a405 (a422 (a442 [])))))⟩,
  ⟨(79,82203919466256925),957086,a30 (a376 (a453 (a405 (a381 (a248 (a289 (a442 [])))))))⟩,
  ⟨(81,80411765450173594),956458,a376 (a453 (a405 (a381 (a248 (a289 (a442 []))))))⟩,
  ⟨(84,77859939857046893),955512,a398 (a468 (a405 (a381 (a345 (a85 (a217 (a442 [])))))))⟩,
  ⟨(86,76257133661523010),954989,a244 (a286 (a468 (a405 (a381 (a345 (a85 (a217 (a442 []))))))))⟩,
  ⟨(88,74705763385008532),954413,a33 (a286 (a468 (a443 (a345 (a85 (a217 (a442 [])))))))⟩,
  ⟨(91,72481151691851727),953605,a286 (a468 (a443 (a345 (a85 (a217 (a442 []))))))⟩,
  ⟨(93,71068950967838314),953061,a35 (a240 (a468 (a458 (a442 []))))⟩,
  ⟨(95,69693717149570740),952587,a240 (a468 (a458 (a442 [])))⟩,
  ⟨(98,67740522803723807),951723,a240 (a468 (a476 (a301 (a385 []))))⟩,
  ⟨(101,65873050747633602),951056,a468 (a476 (a301 (a385 [])))⟩,
  ⟨(103,64680614437323038),950512,a468 (a476 (a301 (a385 [])))⟩,
  ⟨(106,62966344674756894),949878,a282 (a453 (a476 (a395 (a350 []))))⟩,
  ⟨(109,61333516240440060),949208,a236 (a453 (a476 (a423 [])))⟩,
  ⟨(112,59774216079013366),948455,a236 (a453 (a476 (a423 [])))⟩,
  ⟨(115,58290025070599794),947824,a40 (a453 (a418 (a219 (a450 (a389 (a423 []))))))⟩,
  ⟨(118,56853028319774874),947160,a453 (a418 (a219 (a450 (a389 (a423 [])))))⟩,
  ⟨(121,55496084893168864),946563,a326 (a436 (a418 (a219 (a450 (a344 (a89 (a283 (a423 []))))))))⟩,
  ⟨(125,53766633410604452),945757,a42 (a231 (a274 (a478 (a450 (a344 (a89 (a283 (a423 []))))))))⟩,
  ⟨(128,52528541737158817),945194,a231 (a274 (a478 (a450 (a344 (a89 (a283 (a423 [])))))))⟩,
  ⟨(131,51345497026639310),944643,a44 (a274 (a478 (a450 (a430 (a423 [])))))⟩,
  ⟨(135,49829230368848057),943900,a274 (a478 (a450 (a430 (a423 []))))⟩,
  ⟨(139,48395065136938084),943179,a229 (a478 (a346 (a424 (a430 (a423 [])))))⟩,
  ⟨(142,47366847834532934),942714,a46 (a478 (a346 (a424 (a430 (a423 [])))))⟩,
  ⟨(146,46054449986145498),942028,a478 (a346 (a424 (a430 (a425 []))))⟩,
  ⟨(150,44798979167645956),941362,a227 (a374 (a410 (a380 (a346 (a424 (a430 (a425 [])))))))⟩,
  ⟨(154,43607277711265727),940752,a48 (a374 (a410 (a380 (a346 (a262 (a295 (a383 (a430 (a425 [])))))))))⟩,
  ⟨(158,42471683085601048),940045,a48 (a374 (a477 (a383 (a430 (a425 [])))))⟩,
  ⟨(163,41110785695531550),939335,a49 (a277 (a323 (a477 (a383 (a430 (a425 []))))))⟩,
  ⟨(167,40082611843123307),938775,a277 (a323 (a477 (a383 (a467 []))))⟩,
  ⟨(172,38849665466689662),938067,a51 (a109 (a323 (a477 (a383 (a467 [])))))⟩,
  ⟨(176,37919886679892260),937435,a51 (a109 (a323 (a477 (a313 (a433 (a467 []))))))⟩,
  ⟨(181,36793903493330370),936832,a323 (a477 (a313 (a433 (a467 []))))⟩,
  ⟨(186,35735504011145773),936083,a323 (a459 (a433 (a467 [])))⟩,
  ⟨(191,34723380371314995),935452,a53 (a222 (a272 (a459 (a433 (a467 [])))))⟩,
  ⟨(196,33761767449604921),934837,a222 (a272 (a459 (a433 (a444 (a224 (a149 (a340 [])))))))⟩,
  ⟨(201,32839091941126916),934237,a54 (a272 (a459 (a433 (a444 (a224 (a149 (a340 [])))))))⟩,
  ⟨(207,31791028805072319),933520,a272 (a459 (a433 (a461 [])))⟩,
  ⟨(212,30961127917786149),932953,a218 (a459 (a360 (a339 (a461 []))))⟩,
  ⟨(218,30009838125210108),932302,a56 (a459 (a360 (a339 (a461 []))))⟩,
  ⟨(224,29108336264517755),931641,a459 (a360 (a300 (a365 (a461 []))))⟩,
  ⟨(230,28246953854731718),930999,a57 (a273 (a322 (a470 (a360 (a300 (a365 (a461 [])))))))⟩,
  ⟨(236,27431905031838514),930399,a273 (a322 (a479 (a461 [])))⟩,
  ⟨(243,26525364431738411),929702,a59 (a116 (a322 (a479 (a461 []))))⟩,
  ⟨(249,25790248213856180),929110,a116 (a322 (a479 (a416 (a406 (a347 (a445 []))))))⟩,
  ⟨(256,24970415587345128),928450,a322 (a479 (a416 (a406 (a347 (a445 [])))))⟩,
  ⟨(263,24196824534135710),927808,a61 (a112 (a269 (a479 (a416 (a406 (a347 (a359 (a407 (a97 (a296 []))))))))))⟩,
  ⟨(277,22761423154609684),926485,a112 (a269 (a479 (a130 (a156 (a302 (a388 (a406 (a347 (a359 (a407 (a97 (a296 []))))))))))))⟩,
  ⟨(300,20686005736108046),924596,a220 (a479 (a130 (a156 (a302 (a388 (a406 (a347 (a359 (a407 (a97 (a296 [])))))))))))⟩,
  ⟨(436,12812732741426223),915579,a284 (a418 (a157 (a158 (a159 (a160 (a161 (a162 (a163 (a164 (a165 (a166 (a390 (a431 (a130 (a156 (a302 (a167 (a306 (a168 (a105 (a169 (a90 (a146 (a170 (a113 (a171 (a91 (a172 (a406 (a309 (a94 (a173 (a136 (a359 (a407 (a174 (a97 (a296 []))))))))))))))))))))))))))))))))))))))⟩,
  ⟨(473,11456312397829018),913661,a418 (a157 (a158 (a159 (a160 (a161 (a162 (a163 (a164 (a165 (a166 (a175 (a176 (a356 (a431 (a130 (a156 (a302 (a167 (a306 (a168 (a105 (a169 (a90 (a146 (a170 (a113 (a171 (a91 (a172 (a406 (a309 (a94 (a173 (a136 (a359 (a407 (a174 (a97 (a177 (a296 []))))))))))))))))))))))))))))))))))))))))⟩,
  ⟨(945,3850223864410228),896305,a178 (a179 (a180 (a181 (a182 (a183 (a184 (a185 (a186 (a187 (a188 (a189 (a190 (a191 (a192 (a193 (a194 (a113 (a171 (a91 (a172 (a135 (a195 (a92 (a154 (a196 (a127 (a197 (a93 (a198 (a143 (a199 (a94 (a173 (a200 (a136 (a201 (a95 (a202 (a317 (a203 (a407 (a174 (a97 (a177 (a137 (a204 (a98 [])))))))))))))))))))))))))))))))))))))))))))))))⟩,
  ⟨(997,3517509253168085),894482,a181 (a182 (a183 (a205 (a206 (a185 (a186 (a187 (a188 (a189 (a190 (a191 (a192 (a146 (a170 (a113 (a171 (a91 (a172 (a135 (a195 (a92 (a154 (a196 (a127 (a197 (a93 (a198 (a143 (a199 (a94 (a173 (a200 (a136 (a201 (a95 (a202 (a150 (a207 (a104 (a203 (a407 (a174 (a97 (a177 (a137 (a204 (a98 [])))))))))))))))))))))))))))))))))))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step38 : link row38 state38 state39 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step39 : link row39 state39 state40 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step38
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step39
