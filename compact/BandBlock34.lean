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
namespace R34
def a0 (xs : List Step) : List Step := ⟨1,977844,(16,2385709052717054462479)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,976049,(17,2344696442072300532067)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974360,(18,2303127506925584912986)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,972765,(19,2264060699166358651225)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971254,(20,2226825104949419254607)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,969819,(21,2191646656457582800979)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968453,(22,2157940010542736615470)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967150,(23,2125949086731440196053)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,965903,(24,2095122685386684793139)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,964709,(25,2065794366120511786149)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,963563,(26,2037407090808085514442)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,962462,(27,2010135585914703419776)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,961402,(28,1984049612332003744150)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,960380,(29,1958698270485348837882)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,959394,(30,1934203217564937137250)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,958441,(31,1910727035668567603328)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,957519,(32,1887788871704961731126)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,956627,(33,1865603204070478675999)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,955762,(34,1844251496715973266376)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,954923,(35,1823337288396214971133)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,954108,(36,1803019887509898910121)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,953316,(37,1783424443472383208891)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,952546,(38,1764196864855831227780)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,951796,(39,1745462301075601092339)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,951066,(40,1727389752724966158757)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,949661,(42,1692204062301154436239)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,948323,(44,1658845469842885577044)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,947047,(46,1626799505481965608527)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,945826,(48,1596266318301107673888)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,944657,(50,1566998077994388044744)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,943535,(52,1538688647129802064459)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,942991,(53,1524962076160630677134)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,941933,(55,1498391035236542715673)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,940418,(58,1460213522536681583391)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,938982,(61,1423782320947425198129)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,937617,(64,1389259555840415528887)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,936743,(66,1366996043758092182338)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,935896,(68,1345550872684781744368)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,934672,(71,1314309300951544787206)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,933886,(73,1294334959870577272314)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,933121,(75,1274744107164103931237)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,932377,(77,1255803107101759369669)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,931653,(79,1237198284067929719930)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,930948,(81,1219191267117043705008)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,929922,(84,1192776051149904815979)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,928612,(88,1159067422517937799151)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,927669,(91,1134650214045366389940)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,926461,(95,1103404407965195204425)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,925588,(98,1080849994316361207373)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,924743,(101,1058794067428278637948)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,923390,(106,1023544663693764518626)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,922609,(109,1003210848812377088603)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,921851,(112,983256722015982387559)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,921113,(115,963957842735501190619)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,919694,(121,927517479077328677441)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,918788,(125,904617533230590176788)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,917484,(131,872441954783778939915)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,916648,(135,852282245108863457588)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,915837,(139,832789520817665590018)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,914475,(146,800903289846463022521)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,913726,(150,783718656597178373516)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,912288,(158,751366502667389098563)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,911428,(163,732374513956163257177)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,909944,(172,700471717256707932544)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,908539,(181,671149893986856248178)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,907060,(191,641356315140482972351)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,905658,(201,613994312482705508827)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,904851,(207,598660376570500715268)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,903433,(218,572353256105985832555)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,902690,(224,558897902106422284510)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,901263,(236,533741255361081881204)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,900465,(243,520123801479690635296)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,899044,(256,496451637253698664682)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,898310,(263,484488062349429082804)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,896899,(277,462196739335677282527)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,896126,(285,450349380016589446010)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,894734,(300,429471971965188863784)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,893933,(309,417871184332260835595)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,892566,(325,398586554973902374643)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,891109,(343,378776322155229588520)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,890334,(353,368509231339949973673)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,888920,(372,350500005516137237941)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,887511,(392,333155054222944314075)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,886044,(414,315825024462770759449)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,884654,(436,300095181518163568700)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,883219,(460,284476382937428171892)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,881044,(499,261996970257368330657)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,879638,(526,248250632705438500280)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,878209,(555,234810113819301470428)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,876809,(585,222223893196255568289)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,875395,(617,210014236994557706494)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,873973,(651,198327061387314774919)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,872587,(686,187412698804693532713)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,870444,(744,171492539678728531786)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,869064,(784,161774436472029446545)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,865554,(448,292111179548969258691)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨2,862731,(499,261996970257368330657)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨2,859955,(555,234810113819301470428)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨2,857200,(617,210014236994557706494)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨2,854450,(686,187412698804693532713)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨2,851000,(784,161774436472029446545)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨3,846732,(617,210014236994557706494)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨3,844016,(686,187412698804693532713)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨3,841943,(744,171492539678728531786)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨3,838551,(850,147732198341163118023)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨4,833311,(784,161774436472029446545)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨4,829693,(920,134950266032765401792)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,941418,(56,1485391012447214048283)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,920394,(118,945368375476157603571)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,950355,(41,1709589322318819520374)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,939931,(59,1447862203479355344513)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,910758,(167,717944432323028968351)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,924194,(103,1044562664610643202431)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,912998,(154,767209411419863311434)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,948984,(43,1675400389083587552683)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,929259,(86,1175650272625040703249)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,907789,(186,656000869635633836351)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,882474,(473,276613534250917465702)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,915245,(142,818886944842316356622)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,938519,(62,1412053757472821290623)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,918128,(128,888410804087200153057)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨2,864131,(473,276613534250917465702)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨2,866938,(425,307792533629256083641)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,947678,(45,1642627876542824864232)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨2,852351,(744,171492539678728531786)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,909311,(176,687256462525373041749)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,906350,(196,627379002001914963001)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,927058,(93,1118921401234693294444)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,861354,(526,248250632705438500280)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,904197,(212,586332222218116707926)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨3,836543,(920,134950266032765401792)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,901967,(230,546079923190207954080)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,935482,(69,1334989975927782208184)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨3,848099,(585,222223893196255568289)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,945236,(49,1581398028763612012381)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨2,858584,(585,222223893196255568289)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,899800,(249,508921160820098003158)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,897595,(270,473140263302475462395)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨2,855807,(651,198327061387314774919)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,871865,(705,181937342141910725904)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,895374,(293,438989305400888164855)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,891828,(334,388417142308274104975)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨4,831273,(850,147732198341163118023)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,893241,(317,407988567634962761236)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,889655,(362,359821348296574891689)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,886767,(403,324276132565171662091)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨3,840608,(784,161774436472029446545)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,888206,(382,341634111589091363946)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,883927,(448,292111179548969258691)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,885340,(425,307792533629256083641)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,881804,(485,269639439165740367273)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨3,845356,(651,198327061387314774919)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,880357,(512,255188551844296477980)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,878938,(540,241555759787135747115)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,877499,(570,228348142014683550057)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,876092,(601,215966126527003576585)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,874674,(634,204029623795927487217)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,873291,(668,192908212117561779795)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨2,853743,(705,181937342141910725904)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,871163,(724,176711451104928216387)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,869744,(764,166516273068290113035)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨2,850286,(806,156872052242829229326)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨2,864861,(460,284476382937428171892)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨2,866267,(436,300095181518163568700)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨4,834635,(744,171492539678728531786)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨2,867627,(414,315825024462770759449)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨2,863475,(485,269639439165740367273)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,843318,(705,181937342141910725904)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨2,862059,(512,255188551844296477980)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨2,860669,(540,241555759787135747115)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨3,839903,(806,156872052242829229326)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨2,859260,(570,228348142014683550057)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨2,857882,(601,215966126527003576585)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨2,856494,(634,204029623795927487217)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨3,837873,(873,143304610324597835035)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,855139,(668,192908212117561779795)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨1,868335,(806,156872052242829229326)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,853055,(724,176711451104928216387)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨1,867659,(827,152372435791850378071)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨2,851666,(764,166516273068290113035)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨1,866938,(850,147732198341163118023)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,866237,(873,143304610324597835035)⟩ :: xs
def a182 (xs : List Step) : List Step := a79 (a80 xs)
def a183 (xs : List Step) : List Step := a85 (a117 xs)
def a184 (xs : List Step) : List Step := a76 (a77 xs)
def a185 (xs : List Step) : List Step := a74 (a75 xs)
def a186 (xs : List Step) : List Step := a72 (a73 xs)
def a187 (xs : List Step) : List Step := a70 (a71 xs)
def a188 (xs : List Step) : List Step := a102 (a103 xs)
def a189 (xs : List Step) : List Step := a68 (a69 xs)
def a190 (xs : List Step) : List Step := a124 (a100 xs)
def a191 (xs : List Step) : List Step := a66 (a67 xs)
def a192 (xs : List Step) : List Step := a93 (a94 xs)
def a193 (xs : List Step) : List Step := a61 (a62 xs)
def a194 (xs : List Step) : List Step := a111 (a63 xs)
def a195 (xs : List Step) : List Step := a59 (a60 xs)
def a196 (xs : List Step) : List Step := a133 (a101 xs)
def a197 (xs : List Step) : List Step := a116 (a65 xs)
def a198 (xs : List Step) : List Step := a91 (a92 xs)
def a199 (xs : List Step) : List Step := a121 (a96 xs)
def a200 (xs : List Step) : List Step := a57 (a58 xs)
def a201 (xs : List Step) : List Step := a104 (a130 xs)
def a202 (xs : List Step) : List Step := a89 (a90 xs)
def a203 (xs : List Step) : List Step := a54 (a55 xs)
def a204 (xs : List Step) : List Step := a52 (a53 xs)
def a205 (xs : List Step) : List Step := a122 (a95 xs)
def a206 (xs : List Step) : List Step := a87 (a88 xs)
def a207 (xs : List Step) : List Step := a128 (a97 xs)
def a208 (xs : List Step) : List Step := a50 (a51 xs)
def a209 (xs : List Step) : List Step := a48 (a49 xs)
def a210 (xs : List Step) : List Step := a138 (a99 xs)
def a211 (xs : List Step) : List Step := a83 (a84 xs)
def a212 (xs : List Step) : List Step := a135 (a98 xs)
def a213 (xs : List Step) : List Step := a45 (a46 xs)
def a214 (xs : List Step) : List Step := a125 (a64 xs)
def a215 (xs : List Step) : List Step := a105 (a142 xs)
def a216 (xs : List Step) : List Step := a43 (a44 xs)
def a217 (xs : List Step) : List Step := a120 (a56 xs)
def a218 (xs : List Step) : List Step := a81 (a82 xs)
def a219 (xs : List Step) : List Step := a41 (a42 xs)
def a220 (xs : List Step) : List Step := a39 (a40 xs)
def a221 (xs : List Step) : List Step := a78 (a141 xs)
def a222 (xs : List Step) : List Step := a36 (a37 xs)
def a223 (xs : List Step) : List Step := a150 (a86 xs)
def a224 (xs : List Step) : List Step := a32 (a107 xs)
def a225 (xs : List Step) : List Step := a33 (a110 xs)
def a226 (xs : List Step) : List Step := a30 (a31 xs)
def a227 (xs : List Step) : List Step := a27 (a28 xs)
def a228 (xs : List Step) : List Step := a127 (a47 xs)
def a229 (xs : List Step) : List Step := a34 (a119 xs)
def a230 (xs : List Step) : List Step := a23 (a24 xs)
def a231 (xs : List Step) : List Step := a109 (a25 xs)
def a232 (xs : List Step) : List Step := a21 (a22 xs)
def a233 (xs : List Step) : List Step := a139 (a159 xs)
def a234 (xs : List Step) : List Step := a19 (a20 xs)
def a235 (xs : List Step) : List Step := a114 (a26 xs)
def a236 (xs : List Step) : List Step := a17 (a18 xs)
def a237 (xs : List Step) : List Step := a15 (a16 xs)
def a238 (xs : List Step) : List Step := a13 (a14 xs)
def a239 (xs : List Step) : List Step := a11 (a12 xs)
def a240 (xs : List Step) : List Step := a9 (a10 xs)
def a241 (xs : List Step) : List Step := a132 (a38 xs)
def a242 (xs : List Step) : List Step := a7 (a8 xs)
def a243 (xs : List Step) : List Step := a5 (a6 xs)
def a244 (xs : List Step) : List Step := a146 (a170 xs)
def a245 (xs : List Step) : List Step := a3 (a4 xs)
def a246 (xs : List Step) : List Step := a1 (a2 xs)
def a247 (xs : List Step) : List Step := a134 (a29 xs)
def a248 (xs : List Step) : List Step := a193 (a194 xs)
def a249 (xs : List Step) : List Step := a202 (a198 xs)
def a250 (xs : List Step) : List Step := a195 (a113 xs)
def a251 (xs : List Step) : List Step := a108 (a203 xs)
def a252 (xs : List Step) : List Step := a208 (a204 xs)
def a253 (xs : List Step) : List Step := a205 (a199 xs)
def a254 (xs : List Step) : List Step := a86 (a206 xs)
def a255 (xs : List Step) : List Step := a200 (a118 xs)
def a256 (xs : List Step) : List Step := a126 (a191 xs)
def a257 (xs : List Step) : List Step := a214 (a197 xs)
def a258 (xs : List Step) : List Step := a215 (a106 xs)
def a259 (xs : List Step) : List Step := a209 (a112 xs)
def a260 (xs : List Step) : List Step := a129 (a189 xs)
def a261 (xs : List Step) : List Step := a131 (a187 xs)
def a262 (xs : List Step) : List Step := a219 (a216 xs)
def a263 (xs : List Step) : List Step := a207 (a212 xs)
def a264 (xs : List Step) : List Step := a218 (a211 xs)
def a265 (xs : List Step) : List Step := a137 (a185 xs)
def a266 (xs : List Step) : List Step := a221 (a182 xs)
def a267 (xs : List Step) : List Step := a115 (a213 xs)
def a268 (xs : List Step) : List Step := a136 (a186 xs)
def a269 (xs : List Step) : List Step := a35 (a222 xs)
def a270 (xs : List Step) : List Step := a140 (a184 xs)
def a271 (xs : List Step) : List Step := a148 (a183 xs)
def a272 (xs : List Step) : List Step := a82 (a145 xs)
def a273 (xs : List Step) : List Step := a190 (a196 xs)
def a274 (xs : List Step) : List Step := a81 (a147 xs)
def a275 (xs : List Step) : List Step := a149 (a84 xs)
def a276 (xs : List Step) : List Step := a223 (a152 xs)
def a277 (xs : List Step) : List Step := a226 (a224 xs)
def a278 (xs : List Step) : List Step := a87 (a153 xs)
def a279 (xs : List Step) : List Step := a88 (a154 xs)
def a280 (xs : List Step) : List Step := a146 (a201 xs)
def a281 (xs : List Step) : List Step := a89 (a155 xs)
def a282 (xs : List Step) : List Step := a98 (a99 xs)
def a283 (xs : List Step) : List Step := a90 (a156 xs)
def a284 (xs : List Step) : List Step := a227 (a29 xs)
def a285 (xs : List Step) : List Step := a225 (a229 xs)
def a286 (xs : List Step) : List Step := a91 (a157 xs)
def a287 (xs : List Step) : List Step := a101 (a188 xs)
def a288 (xs : List Step) : List Step := a232 (a230 xs)
def a289 (xs : List Step) : List Step := a38 (a220 xs)
def a290 (xs : List Step) : List Step := a139 (a192 xs)
def a291 (xs : List Step) : List Step := a92 (a233 xs)
def a292 (xs : List Step) : List Step := a236 (a234 xs)
def a293 (xs : List Step) : List Step := a231 (a235 xs)
def a294 (xs : List Step) : List Step := a93 (a160 xs)
def a295 (xs : List Step) : List Step := a104 (a105 xs)
def a296 (xs : List Step) : List Step := a210 (a158 xs)
def a297 (xs : List Step) : List Step := a238 (a237 xs)
def a298 (xs : List Step) : List Step := a95 (a162 xs)
def a299 (xs : List Step) : List Step := a122 (a163 xs)
def a300 (xs : List Step) : List Step := a240 (a239 xs)
def a301 (xs : List Step) : List Step := a121 (a166 xs)
def a302 (xs : List Step) : List Step := a94 (a165 xs)
def a303 (xs : List Step) : List Step := a151 (a102 xs)
def a304 (xs : List Step) : List Step := a167 (a103 xs)
def a305 (xs : List Step) : List Step := a96 (a168 xs)
def a306 (xs : List Step) : List Step := a243 (a242 xs)
def a307 (xs : List Step) : List Step := a128 (a169 xs)
def a308 (xs : List Step) : List Step := a97 (a171 xs)
def a309 (xs : List Step) : List Step := a135 (a172 xs)
def a310 (xs : List Step) : List Step := a246 (a245 xs)
def a311 (xs : List Step) : List Step := a64 (a65 xs)
def a312 (xs : List Step) : List Step := a174 (a130 xs)
def a313 (xs : List Step) : List Step := a173 (a138 xs)
def a314 (xs : List Step) : List Step := a250 (a248 xs)
def a315 (xs : List Step) : List Step := a252 (a251 xs)
def a316 (xs : List Step) : List Step := a254 (a249 xs)
def a317 (xs : List Step) : List Step := a217 (a255 xs)
def a318 (xs : List Step) : List Step := a257 (a256 xs)
def a319 (xs : List Step) : List Step := a260 (a261 xs)
def a320 (xs : List Step) : List Step := a268 (a265 xs)
def a321 (xs : List Step) : List Step := a262 (a267 xs)
def a322 (xs : List Step) : List Step := a143 (a266 xs)
def a323 (xs : List Step) : List Step := a78 (a182 xs)
def a324 (xs : List Step) : List Step := a274 (a272 xs)
def a325 (xs : List Step) : List Step := a275 (a271 xs)
def a326 (xs : List Step) : List Step := a253 (a263 xs)
def a327 (xs : List Step) : List Step := a264 (a183 xs)
def a328 (xs : List Step) : List Step := a276 (a278 xs)
def a329 (xs : List Step) : List Step := a185 (a184 xs)
def a330 (xs : List Step) : List Step := a279 (a281 xs)
def a331 (xs : List Step) : List Step := a228 (a259 xs)
def a332 (xs : List Step) : List Step := a285 (a269 xs)
def a333 (xs : List Step) : List Step := a283 (a286 xs)
def a334 (xs : List Step) : List Step := a284 (a277 xs)
def a335 (xs : List Step) : List Step := a188 (a280 xs)
def a336 (xs : List Step) : List Step := a210 (a273 xs)
def a337 (xs : List Step) : List Step := a187 (a186 xs)
def a338 (xs : List Step) : List Step := a292 (a288 xs)
def a339 (xs : List Step) : List Step := a291 (a294 xs)
def a340 (xs : List Step) : List Step := a287 (a295 xs)
def a341 (xs : List Step) : List Step := a161 (a196 xs)
def a342 (xs : List Step) : List Step := a97 (a282 xs)
def a343 (xs : List Step) : List Step := a164 (a258 xs)
def a344 (xs : List Step) : List Step := a191 (a189 xs)
def a345 (xs : List Step) : List Step := a296 (a190 xs)
def a346 (xs : List Step) : List Step := a299 (a298 xs)
def a347 (xs : List Step) : List Step := a300 (a297 xs)
def a348 (xs : List Step) : List Step := a201 (a105 xs)
def a349 (xs : List Step) : List Step := a241 (a220 xs)
def a350 (xs : List Step) : List Step := a293 (a123 xs)
def a351 (xs : List Step) : List Step := a303 (a304 xs)
def a352 (xs : List Step) : List Step := a301 (a305 xs)
def a353 (xs : List Step) : List Step := a192 (a95 xs)
def a354 (xs : List Step) : List Step := a64 (a197 xs)
def a355 (xs : List Step) : List Step := a307 (a308 xs)
def a356 (xs : List Step) : List Step := a309 (a98 xs)
def a357 (xs : List Step) : List Step := a310 (a306 xs)
def a358 (xs : List Step) : List Step := a56 (a200 xs)
def a359 (xs : List Step) : List Step := a225 (a34 xs)
def a360 (xs : List Step) : List Step := a213 (a47 xs)
def a361 (xs : List Step) : List Step := a244 (a104 xs)
def a362 (xs : List Step) : List Step := a313 (a175 xs)
def a363 (xs : List Step) : List Step := a99 (a158 xs)
def a364 (xs : List Step) : List Step := a231 (a26 xs)
def a365 (xs : List Step) : List Step := a227 (a247 xs)
def a366 (xs : List Step) : List Step := a317 (a314 xs)
def a367 (xs : List Step) : List Step := a318 (a319 xs)
def a368 (xs : List Step) : List Step := a322 (a144 xs)
def a369 (xs : List Step) : List Step := a320 (a270 xs)
def a370 (xs : List Step) : List Step := a83 (a325 xs)
def a371 (xs : List Step) : List Step := a327 (a316 xs)
def a372 (xs : List Step) : List Step := a329 (a323 xs)
def a373 (xs : List Step) : List Step := a328 (a330 xs)
def a374 (xs : List Step) : List Step := a331 (a315 xs)
def a375 (xs : List Step) : List Step := a326 (a336 xs)
def a376 (xs : List Step) : List Step := a333 (a339 xs)
def a377 (xs : List Step) : List Step := a335 (a258 xs)
def a378 (xs : List Step) : List Step := a340 (a106 xs)
def a379 (xs : List Step) : List Step := a289 (a321 xs)
def a380 (xs : List Step) : List Step := a344 (a337 xs)
def a381 (xs : List Step) : List Step := a334 (a332 xs)
def a382 (xs : List Step) : List Step := a345 (a341 xs)
def a383 (xs : List Step) : List Step := a347 (a338 xs)
def a384 (xs : List Step) : List Step := a192 (a253 xs)
def a385 (xs : List Step) : List Step := a342 (a100 xs)
def a386 (xs : List Step) : List Step := a302 (a346 xs)
def a387 (xs : List Step) : List Step := a47 (a259 xs)
def a388 (xs : List Step) : List Step := a188 (a348 xs)
def a389 (xs : List Step) : List Step := a353 (a96 xs)
def a390 (xs : List Step) : List Step := a352 (a355 xs)
def a391 (xs : List Step) : List Step := a207 (a282 xs)
def a392 (xs : List Step) : List Step := a264 (a85 xs)
def a393 (xs : List Step) : List Step := a0 (a357 xs)
def a394 (xs : List Step) : List Step := a359 (a269 xs)
def a395 (xs : List Step) : List Step := a249 (a290 xs)
def a396 (xs : List Step) : List Step := a262 (a360 xs)
def a397 (xs : List Step) : List Step := a351 (a361 xs)
def a398 (xs : List Step) : List Step := a312 (a343 xs)
def a399 (xs : List Step) : List Step := a244 (a201 xs)
def a400 (xs : List Step) : List Step := a199 (a263 xs)
def a401 (xs : List Step) : List Step := a358 (a195 xs)
def a402 (xs : List Step) : List Step := a190 (a287 xs)
def a403 (xs : List Step) : List Step := a99 (a273 xs)
def a404 (xs : List Step) : List Step := a211 (a183 xs)
def a405 (xs : List Step) : List Step := a356 (a362 xs)
def a406 (xs : List Step) : List Step := a365 (a277 xs)
def a407 (xs : List Step) : List Step := a324 (a370 xs)
def a408 (xs : List Step) : List Step := a366 (a367 xs)
def a409 (xs : List Step) : List Step := a369 (a368 xs)
def a410 (xs : List Step) : List Step := a372 (a371 xs)
def a411 (xs : List Step) : List Step := a373 (a376 xs)
def a412 (xs : List Step) : List Step := a321 (a374 xs)
def a413 (xs : List Step) : List Step := a290 (a375 xs)
def a414 (xs : List Step) : List Step := a151 (a377 xs)
def a415 (xs : List Step) : List Step := a381 (a379 xs)
def a416 (xs : List Step) : List Step := a385 (a378 xs)
def a417 (xs : List Step) : List Step := a387 (a315 xs)
def a418 (xs : List Step) : List Step := a388 (a106 xs)
def a419 (xs : List Step) : List Step := a354 (a380 xs)
def a420 (xs : List Step) : List Step := a332 (a349 xs)
def a421 (xs : List Step) : List Step := a382 (a351 xs)
def a422 (xs : List Step) : List Step := a384 (a391 xs)
def a423 (xs : List Step) : List Step := a383 (a293 xs)
def a424 (xs : List Step) : List Step := a392 (a316 xs)
def a425 (xs : List Step) : List Step := a386 (a390 xs)
def a426 (xs : List Step) : List Step := a334 (a394 xs)
def a427 (xs : List Step) : List Step := a338 (a350 xs)
def a428 (xs : List Step) : List Step := a289 (a396 xs)
def a429 (xs : List Step) : List Step := a192 (a326 xs)
def a430 (xs : List Step) : List Step := a397 (a398 xs)
def a431 (xs : List Step) : List Step := a399 (a343 xs)
def a432 (xs : List Step) : List Step := a342 (a190 xs)
def a433 (xs : List Step) : List Step := a188 (a201 xs)
def a434 (xs : List Step) : List Step := a358 (a314 xs)
def a435 (xs : List Step) : List Step := a402 (a348 xs)
def a436 (xs : List Step) : List Step := a296 (a273 xs)
def a437 (xs : List Step) : List Step := a405 (a363 xs)
def a438 (xs : List Step) : List Step := a320 (a184 xs)
def a439 (xs : List Step) : List Step := a206 (a395 xs)
def a440 (xs : List Step) : List Step := a409 (a407 xs)
def a441 (xs : List Step) : List Step := a412 (a408 xs)
def a442 (xs : List Step) : List Step := a389 (a416 xs)
def a443 (xs : List Step) : List Step := a415 (a417 xs)
def a444 (xs : List Step) : List Step := a419 (a410 xs)
def a445 (xs : List Step) : List Step := a411 (a94 xs)
def a446 (xs : List Step) : List Step := a372 (a424 xs)
def a447 (xs : List Step) : List Step := a371 (a413 xs)
def a448 (xs : List Step) : List Step := a311 (a380 xs)
def a449 (xs : List Step) : List Step := a366 (a318 xs)
def a450 (xs : List Step) : List Step := a393 (a383 xs)
def a451 (xs : List Step) : List Step := a375 (a414 xs)
def a452 (xs : List Step) : List Step := a421 (a431 xs)
def a453 (xs : List Step) : List Step := a306 (a423 xs)
def a454 (xs : List Step) : List Step := a384 (a432 xs)
def a455 (xs : List Step) : List Step := a433 (a258 xs)
def a456 (xs : List Step) : List Step := a400 (a382 xs)
def a457 (xs : List Step) : List Step := a425 (a356 xs)
def a458 (xs : List Step) : List Step := a422 (a435 xs)
def a459 (xs : List Step) : List Step := a429 (a403 xs)
def a460 (xs : List Step) : List Step := a404 (a316 xs)
def a461 (xs : List Step) : List Step := a373 (a333 xs)
def a462 (xs : List Step) : List Step := a280 (a343 xs)
def a463 (xs : List Step) : List Step := a270 (a368 xs)
def a464 (xs : List Step) : List Step := a386 (a352 xs)
def a465 (xs : List Step) : List Step := a341 (a430 xs)
def a466 (xs : List Step) : List Step := a428 (a209 xs)
def a467 (xs : List Step) : List Step := a259 (a315 xs)
def a468 (xs : List Step) : List Step := a426 (a379 xs)
def a469 (xs : List Step) : List Step := a255 (a314 xs)
def a470 (xs : List Step) : List Step := a297 (a427 xs)
def a471 (xs : List Step) : List Step := a406 (a420 xs)
def a472 (xs : List Step) : List Step := a438 (a323 xs)
def a473 (xs : List Step) : List Step := a151 (a335 xs)
def a474 (xs : List Step) : List Step := a407 (a411 xs)
def a475 (xs : List Step) : List Step := a408 (a440 xs)
def a476 (xs : List Step) : List Step := a446 (a442 xs)
def a477 (xs : List Step) : List Step := a443 (a366 xs)
def a478 (xs : List Step) : List Step := a415 (a374 xs)
def a479 (xs : List Step) : List Step := a186 (a410 xs)
def a480 (xs : List Step) : List Step := a349 (a441 xs)
def a481 (xs : List Step) : List Step := a413 (a377 xs)
def a482 (xs : List Step) : List Step := a454 (a378 xs)
def a483 (xs : List Step) : List Step := a458 (a106 xs)
def a484 (xs : List Step) : List Step := a459 (a418 xs)
def a485 (xs : List Step) : List Step := a436 (a414 xs)
def a486 (xs : List Step) : List Step := a421 (a462 xs)
def a487 (xs : List Step) : List Step := a450 (a364 xs)
def a488 (xs : List Step) : List Step := a468 (a417 xs)
def a489 (xs : List Step) : List Step := a383 (a350 xs)
def a490 (xs : List Step) : List Step := a447 (a455 xs)
def a491 (xs : List Step) : List Step := a473 (a343 xs)
def a492 (xs : List Step) : List Step := a367 (a440 xs)
def a493 (xs : List Step) : List Step := a448 (a476 xs)
def a494 (xs : List Step) : List Step := a477 (a444 xs)
def a495 (xs : List Step) : List Step := a337 (a410 xs)
def a496 (xs : List Step) : List Step := a420 (a441 xs)
def a497 (xs : List Step) : List Step := a478 (a449 xs)
def a498 (xs : List Step) : List Step := a447 (a418 xs)
def a499 (xs : List Step) : List Step := a374 (a408 xs)
def a500 (xs : List Step) : List Step := a463 (a474 xs)
def a501 (xs : List Step) : List Step := a480 (a369 xs)
def a502 (xs : List Step) : List Step := a413 (a414 xs)
def a503 (xs : List Step) : List Step := a411 (a386 xs)
def a504 (xs : List Step) : List Step := a499 (a409 xs)
def a505 (xs : List Step) : List Step := a492 (a461 xs)
def a506 (xs : List Step) : List Step := a319 (a440 xs)
def a507 (xs : List Step) : List Step := a500 (a464 xs)
def a508 (xs : List Step) : List Step := a474 (a457 xs)
def a509 (xs : List Step) : List Step := a471 (a441 xs)
def a510 (xs : List Step) : List Step := a496 (a472 xs)
def a511 (xs : List Step) : List Step := a506 (a445 xs)
def a512 (xs : List Step) : List Step := a440 (a503 xs)
end R34
open R34 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row34 : Row := ⟨34, 16, 617, 826451, [⟨(16,17207651620564564305358970),999650,a450 (a25 (a26 (a284 (a226 (a32 (a33 (a34 (a269 (a466 (a252 (a203 (a401 (a193 (a63 (a493 [])))))))))))))))⟩,
  ⟨(17,16772363504647735760667251),997820,a450 (a25 (a26 (a334 (a33 (a34 (a269 (a466 (a252 (a203 (a401 (a193 (a63 (a493 [])))))))))))))⟩,
  ⟨(18,16362112172505119665678371),996095,a450 (a25 (a26 (a334 (a33 (a34 (a269 (a466 (a315 (a401 (a193 (a63 (a493 []))))))))))))⟩,
  ⟨(19,15974239117994224070330044),994464,a487 (a334 (a33 (a34 (a269 (a466 (a315 (a401 (a193 (a63 (a493 []))))))))))⟩,
  ⟨(20,15606104046912929037667196),992916,a487 (a426 (a466 (a315 (a401 (a193 (a63 (a493 [])))))))⟩,
  ⟨(21,15255859775357150424743108),991443,a487 (a426 (a466 (a315 (a401 (a248 (a493 []))))))⟩,
  ⟨(22,14921821541700740912505703),990038,a487 (a426 (a428 (a467 (a401 (a248 (a493 []))))))⟩,
  ⟨(23,14602812750583292326338030),988696,a487 (a426 (a428 (a467 (a434 (a493 [])))))⟩,
  ⟨(24,14296010566403879122463231),987410,a487 (a426 (a428 (a467 (a434 (a493 [])))))⟩,
  ⟨(25,14002734837331190125544083),986176,a393 (a423 (a426 (a428 (a467 (a434 (a493 []))))))⟩,
  ⟨(26,13721127757546320094282018),984991,a393 (a423 (a488 (a434 (a493 []))))⟩,
  ⟨(27,13449778125313168789466917),983849,a393 (a423 (a488 (a434 (a419 (a476 [])))))⟩,
  ⟨(28,13189314565824980334376869),982829,a357 (a423 (a488 (a434 (a419 (a476 [])))))⟩,
  ⟨(29,12941865676982835888538620),981769,a357 (a423 (a488 (a434 (a444 (a442 [])))))⟩,
  ⟨(30,12704185024116333963954831),980821,a2 (a245 (a453 (a488 (a56 (a469 (a444 (a442 [])))))))⟩,
  ⟨(31,12476405713681393616060515),979832,a2 (a245 (a453 (a488 (a56 (a469 (a444 (a442 [])))))))⟩,
  ⟨(32,12258880223862554698904188),978947,a245 (a453 (a443 (a56 (a469 (a444 (a442 []))))))⟩,
  ⟨(33,12049228203119749887800753),978021,a245 (a453 (a443 (a56 (a469 (a444 (a442 []))))))⟩,
  ⟨(34,11848902106310860056375592),977191,a4 (a453 (a494 (a442 [])))⟩,
  ⟨(35,11655762925687411718332385),976319,a4 (a453 (a494 (a353 (a199 (a416 [])))))⟩,
  ⟨(36,11469847368002656672562484),975539,a453 (a494 (a353 (a199 (a416 []))))⟩,
  ⟨(37,11290506388996606051142282),974716,a453 (a494 (a384 (a416 [])))⟩,
  ⟨(38,11117475766520765541172544),973978,a6 (a242 (a423 (a494 (a384 (a416 [])))))⟩,
  ⟨(39,10950558429071559337404379),973259,a242 (a489 (a494 (a384 (a416 []))))⟩,
  ⟨(40,10789411488297316170543562),972501,a242 (a489 (a494 (a384 (a416 []))))⟩,
  ⟨(41,10632527001423600287120596),971819,a8 (a489 (a494 (a384 (a416 []))))⟩,
  ⟨(42,10482488570738763382531422),971098,a8 (a489 (a494 (a482 [])))⟩,
  ⟨(43,10335559141655408159765109),970449,a489 (a494 (a482 []))⟩,
  ⟨(44,10194658614491417113089717),969762,a489 (a477 (a257 (a380 (a410 (a482 [])))))⟩,
  ⟨(45,10056703193561063560570510),969144,a10 (a239 (a470 (a477 (a257 (a380 (a410 (a482 [])))))))⟩,
  ⟨(46,9923049288404053150823115),968488,a10 (a239 (a470 (a477 (a257 (a380 (a410 (a482 [])))))))⟩,
  ⟨(48,9667943879335789539660534),967270,a239 (a470 (a443 (a449 (a189 (a495 (a482 []))))))⟩,
  ⟨(49,9546364964700118937409761),966705,a12 (a470 (a497 (a189 (a495 (a482 [])))))⟩,
  ⟨(50,9426925178037732312011931),966103,a12 (a470 (a497 (a189 (a495 (a482 [])))))⟩,
  ⟨(52,9198808959208907920046132),964984,a470 (a497 (a189 (a495 (a422 (a190 (a378 []))))))⟩,
  ⟨(53,9088937881923227426430218),964464,a14 (a237 (a427 (a497 (a189 (a495 (a422 (a190 (a378 []))))))))⟩,
  ⟨(55,8878079352977601627747224),963408,a237 (a427 (a497 (a260 (a495 (a422 (a190 (a378 [])))))))⟩,
  ⟨(56,8775665600799367721195231),962916,a16 (a427 (a497 (a260 (a495 (a422 (a190 (a378 [])))))))⟩,
  ⟨(58,8580027696416091270340562),961917,a427 (a497 (a260 (a495 (a483 []))))⟩,
  ⟨(59,8485441613969718001467413),961410,a427 (a497 (a260 (a495 (a483 []))))⟩,
  ⟨(61,8302308759829514505088698),960463,a18 (a234 (a288 (a350 (a497 (a260 (a495 (a483 [])))))))⟩,
  ⟨(62,8214472398531257792887065),960021,a234 (a288 (a350 (a478 (a408 (a479 (a483 []))))))⟩,
  ⟨(64,8043308962541312982987728),959120,a20 (a288 (a350 (a478 (a408 (a479 (a483 []))))))⟩,
  ⟨(66,7880417255892230775018190),958248,a288 (a350 (a381 (a480 (a479 (a483 [])))))⟩,
  ⟨(68,7723417729655454232988374),957403,a22 (a230 (a350 (a381 (a480 (a479 (a483 []))))))⟩,
  ⟨(69,7648055286417222329393676),956971,a22 (a230 (a350 (a381 (a480 (a479 (a422 (a273 (a418 []))))))))⟩,
  ⟨(71,7500424632284965283346635),956164,a230 (a350 (a381 (a480 (a479 (a422 (a273 (a418 [])))))))⟩,
  ⟨(73,7359417333756606589039814),955380,a24 (a350 (a509 (a479 (a422 (a273 (a418 []))))))⟩,
  ⟨(75,7222739061198636474584259),954617,a350 (a509 (a479 (a422 (a273 (a418 [])))))⟩,
  ⟨(77,7092013748023321009823729),953875,a25 (a235 (a123 (a509 (a479 (a484 [])))))⟩,
  ⟨(79,6965330495961231090139274),953153,a235 (a123 (a509 (a479 (a484 []))))⟩,
  ⟨(81,6843153479178490625456654),952450,a26 (a123 (a509 (a479 (a484 []))))⟩,
  ⟨(84,6668514610563819541355825),951443,a509 (a268 (a410 (a484 [])))⟩,
  ⟨(86,6556682516514255695806012),950811,a28 (a247 (a277 (a496 (a268 (a410 (a484 []))))))⟩,
  ⟨(88,6449876628624387108446522),950137,a28 (a247 (a277 (a510 (a371 (a484 [])))))⟩,
  ⟨(91,6293648282957806911370236),949182,a247 (a277 (a510 (a371 (a484 []))))⟩,
  ⟨(93,6194462997589688254774393),948573,a29 (a277 (a510 (a371 (a192 (a375 (a418 []))))))⟩,
  ⟨(95,6098273628501004728142835),948005,a277 (a510 (a371 (a192 (a375 (a418 [])))))⟩,
  ⟨(98,5959350178626556586171440),947122,a31 (a224 (a510 (a498 [])))⟩,
  ⟨(101,5826160470503645361545904),946292,a224 (a510 (a498 []))⟩,
  ⟨(103,5740868528555432397106813),945718,a224 (a496 (a369 (a323 (a498 []))))⟩,
  ⟨(106,5616655187823800447116314),944954,a496 (a369 (a323 (a498 [])))⟩,
  ⟨(109,5498505299616609251542665),944140,a496 (a369 (a266 (a498 [])))⟩,
  ⟨(112,5384070496145478239342251),943419,a229 (a269 (a501 (a266 (a498 []))))⟩,
  ⟨(115,5274439257432526499086318),942649,a229 (a269 (a501 (a266 (a498 []))))⟩,
  ⟨(118,5169286830603292515042428),941966,a269 (a501 (a266 (a490 [])))⟩,
  ⟨(121,5067870883026942181433677),941236,a269 (a501 (a266 (a490 [])))⟩,
  ⟨(125,4938828768928030698248549),940333,a222 (a501 (a322 (a490 [])))⟩,
  ⟨(128,4845810669321750019480048),939686,a37 (a501 (a322 (a490 [])))⟩,
  ⟨(131,4756255488512570488982529),939034,a480 (a409 (a490 []))⟩,
  ⟨(135,4641103653581393744751600),938201,a379 (a504 (a490 []))⟩,
  ⟨(139,4531849306009200166468853),937394,a220 (a441 (a409 (a218 (a145 (a460 (a413 (a455 [])))))))⟩,
  ⟨(142,4452629266024581382877069),936814,a40 (a441 (a409 (a218 (a145 (a460 (a413 (a455 [])))))))⟩,
  ⟨(146,4351348482744468769093976),936046,a441 (a409 (a218 (a145 (a460 (a481 [])))))⟩,
  ⟨(150,4253858785210768325411524),935301,a42 (a216 (a267 (a504 (a218 (a145 (a460 (a481 [])))))))⟩,
  ⟨(154,4160841183753579095046160),934575,a216 (a267 (a504 (a324 (a460 (a481 [])))))⟩,
  ⟨(158,4071218732175309158484680),933886,a44 (a267 (a504 (a324 (a460 (a481 [])))))⟩,
  ⟨(163,3964006586419410407946253),933020,a267 (a504 (a324 (a460 (a481 []))))⟩,
  ⟨(167,3882358858145866138045250),932353,a213 (a504 (a324 (a211 (a271 (a316 (a481 []))))))⟩,
  ⟨(172,3784090672358594010381836),931550,a46 (a504 (a324 (a211 (a271 (a316 (a481 []))))))⟩,
  ⟨(176,3709405256756007131780660),930887,a46 (a374 (a475 (a316 (a481 []))))⟩,
  ⟨(181,3618901936360783272223344),930112,a374 (a475 (a316 (a481 [])))⟩,
  ⟨(186,3532785329167324207395587),929402,a467 (a475 (a223 (a439 (a375 (a377 [])))))⟩,
  ⟨(191,3450424559600417483393764),928640,a467 (a475 (a223 (a439 (a375 (a377 [])))))⟩,
  ⟨(196,3371865463684625682481928),927940,a49 (a112 (a315 (a475 (a223 (a439 (a451 []))))))⟩,
  ⟨(201,3295871853147718193375676),927245,a112 (a315 (a475 (a223 (a439 (a451 [])))))⟩,
  ⟨(207,3209448501183596010692999),926442,a315 (a475 (a276 (a439 (a451 []))))⟩,
  ⟨(212,3140283639210288188380494),925798,a51 (a204 (a251 (a475 (a276 (a439 (a451 []))))))⟩,
  ⟨(218,3061183654950685609030500),925037,a204 (a251 (a475 (a328 (a88 (a395 (a451 []))))))⟩,
  ⟨(224,2985362476062659027252967),924298,a53 (a251 (a475 (a328 (a88 (a395 (a451 []))))))⟩,
  ⟨(230,2912881647516594324877631),923578,a251 (a475 (a328 (a88 (a395 (a451 [])))))⟩,
  ⟨(236,2844153108272705566475528),922878,a203 (a475 (a328 (a279 (a395 (a451 [])))))⟩,
  ⟨(243,2767433653154778133010705),922090,a55 (a475 (a328 (a279 (a395 (a451 [])))))⟩,
  ⟨(249,2705009495641781631546276),921428,a475 (a373 (a90 (a198 (a502 []))))⟩,
  ⟨(256,2634902747265770000622368),920670,a56 (a469 (a492 (a373 (a90 (a198 (a502 []))))))⟩,
  ⟨(263,2568649015498238435505557),919944,a469 (a492 (a373 (a283 (a198 (a502 [])))))⟩,
  ⟨(270,2505008910702877797842651),919238,a58 (a118 (a314 (a492 (a373 (a283 (a198 (a502 [])))))))⟩,
  ⟨(277,2444673348643207590781331),918509,a58 (a118 (a314 (a505 (a92 (a502 [])))))⟩,
  ⟨(285,2378485935568696282960669),917770,a314 (a505 (a92 (a502 [])))⟩,
  ⟨(293,2315963263053961754004748),917022,a60 (a113 (a248 (a505 (a92 (a290 (a326 (a485 [])))))))⟩,
  ⟨(300,2263375741196291085141824),916351,a60 (a113 (a248 (a505 (a92 (a290 (a326 (a485 [])))))))⟩,
  ⟨(309,2199388770925465228879356),915588,a248 (a505 (a291 (a429 (a485 []))))⟩,
  ⟨(317,2144859006754515168727943),914908,a62 (a194 (a505 (a291 (a429 (a485 [])))))⟩,
  ⟨(325,2093080128617814426445529),914201,a62 (a194 (a505 (a291 (a429 (a485 [])))))⟩,
  ⟨(334,2037595670961810174320575),913463,a194 (a492 (a445 (a326 (a485 []))))⟩,
  ⟨(343,1984551750864492615154871),912753,a63 (a492 (a445 (a326 (a485 []))))⟩,
  ⟨(353,1928615913600717503594545),911973,a492 (a445 (a326 (a382 (a414 []))))⟩,
  ⟨(362,1880599419627797072537529),911302,a354 (a256 (a511 (a326 (a382 (a414 [])))))⟩,
  ⟨(372,1830025764108004698887874),910572,a197 (a256 (a511 (a205 (a162 (a456 (a414 []))))))⟩,
  ⟨(382,1781600641038354951897322),909862,a65 (a256 (a511 (a205 (a162 (a456 (a414 []))))))⟩,
  ⟨(392,1735732855523249699777382),909171,a256 (a511 (a346 (a456 (a414 []))))⟩,
  ⟨(403,1687360516555268675262349),908427,a191 (a511 (a346 (a456 (a414 []))))⟩,
  ⟨(414,1641819624557899778810521),907712,a67 (a511 (a346 (a456 (a491 []))))⟩,
  ⟨(425,1598072424436720261067088),907009,a511 (a346 (a456 (a491 [])))⟩,
  ⟨(436,1556720474626525247096326),906331,a189 (a261 (a512 (a456 (a491 []))))⟩,
  ⟨(448,1513447290176126947753534),905607,a69 (a261 (a512 (a456 (a491 []))))⟩,
  ⟨(460,1472553666223775106967327),904903,a261 (a512 (a301 (a96 (a263 (a382 (a491 []))))))⟩,
  ⟨(473,1430220575994778881765920),904159,a187 (a512 (a301 (a96 (a263 (a382 (a491 []))))))⟩,
  ⟨(485,1393295327574607870530581),903499,a71 (a512 (a301 (a96 (a263 (a486 [])))))⟩,
  ⟨(499,1352024485439911122259564),902737,a512 (a301 (a96 (a263 (a486 []))))⟩,
  ⟨(512,1315847085355421189637812),902057,a186 (a265 (a507 (a263 (a486 []))))⟩,
  ⟨(526,1278571059313972609660856),901342,a73 (a265 (a507 (a263 (a486 []))))⟩,
  ⟨(540,1243350477427864282710102),900646,a265 (a507 (a307 (a97 (a212 (a486 [])))))⟩,
  ⟨(555,1207250519026624451529564),899918,a185 (a507 (a307 (a97 (a212 (a486 [])))))⟩,
  ⟨(570,1172974317573632389513642),899215,a75 (a507 (a307 (a97 (a212 (a486 [])))))⟩,
  ⟨(585,1140573698117159393092002),898531,a507 (a307 (a97 (a212 (a452 []))))⟩,
  ⟨(601,1107517803420472514278421),897778,a507 (a307 (a97 (a212 (a452 []))))⟩,
  ⟨(617,1076293953928050179284127),897124,a77 (a368 (a474 (a425 (a212 (a452 [])))))⟩,
  ⟨(634,1044661105274098034029585),896367,a77 (a368 (a474 (a425 (a212 (a452 [])))))⟩,
  ⟨(651,1014787846019885467073687),895669,a368 (a508 (a452 []))⟩,
  ⟨(668,986163065113313183975727),894989,a266 (a144 (a508 (a452 [])))⟩,
  ⟨(686,957372759689694785518488),894290,a141 (a182 (a144 (a508 (a452 []))))⟩,
  ⟨(705,928747738472749601552795),893571,a182 (a144 (a508 (a173 (a452 []))))⟩,
  ⟨(724,901403755296663483283324),892875,a80 (a144 (a508 (a173 (a452 []))))⟩,
  ⟨(744,874253841974654157395386),892157,a144 (a508 (a173 (a382 (a430 []))))⟩,
  ⟨(764,848317267865902179472422),891462,a508 (a173 (a382 (a430 [])))⟩,
  ⟨(784,823687559589550787966837),890786,a147 (a272 (a370 (a411 (a457 (a173 (a382 (a430 [])))))))⟩,
  ⟨(806,798116944708034209284676),890058,a272 (a370 (a411 (a425 (a437 (a190 (a465 []))))))⟩,
  ⟨(827,774848506115084768082082),889388,a145 (a370 (a411 (a425 (a437 (a190 (a465 []))))))⟩,
  ⟨(850,750642088714516193000511),888670,a370 (a411 (a425 (a437 (a190 (a465 [])))))⟩,
  ⟨(873,727844565397492547395737),887972,a325 (a445 (a176 (a346 (a390 (a437 (a177 (a190 (a465 []))))))))⟩,
  ⟨(920,684341103306774818606363),886604,a271 (a445 (a176 (a178 (a298 (a390 (a437 (a177 (a124 (a179 (a100 (a465 [])))))))))))⟩,
  ⟨(945,662904531693845407678869),885904,a183 (a445 (a176 (a178 (a180 (a162 (a390 (a437 (a177 (a124 (a179 (a100 (a465 []))))))))))))⟩,
  ⟨(997,621671866461217709500597),884472,a117 (a445 (a176 (a178 (a180 (a181 (a390 (a437 (a177 (a124 (a179 (a100 (a465 []))))))))))))⟩]⟩

namespace R35
def a0 (xs : List Step) : List Step := ⟨1,957925,(16,2226553922550095691442)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,956219,(17,2161930283854600095936)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,954613,(18,2100950382590557742163)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,953096,(19,2043128437337116632055)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,951659,(20,1988197034841102766537)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,950295,(21,1935852549958278841851)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,948995,(22,1885838123200132890582)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,947755,(23,1837963944698812628919)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,946570,(24,1792038658957574255841)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,945434,(25,1747916819008716445621)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,944344,(26,1705410558657328171606)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,943296,(27,1664597534431512723891)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,942288,(28,1626098037537629243464)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,941316,(29,1589361146258417059129)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,940378,(30,1554574525188169825056)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,939471,(31,1521272383369591254510)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,938594,(32,1489406139720427571167)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,937745,(33,1459101035055042181422)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,936922,(34,1429992928945372894018)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,936124,(35,1402121383418028417631)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,935348,(36,1375322605464040257788)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,934595,(37,1349822151754911341869)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,933862,(38,1324944626320333383418)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,933149,(39,1301400590411431005806)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,932454,(40,1278417111567108618110)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,931777,(41,1256579982811563108472)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,931117,(42,1235268391182188632295)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,930473,(43,1214898636838239205633)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,929844,(44,1195135358996740156501)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,928629,(46,1157661251526766440176)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,927468,(48,1122585801470404971069)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,926355,(50,1089684436662697212298)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,925287,(52,1058733835434779864089)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,924769,(53,1043848895055949686527)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,923762,(55,1015548529322817865745)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,923272,(56,1001904748980659680254)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,922320,(58,975839116357105093502)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,920953,(61,939268747161750466783)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,919653,(64,905338860672697981770)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,918821,(66,884134392956850254369)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,918015,(68,863821384384280322684)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,916850,(71,835121133238220571762)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,916101,(73,817063178527561055215)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,914665,(77,783127716930741554506)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,913303,(81,751915731916509917752)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,912327,(84,730210237956485442695)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,911080,(88,702985990657336392222)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,910182,(91,683911720315428330895)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,909031,(95,659965190831325342729)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,908200,(98,643065882218256792728)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,907395,(101,626963422853233270900)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,906106,(106,601852642764467279362)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,905363,(109,587732992637394259542)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,903937,(115,561220830582471085370)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,902586,(121,536923147204469113100)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,901723,(125,521846308146361879746)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,900481,(131,500656413793882372660)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,898912,(139,474805352540295386431)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,897614,(146,454152811881440618023)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,896901,(150,443066775828427744991)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,895531,(158,422531143123871643305)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,894711,(163,410461180141181269806)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,893298,(172,390424869170860686664)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,891959,(181,372071202520986690805)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,890549,(191,353460655219479727684)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,889213,(201,336505280000450575772)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,887092,(218,310854020356674389438)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,885025,(236,287358104883302778200)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,882910,(256,264763101412947296467)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,880865,(277,244286411499221733831)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,878801,(300,224914818854372858159)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,876735,(325,206769658080068391402)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,875346,(343,195264093262774326925)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,873259,(372,178922003326738589878)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,871915,(392,169003776310733615600)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,869191,(436,150297479404473811099)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨2,866420,(243,279070604062823316114)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨2,865093,(256,264763101412947296467)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨2,863089,(277,244286411499221733831)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨2,861067,(300,224914818854372858159)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨2,859042,(325,206769658080068391402)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨2,855636,(372,178922003326738589878)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨2,852948,(414,159169643342444554389)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨2,850970,(448,145811040032256790549)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨2,848276,(499,129149203570316497386)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨3,842837,(414,159169643342444554389)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨3,838220,(499,129149203570316497386)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨3,833648,(601,104072167548706298520)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨4,828562,(555,114255830156787478726)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨4,825985,(617,100866001099803348870)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨4,821450,(744,80338443872605119929)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨5,816077,(744,80338443872605119929)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨6,807286,(896,63423099982418869157)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨9,795214,(997,55058558729182189664)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨15,783356,(997,55058558729182189664)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,888444,(207,327042337929733084356)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,870515,(414,159169643342444554389)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,915373,(75,799777412552996148142)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨3,845493,(372,178922003326738589878)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,929230,(45,1176105350068942427528)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,921856,(59,963323402334185872687)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨2,857681,(343,195264093262774326925)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,884264,(243,279070604062823316114)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨3,840882,(448,145811040032256790549)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,886384,(224,302652570484593627624)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,913975,(79,767252247185402742208)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,899684,(135,487370307903719394325)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,920512,(62,927622517592034073946)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨5,812886,(850,67897246722074265121)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,882210,(263,257630924130631195549)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,904640,(112,574123869023833428755)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,926905,(49,1105857668305082688546)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨7,801114,(997,55058558729182189664)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,880128,(285,237200619326115603861)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨3,836276,(540,117949730574843231328)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,878037,(309,218062689973292493288)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,911696,(86,716393479392433937065)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,903253,(118,548789511025473925700)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,906872,(103,616676622593959170341)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,874606,(353,189333676092726244868)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,917621,(69,854077825659806351498)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,896207,(154,432622420081353679827)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,894073,(167,401367773209715611692)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,909600,(93,671733798018584272896)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,901094,(128,511022198583794369239)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,898348,(142,465700521198449970123)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,891244,(186,362540241036697367153)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨2,854319,(392,169003776310733615600)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,892694,(176,382030999448202504746)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,889872,(196,344808172045101702324)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨4,831158,(499,129149203570316497386)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨2,849612,(473,137211358583615623972)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨4,823414,(686,88771042071551850212)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,887821,(212,319521894556464367603)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,885696,(230,294838470661408517500)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,883630,(249,272267063600349244116)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨2,864407,(263,257630924130631195549)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨2,862367,(285,237200619326115603861)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,881528,(270,250770202375695304999)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,868497,(448,145811040032256790549)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨3,844191,(392,169003776310733615600)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,860318,(309,218062689973292493288)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨5,818027,(686,88771042071551850212)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,879411,(293,230494851181414066946)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,876030,(334,200867872871493754168)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,856956,(353,189333676092726244868)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,877377,(317,212289382099934684489)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨11,790535,(997,55058558729182189664)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨3,839541,(473,137211358583615623972)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,873959,(362,184288965828228271389)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,871205,(403,163962478037458458266)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨6,804754,(997,55058558729182189664)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,872577,(382,173854410572840480121)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨5,810996,(920,61259891882324816090)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨3,834947,(570,110752128808742537576)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨2,851650,(436,150297479404473811099)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,869844,(425,154625538330257480251)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨4,829871,(526,121579714635433779014)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨2,865798,(249,272267063600349244116)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨2,863739,(270,250770202375695304999)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨4,827280,(585,107432416685178790006)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨3,846171,(362,184288965828228271389)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨2,861665,(293,230494851181414066946)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨2,858352,(334,200867872871493754168)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨3,841554,(436,150297479404473811099)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨4,824683,(651,94588369871678073816)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨5,814821,(784,75239748065201707055)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨2,859672,(317,212289382099934684489)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨2,856322,(362,184288965828228271389)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨2,853624,(403,163962478037458458266)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨8,797974,(997,55058558729182189664)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨2,854969,(382,173854410572840480121)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨3,837586,(512,125412267838404370223)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨2,867165,(236,287358104883302778200)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,850309,(460,141562326777190123990)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,852291,(425,154625538330257480251)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨5,819288,(651,94588369871678073816)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,848987,(485,133369758460953005952)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨6,808539,(850,67897246722074265121)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨3,843505,(403,163962478037458458266)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨13,786660,(997,55058558729182189664)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨3,844833,(382,173854410572840480121)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨3,840229,(460,141562326777190123990)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨3,842187,(425,154625538330257480251)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨4,822752,(705,85863474314888169445)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨3,838922,(485,133369758460953005952)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨4,831854,(485,133369758460953005952)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨6,806023,(945,59131697316390181697)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,846797,(353,189333676092726244868)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨7,802377,(945,59131697316390181697)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨1,867822,(460,141562326777190123990)⟩ :: xs
def a191 (xs : List Step) : List Step := a65 (a95 xs)
def a192 (xs : List Step) : List Step := a67 (a102 xs)
def a193 (xs : List Step) : List Step := a60 (a61 xs)
def a194 (xs : List Step) : List Step := a58 (a59 xs)
def a195 (xs : List Step) : List Step := a66 (a104 xs)
def a196 (xs : List Step) : List Step := a68 (a109 xs)
def a197 (xs : List Step) : List Step := a54 (a55 xs)
def a198 (xs : List Step) : List Step := a51 (a52 xs)
def a199 (xs : List Step) : List Step := a69 (a113 xs)
def a200 (xs : List Step) : List Step := a49 (a50 xs)
def a201 (xs : List Step) : List Step := a70 (a115 xs)
def a202 (xs : List Step) : List Step := a46 (a47 xs)
def a203 (xs : List Step) : List Step := a106 (a57 xs)
def a204 (xs : List Step) : List Step := a44 (a45 xs)
def a205 (xs : List Step) : List Step := a88 (a89 xs)
def a206 (xs : List Step) : List Step := a72 (a119 xs)
def a207 (xs : List Step) : List Step := a76 (a77 xs)
def a208 (xs : List Step) : List Step := a84 (a98 xs)
def a209 (xs : List Step) : List Step := a41 (a42 xs)
def a210 (xs : List Step) : List Step := a80 (a101 xs)
def a211 (xs : List Step) : List Step := a82 (a83 xs)
def a212 (xs : List Step) : List Step := a96 (a75 xs)
def a213 (xs : List Step) : List Step := a97 (a43 xs)
def a214 (xs : List Step) : List Step := a85 (a103 xs)
def a215 (xs : List Step) : List Step := a39 (a40 xs)
def a216 (xs : List Step) : List Step := a73 (a74 xs)
def a217 (xs : List Step) : List Step := a110 (a53 xs)
def a218 (xs : List Step) : List Step := a91 (a108 xs)
def a219 (xs : List Step) : List Step := a35 (a36 xs)
def a220 (xs : List Step) : List Step := a112 (a93 xs)
def a221 (xs : List Step) : List Step := a33 (a34 xs)
def a222 (xs : List Step) : List Step := a86 (a114 xs)
def a223 (xs : List Step) : List Step := a122 (a62 xs)
def a224 (xs : List Step) : List Step := a31 (a32 xs)
def a225 (xs : List Step) : List Step := a126 (a64 xs)
def a226 (xs : List Step) : List Step := a100 (a37 xs)
def a227 (xs : List Step) : List Step := a29 (a30 xs)
def a228 (xs : List Step) : List Step := a87 (a130 xs)
def a229 (xs : List Step) : List Step := a27 (a28 xs)
def a230 (xs : List Step) : List Step := a128 (a63 xs)
def a231 (xs : List Step) : List Step := a25 (a26 xs)
def a232 (xs : List Step) : List Step := a23 (a24 xs)
def a233 (xs : List Step) : List Step := a132 (a90 xs)
def a234 (xs : List Step) : List Step := a107 (a38 xs)
def a235 (xs : List Step) : List Step := a78 (a137 xs)
def a236 (xs : List Step) : List Step := a21 (a22 xs)
def a237 (xs : List Step) : List Step := a124 (a56 xs)
def a238 (xs : List Step) : List Step := a19 (a20 xs)
def a239 (xs : List Step) : List Step := a79 (a141 xs)
def a240 (xs : List Step) : List Step := a17 (a18 xs)
def a241 (xs : List Step) : List Step := a15 (a16 xs)
def a242 (xs : List Step) : List Step := a81 (a127 xs)
def a243 (xs : List Step) : List Step := a71 (a144 xs)
def a244 (xs : List Step) : List Step := a13 (a14 xs)
def a245 (xs : List Step) : List Step := a123 (a48 xs)
def a246 (xs : List Step) : List Step := a11 (a12 xs)
def a247 (xs : List Step) : List Step := a9 (a10 xs)
def a248 (xs : List Step) : List Step := a7 (a8 xs)
def a249 (xs : List Step) : List Step := a5 (a6 xs)
def a250 (xs : List Step) : List Step := a147 (a94 xs)
def a251 (xs : List Step) : List Step := a92 (a151 xs)
def a252 (xs : List Step) : List Step := a3 (a4 xs)
def a253 (xs : List Step) : List Step := a1 (a2 xs)
def a254 (xs : List Step) : List Step := a136 (a159 xs)
def a255 (xs : List Step) : List Step := a145 (a168 xs)
def a256 (xs : List Step) : List Step := a139 (a173 xs)
def a257 (xs : List Step) : List Step := a174 (a131 xs)
def a258 (xs : List Step) : List Step := a175 (a155 xs)
def a259 (xs : List Step) : List Step := a176 (a142 xs)
def a260 (xs : List Step) : List Step := a153 (a178 xs)
def a261 (xs : List Step) : List Step := a140 (a179 xs)
def a262 (xs : List Step) : List Step := a182 (a148 xs)
def a263 (xs : List Step) : List Step := a183 (a164 xs)
def a264 (xs : List Step) : List Step := a209 (a213 xs)
def a265 (xs : List Step) : List Step := a198 (a217 xs)
def a266 (xs : List Step) : List Step := a221 (a219 xs)
def a267 (xs : List Step) : List Step := a216 (a212 xs)
def a268 (xs : List Step) : List Step := a105 (a204 xs)
def a269 (xs : List Step) : List Step := a121 (a193 xs)
def a270 (xs : List Step) : List Step := a129 (a191 xs)
def a271 (xs : List Step) : List Step := a117 (a197 xs)
def a272 (xs : List Step) : List Step := a230 (a225 xs)
def a273 (xs : List Step) : List Step := a134 (a192 xs)
def a274 (xs : List Step) : List Step := a231 (a229 xs)
def a275 (xs : List Step) : List Step := a135 (a196 xs)
def a276 (xs : List Step) : List Step := a133 (a195 xs)
def a277 (xs : List Step) : List Step := a125 (a194 xs)
def a278 (xs : List Step) : List Step := a99 (a227 xs)
def a279 (xs : List Step) : List Step := a234 (a215 xs)
def a280 (xs : List Step) : List Step := a236 (a232 xs)
def a281 (xs : List Step) : List Step := a138 (a199 xs)
def a282 (xs : List Step) : List Step := a200 (a118 xs)
def a283 (xs : List Step) : List Step := a237 (a203 xs)
def a284 (xs : List Step) : List Step := a116 (a202 xs)
def a285 (xs : List Step) : List Step := a78 (a79 xs)
def a286 (xs : List Step) : List Step := a218 (a92 xs)
def a287 (xs : List Step) : List Step := a240 (a238 xs)
def a288 (xs : List Step) : List Step := a143 (a201 xs)
def a289 (xs : List Step) : List Step := a243 (a206 xs)
def a290 (xs : List Step) : List Step := a244 (a241 xs)
def a291 (xs : List Step) : List Step := a205 (a90 xs)
def a292 (xs : List Step) : List Step := a208 (a214 xs)
def a293 (xs : List Step) : List Step := a247 (a246 xs)
def a294 (xs : List Step) : List Step := a111 (a224 xs)
def a295 (xs : List Step) : List Step := a220 (a94 xs)
def a296 (xs : List Step) : List Step := a81 (a211 xs)
def a297 (xs : List Step) : List Step := a63 (a64 xs)
def a298 (xs : List Step) : List Step := a149 (a73 xs)
def a299 (xs : List Step) : List Step := a152 (a74 xs)
def a300 (xs : List Step) : List Step := a249 (a248 xs)
def a301 (xs : List Step) : List Step := a233 (a142 xs)
def a302 (xs : List Step) : List Step := a150 (a96 xs)
def a303 (xs : List Step) : List Step := a156 (a75 xs)
def a304 (xs : List Step) : List Step := a154 (a228 xs)
def a305 (xs : List Step) : List Step := a253 (a252 xs)
def a306 (xs : List Step) : List Step := a76 (a158 xs)
def a307 (xs : List Step) : List Step := a71 (a72 xs)
def a308 (xs : List Step) : List Step := a77 (a254 xs)
def a309 (xs : List Step) : List Step := a157 (a88 xs)
def a310 (xs : List Step) : List Step := a160 (a89 xs)
def a311 (xs : List Step) : List Step := a161 (a98 xs)
def a312 (xs : List Step) : List Step := a235 (a162 xs)
def a313 (xs : List Step) : List Step := a80 (a163 xs)
def a314 (xs : List Step) : List Step := a148 (a222 xs)
def a315 (xs : List Step) : List Step := a153 (a251 xs)
def a316 (xs : List Step) : List Step := a207 (a136 xs)
def a317 (xs : List Step) : List Step := a145 (a242 xs)
def a318 (xs : List Step) : List Step := a86 (a87 xs)
def a319 (xs : List Step) : List Step := a239 (a210 xs)
def a320 (xs : List Step) : List Step := a91 (a166 xs)
def a321 (xs : List Step) : List Step := a69 (a70 xs)
def a322 (xs : List Step) : List Step := a101 (a255 xs)
def a323 (xs : List Step) : List Step := a82 (a155 xs)
def a324 (xs : List Step) : List Step := a83 (a131 xs)
def a325 (xs : List Step) : List Step := a85 (a164 xs)
def a326 (xs : List Step) : List Step := a112 (a170 xs)
def a327 (xs : List Step) : List Step := a171 (a127 xs)
def a328 (xs : List Step) : List Step := a172 (a114 xs)
def a329 (xs : List Step) : List Step := a56 (a57 xs)
def a330 (xs : List Step) : List Step := a257 (a177 xs)
def a331 (xs : List Step) : List Step := a108 (a260 xs)
def a332 (xs : List Step) : List Step := a93 (a250 xs)
def a333 (xs : List Step) : List Step := a147 (a180 xs)
def a334 (xs : List Step) : List Step := a66 (a67 xs)
def a335 (xs : List Step) : List Step := a226 (a38 xs)
def a336 (xs : List Step) : List Step := a181 (a261 xs)
def a337 (xs : List Step) : List Step := a103 (a262 xs)
def a338 (xs : List Step) : List Step := a165 (a132 xs)
def a339 (xs : List Step) : List Step := a264 (a268 xs)
def a340 (xs : List Step) : List Step := a269 (a223 xs)
def a341 (xs : List Step) : List Step := a265 (a271 xs)
def a342 (xs : List Step) : List Step := a272 (a270 xs)
def a343 (xs : List Step) : List Step := a273 (a275 xs)
def a344 (xs : List Step) : List Step := a280 (a274 xs)
def a345 (xs : List Step) : List Step := a226 (a279 xs)
def a346 (xs : List Step) : List Step := a283 (a277 xs)
def a347 (xs : List Step) : List Step := a207 (a285 xs)
def a348 (xs : List Step) : List Step := a281 (a288 xs)
def a349 (xs : List Step) : List Step := a290 (a287 xs)
def a350 (xs : List Step) : List Step := a245 (a282 xs)
def a351 (xs : List Step) : List Step := a146 (a289 xs)
def a352 (xs : List Step) : List Step := a294 (a266 xs)
def a353 (xs : List Step) : List Step := a286 (a295 xs)
def a354 (xs : List Step) : List Step := a298 (a299 xs)
def a355 (xs : List Step) : List Step := a297 (a191 xs)
def a356 (xs : List Step) : List Step := a300 (a293 xs)
def a357 (xs : List Step) : List Step := a195 (a192 xs)
def a358 (xs : List Step) : List Step := a302 (a303 xs)
def a359 (xs : List Step) : List Step := a194 (a193 xs)
def a360 (xs : List Step) : List Step := a210 (a296 xs)
def a361 (xs : List Step) : List Step := a306 (a308 xs)
def a362 (xs : List Step) : List Step := a292 (a222 xs)
def a363 (xs : List Step) : List Step := a309 (a310 xs)
def a364 (xs : List Step) : List Step := a0 (a305 xs)
def a365 (xs : List Step) : List Step := a48 (a200 xs)
def a366 (xs : List Step) : List Step := a307 (a267 xs)
def a367 (xs : List Step) : List Step := a71 (a206 xs)
def a368 (xs : List Step) : List Step := a211 (a131 xs)
def a369 (xs : List Step) : List Step := a199 (a201 xs)
def a370 (xs : List Step) : List Step := a312 (a239 xs)
def a371 (xs : List Step) : List Step := a140 (a214 xs)
def a372 (xs : List Step) : List Step := a220 (a250 xs)
def a373 (xs : List Step) : List Step := a84 (a311 xs)
def a374 (xs : List Step) : List Step := a318 (a291 xs)
def a375 (xs : List Step) : List Step := a56 (a203 xs)
def a376 (xs : List Step) : List Step := a228 (a205 xs)
def a377 (xs : List Step) : List Step := a316 (a235 xs)
def a378 (xs : List Step) : List Step := a167 (a313 xs)
def a379 (xs : List Step) : List Step := a93 (a94 xs)
def a380 (xs : List Step) : List Step := a319 (a317 xs)
def a381 (xs : List Step) : List Step := a314 (a304 xs)
def a382 (xs : List Step) : List Step := a323 (a324 xs)
def a383 (xs : List Step) : List Step := a198 (a53 xs)
def a384 (xs : List Step) : List Step := a325 (a103 xs)
def a385 (xs : List Step) : List Step := a322 (a81 xs)
def a386 (xs : List Step) : List Step := a327 (a169 xs)
def a387 (xs : List Step) : List Step := a68 (a321 xs)
def a388 (xs : List Step) : List Step := a86 (a328 xs)
def a389 (xs : List Step) : List Step := a91 (a92 xs)
def a390 (xs : List Step) : List Step := a278 (a224 xs)
def a391 (xs : List Step) : List Step := a301 (a218 xs)
def a392 (xs : List Step) : List Step := a82 (a258 xs)
def a393 (xs : List Step) : List Step := a259 (a320 xs)
def a394 (xs : List Step) : List Step := a197 (a329 xs)
def a395 (xs : List Step) : List Step := a108 (a315 xs)
def a396 (xs : List Step) : List Step := a204 (a202 xs)
def a397 (xs : List Step) : List Step := a83 (a330 xs)
def a398 (xs : List Step) : List Step := a326 (a332 xs)
def a399 (xs : List Step) : List Step := a335 (a215 xs)
def a400 (xs : List Step) : List Step := a165 (a233 xs)
def a401 (xs : List Step) : List Step := a150 (a212 xs)
def a402 (xs : List Step) : List Step := a331 (a251 xs)
def a403 (xs : List Step) : List Step := a336 (a85 xs)
def a404 (xs : List Step) : List Step := a263 (a337 xs)
def a405 (xs : List Step) : List Step := a37 (a38 xs)
def a406 (xs : List Step) : List Step := a338 (a184 xs)
def a407 (xs : List Step) : List Step := a276 (a343 xs)
def a408 (xs : List Step) : List Step := a346 (a340 xs)
def a409 (xs : List Step) : List Step := a349 (a344 xs)
def a410 (xs : List Step) : List Step := a339 (a284 xs)
def a411 (xs : List Step) : List Step := a350 (a341 xs)
def a412 (xs : List Step) : List Step := a348 (a351 xs)
def a413 (xs : List Step) : List Step := a352 (a345 xs)
def a414 (xs : List Step) : List Step := a62 (a355 xs)
def a415 (xs : List Step) : List Step := a354 (a358 xs)
def a416 (xs : List Step) : List Step := a347 (a360 xs)
def a417 (xs : List Step) : List Step := a357 (a196 xs)
def a418 (xs : List Step) : List Step := a364 (a356 xs)
def a419 (xs : List Step) : List Step := a367 (a267 xs)
def a420 (xs : List Step) : List Step := a361 (a370 xs)
def a421 (xs : List Step) : List Step := a208 (a371 xs)
def a422 (xs : List Step) : List Step := a139 (a377 xs)
def a423 (xs : List Step) : List Step := a291 (a353 xs)
def a424 (xs : List Step) : List Step := a375 (a359 xs)
def a425 (xs : List Step) : List Step := a365 (a383 xs)
def a426 (xs : List Step) : List Step := a362 (a87 xs)
def a427 (xs : List Step) : List Step := a378 (a385 xs)
def a428 (xs : List Step) : List Step := a374 (a389 xs)
def a429 (xs : List Step) : List Step := a387 (a366 xs)
def a430 (xs : List Step) : List Step := a390 (a266 xs)
def a431 (xs : List Step) : List Step := a210 (a242 xs)
def a432 (xs : List Step) : List Step := a373 (a140 xs)
def a433 (xs : List Step) : List Step := a386 (a392 xs)
def a434 (xs : List Step) : List Step := a391 (a315 xs)
def a435 (xs : List Step) : List Step := a388 (a304 xs)
def a436 (xs : List Step) : List Step := a381 (a363 xs)
def a437 (xs : List Step) : List Step := a380 (a368 xs)
def a438 (xs : List Step) : List Step := a376 (a233 xs)
def a439 (xs : List Step) : List Step := a165 (a301 xs)
def a440 (xs : List Step) : List Step := a320 (a395 xs)
def a441 (xs : List Step) : List Step := a265 (a197 xs)
def a442 (xs : List Step) : List Step := a384 (a148 xs)
def a443 (xs : List Step) : List Step := a264 (a396 xs)
def a444 (xs : List Step) : List Step := a326 (a93 xs)
def a445 (xs : List Step) : List Step := a333 (a94 xs)
def a446 (xs : List Step) : List Step := a400 (a393 xs)
def a447 (xs : List Step) : List Step := a80 (a296 xs)
def a448 (xs : List Step) : List Step := a403 (a404 xs)
def a449 (xs : List Step) : List Step := a405 (a215 xs)
def a450 (xs : List Step) : List Step := a286 (a379 xs)
def a451 (xs : List Step) : List Step := a48 (a282 xs)
def a452 (xs : List Step) : List Step := a281 (a201 xs)
def a453 (xs : List Step) : List Step := a101 (a317 xs)
def a454 (xs : List Step) : List Step := a406 (a90 xs)
def a455 (xs : List Step) : List Step := a227 (a224 xs)
def a456 (xs : List Step) : List Step := a342 (a407 xs)
def a457 (xs : List Step) : List Step := a411 (a408 xs)
def a458 (xs : List Step) : List Step := a120 (a410 xs)
def a459 (xs : List Step) : List Step := a278 (a413 xs)
def a460 (xs : List Step) : List Step := a412 (a415 xs)
def a461 (xs : List Step) : List Step := a418 (a409 xs)
def a462 (xs : List Step) : List Step := a417 (a369 xs)
def a463 (xs : List Step) : List Step := a424 (a414 xs)
def a464 (xs : List Step) : List Step := a426 (a423 xs)
def a465 (xs : List Step) : List Step := a420 (a427 xs)
def a466 (xs : List Step) : List Step := a428 (a379 xs)
def a467 (xs : List Step) : List Step := a416 (a292 xs)
def a468 (xs : List Step) : List Step := a339 (a202 xs)
def a469 (xs : List Step) : List Step := a434 (a372 xs)
def a470 (xs : List Step) : List Step := a435 (a363 xs)
def a471 (xs : List Step) : List Step := a425 (a394 xs)
def a472 (xs : List Step) : List Step := a422 (a437 xs)
def a473 (xs : List Step) : List Step := a433 (a397 xs)
def a474 (xs : List Step) : List Step := a431 (a368 xs)
def a475 (xs : List Step) : List Step := a438 (a353 xs)
def a476 (xs : List Step) : List Step := a419 (a347 xs)
def a477 (xs : List Step) : List Step := a376 (a301 xs)
def a478 (xs : List Step) : List Step := a382 (a432 xs)
def a479 (xs : List Step) : List Step := a439 (a440 xs)
def a480 (xs : List Step) : List Step := a365 (a441 xs)
def a481 (xs : List Step) : List Step := a421 (a222 xs)
def a482 (xs : List Step) : List Step := a384 (a436 xs)
def a483 (xs : List Step) : List Step := a444 (a445 xs)
def a484 (xs : List Step) : List Step := a430 (a399 xs)
def a485 (xs : List Step) : List Step := a334 (a429 xs)
def a486 (xs : List Step) : List Step := a374 (a450 xs)
def a487 (xs : List Step) : List Step := a321 (a366 xs)
def a488 (xs : List Step) : List Step := a451 (a341 xs)
def a489 (xs : List Step) : List Step := a446 (a402 xs)
def a490 (xs : List Step) : List Step := a208 (a85 xs)
def a491 (xs : List Step) : List Step := a354 (a401 xs)
def a492 (xs : List Step) : List Step := a454 (a393 xs)
def a493 (xs : List Step) : List Step := a455 (a266 xs)
def a494 (xs : List Step) : List Step := a319 (a242 xs)
def a495 (xs : List Step) : List Step := a313 (a453 xs)
def a496 (xs : List Step) : List Step := a448 (a185 xs)
def a497 (xs : List Step) : List Step := a458 (a457 xs)
def a498 (xs : List Step) : List Step := a456 (a460 xs)
def a499 (xs : List Step) : List Step := a409 (a459 xs)
def a500 (xs : List Step) : List Step := a256 (a465 xs)
def a501 (xs : List Step) : List Step := a416 (a464 xs)
def a502 (xs : List Step) : List Step := a471 (a359 xs)
def a503 (xs : List Step) : List Step := a474 (a362 xs)
def a504 (xs : List Step) : List Step := a480 (a463 xs)
def a505 (xs : List Step) : List Step := a442 (a470 xs)
def a506 (xs : List Step) : List Step := a462 (a419 xs)
def a507 (xs : List Step) : List Step := a478 (a482 xs)
def a508 (xs : List Step) : List Step := a461 (a484 xs)
def a509 (xs : List Step) : List Step := a429 (a467 xs)
def a510 (xs : List Step) : List Step := a472 (a421 xs)
def a511 (xs : List Step) : List Step := a380 (a382 xs)
def a512 (xs : List Step) : List Step := a139 (a420 xs)
def a513 (xs : List Step) : List Step := a473 (a373 xs)
def a514 (xs : List Step) : List Step := a347 (a447 xs)
def a515 (xs : List Step) : List Step := a414 (a485 xs)
def a516 (xs : List Step) : List Step := a481 (a477 xs)
def a517 (xs : List Step) : List Step := a205 (a469 xs)
def a518 (xs : List Step) : List Step := a468 (a425 xs)
def a519 (xs : List Step) : List Step := a430 (a345 xs)
def a520 (xs : List Step) : List Step := a417 (a487 xs)
def a521 (xs : List Step) : List Step := a479 (a398 xs)
def a522 (xs : List Step) : List Step := a490 (a466 xs)
def a523 (xs : List Step) : List Step := a286 (a372 xs)
def a524 (xs : List Step) : List Step := a412 (a491 xs)
def a525 (xs : List Step) : List Step := a493 (a449 xs)
def a526 (xs : List Step) : List Step := a476 (a431 xs)
def a527 (xs : List Step) : List Step := a422 (a494 xs)
def a528 (xs : List Step) : List Step := a497 (a456 xs)
def a529 (xs : List Step) : List Step := a443 (a502 xs)
def a530 (xs : List Step) : List Step := a461 (a459 xs)
def a531 (xs : List Step) : List Step := a506 (a501 xs)
def a532 (xs : List Step) : List Step := a503 (a475 xs)
def a533 (xs : List Step) : List Step := a408 (a498 xs)
def a534 (xs : List Step) : List Step := a468 (a504 xs)
def a535 (xs : List Step) : List Step := a356 (a499 xs)
def a536 (xs : List Step) : List Step := a500 (a513 xs)
def a537 (xs : List Step) : List Step := a509 (a466 xs)
def a538 (xs : List Step) : List Step := a510 (a314 xs)
def a539 (xs : List Step) : List Step := a511 (a421 xs)
def a540 (xs : List Step) : List Step := a518 (a197 xs)
def a541 (xs : List Step) : List Step := a520 (a467 xs)
def a542 (xs : List Step) : List Step := a284 (a457 xs)
def a543 (xs : List Step) : List Step := a515 (a514 xs)
def a544 (xs : List Step) : List Step := a462 (a366 xs)
def a545 (xs : List Step) : List Step := a452 (a419 xs)
def a546 (xs : List Step) : List Step := a516 (a353 xs)
def a547 (xs : List Step) : List Step := a432 (a505 xs)
def a548 (xs : List Step) : List Step := a463 (a357 xs)
def a549 (xs : List Step) : List Step := a526 (a211 xs)
def a550 (xs : List Step) : List Step := a527 (a368 xs)
def a551 (xs : List Step) : List Step := a512 (a495 xs)
def a552 (xs : List Step) : List Step := a507 (a479 xs)
def a553 (xs : List Step) : List Step := a407 (a460 xs)
def a554 (xs : List Step) : List Step := a459 (a528 xs)
def a555 (xs : List Step) : List Step := a499 (a497 xs)
def a556 (xs : List Step) : List Step := a530 (a534 xs)
def a557 (xs : List Step) : List Step := a508 (a529 xs)
def a558 (xs : List Step) : List Step := a461 (a519 xs)
def a559 (xs : List Step) : List Step := a542 (a498 xs)
def a560 (xs : List Step) : List Step := a544 (a501 xs)
def a561 (xs : List Step) : List Step := a535 (a458 xs)
def a562 (xs : List Step) : List Step := a539 (a381 xs)
def a563 (xs : List Step) : List Step := a540 (a548 xs)
def a564 (xs : List Step) : List Step := a541 (a486 xs)
def a565 (xs : List Step) : List Step := a355 (a531 xs)
def a566 (xs : List Step) : List Step := a462 (a549 xs)
def a567 (xs : List Step) : List Step := a476 (a532 xs)
def a568 (xs : List Step) : List Step := a552 (a372 xs)
def a569 (xs : List Step) : List Step := a553 (a536 xs)
def a570 (xs : List Step) : List Step := a528 (a412 xs)
def a571 (xs : List Step) : List Step := a293 (a555 xs)
def a572 (xs : List Step) : List Step := a498 (a500 xs)
def a573 (xs : List Step) : List Step := a344 (a554 xs)
def a574 (xs : List Step) : List Step := a461 (a525 xs)
def a575 (xs : List Step) : List Step := a345 (a570 xs)
def a576 (xs : List Step) : List Step := a340 (a572 xs)
def a577 (xs : List Step) : List Step := a528 (a524 xs)
end R35
open R35 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row35 : Row := ⟨35, 8, 508, 767108, [⟨(16,17399726776471235845895252),999957,a574 (a209 (a43 (a396 (a502 (a62 (a297 (a65 (a334 (a387 (a307 (a216 (a75 (a514 (a84 (a85 (a466 []))))))))))))))))⟩,
  ⟨(17,17009320823116042227409798),998198,a574 (a209 (a43 (a396 (a502 (a414 (a334 (a387 (a307 (a216 (a75 (a514 (a84 (a85 (a466 []))))))))))))))⟩,
  ⟨(18,16641622941100807275398459),996541,a574 (a209 (a43 (a396 (a502 (a543 (a84 (a85 (a466 []))))))))⟩,
  ⟨(19,16292721941437207280549498),994974,a574 (a209 (a43 (a396 (a502 (a543 (a84 (a85 (a466 []))))))))⟩,
  ⟨(20,15963068126387563195217917),993488,a574 (a529 (a543 (a84 (a85 (a466 [])))))⟩,
  ⟨(21,15649863029811461366988122),992076,a574 (a529 (a543 (a522 [])))⟩,
  ⟨(22,15351301339486708092543441),990730,a461 (a430 (a449 (a529 (a543 (a522 [])))))⟩,
  ⟨(23,15064966505046765786624000),989444,a461 (a430 (a449 (a529 (a543 (a522 [])))))⟩,
  ⟨(24,14791993853180850009841435),988213,a557 (a543 (a522 []))⟩,
  ⟨(25,14530372569540085950157260),987033,a557 (a515 (a416 (a522 [])))⟩,
  ⟨(26,14277881354722905098747737),985899,a557 (a515 (a416 (a522 [])))⟩,
  ⟨(27,14036053122724345223906551),984808,a557 (a414 (a66 (a192 (a429 (a416 (a522 []))))))⟩,
  ⟨(28,13802905446414844932937910),983756,a557 (a414 (a66 (a192 (a537 []))))⟩,
  ⟨(29,13577132878668265229825691),982742,a557 (a414 (a66 (a192 (a537 []))))⟩,
  ⟨(30,13360013442422927244203594),981762,a557 (a414 (a357 (a537 [])))⟩,
  ⟨(31,13149158785957433182224037),980815,a557 (a414 (a357 (a537 [])))⟩,
  ⟨(32,12945819355420888002637125),979897,a508 (a468 (a502 (a414 (a357 (a537 [])))))⟩,
  ⟨(33,12748657483256394379527939),979007,a508 (a563 (a537 []))⟩,
  ⟨(34,12556505879740321121356495),978144,a508 (a563 (a537 []))⟩,
  ⟨(35,12370903370300765824078617),977306,a558 (a563 (a537 []))⟩,
  ⟨(36,12189439225612933025226094),976491,a558 (a563 (a537 []))⟩,
  ⟨(37,12014056305365369915872778),975699,a558 (a563 (a509 (a486 [])))⟩,
  ⟨(38,11842166342544502528493456),974927,a558 (a563 (a509 (a486 [])))⟩,
  ⟨(39,11675663603452933994817278),974175,a558 (a540 (a463 (a564 [])))⟩,
  ⟨(40,11512457200930011980634579),973442,a558 (a540 (a463 (a564 [])))⟩,
  ⟨(41,11354191485146990636123212),972727,a558 (a534 (a564 []))⟩,
  ⟨(42,11198778021352993956860560),972029,a558 (a534 (a564 []))⟩,
  ⟨(43,11047837596776543733016978),971347,a556 (a564 [])⟩,
  ⟨(44,10899549105534707359966941),970681,a556 (a564 [])⟩,
  ⟨(45,10755507206858170178962466),970030,a556 (a541 (a374 (a353 [])))⟩,
  ⟨(46,10613453066599474073848466),969392,a556 (a541 (a374 (a353 [])))⟩,
  ⟨(48,10339379120659304696313617),968157,a556 (a417 (a199 (a70 (a366 (a467 (a374 (a353 [])))))))⟩,
  ⟨(49,10206008540698553964396241),967558,a556 (a417 (a199 (a70 (a366 (a467 (a374 (a353 [])))))))⟩,
  ⟨(50,10076209091528957020554489),966971,a556 (a417 (a199 (a70 (a366 (a501 [])))))⟩,
  ⟨(52,9823244731994888433114192),965831,a556 (a560 [])⟩,
  ⟨(53,9699893644685613131808305),965277,a556 (a560 [])⟩,
  ⟨(55,9460717144373897471350450),964199,a530 (a410 (a504 (a560 [])))⟩,
  ⟨(56,9343823063440017447549745),963674,a530 (a410 (a504 (a560 [])))⟩,
  ⟨(58,9116858256448499387497069),962651,a530 (a410 (a365 (a341 (a463 (a560 [])))))⟩,
  ⟨(59,9006975801951699464695120),962251,a305 (a535 (a410 (a488 (a463 (a560 [])))))⟩,
  ⟨(61,8797268564417803255389328),961281,a305 (a535 (a410 (a488 (a463 (a560 [])))))⟩,
  ⟨(62,8695779725776163757320815),960808,a305 (a535 (a410 (a488 (a463 (a531 [])))))⟩,
  ⟨(64,8499629221155168424681061),959979,a2 (a252 (a535 (a410 (a488 (a463 (a531 []))))))⟩,
  ⟨(66,8312341055594723986479071),959084,a2 (a252 (a561 (a488 (a463 (a531 [])))))⟩,
  ⟨(68,8134129255255508386121375),958307,a252 (a561 (a488 (a375 (a194 (a269 (a414 (a531 [])))))))⟩,
  ⟨(69,8047500609512414640922243),957883,a252 (a561 (a488 (a375 (a194 (a269 (a414 (a531 [])))))))⟩,
  ⟨(71,7879387879127012074475565),957139,a4 (a561 (a488 (a375 (a194 (a340 (a565 []))))))⟩,
  ⟨(73,7720022950760601771505056),956334,a4 (a561 (a411 (a375 (a194 (a340 (a565 []))))))⟩,
  ⟨(75,7564613486044438986168249),955631,a561 (a411 (a375 (a194 (a340 (a565 [])))))⟩,
  ⟨(77,7417753529600903603004022),954869,a561 (a411 (a283 (a194 (a340 (a565 [])))))⟩,
  ⟨(79,7275231250025748261731254),954205,a6 (a248 (a571 (a565 [])))⟩,
  ⟨(81,7138885153718378653742176),953482,a6 (a248 (a571 (a565 [])))⟩,
  ⟨(84,6943196148256736652551481),952505,a248 (a571 (a63 (a225 (a191 (a531 [])))))⟩,
  ⟨(86,6818862177673179228465799),951825,a248 (a571 (a63 (a225 (a191 (a566 (a464 []))))))⟩,
  ⟨(88,6698602103055698780531400),951233,a8 (a571 (a63 (a225 (a191 (a566 (a464 []))))))⟩,
  ⟨(91,6526009431257335376677778),950335,a571 (a272 (a191 (a566 (a464 []))))⟩,
  ⟨(93,6416415046705488855537341),949708,a571 (a272 (a191 (a566 (a464 []))))⟩,
  ⟨(95,6309829851491677418688344),949095,a571 (a342 (a566 (a464 [])))⟩,
  ⟨(98,6157634102999295069933869),948266,a10 (a246 (a555 (a342 (a566 (a362 (a228 (a423 [])))))))⟩,
  ⟨(101,6012358043398525411447292),947462,a246 (a555 (a342 (a462 (a476 (a503 (a228 (a423 [])))))))⟩,
  ⟨(103,5918478352068566167883744),946960,a12 (a555 (a342 (a462 (a476 (a503 (a228 (a423 [])))))))⟩,
  ⟨(106,5784867269220949056386968),946135,a12 (a555 (a342 (a462 (a567 []))))⟩,
  ⟨(109,5656419825849289554185036),945393,a555 (a342 (a462 (a567 [])))⟩,
  ⟨(112,5533960928309609948336019),944671,a14 (a241 (a287 (a344 (a459 (a497 (a342 (a276 (a192 (a196 (a369 (a567 [])))))))))))⟩,
  ⟨(115,5416663416543915860670497),943969,a241 (a287 (a344 (a459 (a497 (a342 (a276 (a273 (a196 (a369 (a567 []))))))))))⟩,
  ⟨(118,5304393514651240026087659),943231,a241 (a287 (a344 (a459 (a497 (a342 (a276 (a273 (a196 (a369 (a567 []))))))))))⟩,
  ⟨(121,5196978491254478874785154),942566,a16 (a287 (a573 (a369 (a567 []))))⟩,
  ⟨(125,5060272735479074780496851),941688,a287 (a573 (a369 (a419 (a316 (a285 (a532 []))))))⟩,
  ⟨(128,4961856824376049109914556),941060,a18 (a238 (a573 (a369 (a419 (a316 (a285 (a532 [])))))))⟩,
  ⟨(131,4867634809876895337450407),940398,a18 (a238 (a573 (a369 (a419 (a377 (a79 (a532 [])))))))⟩,
  ⟨(135,4747560285487559183379403),939588,a238 (a573 (a545 (a377 (a79 (a532 [])))))⟩,
  ⟨(139,4633431220020939860940302),938850,a573 (a545 (a422 (a79 (a532 []))))⟩,
  ⟨(142,4551227050979065760220480),938241,a573 (a545 (a422 (a79 (a532 []))))⟩,
  ⟨(146,4446058718328362489742954),937494,a22 (a232 (a274 (a554 (a545 (a422 (a79 (a474 (a481 (a475 [])))))))))⟩,
  ⟨(150,4345896232094808095378342),936769,a232 (a274 (a554 (a545 (a550 (a481 (a475 []))))))⟩,
  ⟨(154,4249582118106084812721383),936063,a24 (a274 (a554 (a545 (a550 (a481 (a475 []))))))⟩,
  ⟨(158,4157934676860627584044050),935376,a274 (a554 (a545 (a550 (a546 []))))⟩,
  ⟨(163,4048413889256595841754205),934572,a229 (a554 (a348 (a419 (a550 (a546 [])))))⟩,
  ⟨(167,3964707373178441160486091),933883,a229 (a554 (a348 (a419 (a550 (a546 [])))))⟩,
  ⟨(172,3865228782107476280239743),933124,a554 (a348 (a289 (a267 (a550 (a546 [])))))⟩,
  ⟨(176,3789043270333765598226020),932509,a227 (a413 (a528 (a348 (a289 (a267 (a472 (a546 [])))))))⟩,
  ⟨(181,3697947867502294680222347),931788,a30 (a413 (a528 (a348 (a289 (a267 (a472 (a546 [])))))))⟩,
  ⟨(186,3611648545414090591799562),931016,a30 (a413 (a570 (a267 (a472 (a546 [])))))⟩,
  ⟨(191,3528652834541549931165853),930301,a413 (a570 (a267 (a472 (a516 (a523 [])))))⟩,
  ⟨(196,3448885238725473115097552),929671,a32 (a266 (a575 (a267 (a472 (a516 (a523 []))))))⟩,
  ⟨(201,3373969641355154737719173),928960,a32 (a266 (a575 (a267 (a538 (a477 (a523 []))))))⟩,
  ⟨(207,3286911171699779149952913),928161,a266 (a575 (a149 (a267 (a538 (a477 (a523 []))))))⟩,
  ⟨(212,3218148696422630582436954),927551,a34 (a219 (a575 (a149 (a267 (a538 (a477 (a523 [])))))))⟩,
  ⟨(218,3138918252057355412630333),926795,a219 (a575 (a149 (a216 (a401 (a538 (a477 (a523 [])))))))⟩,
  ⟨(224,3063504187002904626833586),926090,a36 (a575 (a149 (a216 (a401 (a538 (a477 (a523 [])))))))⟩,
  ⟨(230,2991471925619851917627932),925375,a575 (a149 (a216 (a401 (a538 (a376 (a391 (a251 (a372 []))))))))⟩,
  ⟨(236,2922962337581457951126235),924707,a37 (a279 (a577 (a538 (a376 (a391 (a251 (a372 [])))))))⟩,
  ⟨(243,2846083397542143123677318),923913,a279 (a577 (a538 (a376 (a391 (a251 (a372 []))))))⟩,
  ⟨(249,2783888913297967652285495),923282,a38 (a215 (a577 (a538 (a376 (a469 [])))))⟩,
  ⟨(256,2714388631228078919584280),922556,a215 (a577 (a510 (a381 (a517 []))))⟩,
  ⟨(263,2647815244656072789602399),921850,a40 (a577 (a510 (a381 (a517 []))))⟩,
  ⟨(270,2584603838081561396268180),921139,a577 (a422 (a562 (a517 [])))⟩,
  ⟨(277,2523931086057237509530587),920470,a410 (a457 (a456 (a524 (a422 (a562 (a517 []))))))⟩,
  ⟨(285,2458263844881296682845521),919721,a42 (a213 (a268 (a559 (a422 (a562 (a517 []))))))⟩,
  ⟨(293,2395639625125247600488747),918992,a213 (a268 (a559 (a422 (a562 (a157 (a517 []))))))⟩,
  ⟨(300,2343090495257432604067476),918377,a43 (a268 (a559 (a422 (a562 (a157 (a517 []))))))⟩,
  ⟨(309,2278994314616869985229023),917595,a268 (a559 (a139 (a306 (a77 (a136 (a235 (a562 (a157 (a517 [])))))))))⟩,
  ⟨(317,2224715008627547029498575),916924,a204 (a559 (a139 (a361 (a235 (a562 (a157 (a517 [])))))))⟩,
  ⟨(325,2172979962337238361904616),916291,a45 (a559 (a139 (a361 (a235 (a539 (a436 (a469 [])))))))⟩,
  ⟨(334,2117337942204954171171257),915529,a45 (a559 (a139 (a361 (a235 (a539 (a436 (a469 [])))))))⟩,
  ⟨(343,2064326690158730894137829),914829,a559 (a139 (a361 (a235 (a511 (a373 (a371 (a436 (a469 []))))))))⟩,
  ⟨(353,2008289068714549375103526),914126,a47 (a457 (a498 (a139 (a361 (a312 (a511 (a373 (a371 (a436 (a469 []))))))))))⟩,
  ⟨(362,1960540187516938669347704),913425,a47 (a457 (a498 (a551 (a382 (a373 (a371 (a436 (a469 []))))))))⟩,
  ⟨(372,1909616538315181563268873),912705,a457 (a498 (a551 (a507 (a469 []))))⟩,
  ⟨(382,1860968862475512809803174),912058,a282 (a341 (a533 (a551 (a507 (a469 [])))))⟩,
  ⟨(392,1814986086152136080663614),911340,a282 (a341 (a533 (a551 (a507 (a165 (a469 []))))))⟩,
  ⟨(403,1766808664201744459646322),910624,a50 (a118 (a341 (a533 (a551 (a568 [])))))⟩,
  ⟨(414,1720530493547555298037496),909911,a118 (a341 (a533 (a551 (a568 []))))⟩,
  ⟨(425,1676917402380883963840466),909234,a341 (a533 (a512 (a378 (a453 (a568 [])))))⟩,
  ⟨(436,1635270260361580573422345),908574,a52 (a217 (a271 (a533 (a512 (a378 (a322 (a242 (a568 []))))))))⟩,
  ⟨(448,1591988082066266116454391),907870,a217 (a271 (a533 (a512 (a378 (a322 (a242 (a169 (a568 []))))))))⟩,
  ⟨(460,1550590635770307848850894),907184,a53 (a271 (a533 (a512 (a378 (a322 (a242 (a169 (a568 []))))))))⟩,
  ⟨(473,1508155352362530279394448),906459,a271 (a533 (a512 (a378 (a322 (a242 (a169 (a507 (a521 []))))))))⟩,
  ⟨(485,1470834401715568143608172),905810,a197 (a533 (a139 (a465 (a386 (a507 (a521 []))))))⟩,
  ⟨(499,1429414973791540499336044),905081,a55 (a533 (a139 (a465 (a386 (a507 (a521 []))))))⟩,
  ⟨(512,1392867028336962060251445),904413,a533 (a139 (a465 (a386 (a478 (a505 (a521 []))))))⟩,
  ⟨(526,1355344765347374041720239),903709,a375 (a277 (a576 (a386 (a478 (a505 (a521 []))))))⟩,
  ⟨(540,1319804949792101964551644),903038,a203 (a277 (a576 (a386 (a323 (a83 (a257 (a547 (a521 []))))))))⟩,
  ⟨(555,1283401075149434175199057),902334,a57 (a277 (a576 (a386 (a323 (a83 (a257 (a547 (a521 []))))))))⟩,
  ⟨(570,1248910967141665318671195),901638,a277 (a576 (a433 (a83 (a257 (a547 (a521 []))))))⟩,
  ⟨(585,1216138805995066387194687),900972,a194 (a576 (a433 (a83 (a257 (a547 (a446 (a395 (a398 []))))))))⟩,
  ⟨(601,1182758426126780132573048),900278,a59 (a576 (a433 (a83 (a257 (a547 (a446 (a395 (a398 []))))))))⟩,
  ⟨(617,1151145971704207408529926),899602,a576 (a473 (a547 (a446 (a395 (a398 [])))))⟩,
  ⟨(634,1119203607478561733281215),898901,a193 (a223 (a572 (a473 (a547 (a489 (a398 []))))))⟩,
  ⟨(651,1088891669401829397251514),898230,a61 (a223 (a498 (a536 (a261 (a505 (a489 (a398 [])))))))⟩,
  ⟨(668,1059935899728791757485202),897566,a223 (a498 (a536 (a261 (a505 (a489 (a398 []))))))⟩,
  ⟨(686,1030905540112569025922169),896890,a62 (a498 (a536 (a261 (a505 (a489 (a483 []))))))⟩,
  ⟨(705,1001808473852354997579208),896142,a62 (a498 (a536 (a336 (a505 (a489 (a483 []))))))⟩,
  ⟨(724,974150145929175205995034),895504,a63 (a225 (a270 (a569 (a336 (a325 (a337 (a470 (a489 (a483 [])))))))))⟩,
  ⟨(744,946561823071672442364102),894760,a63 (a225 (a270 (a569 (a448 (a470 (a489 (a483 [])))))))⟩,
  ⟨(764,920286313202003288262761),894083,a225 (a270 (a569 (a448 (a470 (a489 (a483 []))))))⟩,
  ⟨(784,895400660884730959756741),893424,a64 (a270 (a569 (a448 (a470 (a492 (a402 (a483 [])))))))⟩,
  ⟨(806,869404879049692576576192),892715,a270 (a569 (a496 (a470 (a492 (a402 (a483 []))))))⟩,
  ⟨(850,821434105377773257143497),891363,a95 (a569 (a496 (a388 (a154 (a87 (a186 (a130 (a363 (a492 (a331 (a92 (a187 (a151 (a483 []))))))))))))))⟩,
  ⟨(896,776097565674548406134661),890020,a195 (a343 (a460 (a500 (a473 (a84 (a188 (a311 (a496 (a388 (a154 (a87 (a186 (a130 (a363 (a492 (a331 (a92 (a187 (a151 (a483 []))))))))))))))))))))⟩,
  ⟨(920,754195422990605111879865),889349,a104 (a343 (a460 (a500 (a473 (a84 (a188 (a311 (a496 (a388 (a154 (a87 (a186 (a130 (a363 (a492 (a331 (a92 (a187 (a151 (a483 []))))))))))))))))))))⟩,
  ⟨(945,732650187650713636132986),888668,a343 (a460 (a500 (a473 (a84 (a188 (a311 (a496 (a388 (a154 (a87 (a186 (a130 (a363 (a492 (a331 (a92 (a187 (a151 (a189 (a483 []))))))))))))))))))))⟩,
  ⟨(997,691082686860634174034783),887311,a102 (a275 (a460 (a139 (a190 (a465 (a473 (a84 (a188 (a311 (a496 (a388 (a154 (a87 (a186 (a130 (a363 (a492 (a331 (a92 (a187 (a151 (a189 (a483 [])))))))))))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step34 : link row34 state34 state35 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step35 : link row35 state35 state36 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step34
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step35
