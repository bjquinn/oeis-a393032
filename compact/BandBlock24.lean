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
namespace R24
def a0 (xs : List Step) : List Step := ⟨1,953954,(16,82822811357194138553493194142631342431235)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,951443,(17,80920264471405524483411748713730015443284)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,949081,(18,78680148460425920497752625902461108149582)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,946853,(19,76567293017269913022584175025468825297118)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,944744,(20,74565761771887527587622447587795709147837)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,942742,(21,72664774900646785631788782510947801965837)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,940837,(22,70855930830443943051530127554827313734150)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,939020,(23,69130685189896927128538457105664533761904)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,937284,(24,67480738007084258952497369694060457250287)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,935622,(25,65900807740219629682642441994562947518807)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,934028,(26,64385300905645442038521401832110005863690)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,932497,(27,62923332347912620284432143633085032658487)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,931024,(28,61546534836464848165182169745446079647850)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,929604,(29,60223780684895969420291384599965580476656)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,928235,(30,58971723952886225486836777381271717944954)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,926913,(31,57771915912489567331406161662396785753073)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,925634,(32,56622172774674175341916808376144214161470)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,924396,(33,55527810771125161294956839505696354474678)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,923197,(34,54475090934493261690999357371352964107096)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,922035,(35,53466666199678873001562097357659130882035)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,920906,(36,52495926430045419905063293733923583105207)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,919809,(37,51570749474850530123222500472907774275252)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,918744,(38,50670655995785415293889617866332533684739)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,917707,(39,49811496317769279701807694956133715669352)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,916697,(40,48981383084650987224250547858351589653122)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,915713,(41,48176169752295881361899594786017856041186)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,914754,(42,47405193505735852495476145256025376896098)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,913819,(43,46653319963913869530833312443476975604693)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,912906,(44,45933655829178115037744599269207122611405)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,912015,(45,45229410327034006605138286007924001389297)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,911143,(46,44556542744870330076466575866434017920466)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,909459,(48,43264313918132629190360248326980995668130)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,907846,(50,42048564120387274331203189468760788562943)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,906299,(52,40902653008952303871850082593280907369374)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,905549,(53,40354252904077847979555737559617918469729)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,904092,(55,39302268944141643004000162892449735058018)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,903384,(56,38794781786913681093835399980935413184831)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,902007,(58,37825644783971831644757778942430614084744)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,901337,(59,37361165495337887198420194230782882249843)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,900031,(61,36460015376108424568716683691211850497315)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,898154,(64,35194325058932006763074966520022315059515)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,896954,(66,34400183218218976453952781639057073962282)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,895790,(68,33642573872162333065179028320879713473493)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,894110,(71,32566781018752160178627977973466923643581)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,893031,(73,31889150042224898258293052084121168166162)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,891982,(75,31236873659759244312020535602370873531406)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,890962,(77,30614204806392027271497406772160300594087)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,889002,(81,29439511481759906400392905059037168646271)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,887598,(84,28625137281970945832800284407217078109409)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,885804,(88,27600381374133034307491443067940043274258)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,884514,(91,26885347733084489596906518240462402023389)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,882862,(95,25985067540556021074134000444732983597165)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,881669,(98,25349879349663364243318728150950996821412)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,880514,(101,24747237670145236278559776044415595334123)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,878666,(106,23806601490657276642070747422502622060896)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,877600,(109,23276405574823341660043989207757006122854)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,875558,(115,22287297436949334212212679941444687497514)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,873624,(121,21382472662042563462752341330817945727052)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,872390,(125,20818732609072302805384042343093925391838)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,870613,(131,20029312596811316792073302489063552560500)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,868372,(139,19067133504574279408004174215099332908142)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,866519,(146,18300440220797336713459403190509223893537)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,865502,(150,17893870019224636809968436563652326206431)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,863549,(158,17126141489137019358090414557457335455123)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,862380,(163,16682454501300517124677487933709215253568)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,860367,(172,15935550692629969479581619614171682675628)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,858461,(181,15258113035716126117921325215372851410103)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,856456,(191,14568106636272158127682368040956660116991)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,854558,(201,13939274349143933660700253557659691559848)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,853466,(207,13588018033249073523389800130914381151328)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,851547,(218,12987679151443117244101091873469669812311)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,848615,(236,12114198758781030329266148180747651997401)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,847537,(243,11806108932220492259113955217104999225955)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,845619,(256,11273363989320203023357179054397088444775)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,842725,(277,10507398639281088340043880620119363593827)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,839807,(300,9780642554863215126402909758846372662634)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,836890,(325,9096032225544135170363402300709417769947)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,834931,(343,8659591927730647519318180597910277977526)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,831990,(372,8038307930410692268827033717328173924262)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,830097,(392,7658438753897237079948105926879576646353)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,828129,(414,7279464013156589754632876134762708336040)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,826267,(436,6936718137335426288470824224710544405517)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,824344,(460,6596565032689445909794639680912847563703)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,821432,(499,6108951638407298217050896303009458381484)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,817643,(555,5520991228543693847978883687140921461237)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,813887,(617,4987453262795134219161308634623344768221)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,810144,(686,4500462398785616308451946345167916478246)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,807290,(744,4157545909990069361333869833540403933356)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,805454,(784,3949095213859695799440646546374998876503)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,800791,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,797081,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,793369,(555,5520991228543693847978883687140921461237)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,789724,(617,4987453262795134219161308634623344768221)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,786093,(686,4500462398785616308451946345167916478246)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,781542,(784,3949095213859695799440646546374998876503)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,777018,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨2,773418,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,767885,(784,3949095213859695799440646546374998876503)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨3,759903,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨4,750457,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨5,743212,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨6,737344,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨8,728178,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨12,715454,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨21,698256,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,889969,(79,30016851679907613838197051409183172471862)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,850542,(224,12683401710134949140206501678119242734291)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,819553,(526,5810604589585780226621057045053060038760)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,869476,(135,19535416901347485232885376686334837472293)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,899395,(62,36030741573309462794582118178460196566656)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,802628,(850,3646130577933458421091307034512271905356)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨4,753951,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨3,763440,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,876565,(112,22770302904598736964574936695992077248389)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,844627,(263,11005534293448710068875608226550087736914)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,815773,(585,5249968856908010597031783025315326430635)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,908644,(49,42645764169518237127385367781628742715729)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,841682,(285,10242569850352480632314621176307231474256)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,838729,(309,9522763861095722177114321501187396377652)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,886690,(86,28104316589172818064929606573001259047394)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,811991,(651,4735367070601094868598211057798958114464)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,874578,(118,21824153612545694354942357624872010358298)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,879763,(103,24363048286021096473589118893083286007789)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,833888,(353,8434701186100273009446485683348619919443)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨16,706561,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,895222,(69,33274881770941695842367590303248015923262)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,864512,(154,17502263435092534540721851529855629693701)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,861471,(167,16342934095559033477750434870639528079519)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,883679,(93,26427798015587224196474641199456710566656)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨10,721148,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,867567,(142,18732318496683097800769964741189171059742)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,871491,(128,20414794058486013655704019328038523565152)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,857445,(186,14903940424091512966309755459552480143926)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,798940,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,859507,(176,15627411878885752354059011694258906530473)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,823346,(473,6425226325239282573692644543071682653394)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,855495,(196,14247559632761304898526254776230890921439)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨2,783324,(744,4157545909990069361333869833540403933356)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨3,771440,(705,4382525729820235830351221083370663393075)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,852581,(212,13307741414477696601485897895797674125997)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,849565,(230,12391841643742094458878207495640837467247)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,795222,(526,5810604589585780226621057045053060038760)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨5,746671,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨7,734126,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,778801,(850,3646130577933458421091307034512271905356)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,846638,(249,11553163968708050132298007327869341979565)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨2,791555,(585,5249968856908010597031783025315326430635)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨4,757429,(806,3843083507442296029493925087491317281760)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,843663,(270,10750177093714395593110498203346549281674)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,809182,(705,4382525729820235830351221083370663393075)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨2,787885,(651,4735367070601094868598211057798958114464)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,835896,(334,8872841948661224479841306552210794881000)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,840670,(293,9989723385633971300465753039908944195936)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,837797,(317,9304450914931999154774944842209187888792)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,804485,(806,3843083507442296029493925087491317281760)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,832976,(362,8242282138834141564066258533270919944835)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,829099,(403,7464576608764804866428825238044375537125)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,831031,(382,7843579615644921211260431271836973065448)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨3,765192,(850,3646130577933458421091307034512271905356)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,827185,(425,7104104193136517315740385028968134503662)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,825292,(448,6761994670585603655849383857129202609278)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨2,775221,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,822449,(485,6275298905699836430179883554199613321089)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨6,740776,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,820514,(512,5961372295482823606521264820859250019571)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,818617,(540,5667656835144600505465407582423856955202)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨14,710675,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨9,724459,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,769636,(744,4157545909990069361333869833540403933356)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,816695,(570,5381901803688900672153240443974330294008)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,814817,(601,5115211933114412760199564459000241263280)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,812925,(634,4857956400126589341710728135586380991275)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨8,731568,(896,3459996811506623219421166061124060543331)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,811081,(668,4618794761183121517761421548503886141974)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,808247,(724,4269822568649366747527014965387286485820)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,785160,(705,4382525729820235830351221083370663393075)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨3,761675,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,806360,(764,4051024031942470126234644443104682217166)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,780603,(806,3843083507442296029493925087491317281760)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,803586,(827,3746305219201136490788475772889056770396)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨1,801697,(873,3550553803061352296605268491964233646194)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,799872,(920,3369777278360677746698070078583178613040)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨4,755680,(850,3646130577933458421091307034512271905356)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨19,701301,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨1,797997,(971,3192656976578849010040604985131227109548)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨5,748384,(850,3646130577933458421091307034512271905356)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨4,752207,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨11,718166,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,796156,(512,5961372295482823606521264820859250019571)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,794315,(540,5667656835144600505465407582423856955202)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,792450,(570,5381901803688900672153240443974330294008)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨3,766962,(806,3843083507442296029493925087491317281760)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨2,790627,(601,5115211933114412760199564459000241263280)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨5,744945,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨2,788792,(634,4857956400126589341710728135586380991275)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨2,787002,(668,4618794761183121517761421548503886141974)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,784252,(724,4269822568649366747527014965387286485820)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨6,739063,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,782421,(764,4051024031942470126234644443104682217166)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨2,779730,(827,3746305219201136490788475772889056770396)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨13,712968,(997,3109347741144298042666457564502070955916)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨3,772356,(686,4500462398785616308451946345167916478246)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,758341,(784,3949095213859695799440646546374998876503)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨2,777897,(873,3550553803061352296605268491964233646194)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨2,776126,(920,3369777278360677746698070078583178613040)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨9,726148,(945,3280949164286321260464817161544848412199)⟩ :: xs
def a206 (xs : List Step) : List Step := a71 (a72 xs)
def a207 (xs : List Step) : List Step := a68 (a69 xs)
def a208 (xs : List Step) : List Step := a70 (a106 xs)
def a209 (xs : List Step) : List Step := a73 (a114 xs)
def a210 (xs : List Step) : List Step := a74 (a117 xs)
def a211 (xs : List Step) : List Step := a75 (a118 xs)
def a212 (xs : List Step) : List Step := a63 (a64 xs)
def a213 (xs : List Step) : List Step := a61 (a62 xs)
def a214 (xs : List Step) : List Step := a77 (a123 xs)
def a215 (xs : List Step) : List Step := a57 (a58 xs)
def a216 (xs : List Step) : List Step := a108 (a60 xs)
def a217 (xs : List Step) : List Step := a111 (a99 xs)
def a218 (xs : List Step) : List Step := a54 (a55 xs)
def a219 (xs : List Step) : List Step := a87 (a88 xs)
def a220 (xs : List Step) : List Step := a52 (a53 xs)
def a221 (xs : List Step) : List Step := a110 (a89 xs)
def a222 (xs : List Step) : List Step := a49 (a50 xs)
def a223 (xs : List Step) : List Step := a82 (a135 xs)
def a224 (xs : List Step) : List Step := a113 (a56 xs)
def a225 (xs : List Step) : List Step := a47 (a48 xs)
def a226 (xs : List Step) : List Step := a112 (a98 xs)
def a227 (xs : List Step) : List Step := a45 (a46 xs)
def a228 (xs : List Step) : List Step := a43 (a44 xs)
def a229 (xs : List Step) : List Step := a127 (a65 xs)
def a230 (xs : List Step) : List Step := a96 (a138 xs)
def a231 (xs : List Step) : List Step := a101 (a143 xs)
def a232 (xs : List Step) : List Step := a41 (a42 xs)
def a233 (xs : List Step) : List Step := a132 (a67 xs)
def a234 (xs : List Step) : List Step := a137 (a94 xs)
def a235 (xs : List Step) : List Step := a107 (a84 xs)
def a236 (xs : List Step) : List Step := a124 (a104 xs)
def a237 (xs : List Step) : List Step := a37 (a38 xs)
def a238 (xs : List Step) : List Step := a129 (a103 xs)
def a239 (xs : List Step) : List Step := a144 (a95 xs)
def a240 (xs : List Step) : List Step := a134 (a66 xs)
def a241 (xs : List Step) : List Step := a115 (a85 xs)
def a242 (xs : List Step) : List Step := a35 (a36 xs)
def a243 (xs : List Step) : List Step := a80 (a81 xs)
def a244 (xs : List Step) : List Step := a39 (a109 xs)
def a245 (xs : List Step) : List Step := a86 (a149 xs)
def a246 (xs : List Step) : List Step := a33 (a34 xs)
def a247 (xs : List Step) : List Step := a78 (a79 xs)
def a248 (xs : List Step) : List Step := a76 (a151 xs)
def a249 (xs : List Step) : List Step := a131 (a59 xs)
def a250 (xs : List Step) : List Step := a30 (a31 xs)
def a251 (xs : List Step) : List Step := a133 (a90 xs)
def a252 (xs : List Step) : List Step := a142 (a100 xs)
def a253 (xs : List Step) : List Step := a28 (a29 xs)
def a254 (xs : List Step) : List Step := a26 (a27 xs)
def a255 (xs : List Step) : List Step := a24 (a25 xs)
def a256 (xs : List Step) : List Step := a141 (a91 xs)
def a257 (xs : List Step) : List Step := a22 (a23 xs)
def a258 (xs : List Step) : List Step := a92 (a93 xs)
def a259 (xs : List Step) : List Step := a128 (a51 xs)
def a260 (xs : List Step) : List Step := a20 (a21 xs)
def a261 (xs : List Step) : List Step := a18 (a19 xs)
def a262 (xs : List Step) : List Step := a116 (a32 xs)
def a263 (xs : List Step) : List Step := a162 (a83 xs)
def a264 (xs : List Step) : List Step := a16 (a17 xs)
def a265 (xs : List Step) : List Step := a14 (a15 xs)
def a266 (xs : List Step) : List Step := a12 (a13 xs)
def a267 (xs : List Step) : List Step := a102 (a167 xs)
def a268 (xs : List Step) : List Step := a168 (a97 xs)
def a269 (xs : List Step) : List Step := a10 (a11 xs)
def a270 (xs : List Step) : List Step := a8 (a9 xs)
def a271 (xs : List Step) : List Step := a171 (a120 xs)
def a272 (xs : List Step) : List Step := a6 (a7 xs)
def a273 (xs : List Step) : List Step := a4 (a5 xs)
def a274 (xs : List Step) : List Step := a2 (a3 xs)
def a275 (xs : List Step) : List Step := a154 (a179 xs)
def a276 (xs : List Step) : List Step := a0 (a1 xs)
def a277 (xs : List Step) : List Step := a147 (a182 xs)
def a278 (xs : List Step) : List Step := a190 (a146 xs)
def a279 (xs : List Step) : List Step := a191 (a158 xs)
def a280 (xs : List Step) : List Step := a194 (a150 xs)
def a281 (xs : List Step) : List Step := a175 (a196 xs)
def a282 (xs : List Step) : List Step := a163 (a197 xs)
def a283 (xs : List Step) : List Step := a178 (a199 xs)
def a284 (xs : List Step) : List Step := a200 (a166 xs)
def a285 (xs : List Step) : List Step := a218 (a224 xs)
def a286 (xs : List Step) : List Step := a105 (a225 xs)
def a287 (xs : List Step) : List Step := a228 (a227 xs)
def a288 (xs : List Step) : List Step := a126 (a212 xs)
def a289 (xs : List Step) : List Step := a40 (a232 xs)
def a290 (xs : List Step) : List Step := a121 (a215 xs)
def a291 (xs : List Step) : List Step := a140 (a206 xs)
def a292 (xs : List Step) : List Step := a136 (a207 xs)
def a293 (xs : List Step) : List Step := a240 (a233 xs)
def a294 (xs : List Step) : List Step := a139 (a208 xs)
def a295 (xs : List Step) : List Step := a242 (a237 xs)
def a296 (xs : List Step) : List Step := a83 (a235 xs)
def a297 (xs : List Step) : List Step := a130 (a213 xs)
def a298 (xs : List Step) : List Step := a145 (a209 xs)
def a299 (xs : List Step) : List Step := a148 (a210 xs)
def a300 (xs : List Step) : List Step := a119 (a222 xs)
def a301 (xs : List Step) : List Step := a220 (a122 xs)
def a302 (xs : List Step) : List Step := a248 (a214 xs)
def a303 (xs : List Step) : List Step := a247 (a243 xs)
def a304 (xs : List Step) : List Step := a249 (a216 xs)
def a305 (xs : List Step) : List Step := a152 (a211 xs)
def a306 (xs : List Step) : List Step := a241 (a120 xs)
def a307 (xs : List Step) : List Step := a253 (a250 xs)
def a308 (xs : List Step) : List Step := a97 (a226 xs)
def a309 (xs : List Step) : List Step := a255 (a254 xs)
def a310 (xs : List Step) : List Step := a221 (a251 xs)
def a311 (xs : List Step) : List Step := a155 (a78 xs)
def a312 (xs : List Step) : List Step := a157 (a79 xs)
def a313 (xs : List Step) : List Step := a86 (a219 xs)
def a314 (xs : List Step) : List Step := a260 (a257 xs)
def a315 (xs : List Step) : List Step := a156 (a80 xs)
def a316 (xs : List Step) : List Step := a159 (a81 xs)
def a317 (xs : List Step) : List Step := a160 (a223 xs)
def a318 (xs : List Step) : List Step := a256 (a146 xs)
def a319 (xs : List Step) : List Step := a92 (a150 xs)
def a320 (xs : List Step) : List Step := a262 (a246 xs)
def a321 (xs : List Step) : List Step := a217 (a252 xs)
def a322 (xs : List Step) : List Step := a264 (a261 xs)
def a323 (xs : List Step) : List Step := a239 (a161 xs)
def a324 (xs : List Step) : List Step := a263 (a164 xs)
def a325 (xs : List Step) : List Step := a107 (a165 xs)
def a326 (xs : List Step) : List Step := a101 (a102 xs)
def a327 (xs : List Step) : List Step := a266 (a265 xs)
def a328 (xs : List Step) : List Step := a91 (a258 xs)
def a329 (xs : List Step) : List Step := a238 (a236 xs)
def a330 (xs : List Step) : List Step := a84 (a169 xs)
def a331 (xs : List Step) : List Step := a95 (a96 xs)
def a332 (xs : List Step) : List Step := a115 (a170 xs)
def a333 (xs : List Step) : List Step := a270 (a269 xs)
def a334 (xs : List Step) : List Step := a85 (a271 xs)
def a335 (xs : List Step) : List Step := a163 (a231 xs)
def a336 (xs : List Step) : List Step := a230 (a268 xs)
def a337 (xs : List Step) : List Step := a172 (a267 xs)
def a338 (xs : List Step) : List Step := a173 (a245 xs)
def a339 (xs : List Step) : List Step := a273 (a272 xs)
def a340 (xs : List Step) : List Step := a66 (a67 xs)
def a341 (xs : List Step) : List Step := a112 (a176 xs)
def a342 (xs : List Step) : List Step := a174 (a87 xs)
def a343 (xs : List Step) : List Step := a177 (a88 xs)
def a344 (xs : List Step) : List Step := a93 (a234 xs)
def a345 (xs : List Step) : List Step := a275 (a110 xs)
def a346 (xs : List Step) : List Step := a180 (a89 xs)
def a347 (xs : List Step) : List Step := a276 (a274 xs)
def a348 (xs : List Step) : List Step := a124 (a183 xs)
def a349 (xs : List Step) : List Step := a181 (a133 xs)
def a350 (xs : List Step) : List Step := a184 (a90 xs)
def a351 (xs : List Step) : List Step := a103 (a104 xs)
def a352 (xs : List Step) : List Step := a98 (a277 xs)
def a353 (xs : List Step) : List Step := a76 (a77 xs)
def a354 (xs : List Step) : List Step := a111 (a186 xs)
def a355 (xs : List Step) : List Step := a99 (a185 xs)
def a356 (xs : List Step) : List Step := a129 (a187 xs)
def a357 (xs : List Step) : List Step := a188 (a141 xs)
def a358 (xs : List Step) : List Step := a278 (a192 xs)
def a359 (xs : List Step) : List Step := a74 (a75 xs)
def a360 (xs : List Step) : List Step := a142 (a193 xs)
def a361 (xs : List Step) : List Step := a280 (a195 xs)
def a362 (xs : List Step) : List Step := a100 (a282 xs)
def a363 (xs : List Step) : List Step := a281 (a137 xs)
def a364 (xs : List Step) : List Step := a198 (a94 xs)
def a365 (xs : List Step) : List Step := a201 (a138 xs)
def a366 (xs : List Step) : List Step := a287 (a286 xs)
def a367 (xs : List Step) : List Step := a288 (a229 xs)
def a368 (xs : List Step) : List Step := a285 (a290 xs)
def a369 (xs : List Step) : List Step := a294 (a291 xs)
def a370 (xs : List Step) : List Step := a244 (a289 xs)
def a371 (xs : List Step) : List Step := a293 (a292 xs)
def a372 (xs : List Step) : List Step := a298 (a299 xs)
def a373 (xs : List Step) : List Step := a304 (a297 xs)
def a374 (xs : List Step) : List Step := a305 (a153 xs)
def a375 (xs : List Step) : List Step := a309 (a307 xs)
def a376 (xs : List Step) : List Step := a302 (a311 xs)
def a377 (xs : List Step) : List Step := a259 (a301 xs)
def a378 (xs : List Step) : List Step := a312 (a315 xs)
def a379 (xs : List Step) : List Step := a316 (a317 xs)
def a380 (xs : List Step) : List Step := a296 (a306 xs)
def a381 (xs : List Step) : List Step := a320 (a295 xs)
def a382 (xs : List Step) : List Step := a322 (a314 xs)
def a383 (xs : List Step) : List Step := a324 (a325 xs)
def a384 (xs : List Step) : List Step := a318 (a319 xs)
def a385 (xs : List Step) : List Step := a100 (a326 xs)
def a386 (xs : List Step) : List Step := a330 (a332 xs)
def a387 (xs : List Step) : List Step := a333 (a327 xs)
def a388 (xs : List Step) : List Step := a147 (a321 xs)
def a389 (xs : List Step) : List Step := a328 (a94 xs)
def a390 (xs : List Step) : List Step := a208 (a206 xs)
def a391 (xs : List Step) : List Step := a323 (a336 xs)
def a392 (xs : List Step) : List Step := a303 (a82 xs)
def a393 (xs : List Step) : List Step := a308 (a217 xs)
def a394 (xs : List Step) : List Step := a210 (a211 xs)
def a395 (xs : List Step) : List Step := a334 (a338 xs)
def a396 (xs : List Step) : List Step := a76 (a214 xs)
def a397 (xs : List Step) : List Step := a340 (a207 xs)
def a398 (xs : List Step) : List Step := a342 (a343 xs)
def a399 (xs : List Step) : List Step := a154 (a310 xs)
def a400 (xs : List Step) : List Step := a345 (a346 xs)
def a401 (xs : List Step) : List Step := a59 (a216 xs)
def a402 (xs : List Step) : List Step := a313 (a221 xs)
def a403 (xs : List Step) : List Step := a347 (a339 xs)
def a404 (xs : List Step) : List Step := a102 (a329 xs)
def a405 (xs : List Step) : List Step := a245 (a219 xs)
def a406 (xs : List Step) : List Step := a335 (a337 xs)
def a407 (xs : List Step) : List Step := a213 (a212 xs)
def a408 (xs : List Step) : List Step := a348 (a104 xs)
def a409 (xs : List Step) : List Step := a238 (a166 xs)
def a410 (xs : List Step) : List Step := a93 (a175 xs)
def a411 (xs : List Step) : List Step := a349 (a350 xs)
def a412 (xs : List Step) : List Step := a341 (a352 xs)
def a413 (xs : List Step) : List Step := a234 (a178 xs)
def a414 (xs : List Step) : List Step := a354 (a355 xs)
def a415 (xs : List Step) : List Step := a158 (a226 xs)
def a416 (xs : List Step) : List Step := a356 (a103 xs)
def a417 (xs : List Step) : List Step := a51 (a220 xs)
def a418 (xs : List Step) : List Step := a239 (a230 xs)
def a419 (xs : List Step) : List Step := a357 (a189 xs)
def a420 (xs : List Step) : List Step := a91 (a358 xs)
def a421 (xs : List Step) : List Step := a359 (a353 xs)
def a422 (xs : List Step) : List Step := a32 (a246 xs)
def a423 (xs : List Step) : List Step := a92 (a361 xs)
def a424 (xs : List Step) : List Step := a360 (a362 xs)
def a425 (xs : List Step) : List Step := a218 (a56 xs)
def a426 (xs : List Step) : List Step := a363 (a364 xs)
def a427 (xs : List Step) : List Step := a331 (a97 xs)
def a428 (xs : List Step) : List Step := a98 (a99 xs)
def a429 (xs : List Step) : List Step := a89 (a90 xs)
def a430 (xs : List Step) : List Step := a256 (a258 xs)
def a431 (xs : List Step) : List Step := a96 (a365 xs)
def a432 (xs : List Step) : List Step := a268 (a279 xs)
def a433 (xs : List Step) : List Step := a373 (a367 xs)
def a434 (xs : List Step) : List Step := a371 (a369 xs)
def a435 (xs : List Step) : List Step := a366 (a300 xs)
def a436 (xs : List Step) : List Step := a372 (a374 xs)
def a437 (xs : List Step) : List Step := a377 (a368 xs)
def a438 (xs : List Step) : List Step := a376 (a378 xs)
def a439 (xs : List Step) : List Step := a381 (a370 xs)
def a440 (xs : List Step) : List Step := a382 (a375 xs)
def a441 (xs : List Step) : List Step := a379 (a383 xs)
def a442 (xs : List Step) : List Step := a393 (a385 xs)
def a443 (xs : List Step) : List Step := a386 (a395 xs)
def a444 (xs : List Step) : List Step := a209 (a394 xs)
def a445 (xs : List Step) : List Step := a389 (a331 xs)
def a446 (xs : List Step) : List Step := a397 (a390 xs)
def a447 (xs : List Step) : List Step := a384 (a344 xs)
def a448 (xs : List Step) : List Step := a398 (a400 xs)
def a449 (xs : List Step) : List Step := a402 (a90 xs)
def a450 (xs : List Step) : List Step := a223 (a380 xs)
def a451 (xs : List Step) : List Step := a403 (a387 xs)
def a452 (xs : List Step) : List Step := a407 (a65 xs)
def a453 (xs : List Step) : List Step := a231 (a404 xs)
def a454 (xs : List Step) : List Step := a413 (a391 xs)
def a455 (xs : List Step) : List Step := a405 (a399 xs)
def a456 (xs : List Step) : List Step := a415 (a388 xs)
def a457 (xs : List Step) : List Step := a313 (a310 xs)
def a458 (xs : List Step) : List Step := a409 (a236 xs)
def a459 (xs : List Step) : List Step := a396 (a303 xs)
def a460 (xs : List Step) : List Step := a411 (a419 xs)
def a461 (xs : List Step) : List Step := a412 (a414 xs)
def a462 (xs : List Step) : List Step := a418 (a308 xs)
def a463 (xs : List Step) : List Step := a222 (a417 xs)
def a464 (xs : List Step) : List Step := a392 (a296 xs)
def a465 (xs : List Step) : List Step := a215 (a401 xs)
def a466 (xs : List Step) : List Step := a416 (a166 xs)
def a467 (xs : List Step) : List Step := a422 (a295 xs)
def a468 (xs : List Step) : List Step := a420 (a423 xs)
def a469 (xs : List Step) : List Step := a73 (a421 xs)
def a470 (xs : List Step) : List Step := a341 (a98 xs)
def a471 (xs : List Step) : List Step := a252 (a406 xs)
def a472 (xs : List Step) : List Step := a51 (a301 xs)
def a473 (xs : List Step) : List Step := a93 (a426 xs)
def a474 (xs : List Step) : List Step := a323 (a230 xs)
def a475 (xs : List Step) : List Step := a427 (a428 xs)
def a476 (xs : List Step) : List Step := a234 (a95 xs)
def a477 (xs : List Step) : List Step := a284 (a408 xs)
def a478 (xs : List Step) : List Step := a318 (a258 xs)
def a479 (xs : List Step) : List Step := a335 (a267 xs)
def a480 (xs : List Step) : List Step := a319 (a410 xs)
def a481 (xs : List Step) : List Step := a39 (a289 xs)
def a482 (xs : List Step) : List Step := a84 (a306 xs)
def a483 (xs : List Step) : List Step := a431 (a432 xs)
def a484 (xs : List Step) : List Step := a437 (a433 xs)
def a485 (xs : List Step) : List Step := a436 (a438 xs)
def a486 (xs : List Step) : List Step := a125 (a435 xs)
def a487 (xs : List Step) : List Step := a441 (a443 xs)
def a488 (xs : List Step) : List Step := a440 (a439 xs)
def a489 (xs : List Step) : List Step := a445 (a442 xs)
def a490 (xs : List Step) : List Step := a452 (a446 xs)
def a491 (xs : List Step) : List Step := a455 (a447 xs)
def a492 (xs : List Step) : List Step := a392 (a380 xs)
def a493 (xs : List Step) : List Step := a459 (a450 xs)
def a494 (xs : List Step) : List Step := a448 (a460 xs)
def a495 (xs : List Step) : List Step := a384 (a410 xs)
def a496 (xs : List Step) : List Step := a444 (a396 xs)
def a497 (xs : List Step) : List Step := a454 (a158 xs)
def a498 (xs : List Step) : List Step := a366 (a463 xs)
def a499 (xs : List Step) : List Step := a466 (a408 xs)
def a500 (xs : List Step) : List Step := a462 (a388 xs)
def a501 (xs : List Step) : List Step := a406 (a458 xs)
def a502 (xs : List Step) : List Step := a97 (a456 xs)
def a503 (xs : List Step) : List Step := a279 (a461 xs)
def a504 (xs : List Step) : List Step := a424 (a231 xs)
def a505 (xs : List Step) : List Step := a285 (a465 xs)
def a506 (xs : List Step) : List Step := a368 (a401 xs)
def a507 (xs : List Step) : List Step := a468 (a473 xs)
def a508 (xs : List Step) : List Step := a464 (a85 xs)
def a509 (xs : List Step) : List Step := a467 (a370 xs)
def a510 (xs : List Step) : List Step := a385 (a351 xs)
def a511 (xs : List Step) : List Step := a389 (a475 xs)
def a512 (xs : List Step) : List Step := a241 (a449 xs)
def a513 (xs : List Step) : List Step := a339 (a387 xs)
def a514 (xs : List Step) : List Step := a476 (a230 xs)
def a515 (xs : List Step) : List Step := a434 (a372 xs)
def a516 (xs : List Step) : List Step := a416 (a477 xs)
def a517 (xs : List Step) : List Step := a313 (a429 xs)
def a518 (xs : List Step) : List Step := a103 (a236 xs)
def a519 (xs : List Step) : List Step := a321 (a453 xs)
def a520 (xs : List Step) : List Step := a478 (a234 xs)
def a521 (xs : List Step) : List Step := a405 (a310 xs)
def a522 (xs : List Step) : List Step := a207 (a390 xs)
def a523 (xs : List Step) : List Step := a457 (a328 xs)
def a524 (xs : List Step) : List Step := a302 (a303 xs)
def a525 (xs : List Step) : List Step := a219 (a399 xs)
def a526 (xs : List Step) : List Step := a486 (a484 xs)
def a527 (xs : List Step) : List Step := a434 (a485 xs)
def a528 (xs : List Step) : List Step := a449 (a489 xs)
def a529 (xs : List Step) : List Step := a487 (a494 xs)
def a530 (xs : List Step) : List Step := a451 (a488 xs)
def a531 (xs : List Step) : List Step := a496 (a492 xs)
def a532 (xs : List Step) : List Step := a500 (a453 xs)
def a533 (xs : List Step) : List Step := a495 (a497 xs)
def a534 (xs : List Step) : List Step := a444 (a493 xs)
def a535 (xs : List Step) : List Step := a505 (a490 xs)
def a536 (xs : List Step) : List Step := a391 (a456 xs)
def a537 (xs : List Step) : List Step := a504 (a337 xs)
def a538 (xs : List Step) : List Step := a472 (a506 xs)
def a539 (xs : List Step) : List Step := a491 (a474 xs)
def a540 (xs : List Step) : List Step := a498 (a425 xs)
def a541 (xs : List Step) : List Step := a440 (a509 xs)
def a542 (xs : List Step) : List Step := a375 (a439 xs)
def a543 (xs : List Step) : List Step := a471 (a499 xs)
def a544 (xs : List Step) : List Step := a454 (a503 xs)
def a545 (xs : List Step) : List Step := a507 (a283 xs)
def a546 (xs : List Step) : List Step := a511 (a510 xs)
def a547 (xs : List Step) : List Step := a469 (a508 xs)
def a548 (xs : List Step) : List Step := a464 (a512 xs)
def a549 (xs : List Step) : List Step := a442 (a329 xs)
def a550 (xs : List Step) : List Step := a479 (a458 xs)
def a551 (xs : List Step) : List Step := a470 (a388 xs)
def a552 (xs : List Step) : List Step := a448 (a411 xs)
def a553 (xs : List Step) : List Step := a467 (a481 xs)
def a554 (xs : List Step) : List Step := a457 (a430 xs)
def a555 (xs : List Step) : List Step := a515 (a211 xs)
def a556 (xs : List Step) : List Step := a521 (a447 xs)
def a557 (xs : List Step) : List Step := a524 (a450 xs)
def a558 (xs : List Step) : List Step := a502 (a335 xs)
def a559 (xs : List Step) : List Step := a441 (a482 xs)
def a560 (xs : List Step) : List Step := a409 (a408 xs)
def a561 (xs : List Step) : List Step := a527 (a487 xs)
def a562 (xs : List Step) : List Step := a488 (a526 xs)
def a563 (xs : List Step) : List Step := a531 (a528 xs)
def a564 (xs : List Step) : List Step := a485 (a529 xs)
def a565 (xs : List Step) : List Step := a530 (a435 xs)
def a566 (xs : List Step) : List Step := a451 (a541 xs)
def a567 (xs : List Step) : List Step := a498 (a535 xs)
def a568 (xs : List Step) : List Step := a444 (a353 xs)
def a569 (xs : List Step) : List Step := a434 (a436 xs)
def a570 (xs : List Step) : List Step := a548 (a489 xs)
def a571 (xs : List Step) : List Step := a517 (a546 xs)
def a572 (xs : List Step) : List Step := a490 (a547 xs)
def a573 (xs : List Step) : List Step := a502 (a453 xs)
def a574 (xs : List Step) : List Step := a300 (a484 xs)
def a575 (xs : List Step) : List Step := a491 (a536 xs)
def a576 (xs : List Step) : List Step := a551 (a501 xs)
def a577 (xs : List Step) : List Step := a533 (a412 xs)
def a578 (xs : List Step) : List Step := a537 (a516 xs)
def a579 (xs : List Step) : List Step := a440 (a553 xs)
def a580 (xs : List Step) : List Step := a540 (a465 xs)
def a581 (xs : List Step) : List Step := a534 (a523 xs)
def a582 (xs : List Step) : List Step := a493 (a457 xs)
def a583 (xs : List Step) : List Step := a556 (a532 xs)
def a584 (xs : List Step) : List Step := a539 (a558 xs)
def a585 (xs : List Step) : List Step := a461 (a543 xs)
def a586 (xs : List Step) : List Step := a433 (a561 xs)
def a587 (xs : List Step) : List Step := a528 (a351 xs)
def a588 (xs : List Step) : List Step := a446 (a563 xs)
def a589 (xs : List Step) : List Step := a542 (a526 xs)
def a590 (xs : List Step) : List Step := a562 (a434 xs)
def a591 (xs : List Step) : List Step := a527 (a379 xs)
def a592 (xs : List Step) : List Step := a538 (a490 xs)
def a593 (xs : List Step) : List Step := a369 (a564 xs)
def a594 (xs : List Step) : List Step := a451 (a579 xs)
def a595 (xs : List Step) : List Step := a580 (a572 xs)
def a596 (xs : List Step) : List Step := a567 (a209 xs)
def a597 (xs : List Step) : List Step := a457 (a489 xs)
def a598 (xs : List Step) : List Step := a534 (a554 xs)
def a599 (xs : List Step) : List Step := a582 (a520 xs)
def a600 (xs : List Step) : List Step := a491 (a532 xs)
def a601 (xs : List Step) : List Step := a575 (a550 xs)
def a602 (xs : List Step) : List Step := a526 (a569 xs)
def a603 (xs : List Step) : List Step := a570 (a351 xs)
def a604 (xs : List Step) : List Step := a387 (a562 xs)
def a605 (xs : List Step) : List Step := a574 (a527 xs)
def a606 (xs : List Step) : List Step := a367 (a561 xs)
def a607 (xs : List Step) : List Step := a565 (a592 xs)
def a608 (xs : List Step) : List Step := a597 (a329 xs)
def a609 (xs : List Step) : List Step := a590 (a598 xs)
def a610 (xs : List Step) : List Step := a526 (a591 xs)
def a611 (xs : List Step) : List Step := a606 (a552 xs)
end R24
open R24 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row24 : Row := ⟨24, 8, 30679, 679479, [⟨(16,850084098690741286696363098560520375425306315),1000000,a594 (a287 (a225 (a463 (a425 (a215 (a59 (a60 (a452 (a397 (a70 (a206 (a469 (a392 (a83 (a84 (a85 (a571 [])))))))))))))))))⟩,
  ⟨(17,834041320130852782058551466855092684396376096),998063,a594 (a287 (a225 (a463 (a425 (a215 (a59 (a60 (a452 (a397 (a70 (a206 (a469 (a392 (a83 (a84 (a85 (a571 [])))))))))))))))))⟩,
  ⟨(18,814428232315195241500670784978787238748838969),995688,a594 (a540 (a215 (a59 (a60 (a452 (a397 (a70 (a206 (a469 (a392 (a83 (a84 (a85 (a571 []))))))))))))))⟩,
  ⟨(19,795924845186659103891332465697909399779056651),993447,a594 (a540 (a215 (a59 (a60 (a490 (a469 (a392 (a83 (a84 (a85 (a571 [])))))))))))⟩,
  ⟨(20,778412545248338035134683423594208982888108279),991326,a594 (a540 (a215 (a59 (a60 (a572 (a571 []))))))⟩,
  ⟨(21,761785274863212249132298887014862507391401519),989312,a594 (a595 (a571 []))⟩,
  ⟨(22,745961338016352538975198096543196728311187937),987395,a566 (a595 (a571 []))⟩,
  ⟨(23,730882211783785393489466871812417490579909567),985568,a566 (a595 (a449 (a546 [])))⟩,
  ⟨(24,716465100351201937343391990605883004701904604),983821,a566 (a595 (a449 (a389 (a427 (a98 (a217 (a510 [])))))))⟩,
  ⟨(25,702660798515068709143748401868070272570360829),982148,a566 (a595 (a587 []))⟩,
  ⟨(26,689376019573374769319768093527592205244390735),980544,a566 (a595 (a587 []))⟩,
  ⟨(27,676654733127997146339688936564894107080709861),979002,a566 (a567 (a547 (a587 [])))⟩,
  ⟨(28,664421525260618683667706003252099806833151940),977519,a566 (a596 (a421 (a508 (a587 []))))⟩,
  ⟨(29,652586145517675641268411825809117787999728459),976090,a566 (a596 (a421 (a508 (a587 []))))⟩,
  ⟨(30,641222252528753396858402242367322589583575694),974712,a566 (a596 (a421 (a603 [])))⟩,
  ⟨(31,630238925859979311070965796440022833035187251),973380,a530 (a596 (a421 (a603 [])))⟩,
  ⟨(32,619579630038308425439131222353866179264287306),972093,a530 (a596 (a421 (a603 [])))⟩,
  ⟨(33,609308086760121566167632561864535481571407600),970847,a530 (a596 (a210 (a75 (a353 (a603 [])))))⟩,
  ⟨(34,599349092818484975309698333101917141499625011),969639,a530 (a567 (a568 (a603 [])))⟩,
  ⟨(35,589650541608557541685084280067815011300927393),968468,a530 (a567 (a568 (a603 [])))⟩,
  ⟨(36,580279345274770180496727489140057386058696722),967331,a565 (a417 (a535 (a568 (a603 []))))⟩,
  ⟨(37,571135706900935947600421840506710885854288378),966227,a565 (a417 (a535 (a568 (a603 []))))⟩,
  ⟨(38,562285074886949511854780403245307125171400672),965153,a565 (a417 (a535 (a568 (a492 (a587 [])))))⟩,
  ⟨(39,553681658114407750617230335373633711355441846),964109,a565 (a417 (a506 (a490 (a568 (a492 (a587 []))))))⟩,
  ⟨(40,545250295918245387312484728209913840695942123),963091,a565 (a417 (a506 (a490 (a568 (a492 (a587 []))))))⟩,
  ⟨(41,537084344467079271051180582367819682523418398),962100,a607 (a568 (a492 (a587 [])))⟩,
  ⟨(42,529083660889974317266913139813641494844561097),961134,a607 (a568 (a492 (a587 [])))⟩,
  ⟨(43,521323095876695052686420689765461554904836139),960192,a607 (a563 (a351 []))⟩,
  ⟨(44,513703397231833191939499315904339471401162519),959272,a607 (a563 (a351 []))⟩,
  ⟨(45,506298472811409427086235675301365362135391775),958373,a607 (a563 (a518 []))⟩,
  ⟨(46,499026629974247781721238972855642330269929342),957495,a607 (a563 (a518 []))⟩,
  ⟨(48,485011819009656302034411587789969357500834643),955798,a530 (a486 (a592 (a563 (a518 []))))⟩,
  ⟨(49,478241019988744539848394959491712492282606348),954976,a530 (a486 (a538 (a213 (a288 (a65 (a588 (a518 [])))))))⟩,
  ⟨(50,471582065955626131108694106682644932351135054),954172,a530 (a486 (a538 (a213 (a288 (a65 (a588 (a518 [])))))))⟩,
  ⟨(52,458981437138229129939209001904710731553816276),952615,a1 (a274 (a513 (a488 (a486 (a538 (a213 (a367 (a588 (a518 [])))))))))⟩,
  ⟨(53,452892741112408837196530176030100800586712176),951858,a1 (a274 (a513 (a488 (a486 (a437 (a401 (a213 (a367 (a588 (a518 []))))))))))⟩,
  ⟨(55,441297311686253463648114453303303372766172582),950391,a274 (a513 (a488 (a486 (a437 (a401 (a213 (a367 (a588 (a329 [])))))))))⟩,
  ⟨(56,435679549086179052924574915813867649644292427),949677,a274 (a513 (a488 (a486 (a437 (a401 (a213 (a367 (a588 (a329 [])))))))))⟩,
  ⟨(58,424971949049604474005854664642535029077115691),948290,a3 (a513 (a488 (a486 (a437 (a401 (a297 (a367 (a588 (a329 [])))))))))⟩,
  ⟨(59,419830654825041583133568375854637186380348729),947614,a3 (a513 (a562 (a588 (a329 []))))⟩,
  ⟨(61,409883659254689790609284068934898826552451227),946300,a513 (a562 (a588 (a329 [])))⟩,
  ⟨(62,405130658061777057789763250361491677339896687),945658,a513 (a562 (a66 (a233 (a522 (a563 (a329 []))))))⟩,
  ⟨(64,395915939089183776496595932020744889708129301),944409,a5 (a272 (a604 (a66 (a233 (a522 (a531 (a608 [])))))))⟩,
  ⟨(66,387116234848715450756586310458669110890066441),943198,a5 (a272 (a604 (a66 (a233 (a522 (a531 (a608 [])))))))⟩,
  ⟨(68,378764144182971731978441368093271313670326770),942026,a272 (a604 (a293 (a522 (a531 (a608 [])))))⟩,
  ⟨(69,374697013753304249647283538771624225861986560),941452,a272 (a604 (a293 (a522 (a531 (a608 [])))))⟩,
  ⟨(71,366889563457087450960511244222639155565368611),940333,a7 (a604 (a293 (a522 (a534 (a608 [])))))⟩,
  ⟨(73,359390858055663304972168484960936980097346160),939244,a7 (a604 (a371 (a390 (a534 (a608 [])))))⟩,
  ⟨(75,352252734280109385541822202684491798375315075),938187,a604 (a371 (a390 (a581 (a234 (a331 (a549 []))))))⟩,
  ⟨(77,345338038479005357920163064199963763687131663),937159,a9 (a269 (a327 (a562 (a371 (a390 (a581 (a234 (a331 (a549 [])))))))))⟩,
  ⟨(79,338769709677530043121848592006746022757443346),936158,a9 (a269 (a327 (a562 (a371 (a390 (a581 (a514 (a549 []))))))))⟩,
  ⟨(81,332448145654975809240932487702438522994025762),935184,a269 (a327 (a562 (a371 (a294 (a206 (a581 (a514 (a549 []))))))))⟩,
  ⟨(84,323398706625231566016170655716517317396657147),933768,a11 (a327 (a590 (a581 (a514 (a549 [])))))⟩,
  ⟨(86,317634929382162769998116671359726728405139738),932852,a11 (a327 (a590 (a581 (a514 (a549 [])))))⟩,
  ⟨(88,312118874944707305937014471807798516743279269),931959,a327 (a609 (a514 (a549 [])))⟩,
  ⟨(91,304188676213289335204456221532489162202702905),930658,a13 (a265 (a609 (a514 (a308 (a321 (a326 (a329 [])))))))⟩,
  ⟨(93,299113059642767588886762471779389635842514843),929815,a265 (a609 (a514 (a308 (a519 []))))⟩,
  ⟨(95,294253789589049763906647121323172846283850634),928991,a265 (a609 (a514 (a308 (a519 []))))⟩,
  ⟨(98,287246364863544989813077797442692333260192428),927789,a15 (a609 (a234 (a462 (a519 []))))⟩,
  ⟨(101,280551038064021202315449004560682714323404749),926624,a609 (a234 (a462 (a519 [])))⟩,
  ⟨(103,276289988701399280990936202983266356626941057),925867,a17 (a261 (a314 (a589 (a434 (a298 (a394 (a599 (a462 (a519 [])))))))))⟩,
  ⟨(106,270143060049035725635584480849985770186594202),924760,a17 (a261 (a314 (a589 (a434 (a298 (a394 (a599 (a462 (a519 [])))))))))⟩,
  ⟨(109,264250384472552089691693595682771480909239619),923685,a261 (a314 (a589 (a434 (a298 (a394 (a599 (a462 (a519 []))))))))⟩,
  ⟨(112,258644434729482361546610714316702573970494667),922641,a19 (a314 (a589 (a434 (a298 (a394 (a599 (a532 [])))))))⟩,
  ⟨(115,253277007708766629075316935117828325613590557),921625,a314 (a589 (a555 (a599 (a532 []))))⟩,
  ⟨(118,248116805271849090795789216006955540233883541),920637,a21 (a257 (a589 (a555 (a599 (a532 [])))))⟩,
  ⟨(121,243185803371801364827707091328223534178959372),919674,a257 (a589 (a555 (a493 (a521 (a520 (a532 []))))))⟩,
  ⟨(125,236927369955439600028344009092495368807506614),918429,a23 (a589 (a555 (a493 (a583 []))))⟩,
  ⟨(128,232426177235617749768884458021261141953953808),917522,a589 (a555 (a493 (a583 [])))⟩,
  ⟨(131,228113847867769142714901872982262582078324581),916636,a25 (a254 (a307 (a439 (a526 (a555 (a557 (a583 [])))))))⟩,
  ⟨(135,222622986046976105990892970556736807893242248),915488,a254 (a307 (a439 (a526 (a515 (a305 (a557 (a583 [])))))))⟩,
  ⟨(139,217376509404978399400996355236156527952238431),914375,a27 (a307 (a439 (a526 (a515 (a305 (a557 (a583 [])))))))⟩,
  ⟨(142,213622687375755667885743960766046525001910398),913562,a307 (a439 (a602 (a557 (a583 []))))⟩,
  ⟨(146,208815972702878072476200668228242676321462980),912505,a29 (a250 (a439 (a602 (a557 (a600 [])))))⟩,
  ⟨(150,204203686222855192682463726228944005073895632),911477,a250 (a439 (a602 (a557 (a600 []))))⟩,
  ⟨(154,199863455746649442100987259617820624955878463),910479,a31 (a439 (a602 (a302 (a155 (a303 (a450 (a600 [])))))))⟩,
  ⟨(158,195674677731648857821452897874893999270787008),909507,a439 (a602 (a302 (a155 (a247 (a156 (a243 (a450 (a600 []))))))))⟩,
  ⟨(163,190658177249085800603046396812359492515407988),908326,a509 (a602 (a302 (a155 (a247 (a156 (a243 (a450 (a600 []))))))))⟩,
  ⟨(167,186876113090999497464494204370177343964074234),907410,a246 (a295 (a370 (a602 (a376 (a312 (a156 (a243 (a450 (a600 [])))))))))⟩,
  ⟨(172,182333289019463845338421105800054790918301753),906295,a34 (a295 (a370 (a602 (a376 (a312 (a156 (a243 (a450 (a491 (a418 (a573 [])))))))))))⟩,
  ⟨(176,178845088573412274156958340172427621819485275),905427,a295 (a370 (a602 (a376 (a312 (a156 (a243 (a450 (a491 (a418 (a573 []))))))))))⟩,
  ⟨(181,174709488328486077738336412791219878025297142),904370,a36 (a237 (a370 (a610 (a380 (a491 (a418 (a573 [])))))))⟩,
  ⟨(186,170738382309092175879933270608298427457994585),903345,a237 (a370 (a610 (a380 (a491 (a418 (a573 []))))))⟩,
  ⟨(191,166975018783042700684741151101743902665375597),902346,a237 (a370 (a610 (a380 (a539 (a573 [])))))⟩,
  ⟨(196,163333951071223719432927178836956071483206492),901376,a370 (a610 (a380 (a539 (a573 []))))⟩,
  ⟨(201,159899754966520003146444250716199187324243061),900430,a370 (a610 (a263 (a235 (a306 (a539 (a573 []))))))⟩,
  ⟨(207,155930327679953495924317255157742359224393422),899327,a289 (a610 (a263 (a235 (a306 (a584 (a404 []))))))⟩,
  ⟨(212,152783955019684974519698353150852364258072781),898433,a289 (a610 (a263 (a235 (a306 (a584 (a404 []))))))⟩,
  ⟨(218,149185554085703766293087128911617924985241432),897389,a232 (a610 (a324 (a235 (a306 (a584 (a404 []))))))⟩,
  ⟨(224,145752839467954481411608217022462432419685024),896374,a42 (a526 (a527 (a559 (a584 (a404 [])))))⟩,
  ⟨(230,142450382044780740022708334258084220588300892),895387,a435 (a484 (a527 (a559 (a584 (a102 (a458 []))))))⟩,
  ⟨(236,139323971066980532645560048372631395918517116),894427,a435 (a484 (a527 (a559 (a584 (a102 (a458 []))))))⟩,
  ⟨(243,135843658324097800063727479650414329485979098),893338,a44 (a227 (a286 (a605 (a559 (a539 (a502 (a550 [])))))))⟩,
  ⟨(249,133004046899974120381075073209022554443951877),892431,a227 (a286 (a605 (a559 (a601 []))))⟩,
  ⟨(256,129820779365744246338085583371303631394880193),891400,a46 (a286 (a605 (a559 (a601 []))))⟩,
  ⟨(263,126803409242777293453320411946417519133248138),890399,a286 (a605 (a441 (a330 (a306 (a601 [])))))⟩,
  ⟨(270,123924329861936144880920751170156785669591856),889425,a225 (a605 (a441 (a386 (a85 (a120 (a601 []))))))⟩,
  ⟨(277,121177546069190200238800267240813114782463634),888477,a48 (a605 (a441 (a386 (a85 (a120 (a601 []))))))⟩,
  ⟨(285,118185023309752353644589377569503055608319226),887424,a605 (a441 (a386 (a334 (a601 []))))⟩,
  ⟨(293,115333717284402331188408851229958581905939991),886400,a222 (a484 (a527 (a441 (a386 (a334 (a575 (a501 [])))))))⟩,
  ⟨(300,112961321083869270828863626003564829416660094),885529,a50 (a484 (a561 (a525 (a447 (a536 (a501 []))))))⟩,
  ⟨(309,110034995508915344875205733065473658556518300),884439,a484 (a561 (a525 (a447 (a536 (a501 [])))))⟩,
  ⟨(317,107564774051053268465244300115515755578080168),883497,a472 (a368 (a586 (a174 (a525 (a447 (a536 (a501 [])))))))⟩,
  ⟨(325,105213921177680327573069945708131133350402301),882581,a301 (a368 (a586 (a174 (a525 (a495 (a234 (a536 (a501 []))))))))⟩,
  ⟨(334,102675319767377089509754838905760452194884308),881577,a53 (a122 (a368 (a586 (a174 (a525 (a495 (a234 (a536 (a501 [])))))))))⟩,
  ⟨(343,100264932645944857445179519719065120719645135),880600,a122 (a368 (a586 (a174 (a525 (a495 (a234 (a391 (a158 (a576 [])))))))))⟩,
  ⟨(353,97719528517623475252221198955109109874601081),879546,a368 (a586 (a398 (a399 (a495 (a234 (a391 (a158 (a576 []))))))))⟩,
  ⟨(362,95536897725415168822617924152651524057931207),878624,a55 (a224 (a290 (a586 (a398 (a399 (a533 (a576 [])))))))⟩,
  ⟨(372,93215698448065391652483299436433889279539967),877627,a224 (a290 (a586 (a398 (a399 (a533 (a576 []))))))⟩,
  ⟨(382,91012328308593331448262605613893388305773122),876657,a56 (a290 (a586 (a398 (a275 (a310 (a533 (a576 [])))))))⟩,
  ⟨(392,88912596794772905603528290699080804343712043),875714,a290 (a586 (a448 (a251 (a533 (a576 [])))))⟩,
  ⟨(403,86711675246095532338343812017926040092741823),874704,a215 (a586 (a448 (a181 (a251 (a533 (a576 []))))))⟩,
  ⟨(414,84617531122246392997526323823607046622463587),873723,a58 (a586 (a448 (a181 (a251 (a577 (a321 (a501 [])))))))⟩,
  ⟨(425,82631424031340895309892686184075886140082242),872769,a58 (a586 (a448 (a181 (a251 (a577 (a321 (a501 [])))))))⟩,
  ⟨(436,80730402078334758532499054174214394046776677),871841,a586 (a448 (a181 (a251 (a577 (a321 (a406 (a560 [])))))))⟩,
  ⟨(448,78742648254848066310523534700145339935810528),870855,a401 (a297 (a606 (a448 (a181 (a251 (a577 (a321 (a406 (a560 [])))))))))⟩,
  ⟨(460,76865910500074691286408261102400246452322288),869896,a216 (a297 (a611 (a577 (a321 (a406 (a560 []))))))⟩,
  ⟨(473,74930788459961429826807499584355744689128528),868887,a60 (a297 (a611 (a577 (a217 (a185 (a471 (a560 [])))))))⟩,
  ⟨(485,73215069873984401697281356451012564945069814),867980,a297 (a611 (a577 (a217 (a185 (a471 (a560 []))))))⟩,
  ⟨(499,71322303690805464668133024318448627209297358),866951,a213 (a611 (a533 (a461 (a471 (a560 [])))))⟩,
  ⟨(512,69651837248703162260866513899512444084786436),866023,a62 (a611 (a533 (a585 [])))⟩,
  ⟨(526,67929102545750855932559029418670578757164179),865050,a611 (a533 (a585 []))⟩,
  ⟨(540,66296197343310913992381673003932695289556734),864104,a212 (a229 (a561 (a552 (a188 (a533 (a585 []))))))⟩,
  ⟨(555,64634057098797933081808878907654124840916975),863118,a64 (a229 (a527 (a529 (a91 (a146 (a480 (a497 (a585 []))))))))⟩,
  ⟨(570,63048328775333352739451575515149892569236755),862159,a229 (a527 (a529 (a91 (a278 (a480 (a497 (a585 [])))))))⟩,
  ⟨(585,61535771417707334772754749480274606026111834),861227,a65 (a527 (a529 (a91 (a278 (a480 (a497 (a585 [])))))))⟩,
  ⟨(601,60003099793249170659989994521215634709093485),860259,a527 (a529 (a91 (a278 (a480 (a544 (a543 []))))))⟩,
  ⟨(617,58546069961505149311231303461594177524409470),859318,a66 (a233 (a292 (a593 (a420 (a480 (a544 (a543 [])))))))⟩,
  ⟨(634,57066141188625742466476309394335186830704749),858345,a233 (a292 (a593 (a420 (a480 (a544 (a543 []))))))⟩,
  ⟨(651,55664244276022508302165982621923278136834042),857399,a67 (a292 (a593 (a420 (a480 (a544 (a360 (a100 (a406 (a499 [])))))))))⟩,
  ⟨(668,54329476291013218381929583262709279822952988),856479,a292 (a593 (a420 (a92 (a280 (a410 (a544 (a360 (a100 (a406 (a499 []))))))))))⟩,
  ⟨(686,52978200247788753048876663195868815001832203),855531,a207 (a593 (a420 (a92 (a280 (a410 (a544 (a360 (a100 (a406 (a499 []))))))))))⟩,
  ⟨(705,51626346895896005632008674913494290900678646),854557,a69 (a593 (a468 (a410 (a544 (a360 (a100 (a406 (a499 []))))))))⟩,
  ⟨(724,50345978974810208820716689663219513235231716),853610,a593 (a468 (a93 (a281 (a544 (a537 (a499 []))))))⟩,
  ⟨(744,49055060089029040473999197552447804865222465),852641,a208 (a291 (a564 (a468 (a93 (a281 (a544 (a537 (a499 []))))))))⟩,
  ⟨(764,47832093687075435904940282169518846560844771),851699,a106 (a291 (a564 (a507 (a178 (a391 (a503 (a537 (a499 []))))))))⟩,
  ⟨(784,46670294090427074563697366615803123926383715),850783,a106 (a291 (a564 (a507 (a178 (a391 (a503 (a537 (a499 []))))))))⟩,
  ⟨(806,45452475629236283552033255181690733462420977),849802,a291 (a564 (a545 (a391 (a503 (a537 (a499 []))))))⟩,
  ⟨(827,44348175222765529573780829101133533550130890),848892,a206 (a564 (a545 (a391 (a503 (a578 [])))))⟩,
  ⟨(850,43194950686574873113118573541638024366905601),847922,a72 (a564 (a545 (a391 (a503 (a578 [])))))⟩,
  ⟨(873,42101427391932984362942836776646079241856767),846980,a564 (a545 (a323 (a483 (a461 (a578 [])))))⟩,
  ⟨(896,41061515993854364036200099823030202115524329),846062,a209 (a299 (a374 (a438 (a529 (a545 (a323 (a483 (a470 (a202 (a277 (a414 (a578 []))))))))))))⟩,
  ⟨(920,40029565574927179225349560297264110156500940),845131,a114 (a299 (a374 (a438 (a529 (a545 (a144 (a203 (a95 (a161 (a483 (a470 (a202 (a277 (a414 (a578 [])))))))))))))))⟩,
  ⟨(945,39003370048008654327267803368186505218349199),844188,a299 (a374 (a438 (a529 (a545 (a144 (a203 (a95 (a161 (a483 (a470 (a202 (a277 (a414 (a578 []))))))))))))))⟩,
  ⟨(971,37991525018293567878474599907713617195039518),843233,a210 (a374 (a438 (a529 (a545 (a144 (a203 (a95 (a204 (a161 (a483 (a470 (a202 (a277 (a414 (a578 [])))))))))))))))⟩,
  ⟨(997,37031832336905102950980707635893022386790352),842305,a117 (a374 (a438 (a529 (a545 (a144 (a203 (a95 (a204 (a161 (a483 (a470 (a202 (a277 (a414 (a504 (a172 (a102 (a205 (a167 (a516 []))))))))))))))))))))⟩]⟩

namespace R25
def a0 (xs : List Step) : List Step := ⟨1,954205,(16,79973429766275178683633272109886429663565)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,951798,(17,78161074301149045212426334112582036928698)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,949534,(18,76003255332407197211958856021540385937142)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,947397,(19,73960315014344408432486280694986301980590)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,945375,(20,72027043877656085484911216837161676265988)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,943455,(21,70190380332314672118454388882462014290739)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,941628,(22,68443611119763252430966196708833936534768)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,939885,(23,66776608782727235029597756347510270935332)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,938220,(24,65183674933606874818349827001463477466070)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,936626,(25,63653109539807569872944019920057087751946)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,935096,(26,62189542925029842225279591335141067337384)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,933627,(27,60803938490069705456253029308825896896581)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,932213,(28,59476375186978676096707015728038958056502)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,930851,(29,58222694575975720515361603696905003364569)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,929537,(30,57022261827262934511866984414082119280121)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,928268,(31,55873235029435579874286119165163863361899)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,927041,(32,54780994397772245357455293458262381278423)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,925853,(33,53730019898822326958989843671067825431436)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,924702,(34,52726740233096301893428424542064443863396)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,923586,(35,51761607162364814581819663039846005889643)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,922503,(36,50839325334335522182285608142271113279939)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,921450,(37,49947444437288131879011030062520408358934)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,920427,(38,49091759909956723989695937507473158092521)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,919431,(39,48265964531257930132701232105704969292539)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,918462,(40,47470320478935373451338241624647062864281)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,917517,(41,46707970399552485849183034197591090618744)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,916596,(42,45963531534233630687260298005905358020759)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,915698,(43,45250831819642420838957362018429493804550)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,914821,(44,44556867894083368225958187119234273412145)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,913965,(45,43888797048314025156628078063215534520507)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,913129,(46,43239917128647161827758599419484429763425)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,911511,(48,42002869015159831287235104669342610743698)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,909962,(50,40838416423919548396660582982181336835193)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,908476,(52,39741681621023397400181082084318074657692)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,907755,(53,39214811335268820543017756690548046722571)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,906355,(55,38207565746017893482325357514580372081663)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,905675,(56,37724709093804153101275875016001983346941)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,904352,(58,36791857625223800332622651674344495843849)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,903708,(59,36346390661252696057697469284978139559148)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,902453,(61,35485084116060426367004672942983334936922)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,900650,(64,34270906820409722122248820374696137441601)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,899496,(66,33505679932149644912152620796261945254244)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,898378,(68,32778238716903843791560394386551588399235)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,896763,(71,31744470512677804886078621464083280826020)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,895726,(73,31093315604051232241636537849278324891074)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,894718,(75,30466835412922439620724064301625628671681)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,893737,(77,29868937945617049136707852725089381463704)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,891853,(81,28744794913156512228317518181317822747221)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,890503,(84,27955026911860581416480667296225890967072)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,888778,(88,26972530749441898031333272203691688501384)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,887538,(91,26278828882337276783481878295284309415143)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,885948,(95,25412292759649899770453155280429125000633)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,884801,(98,24802273607159241731633152233337105749946)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,883690,(101,24217666881615006449384405992628713331184)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,881913,(106,23309193958727355594588701010377671232995)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,880888,(109,22795848064850380847564664251872696477658)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,878924,(115,21838273663135110521503319160109883261543)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,877063,(121,20958506159153237360895606701442934732534)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,875875,(125,20412657770448015355331281966496609852444)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,874166,(131,19643858472625031405678885303573350087685)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,872010,(139,18707438653043764898402365921606351759074)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,870226,(146,17961567146830205993183869595894505251879)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,869247,(150,17561378752122366955436705889566706183478)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,867367,(158,16813326437978394188620492033611106581929)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,866242,(163,16377002702865654626914231301250347758288)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,864304,(172,15647485814926104081182445142004504080702)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,862469,(181,14981884277433207160745210930485049025296)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,860539,(191,14305529134658640868746406193159070586371)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,858711,(201,13687684429356625655963213368570806053347)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,857659,(207,13342825359155036994427529418734227836157)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,855811,(218,12752863589629882317268900966864989448551)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,852987,(236,11892968693312672680423980358839540885334)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,850100,(256,11064583918182767648080689232606660669196)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,847312,(277,10310455098153939180548630202577067576896)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,844501,(300,9594700324142479995748429986627595194150)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,841689,(325,8921245914995895484308196231023053982497)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,839801,(343,8492175213537841517495753366605593955614)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,836966,(372,7880532027037820465220273712288740074549)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,835141,(392,7506792679197184706132902268058737721094)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,833243,(414,7134365688134660640145006622069674757334)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,831448,(436,6797594340898880657376071445872284141805)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,829593,(460,6463403872278965988862230607776201471576)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,826785,(499,5984673193469576369803712499989945214039)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,823129,(555,5407395343121091503112345523662527508029)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,819505,(617,4884329468940202273053506766575311275179)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,815893,(686,4407010079364200909146506461586945961211)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,813139,(744,4070981228833747070502165837614027921152)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,808639,(850,3569860821913955697055911762134536910694)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,805977,(920,3299176107457655303387955371959698216134)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,803282,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨2,799696,(555,5407395343121091503112345523662527508029)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,796175,(617,4884329468940202273053506766575311275179)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,792666,(686,4407010079364200909146506461586945961211)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,788268,(784,3866597904658266848153320083685313232353)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,783895,(896,3387567099675098752189949758617630298270)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,780414,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,775063,(784,3866597904658266848153320083685313232353)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,769914,(920,3299176107457655303387955371959698216134)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨4,761579,(896,3387567099675098752189949758617630298270)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨5,755349,(873,3476153902206475883121077123556418643053)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨6,747996,(920,3299176107457655303387955371959698216134)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨8,736613,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨13,721861,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨21,707580,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,851948,(243,11589954465172619605980973448241032452108)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,854843,(224,12453237836730718777067899631109863006192)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,811366,(784,3866597904658266848153320083685313232353)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,892783,(79,29293793267941240639664929423135093642978)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,824972,(526,5692275098719182379680958511206713604815)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,873071,(135,19162756213349912988933641702297851367101)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,901842,(62,35070075936108388237938908681765338778454)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,849145,(263,10801826960510629508449651356718263544205)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,879892,(112,22306541971835850848598133759038269519110)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,821326,(585,5141621249038715914701581672108958112812)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨4,764945,(806,3762203331851070842198148654827509695837)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,846308,(285,10049916222561743271256512857740230210350)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,910728,(49,41413360558045500919023607071632473999556)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨7,742378,(945,3212156741439358189795331670235563720647)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,843462,(309,9341502794547993633346481152637394015297)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,817676,(651,4637218011266230925062114033051574316453)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,889630,(86,27453080479613627844300813031209822683138)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨11,726903,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,877981,(118,21389262639308269773154416763077611332797)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,838796,(353,8270219417083822221507297965972766511968)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,882969,(103,23846268161365753422718102343026083561152)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,897831,(69,32428121531084051978799678302958013106700)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,868294,(154,17178754501100917606118662564224535406636)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,865367,(167,16044415280553953447041711867023034507458)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,886734,(93,25841193636032074712581610584206929267505)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,875010,(128,20019689146965937436685061102742915758681)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,871234,(142,18378182781561379930014444201192802760251)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,861491,(186,14635030944348369367090380409201836405374)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,863476,(176,15345240647396820656642382422134783576936)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,828631,(473,6295241240571951214271968182444433665745)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,859613,(196,13989191678906202604128978612832010785928)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨2,789990,(744,4070981228833747070502165837614027921152)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨17,713837,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,856807,(212,13067056945786650937779381963389671010750)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨3,778501,(705,4291272341624471728940646246594581404447)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,853902,(230,12165860670709596466465411988984088910058)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨2,801487,(526,5692275098719182379680958511206713604815)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨5,751180,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,785618,(850,3569860821913955697055911762134536910694)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,851083,(249,11341403555870558608684942188813253174347)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨3,772457,(850,3569860821913955697055911762134536910694)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,797944,(585,5141621249038715914701581672108958112812)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,848217,(270,10549969963561968802992249875648169149215)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨4,758197,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨9,733007,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,794398,(651,4637218011266230925062114033051574316453)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,814965,(705,4291272341624471728940646246594581404447)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,845332,(293,9801686386026130909983260957272740347657)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,840732,(334,8701459935283209600355079887594325983952)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨3,767340,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,842564,(317,9125645285103457630183143022392804758438)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,810431,(806,3762203331851070842198148654827509695837)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,837916,(362,8080724395517734448386337819927984545290)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,834179,(403,7316342111659994065833856676673096772863)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,836041,(382,7688647093702386668449894485551943573656)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,807739,(873,3476153902206475883121077123556418643053)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,830508,(448,6625898364038019328747851299400954254709)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,805077,(945,3212156741439358189795331670235563720647)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,832333,(425,6961859599749104505587860890265514652312)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨2,782158,(945,3212156741439358189795331670235563720647)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,827766,(485,6147994259559917093110705455071113822910)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,825900,(512,5839835333993763775048867663018376964277)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,824069,(540,5551483564095182822581332875832738836246)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨6,745495,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,776756,(744,4070981228833747070502165837614027921152)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,822215,(570,5271349814765047067591910571001208909658)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,820403,(601,5009374658281852957189327115197808112657)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,818578,(634,4757188315582355041293765900388936544165)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨8,739084,(920,3299176107457655303387955371959698216134)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,816798,(668,4522719137968685038966664123581740960704)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,791765,(705,4291272341624471728940646246594581404447)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨15,717570,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨1,814063,(724,4180813114719470666625205110410642490642)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,812241,(764,3966030803714184992557652340869334978897)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨10,729796,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨2,787360,(806,3762203331851070842198148654827509695837)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨1,809563,(827,3667962738070219439996055467305053658432)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨5,753700,(920,3299176107457655303387955371959698216134)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,806865,(896,3387567099675098752189949758617630298270)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨4,763253,(850,3569860821913955697055911762134536910694)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨1,804167,(971,3125506530514807780950222189186818465617)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨4,759891,(945,3212156741439358189795331670235563720647)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,802388,(512,5839835333993763775048867663018376964277)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,800610,(540,5551483564095182822581332875832738836246)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,798808,(570,5271349814765047067591910571001208909658)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨3,774170,(806,3762203331851070842198148654827509695837)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,797048,(601,5009374658281852957189327115197808112657)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,795274,(634,4757188315582355041293765900388936544165)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,724273,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨3,771598,(873,3476153902206475883121077123556418643053)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨19,710537,(997,3043649946131691385469737153615683019005)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨2,793545,(668,4522719137968685038966664123581740960704)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨3,769055,(945,3212156741439358189795331670235563720647)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,790888,(724,4180813114719470666625205110410642490642)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨6,749632,(873,3476153902206475883121077123556418643053)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨2,789118,(764,3966030803714184992557652340869334978897)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨5,757054,(827,3667962738070219439996055467305053658432)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,786517,(827,3667962738070219439996055467305053658432)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,765828,(784,3866597904658266848153320083685313232353)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨3,779387,(686,4407010079364200909146506461586945961211)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨2,784745,(873,3476153902206475883121077123556418643053)⟩ :: xs
def a205 (xs : List Step) : List Step := a71 (a104 xs)
def a206 (xs : List Step) : List Step := a70 (a105 xs)
def a207 (xs : List Step) : List Step := a68 (a69 xs)
def a208 (xs : List Step) : List Step := a72 (a111 xs)
def a209 (xs : List Step) : List Step := a73 (a115 xs)
def a210 (xs : List Step) : List Step := a74 (a118 xs)
def a211 (xs : List Step) : List Step := a63 (a64 xs)
def a212 (xs : List Step) : List Step := a61 (a62 xs)
def a213 (xs : List Step) : List Step := a76 (a123 xs)
def a214 (xs : List Step) : List Step := a57 (a58 xs)
def a215 (xs : List Step) : List Step := a109 (a60 xs)
def a216 (xs : List Step) : List Step := a54 (a55 xs)
def a217 (xs : List Step) : List Step := a52 (a53 xs)
def a218 (xs : List Step) : List Step := a86 (a106 xs)
def a219 (xs : List Step) : List Step := a121 (a102 xs)
def a220 (xs : List Step) : List Step := a114 (a98 xs)
def a221 (xs : List Step) : List Step := a81 (a133 xs)
def a222 (xs : List Step) : List Step := a49 (a50 xs)
def a223 (xs : List Step) : List Step := a112 (a56 xs)
def a224 (xs : List Step) : List Step := a47 (a48 xs)
def a225 (xs : List Step) : List Step := a45 (a46 xs)
def a226 (xs : List Step) : List Step := a43 (a44 xs)
def a227 (xs : List Step) : List Step := a127 (a65 xs)
def a228 (xs : List Step) : List Step := a135 (a93 xs)
def a229 (xs : List Step) : List Step := a95 (a138 xs)
def a230 (xs : List Step) : List Step := a131 (a67 xs)
def a231 (xs : List Step) : List Step := a41 (a42 xs)
def a232 (xs : List Step) : List Step := a142 (a94 xs)
def a233 (xs : List Step) : List Step := a108 (a83 xs)
def a234 (xs : List Step) : List Step := a38 (a39 xs)
def a235 (xs : List Step) : List Step := a79 (a80 xs)
def a236 (xs : List Step) : List Step := a113 (a84 xs)
def a237 (xs : List Step) : List Step := a132 (a66 xs)
def a238 (xs : List Step) : List Step := a36 (a37 xs)
def a239 (xs : List Step) : List Step := a88 (a89 xs)
def a240 (xs : List Step) : List Step := a136 (a103 xs)
def a241 (xs : List Step) : List Step := a34 (a35 xs)
def a242 (xs : List Step) : List Step := a117 (a101 xs)
def a243 (xs : List Step) : List Step := a119 (a85 xs)
def a244 (xs : List Step) : List Step := a141 (a100 xs)
def a245 (xs : List Step) : List Step := a77 (a78 xs)
def a246 (xs : List Step) : List Step := a110 (a40 xs)
def a247 (xs : List Step) : List Step := a32 (a33 xs)
def a248 (xs : List Step) : List Step := a129 (a59 xs)
def a249 (xs : List Step) : List Step := a30 (a31 xs)
def a250 (xs : List Step) : List Step := a147 (a99 xs)
def a251 (xs : List Step) : List Step := a75 (a152 xs)
def a252 (xs : List Step) : List Step := a28 (a29 xs)
def a253 (xs : List Step) : List Step := a26 (a27 xs)
def a254 (xs : List Step) : List Step := a144 (a97 xs)
def a255 (xs : List Step) : List Step := a23 (a24 xs)
def a256 (xs : List Step) : List Step := a140 (a90 xs)
def a257 (xs : List Step) : List Step := a21 (a22 xs)
def a258 (xs : List Step) : List Step := a128 (a51 xs)
def a259 (xs : List Step) : List Step := a91 (a92 xs)
def a260 (xs : List Step) : List Step := a19 (a20 xs)
def a261 (xs : List Step) : List Step := a87 (a159 xs)
def a262 (xs : List Step) : List Step := a17 (a18 xs)
def a263 (xs : List Step) : List Step := a15 (a16 xs)
def a264 (xs : List Step) : List Step := a13 (a14 xs)
def a265 (xs : List Step) : List Step := a164 (a82 xs)
def a266 (xs : List Step) : List Step := a11 (a12 xs)
def a267 (xs : List Step) : List Step := a9 (a10 xs)
def a268 (xs : List Step) : List Step := a168 (a96 xs)
def a269 (xs : List Step) : List Step := a7 (a8 xs)
def a270 (xs : List Step) : List Step := a5 (a6 xs)
def a271 (xs : List Step) : List Step := a3 (a4 xs)
def a272 (xs : List Step) : List Step := a150 (a176 xs)
def a273 (xs : List Step) : List Step := a1 (a2 xs)
def a274 (xs : List Step) : List Step := a148 (a178 xs)
def a275 (xs : List Step) : List Step := a155 (a180 xs)
def a276 (xs : List Step) : List Step := a161 (a184 xs)
def a277 (xs : List Step) : List Step := a188 (a145 xs)
def a278 (xs : List Step) : List Step := a191 (a149 xs)
def a279 (xs : List Step) : List Step := a196 (a153 xs)
def a280 (xs : List Step) : List Step := a174 (a197 xs)
def a281 (xs : List Step) : List Step := a179 (a201 xs)
def a282 (xs : List Step) : List Step := a216 (a223 xs)
def a283 (xs : List Step) : List Step := a226 (a225 xs)
def a284 (xs : List Step) : List Step := a107 (a224 xs)
def a285 (xs : List Step) : List Step := a126 (a211 xs)
def a286 (xs : List Step) : List Step := a134 (a207 xs)
def a287 (xs : List Step) : List Step := a122 (a214 xs)
def a288 (xs : List Step) : List Step := a137 (a206 xs)
def a289 (xs : List Step) : List Step := a139 (a205 xs)
def a290 (xs : List Step) : List Step := a237 (a230 xs)
def a291 (xs : List Step) : List Step := a238 (a234 xs)
def a292 (xs : List Step) : List Step := a82 (a233 xs)
def a293 (xs : List Step) : List Step := a143 (a208 xs)
def a294 (xs : List Step) : List Step := a146 (a209 xs)
def a295 (xs : List Step) : List Step := a87 (a239 xs)
def a296 (xs : List Step) : List Step := a130 (a212 xs)
def a297 (xs : List Step) : List Step := a246 (a231 xs)
def a298 (xs : List Step) : List Step := a247 (a241 xs)
def a299 (xs : List Step) : List Step := a248 (a215 xs)
def a300 (xs : List Step) : List Step := a151 (a210 xs)
def a301 (xs : List Step) : List Step := a245 (a235 xs)
def a302 (xs : List Step) : List Step := a120 (a222 xs)
def a303 (xs : List Step) : List Step := a236 (a243 xs)
def a304 (xs : List Step) : List Step := a217 (a124 xs)
def a305 (xs : List Step) : List Step := a251 (a213 xs)
def a306 (xs : List Step) : List Step := a252 (a249 xs)
def a307 (xs : List Step) : List Step := a25 (a253 xs)
def a308 (xs : List Step) : List Step := a257 (a255 xs)
def a309 (xs : List Step) : List Step := a156 (a77 xs)
def a310 (xs : List Step) : List Step := a158 (a78 xs)
def a311 (xs : List Step) : List Step := a262 (a260 xs)
def a312 (xs : List Step) : List Step := a160 (a221 xs)
def a313 (xs : List Step) : List Step := a256 (a145 xs)
def a314 (xs : List Step) : List Step := a91 (a149 xs)
def a315 (xs : List Step) : List Step := a157 (a79 xs)
def a316 (xs : List Step) : List Step := a162 (a80 xs)
def a317 (xs : List Step) : List Step := a96 (a97 xs)
def a318 (xs : List Step) : List Step := a264 (a263 xs)
def a319 (xs : List Step) : List Step := a254 (a153 xs)
def a320 (xs : List Step) : List Step := a232 (a163 xs)
def a321 (xs : List Step) : List Step := a265 (a165 xs)
def a322 (xs : List Step) : List Step := a99 (a100 xs)
def a323 (xs : List Step) : List Step := a219 (a240 xs)
def a324 (xs : List Step) : List Step := a108 (a166 xs)
def a325 (xs : List Step) : List Step := a90 (a259 xs)
def a326 (xs : List Step) : List Step := a220 (a250 xs)
def a327 (xs : List Step) : List Step := a267 (a266 xs)
def a328 (xs : List Step) : List Step := a94 (a95 xs)
def a329 (xs : List Step) : List Step := a83 (a169 xs)
def a330 (xs : List Step) : List Step := a229 (a268 xs)
def a331 (xs : List Step) : List Step := a113 (a170 xs)
def a332 (xs : List Step) : List Step := a84 (a171 xs)
def a333 (xs : List Step) : List Step := a167 (a117 xs)
def a334 (xs : List Step) : List Step := a172 (a101 xs)
def a335 (xs : List Step) : List Step := a270 (a269 xs)
def a336 (xs : List Step) : List Step := a119 (a173 xs)
def a337 (xs : List Step) : List Step := a66 (a67 xs)
def a338 (xs : List Step) : List Step := a85 (a272 xs)
def a339 (xs : List Step) : List Step := a150 (a218 xs)
def a340 (xs : List Step) : List Step := a86 (a177 xs)
def a341 (xs : List Step) : List Step := a244 (a242 xs)
def a342 (xs : List Step) : List Step := a273 (a271 xs)
def a343 (xs : List Step) : List Step := a92 (a228 xs)
def a344 (xs : List Step) : List Step := a88 (a161 xs)
def a345 (xs : List Step) : List Step := a106 (a275 xs)
def a346 (xs : List Step) : List Step := a155 (a261 xs)
def a347 (xs : List Step) : List Step := a114 (a183 xs)
def a348 (xs : List Step) : List Step := a75 (a76 xs)
def a349 (xs : List Step) : List Step := a276 (a89 xs)
def a350 (xs : List Step) : List Step := a98 (a185 xs)
def a351 (xs : List Step) : List Step := a102 (a103 xs)
def a352 (xs : List Step) : List Step := a186 (a140 xs)
def a353 (xs : List Step) : List Step := a277 (a190 xs)
def a354 (xs : List Step) : List Step := a274 (a121 xs)
def a355 (xs : List Step) : List Step := a189 (a144 xs)
def a356 (xs : List Step) : List Step := a175 (a136 xs)
def a357 (xs : List Step) : List Step := a73 (a74 xs)
def a358 (xs : List Step) : List Step := a278 (a195 xs)
def a359 (xs : List Step) : List Step := a181 (a141 xs)
def a360 (xs : List Step) : List Step := a280 (a135 xs)
def a361 (xs : List Step) : List Step := a199 (a93 xs)
def a362 (xs : List Step) : List Step := a147 (a200 xs)
def a363 (xs : List Step) : List Step := a59 (a60 xs)
def a364 (xs : List Step) : List Step := a283 (a284 xs)
def a365 (xs : List Step) : List Step := a285 (a227 xs)
def a366 (xs : List Step) : List Step := a286 (a288 xs)
def a367 (xs : List Step) : List Step := a282 (a287 xs)
def a368 (xs : List Step) : List Step := a289 (a293 xs)
def a369 (xs : List Step) : List Step := a298 (a291 xs)
def a370 (xs : List Step) : List Step := a299 (a296 xs)
def a371 (xs : List Step) : List Step := a294 (a300 xs)
def a372 (xs : List Step) : List Step := a154 (a305 xs)
def a373 (xs : List Step) : List Step := a307 (a306 xs)
def a374 (xs : List Step) : List Step := a292 (a303 xs)
def a375 (xs : List Step) : List Step := a258 (a304 xs)
def a376 (xs : List Step) : List Step := a309 (a310 xs)
def a377 (xs : List Step) : List Step := a218 (a295 xs)
def a378 (xs : List Step) : List Step := a311 (a308 xs)
def a379 (xs : List Step) : List Step := a315 (a316 xs)
def a380 (xs : List Step) : List Step := a297 (a125 xs)
def a381 (xs : List Step) : List Step := a313 (a314 xs)
def a382 (xs : List Step) : List Step := a312 (a321 xs)
def a383 (xs : List Step) : List Step := a327 (a318 xs)
def a384 (xs : List Step) : List Step := a328 (a317 xs)
def a385 (xs : List Step) : List Step := a324 (a329 xs)
def a386 (xs : List Step) : List Step := a320 (a330 xs)
def a387 (xs : List Step) : List Step := a206 (a205 xs)
def a388 (xs : List Step) : List Step := a331 (a332 xs)
def a389 (xs : List Step) : List Step := a333 (a334 xs)
def a390 (xs : List Step) : List Step := a325 (a93 xs)
def a391 (xs : List Step) : List Step := a208 (a209 xs)
def a392 (xs : List Step) : List Step := a319 (a326 xs)
def a393 (xs : List Step) : List Step := a301 (a81 xs)
def a394 (xs : List Step) : List Step := a220 (a322 xs)
def a395 (xs : List Step) : List Step := a75 (a213 xs)
def a396 (xs : List Step) : List Step := a337 (a207 xs)
def a397 (xs : List Step) : List Step := a336 (a338 xs)
def a398 (xs : List Step) : List Step := a148 (a323 xs)
def a399 (xs : List Step) : List Step := a342 (a335 xs)
def a400 (xs : List Step) : List Step := a229 (a96 xs)
def a401 (xs : List Step) : List Step := a344 (a89 xs)
def a402 (xs : List Step) : List Step := a340 (a345 xs)
def a403 (xs : List Step) : List Step := a212 (a211 xs)
def a404 (xs : List Step) : List Step := a59 (a215 xs)
def a405 (xs : List Step) : List Step := a92 (a174 xs)
def a406 (xs : List Step) : List Step := a261 (a182 xs)
def a407 (xs : List Step) : List Step := a51 (a217 xs)
def a408 (xs : List Step) : List Step := a175 (a240 xs)
def a409 (xs : List Step) : List Step := a228 (a179 xs)
def a410 (xs : List Step) : List Step := a88 (a349 xs)
def a411 (xs : List Step) : List Step := a347 (a350 xs)
def a412 (xs : List Step) : List Step := a339 (a346 xs)
def a413 (xs : List Step) : List Step := a242 (a219 xs)
def a414 (xs : List Step) : List Step := a352 (a187 xs)
def a415 (xs : List Step) : List Step := a181 (a244 xs)
def a416 (xs : List Step) : List Step := a343 (a232 xs)
def a417 (xs : List Step) : List Step := a90 (a353 xs)
def a418 (xs : List Step) : List Step := a101 (a351 xs)
def a419 (xs : List Step) : List Step := a354 (a192 xs)
def a420 (xs : List Step) : List Step := a355 (a193 xs)
def a421 (xs : List Step) : List Step := a102 (a356 xs)
def a422 (xs : List Step) : List Step := a194 (a103 xs)
def a423 (xs : List Step) : List Step := a357 (a348 xs)
def a424 (xs : List Step) : List Step := a91 (a358 xs)
def a425 (xs : List Step) : List Step := a97 (a279 xs)
def a426 (xs : List Step) : List Step := a84 (a85 xs)
def a427 (xs : List Step) : List Step := a216 (a56 xs)
def a428 (xs : List Step) : List Step := a359 (a198 xs)
def a429 (xs : List Step) : List Step := a40 (a231 xs)
def a430 (xs : List Step) : List Step := a157 (a235 xs)
def a431 (xs : List Step) : List Step := a256 (a259 xs)
def a432 (xs : List Step) : List Step := a99 (a341 xs)
def a433 (xs : List Step) : List Step := a360 (a361 xs)
def a434 (xs : List Step) : List Step := a214 (a363 xs)
def a435 (xs : List Step) : List Step := a365 (a290 xs)
def a436 (xs : List Step) : List Step := a366 (a368 xs)
def a437 (xs : List Step) : List Step := a371 (a372 xs)
def a438 (xs : List Step) : List Step := a364 (a302 xs)
def a439 (xs : List Step) : List Step := a367 (a370 xs)
def a440 (xs : List Step) : List Step := a378 (a373 xs)
def a441 (xs : List Step) : List Step := a116 (a369 xs)
def a442 (xs : List Step) : List Step := a376 (a379 xs)
def a443 (xs : List Step) : List Step := a382 (a385 xs)
def a444 (xs : List Step) : List Step := a390 (a384 xs)
def a445 (xs : List Step) : List Step := a374 (a377 xs)
def a446 (xs : List Step) : List Step := a210 (a395 xs)
def a447 (xs : List Step) : List Step := a388 (a397 xs)
def a448 (xs : List Step) : List Step := a396 (a387 xs)
def a449 (xs : List Step) : List Step := a399 (a383 xs)
def a450 (xs : List Step) : List Step := a301 (a221 xs)
def a451 (xs : List Step) : List Step := a401 (a381 xs)
def a452 (xs : List Step) : List Step := a403 (a65 xs)
def a453 (xs : List Step) : List Step := a402 (a406 xs)
def a454 (xs : List Step) : List Step := a341 (a398 xs)
def a455 (xs : List Step) : List Step := a409 (a386 xs)
def a456 (xs : List Step) : List Step := a219 (a408 xs)
def a457 (xs : List Step) : List Step := a394 (a413 xs)
def a458 (xs : List Step) : List Step := a410 (a414 xs)
def a459 (xs : List Step) : List Step := a222 (a407 xs)
def a460 (xs : List Step) : List Step := a415 (a389 xs)
def a461 (xs : List Step) : List Step := a400 (a392 xs)
def a462 (xs : List Step) : List Step := a214 (a404 xs)
def a463 (xs : List Step) : List Step := a411 (a250 xs)
def a464 (xs : List Step) : List Step := a393 (a292 xs)
def a465 (xs : List Step) : List Step := a419 (a421 xs)
def a466 (xs : List Step) : List Step := a417 (a424 xs)
def a467 (xs : List Step) : List Step := a98 (a322 xs)
def a468 (xs : List Step) : List Step := a420 (a425 xs)
def a469 (xs : List Step) : List Step := a236 (a85 xs)
def a470 (xs : List Step) : List Step := a228 (a232 xs)
def a471 (xs : List Step) : List Step := a428 (a100 xs)
def a472 (xs : List Step) : List Step := a72 (a423 xs)
def a473 (xs : List Step) : List Step := a254 (a326 xs)
def a474 (xs : List Step) : List Step := a229 (a317 xs)
def a475 (xs : List Step) : List Step := a220 (a432 xs)
def a476 (xs : List Step) : List Step := a339 (a295 xs)
def a477 (xs : List Step) : List Step := a303 (a412 xs)
def a478 (xs : List Step) : List Step := a92 (a433 xs)
def a479 (xs : List Step) : List Step := a51 (a304 xs)
def a480 (xs : List Step) : List Step := a242 (a323 xs)
def a481 (xs : List Step) : List Step := a343 (a320 xs)
def a482 (xs : List Step) : List Step := a362 (a99 xs)
def a483 (xs : List Step) : List Step := a427 (a434 xs)
def a484 (xs : List Step) : List Step := a289 (a391 xs)
def a485 (xs : List Step) : List Step := a244 (a167 xs)
def a486 (xs : List Step) : List Step := a189 (a319 xs)
def a487 (xs : List Step) : List Step := a439 (a435 xs)
def a488 (xs : List Step) : List Step := a436 (a437 xs)
def a489 (xs : List Step) : List Step := a380 (a438 xs)
def a490 (xs : List Step) : List Step := a442 (a443 xs)
def a491 (xs : List Step) : List Step := a440 (a441 xs)
def a492 (xs : List Step) : List Step := a0 (a449 xs)
def a493 (xs : List Step) : List Step := a452 (a448 xs)
def a494 (xs : List Step) : List Step := a447 (a453 xs)
def a495 (xs : List Step) : List Step := a445 (a444 xs)
def a496 (xs : List Step) : List Step := a446 (a450 xs)
def a497 (xs : List Step) : List Step := a405 (a455 xs)
def a498 (xs : List Step) : List Step := a457 (a103 xs)
def a499 (xs : List Step) : List Step := a461 (a454 xs)
def a500 (xs : List Step) : List Step := a364 (a459 xs)
def a501 (xs : List Step) : List Step := a274 (a456 xs)
def a502 (xs : List Step) : List Step := a381 (a416 xs)
def a503 (xs : List Step) : List Step := a463 (a460 xs)
def a504 (xs : List Step) : List Step := a282 (a462 xs)
def a505 (xs : List Step) : List Step := a386 (a392 xs)
def a506 (xs : List Step) : List Step := a465 (a422 xs)
def a507 (xs : List Step) : List Step := a412 (a451 xs)
def a508 (xs : List Step) : List Step := a244 (a389 xs)
def a509 (xs : List Step) : List Step := a458 (a466 xs)
def a510 (xs : List Step) : List Step := a467 (a418 xs)
def a511 (xs : List Step) : List Step := a367 (a404 xs)
def a512 (xs : List Step) : List Step := a464 (a469 xs)
def a513 (xs : List Step) : List Step := a391 (a210 xs)
def a514 (xs : List Step) : List Step := a335 (a383 xs)
def a515 (xs : List Step) : List Step := a400 (a473 xs)
def a516 (xs : List Step) : List Step := a369 (a429 xs)
def a517 (xs : List Step) : List Step := a426 (a377 xs)
def a518 (xs : List Step) : List Step := a475 (a323 xs)
def a519 (xs : List Step) : List Step := a374 (a476 xs)
def a520 (xs : List Step) : List Step := a348 (a393 xs)
def a521 (xs : List Step) : List Step := a325 (a228 xs)
def a522 (xs : List Step) : List Step := a394 (a480 xs)
def a523 (xs : List Step) : List Step := a302 (a375 xs)
def a524 (xs : List Step) : List Step := a411 (a482 xs)
def a525 (xs : List Step) : List Step := a242 (a351 xs)
def a526 (xs : List Step) : List Step := a366 (a484 xs)
def a527 (xs : List Step) : List Step := a339 (a155 xs)
def a528 (xs : List Step) : List Step := a430 (a221 xs)
def a529 (xs : List Step) : List Step := a478 (a281 xs)
def a530 (xs : List Step) : List Step := a375 (a487 xs)
def a531 (xs : List Step) : List Step := a488 (a490 xs)
def a532 (xs : List Step) : List Step := a491 (a489 xs)
def a533 (xs : List Step) : List Step := a495 (a498 xs)
def a534 (xs : List Step) : List Step := a496 (a445 xs)
def a535 (xs : List Step) : List Step := a492 (a440 xs)
def a536 (xs : List Step) : List Step := a504 (a493 xs)
def a537 (xs : List Step) : List Step := a297 (a500 xs)
def a538 (xs : List Step) : List Step := a391 (a446 xs)
def a539 (xs : List Step) : List Step := a494 (a509 xs)
def a540 (xs : List Step) : List Step := a444 (a510 xs)
def a541 (xs : List Step) : List Step := a502 (a499 xs)
def a542 (xs : List Step) : List Step := a505 (a508 xs)
def a543 (xs : List Step) : List Step := a512 (a377 xs)
def a544 (xs : List Step) : List Step := a471 (a389 xs)
def a545 (xs : List Step) : List Step := a503 (a501 xs)
def a546 (xs : List Step) : List Step := a373 (a441 xs)
def a547 (xs : List Step) : List Step := a477 (a451 xs)
def a548 (xs : List Step) : List Step := a497 (a319 xs)
def a549 (xs : List Step) : List Step := a513 (a520 xs)
def a550 (xs : List Step) : List Step := a438 (a407 xs)
def a551 (xs : List Step) : List Step := a515 (a454 xs)
def a552 (xs : List Step) : List Step := a450 (a519 xs)
def a553 (xs : List Step) : List Step := a405 (a228 xs)
def a554 (xs : List Step) : List Step := a370 (a435 xs)
def a555 (xs : List Step) : List Step := a458 (a417 xs)
def a556 (xs : List Step) : List Step := a464 (a517 xs)
def a557 (xs : List Step) : List Step := a394 (a525 xs)
def a558 (xs : List Step) : List Step := a479 (a511 xs)
def a559 (xs : List Step) : List Step := a365 (a448 xs)
def a560 (xs : List Step) : List Step := a436 (a294 xs)
def a561 (xs : List Step) : List Step := a374 (a527 xs)
def a562 (xs : List Step) : List Step := a442 (a382 xs)
def a563 (xs : List Step) : List Step := a485 (a242 xs)
def a564 (xs : List Step) : List Step := a507 (a343 xs)
def a565 (xs : List Step) : List Step := a148 (a456 xs)
def a566 (xs : List Step) : List Step := a368 (a437 xs)
def a567 (xs : List Step) : List Step := a489 (a530 xs)
def a568 (xs : List Step) : List Step := a531 (a494 xs)
def a569 (xs : List Step) : List Step := a492 (a491 xs)
def a570 (xs : List Step) : List Step := a538 (a393 xs)
def a571 (xs : List Step) : List Step := a537 (a536 xs)
def a572 (xs : List Step) : List Step := a490 (a539 xs)
def a573 (xs : List Step) : List Step := a544 (a506 xs)
def a574 (xs : List Step) : List Step := a514 (a532 xs)
def a575 (xs : List Step) : List Step := a535 (a516 xs)
def a576 (xs : List Step) : List Step := a543 (a444 xs)
def a577 (xs : List Step) : List Step := a534 (a431 xs)
def a578 (xs : List Step) : List Step := a493 (a472 xs)
def a579 (xs : List Step) : List Step := a297 (a550 xs)
def a580 (xs : List Step) : List Step := a523 (a487 xs)
def a581 (xs : List Step) : List Step := a553 (a542 xs)
def a582 (xs : List Step) : List Step := a556 (a540 xs)
def a583 (xs : List Step) : List Step := a387 (a391 xs)
def a584 (xs : List Step) : List Step := a502 (a551 xs)
def a585 (xs : List Step) : List Step := a561 (a295 xs)
def a586 (xs : List Step) : List Step := a488 (a376 xs)
def a587 (xs : List Step) : List Step := a312 (a374 xs)
def a588 (xs : List Step) : List Step := a481 (a499 xs)
def a589 (xs : List Step) : List Step := a563 (a398 xs)
def a590 (xs : List Step) : List Step := a346 (a451 xs)
def a591 (xs : List Step) : List Step := a497 (a392 xs)
def a592 (xs : List Step) : List Step := a460 (a501 xs)
def a593 (xs : List Step) : List Step := a532 (a530 xs)
def a594 (xs : List Step) : List Step := a570 (a533 xs)
def a595 (xs : List Step) : List Step := a567 (a488 xs)
def a596 (xs : List Step) : List Step := a531 (a447 xs)
def a597 (xs : List Step) : List Step := a535 (a369 xs)
def a598 (xs : List Step) : List Step := a348 (a576 xs)
def a599 (xs : List Step) : List Step := a569 (a571 xs)
def a600 (xs : List Step) : List Step := a534 (a521 xs)
def a601 (xs : List Step) : List Step := a435 (a568 xs)
def a602 (xs : List Step) : List Step := a524 (a573 xs)
def a603 (xs : List Step) : List Step := a585 (a541 xs)
def a604 (xs : List Step) : List Step := a581 (a565 xs)
def a605 (xs : List Step) : List Step := a497 (a486 xs)
def a606 (xs : List Step) : List Step := a566 (a572 xs)
def a607 (xs : List Step) : List Step := a546 (a567 xs)
def a608 (xs : List Step) : List Step := a569 (a579 xs)
def a609 (xs : List Step) : List Step := a531 (a388 xs)
def a610 (xs : List Step) : List Step := a568 (a555 xs)
def a611 (xs : List Step) : List Step := a597 (a571 xs)
def a612 (xs : List Step) : List Step := a559 (a594 xs)
def a613 (xs : List Step) : List Step := a383 (a593 xs)
def a614 (xs : List Step) : List Step := a488 (a562 xs)
def a615 (xs : List Step) : List Step := a554 (a596 xs)
def a616 (xs : List Step) : List Step := a437 (a572 xs)
def a617 (xs : List Step) : List Step := a318 (a593 xs)
def a618 (xs : List Step) : List Step := a567 (a586 xs)
def a619 (xs : List Step) : List Step := a617 (a526 xs)
end R25
open R25 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row25 : Row := ⟨25, 8, 20810, 504351, [⟨(16,803491535923782212066389987506614851778573209),1000000,a575 (a283 (a224 (a459 (a483 (a452 (a396 (a70 (a71 (a472 (a393 (a82 (a83 (a426 (a86 (a295 (a540 []))))))))))))))))⟩,
  ⟨(17,788631077272204136860318221788125443874562894),998135,a575 (a283 (a224 (a459 (a483 (a452 (a396 (a70 (a205 (a472 (a393 (a82 (a83 (a426 (a86 (a295 (a540 []))))))))))))))))⟩,
  ⟨(18,770451369338576262982604967132627105092569128),995855,a575 (a283 (a224 (a459 (a483 (a578 (a393 (a82 (a83 (a426 (a86 (a295 (a540 []))))))))))))⟩,
  ⟨(19,753293698737644410896976657469990498070800081),993703,a575 (a283 (a224 (a459 (a483 (a578 (a393 (a82 (a83 (a517 (a540 []))))))))))⟩,
  ⟨(20,737047488194323992571694739646465011348820752),991665,a575 (a500 (a483 (a578 (a393 (a82 (a83 (a517 (a540 []))))))))⟩,
  ⟨(21,721632275577216306890201954355054736791234582),989731,a575 (a500 (a483 (a578 (a582 []))))⟩,
  ⟨(22,706959024430098569710458243657610364297251222),987890,a575 (a500 (a427 (a462 (a578 (a582 [])))))⟩,
  ⟨(23,692915690163140648333612241075114307248329208),986134,a575 (a500 (a427 (a462 (a578 (a582 [])))))⟩,
  ⟨(24,679536980538352234332298879083426303909498363),984455,a597 (a537 (a427 (a462 (a578 (a582 [])))))⟩,
  ⟨(25,666732176387766877044153559775588038877441477),982848,a597 (a537 (a427 (a462 (a493 (a208 (a423 (a582 [])))))))⟩,
  ⟨(26,654454910384330465745584316077507807337539784),981307,a611 (a208 (a423 (a582 [])))⟩,
  ⟨(27,642649237800920246274259013056290354986224681),979825,a611 (a208 (a423 (a543 (a540 []))))⟩,
  ⟨(28,631253024059226033311841271780631538759166668),978400,a611 (a208 (a423 (a543 (a540 []))))⟩,
  ⟨(29,620318986304481375435913074897301891524648479),977027,a611 (a208 (a423 (a576 (a394 (a418 [])))))⟩,
  ⟨(30,609768210536651208293192677863001648149852597),975702,a611 (a391 (a74 (a598 (a394 (a418 [])))))⟩,
  ⟨(31,599531611526567985421687619032936185152916277),974422,a611 (a391 (a74 (a598 (a394 (a418 [])))))⟩,
  ⟨(32,589675919047205180383154844731936269200536553),973184,a599 (a391 (a74 (a598 (a394 (a418 [])))))⟩,
  ⟨(33,580095102161205413976855578733171874926841466),971986,a599 (a391 (a74 (a598 (a394 (a418 [])))))⟩,
  ⟨(34,570862054086390519020103120971017919132326733),970826,a599 (a391 (a74 (a598 (a557 []))))⟩,
  ⟨(35,561900710584493396898011092334800437081617234),969700,a599 (a513 (a598 (a557 [])))⟩,
  ⟨(36,553159614711039519867889975693189850319389579),968607,a599 (a513 (a598 (a557 [])))⟩,
  ⟨(37,544708541500605977181599086819940792015292738),967545,a599 (a549 (a495 (a557 [])))⟩,
  ⟨(38,536447286205749751223579769810989523831046473),966512,a599 (a549 (a495 (a557 [])))⟩,
  ⟨(39,528459905848659715296415055605399259406891672),965508,a608 (a536 (a549 (a495 (a557 []))))⟩,
  ⟨(40,520671534280787088082303355576117075467639213),964529,a608 (a536 (a549 (a533 [])))⟩,
  ⟨(41,513050066424061063553753104744044898720701469),963576,a608 (a536 (a549 (a533 [])))⟩,
  ⟨(42,505661155134852719010519579553848599408361081),962647,a608 (a511 (a493 (a549 (a533 []))))⟩,
  ⟨(43,498407565055051560303914041773481900237875735),961740,a608 (a511 (a493 (a549 (a533 []))))⟩,
  ⟨(44,491369080103435830166919343129252195869610842),960855,a608 (a511 (a493 (a594 [])))⟩,
  ⟨(45,484459375771629654728653428418958008346678826),959991,a608 (a511 (a493 (a594 [])))⟩,
  ⟨(46,477748341349366258131162910088967544211934060),959147,a569 (a297 (a438 (a558 (a493 (a594 [])))))⟩,
  ⟨(48,464718078636263715650229075235298549460660735),957513,a492 (a532 (a558 (a493 (a594 []))))⟩,
  ⟨(49,458400177684727976534222046738617521517239100),956723,a492 (a532 (a558 (a493 (a594 []))))⟩,
  ⟨(50,452245059515233854185796407128879771628273746),955949,a492 (a532 (a558 (a212 (a285 (a65 (a448 (a594 [])))))))⟩,
  ⟨(52,440283776378535014202764102150835928591080146),954449,a492 (a532 (a558 (a212 (a612 []))))⟩,
  ⟨(53,434577231548542746418024482078783867961520629),953724,a449 (a532 (a558 (a212 (a612 []))))⟩,
  ⟨(55,423559739272821398290334526241688503402859241),952310,a449 (a532 (a375 (a511 (a212 (a612 [])))))⟩,
  ⟨(56,418255820849131059221952892680489516429280720),951626,a2 (a271 (a574 (a375 (a511 (a212 (a612 []))))))⟩,
  ⟨(58,408126694964518705326396027837037734260025988),950289,a2 (a271 (a574 (a375 (a367 (a299 (a212 (a612 [])))))))⟩,
  ⟨(59,403224458516676236860693832418116772609351816),949642,a271 (a574 (a375 (a439 (a612 []))))⟩,
  ⟨(61,393885911881346455759435861332390990645509557),948375,a271 (a574 (a375 (a439 (a365 (a66 (a230 (a207 (a387 (a594 [])))))))))⟩,
  ⟨(62,389315164413459971318308209185440837183109095),947757,a271 (a574 (a375 (a439 (a365 (a66 (a230 (a207 (a387 (a594 [])))))))))⟩,
  ⟨(64,380622646939065539526208904748665289592131671),946555,a4 (a574 (a530 (a207 (a387 (a594 [])))))⟩,
  ⟨(66,372277068989194319770428351929086386526456865),945392,a574 (a530 (a207 (a583 (a496 (a533 [])))))⟩,
  ⟨(68,364345556011642761821043005985368178911603358),944262,a574 (a530 (a207 (a583 (a496 (a533 [])))))⟩,
  ⟨(69,360498966588607282745504473580674863280991566),943710,a574 (a530 (a286 (a583 (a496 (a533 [])))))⟩,
  ⟨(71,353114590491553815184333508257287091902644690),942633,a6 (a269 (a613 (a286 (a583 (a600 (a384 (a498 [])))))))⟩,
  ⟨(73,345966228769543832747991521386595185146998456),941587,a269 (a613 (a286 (a583 (a600 (a384 (a498 []))))))⟩,
  ⟨(75,339188728445679451580494234656839499561706487),940568,a269 (a613 (a286 (a583 (a600 (a384 (a522 []))))))⟩,
  ⟨(77,332663862214640443093896456695179062060557662),939579,a8 (a613 (a366 (a205 (a391 (a600 (a384 (a522 [])))))))⟩,
  ⟨(79,326380155951040740361407533372237982832828514),938615,a8 (a613 (a366 (a205 (a391 (a600 (a384 (a522 [])))))))⟩,
  ⟨(81,320379454371649002876775326863862139758332786),937677,a613 (a366 (a205 (a391 (a600 (a94 (a474 (a522 [])))))))⟩,
  ⟨(84,311784613407473472321859719391007907518789339),936315,a10 (a266 (a619 (a600 (a94 (a474 (a522 []))))))⟩,
  ⟨(86,306324721440536355041195335347339537117262167),935433,a10 (a266 (a619 (a577 (a228 (a94 (a474 (a522 [])))))))⟩,
  ⟨(88,301052217040256951808898627552967295589029643),934573,a266 (a619 (a577 (a228 (a94 (a474 (a522 []))))))⟩,
  ⟨(91,293507918882102188685953018297064540926016603),933321,a12 (a619 (a577 (a228 (a94 (a474 (a518 []))))))⟩,
  ⟨(93,288702591135116168732095148585413767657974820),932509,a12 (a619 (a577 (a470 (a474 (a518 [])))))⟩,
  ⟨(95,284051434716294008713770579807264430533609406),931716,a619 (a577 (a470 (a474 (a518 []))))⟩,
  ⟨(98,277371248531571465058675252964176219405571834),930558,a14 (a263 (a593 (a436 (a209 (a577 (a470 (a474 (a518 []))))))))⟩,
  ⟨(101,271016817483937911931908003366001296532239463),929437,a263 (a593 (a436 (a209 (a577 (a470 (a400 (a254 (a518 []))))))))⟩,
  ⟨(103,266938071326789114601085116666944334506820836),928707,a263 (a593 (a436 (a209 (a577 (a470 (a400 (a254 (a518 []))))))))⟩,
  ⟨(106,261075631036943955501727825777895960517323332),927641,a16 (a593 (a436 (a209 (a534 (a313 (a259 (a470 (a400 (a254 (a518 []))))))))))⟩,
  ⟨(109,255481640655963099386119958402753197461082072),926607,a593 (a560 (a534 (a313 (a259 (a470 (a400 (a254 (a518 []))))))))⟩,
  ⟨(112,250126307425755361844512047940145541432208386),925601,a18 (a260 (a308 (a607 (a560 (a534 (a313 (a259 (a470 (a515 (a341 (a323 [])))))))))))⟩,
  ⟨(115,244979575698773620893103205821820833002240178),924623,a260 (a308 (a607 (a560 (a534 (a313 (a259 (a470 (a515 (a341 (a323 []))))))))))⟩,
  ⟨(118,240063188119432601845345320459028801973861288),923670,a20 (a308 (a607 (a560 (a534 (a313 (a259 (a470 (a551 []))))))))⟩,
  ⟨(121,235351574408376893532395773785866239973356487),922743,a308 (a607 (a560 (a534 (a584 []))))⟩,
  ⟨(125,229372422170589697773642478057015716032117121),921543,a22 (a255 (a607 (a560 (a496 (a519 (a584 []))))))⟩,
  ⟨(128,225084004077070562759131502253521946539523331),920669,a255 (a607 (a436 (a371 (a395 (a552 (a584 []))))))⟩,
  ⟨(131,220971743899007387111825357278115883155799009),919817,a255 (a607 (a436 (a371 (a395 (a552 (a584 []))))))⟩,
  ⟨(135,215690933205971939776788877393416597348011596),918710,a607 (a436 (a371 (a305 (a552 (a584 [])))))⟩,
  ⟨(139,210676619725441681179843377315026453167752111),917638,a253 (a306 (a441 (a567 (a436 (a371 (a305 (a552 (a584 []))))))))⟩,
  ⟨(142,207075450978694676804394755693876859200978994),916854,a27 (a306 (a441 (a567 (a436 (a371 (a305 (a552 (a541 []))))))))⟩,
  ⟨(146,202479362041605958732460887495219064523280830),915836,a306 (a441 (a595 (a552 (a541 []))))⟩,
  ⟨(150,198072555990499915684945210034307764948082109),914847,a29 (a249 (a441 (a595 (a552 (a541 [])))))⟩,
  ⟨(154,193875187836440668469220068263271258540660240),913885,a249 (a441 (a595 (a450 (a603 []))))⟩,
  ⟨(158,189848970416726632093885579318597343475901116),912948,a31 (a441 (a595 (a450 (a603 []))))⟩,
  ⟨(163,185087957086975641967706086445389791599839847),911810,a441 (a595 (a156 (a245 (a528 (a603 [])))))⟩,
  ⟨(167,181417013532893305241520081246989979178110348),910926,a369 (a595 (a156 (a245 (a528 (a603 [])))))⟩,
  ⟨(172,177049640974813894766516325909438951481265279),909853,a33 (a241 (a291 (a595 (a156 (a245 (a528 (a603 [])))))))⟩,
  ⟨(176,173740083756475967585635491119099650173778444),909016,a33 (a241 (a291 (a618 (a528 (a603 [])))))⟩,
  ⟨(181,169732837394009813681920992510999736836127592),907997,a241 (a291 (a618 (a528 (a374 (a412 (a239 (a541 [])))))))⟩,
  ⟨(186,165935974654969492849760366186588158633206758),907009,a35 (a291 (a618 (a528 (a374 (a412 (a239 (a541 [])))))))⟩,
  ⟨(191,162287940981746018284193895087642003740504429),906046,a291 (a618 (a430 (a587 (a412 (a239 (a541 []))))))⟩,
  ⟨(196,158830700469721846526417203220632371661517341),905111,a37 (a234 (a618 (a430 (a587 (a507 (a416 (a499 [])))))))⟩,
  ⟨(201,155483169018321532380923560526613837450783677),904199,a234 (a618 (a430 (a587 (a507 (a416 (a499 []))))))⟩,
  ⟨(207,151685832017467116376419609558977749373106458),903136,a39 (a595 (a442 (a587 (a507 (a416 (a499 []))))))⟩,
  ⟨(212,148650078364681000501757272061038934225198188),902274,a595 (a442 (a587 (a507 (a588 []))))⟩,
  ⟨(218,145166394098520463159064021065453342873374017),901267,a429 (a125 (a438 (a530 (a488 (a442 (a587 (a507 (a588 []))))))))⟩,
  ⟨(224,141858289978135439990385274867219995968169653),900289,a231 (a125 (a438 (a530 (a488 (a442 (a312 (a265 (a233 (a547 (a588 []))))))))))⟩,
  ⟨(230,138698200285081730355107232034867888962484056),899338,a42 (a125 (a438 (a530 (a614 (a233 (a547 (a588 [])))))))⟩,
  ⟨(236,135659343392727732359871790065747341781236936),898411,a125 (a438 (a530 (a614 (a233 (a547 (a588 []))))))⟩,
  ⟨(243,132301175998341553578357057299211192185030474),897361,a438 (a530 (a614 (a324 (a83 (a547 (a588 []))))))⟩,
  ⟨(249,129555240047177144822171285081418767707217608),896486,a44 (a225 (a284 (a580 (a614 (a324 (a83 (a547 (a481 (a461 (a589 []))))))))))⟩,
  ⟨(256,126495664331163332573737137623840166393387021),895493,a225 (a284 (a580 (a614 (a324 (a83 (a547 (a343 (a505 (a589 [])))))))))⟩,
  ⟨(263,123565424434772507385244641268447496404904015),894527,a46 (a284 (a580 (a614 (a324 (a83 (a547 (a343 (a505 (a589 [])))))))))⟩,
  ⟨(270,120782539903232587241984292503389907272749531),893588,a284 (a580 (a531 (a547 (a343 (a505 (a589 []))))))⟩,
  ⟨(277,118121057545508536793816396784082053793008123),892673,a224 (a580 (a531 (a331 (a84 (a243 (a564 (a505 (a589 []))))))))⟩,
  ⟨(285,115217963403637043013812446496488339520668340),891657,a48 (a580 (a531 (a331 (a84 (a243 (a564 (a505 (a589 []))))))))⟩,
  ⟨(293,112470446249253400784998265753398712805291678),890669,a580 (a609 (a243 (a564 (a542 (a398 [])))))⟩,
  ⟨(300,110155979161853871419081902408389049473087995),889829,a222 (a530 (a609 (a243 (a564 (a542 (a398 []))))))⟩,
  ⟨(309,107322832931329970562725564048335611827273078),888778,a50 (a530 (a609 (a243 (a564 (a542 (a398 []))))))⟩,
  ⟨(317,104944246641270985809705271154017411102392064),887869,a50 (a530 (a609 (a336 (a85 (a564 (a542 (a398 [])))))))⟩,
  ⟨(325,102654227550213284238526734750902634766862460),886984,a479 (a487 (a609 (a336 (a85 (a507 (a604 []))))))⟩,
  ⟨(334,100194115395738971309618911018505979561922463),886017,a304 (a487 (a609 (a336 (a85 (a507 (a604 []))))))⟩,
  ⟨(343,97855260994583854814325904762902290489702555),885074,a304 (a487 (a609 (a336 (a85 (a507 (a604 []))))))⟩,
  ⟨(353,95387675974549294757894638000816775505659441),884057,a53 (a124 (a487 (a596 (a218 (a590 (a604 []))))))⟩,
  ⟨(362,93261549205857546631498310849457354034729288),883167,a124 (a487 (a596 (a340 (a106 (a590 (a604 []))))))⟩,
  ⟨(372,91009861101176230656508858004490191408464938),882205,a487 (a596 (a340 (a106 (a590 (a604 [])))))⟩,
  ⟨(382,88871231643292447658634379183710023181172129),881269,a55 (a223 (a287 (a615 (a340 (a106 (a590 (a581 (a501 []))))))))⟩,
  ⟨(392,86832601763015426617984478368178609152062183),880359,a223 (a287 (a615 (a340 (a106 (a590 (a591 (a508 (a501 []))))))))⟩,
  ⟨(403,84684810882267168373925046352657315579636611),879385,a56 (a287 (a615 (a340 (a106 (a590 (a591 (a508 (a501 []))))))))⟩,
  ⟨(414,82648142383200728338182353639791627563336416),878438,a287 (a615 (a402 (a261 (a451 (a591 (a508 (a501 [])))))))⟩,
  ⟨(425,80707640622324223514397791576829820221652036),877517,a214 (a615 (a402 (a261 (a451 (a591 (a592 []))))))⟩,
  ⟨(436,78855196474263377527180636675131153921292195),876621,a58 (a615 (a402 (a261 (a451 (a591 (a592 []))))))⟩,
  ⟨(448,76928676163060660861825249494913176794736139),875669,a554 (a568 (a451 (a591 (a592 []))))⟩,
  ⟨(460,75095466042338483652884221549059740481956711),874744,a404 (a296 (a601 (a451 (a548 (a347 (a98 (a250 (a592 []))))))))⟩,
  ⟨(473,73200445541025909737955002235707746207010534),873769,a215 (a296 (a601 (a451 (a548 (a347 (a98 (a250 (a592 []))))))))⟩,
  ⟨(485,71540306429764709430857904052060795446321287),872894,a60 (a296 (a601 (a410 (a381 (a548 (a347 (a98 (a250 (a592 [])))))))))⟩,
  ⟨(499,69694148747402301375484036825114705304349361),871901,a296 (a601 (a410 (a381 (a548 (a545 [])))))⟩,
  ⟨(512,68062627581828015825429379123236611394903775),871004,a212 (a601 (a410 (a186 (a381 (a548 (a545 []))))))⟩,
  ⟨(526,66383440988955301532209692752355503323933797),870065,a62 (a601 (a410 (a186 (a381 (a548 (a545 []))))))⟩,
  ⟨(540,64789241760160480089281438320582119306868905),869151,a601 (a458 (a90 (a145 (a314 (a548 (a545 []))))))⟩,
  ⟨(555,63163933857297090189942342374901214697521541),868199,a211 (a227 (a290 (a568 (a458 (a90 (a277 (a314 (a548 (a545 [])))))))))⟩,
  ⟨(570,61619532719017287532717766674323195639678635),867274,a64 (a227 (a290 (a568 (a458 (a90 (a277 (a314 (a605 (a545 [])))))))))⟩,
  ⟨(585,60144404568022195652204044816349088992708215),866372,a227 (a290 (a610 (a314 (a605 (a545 [])))))⟩,
  ⟨(601,58642426931891236355754671376312347673472438),865437,a65 (a290 (a610 (a314 (a605 (a545 [])))))⟩,
  ⟨(617,57225475133523894886211423029527686420895051),864528,a65 (a290 (a610 (a91 (a278 (a605 (a545 []))))))⟩,
  ⟨(634,55780364456586017236842945538296820863667917),863589,a66 (a230 (a610 (a91 (a278 (a605 (a503 (a419 (a102 (a408 [])))))))))⟩,
  ⟨(651,54411020233628622102350833259250487382755863),862675,a66 (a230 (a610 (a91 (a278 (a605 (a503 (a419 (a102 (a408 [])))))))))⟩,
  ⟨(668,53108721649590702190378869650150828716122213),861786,a230 (a610 (a91 (a278 (a497 (a420 (a97 (a153 (a503 (a419 (a102 (a408 [])))))))))))⟩,
  ⟨(686,51794367864655075994406111393166159456204990),860870,a67 (a610 (a91 (a278 (a497 (a420 (a97 (a153 (a503 (a506 [])))))))))⟩,
  ⟨(705,50474608129564276127583816477675056349191651),859930,a531 (a539 (a497 (a420 (a97 (a153 (a503 (a506 [])))))))⟩,
  ⟨(724,49213351653226552500196442461330912241262069),859015,a207 (a288 (a606 (a497 (a420 (a97 (a153 (a503 (a506 []))))))))⟩,
  ⟨(744,47960967267439451984776556125962877028812378),858080,a69 (a288 (a606 (a497 (a468 (a503 (a506 []))))))⟩,
  ⟨(764,46764427243960295512387416195155063285365134),857169,a288 (a606 (a92 (a280 (a455 (a468 (a503 (a506 [])))))))⟩,
  ⟨(784,45629675082950320090231036050753028517880171),856284,a206 (a606 (a92 (a280 (a455 (a468 (a463 (a573 [])))))))⟩,
  ⟨(806,44436901069803825097740167841270135473810811),855337,a105 (a606 (a92 (a280 (a455 (a468 (a463 (a573 [])))))))⟩,
  ⟨(827,43357134651713184429528634929701005185916525),854457,a606 (a478 (a179 (a386 (a468 (a463 (a573 []))))))⟩,
  ⟨(850,42232566234020704961437987809214591550051782),853520,a205 (a293 (a616 (a478 (a179 (a386 (a468 (a602 [])))))))⟩,
  ⟨(873,41165433769212647742957393550052417388097264),852609,a104 (a293 (a616 (a529 (a386 (a468 (a602 []))))))⟩,
  ⟨(896,40144753390093935604556750604768774210592426),851723,a293 (a616 (a529 (a386 (a468 (a602 [])))))⟩,
  ⟨(920,39135772900578036395748808602031228408282995),850823,a208 (a616 (a529 (a386 (a468 (a202 (a602 []))))))⟩,
  ⟨(945,38136149672068629203416225462001096930350581),849911,a111 (a616 (a529 (a320 (a95 (a203 (a138 (a268 (a468 (a202 (a602 []))))))))))⟩,
  ⟨(971,37147567146939452039517722762295669789809811),848988,a616 (a529 (a142 (a204 (a94 (a163 (a95 (a203 (a138 (a268 (a468 (a202 (a602 []))))))))))))⟩,
  ⟨(997,36204828208726904480479641481542332541271666),848091,a209 (a300 (a372 (a572 (a529 (a142 (a204 (a94 (a163 (a95 (a203 (a138 (a268 (a468 (a202 (a602 [])))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step24 : link row24 state24 state25 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step25 : link row25 state25 state26 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step24
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step25
