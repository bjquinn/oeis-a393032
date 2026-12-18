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
namespace R26
def a0 (xs : List Step) : List Step := ⟨1,981332,(16,9880990276302807910947753914824982015)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,978955,(17,9708225389848383457454578428295711263)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,976720,(18,9504098586250739928749407613071789886)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,974610,(19,9311400306542582152195018224621198689)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,972612,(20,9128919365571781434124415860421837010)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970716,(21,8955669486011127320594107981425677225)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968911,(22,8790132415840676464225574351392692059)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967190,(23,8632839631605527961464675718786377417)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,965545,(24,8482471818731483870632912382333183722)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,963969,(25,8338515070062771228793956833217062370)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,962458,(26,8199680765608111717358127839684243398)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,961006,(27,8066966759798178654174891544218289126)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,959609,(28,7939171604604714938232946416956403658)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,958263,(29,7815495637078944498544630205797739180)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,956965,(30,7696708622837383164163642429064754543)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,955711,(31,7581364721305637843382899469144863727)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,954498,(32,7470399156333764713651397243587735063)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,953323,(33,7362383457423270401066471721504356022)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,952186,(34,7258214126589544857469915461119736326)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,951082,(35,7157152472457438215827651373365365872)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,950011,(36,7058573089251020543933230497263248569)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,948971,(37,6963224495839565923922219147952955679)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,947959,(38,6870065974846128449871279664223052566)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,946974,(39,6779937063155152289325408155090022424)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,946016,(40,6691597086351030546690896575690976368)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,945082,(41,6605984638109279486051246860256137595)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,944171,(42,6522061660145363830548460859827043841)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,943283,(43,6440665169752648749888328809459724859)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,942416,(44,6360757645279829537232566062639678653)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,941569,(45,6282657074878003723857963779943703845)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,940742,(46,6206757973442593186268954528659997398)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,939142,(48,6059584489897664584408512602839634611)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,937610,(50,5918611284393254302857009537900451864)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,936140,(52,5782788570056917123556447984574418553)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,935427,(53,5717403812274458368842200425087517621)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,934042,(55,5589861637120317484906234601975588311)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,933369,(56,5527622108008322620777374171035351317)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,932060,(58,5408347527298350024021144802421439720)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,931423,(59,5350540047806811550771336942058497966)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,930181,(61,5238607028747308879992332081665340281)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,929577,(62,5184959243608015973167063746171495572)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,928397,(64,5080686055836740267915452455251248530)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,927255,(66,4981370385912007807040491322993318660)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,926148,(68,4885218814581363493072237561981338122)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,924550,(71,4749352133694820452711125354587806961)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,923523,(73,4663201128823120215479478028477214985)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,922526,(75,4579946445244883595513446546239061909)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,921555,(77,4500290134373476998135749827503527597)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,920610,(79,4423380784504030517742536663540308162)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,919690,(81,4349096074088781778801836964013147058)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,918353,(84,4242521738606659234527236306499974627)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,916646,(88,4108801809976734829396733508136352295)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,915417,(91,4014057999833849960074306789748648279)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,913844,(95,3894797165994545048273586592991451897)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,912708,(98,3810082444200674527321073572971929858)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,911608,(101,3728897588005295214471992687450634922)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,909848,(106,3601555941851437586429807747866340799)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,908832,(109,3529212664652994460796144906014316719)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,907846,(112,3460025597003368312920761766608841535)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,906887,(115,3393525664296630648704564701104886120)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,905043,(121,3267691941744478335862356857900393971)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,903867,(125,3189050168879157351010709302782942749)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,902173,(131,3078034594418787022790296918011786148)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,901089,(135,3008288684135815722903456560812609132)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,900037,(139,2941462131616053236200922981300670530)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,898270,(146,2831822505309390248184338358595470842)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,897299,(150,2772488461517751133969142545200379855)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,895436,(158,2661514112073577805731304171370921543)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,894321,(163,2596546407276279929636526155517676388)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,892400,(172,2487137719104823608956563192781229266)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,890582,(181,2387041005368770104160084857513757437)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,888668,(191,2285071862552329346298617456295714968)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,886856,(201,2191222458233225328684933359310995869)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,885813,(207,2138637470662039084016050305584294421)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,883980,(218,2048590072245217287846145086224737417)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,883021,(224,2002705643677533386259017877026410827)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,881180,(236,1916798480575779024478718311404892483)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,880150,(243,1870163799472541249062066599785839044)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,878317,(256,1789347116243157741278010428351728719)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,877370,(263,1748626267950760934242025188092744921)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,875551,(277,1672619699211419974827375960550305491)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,874555,(285,1632207977477997315579982745534313995)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,872762,(300,1561374115619996514087302457953602599)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,871731,(309,1521802469513478140425138017398231546)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,869973,(325,1456428650662041439196873384311866423)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,868099,(343,1389146512876571093153517192658069817)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,867101,(353,1354402020671522219553274466544613279)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,865285,(372,1292979521818761373895870878854482345)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,863474,(392,1234172452561365190695879373654845600)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,861590,(414,1175311963588865717478490461941996202)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,859808,(436,1121769152493642374953572200760223391)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,857967,(460,1068744563982560297476893434573508955)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,855179,(499,992418730614931501367853536333052551)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,853378,(526,945590344025801682342093264292643661)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,851548,(555,900008011569267588594790622783673122)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,849757,(585,857148857042198896489797044157775318)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,847948,(617,815727567934304466051997687527035988)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,846131,(651,775827916960777018372733912338841316)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,844361,(686,738629319881239936231122687170169495)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,841624,(744,684081467385313357334060263578576115)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,839863,(784,650860281180491178854769901044075446)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,837152,(850,602422197342842865224055572260513246)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,834506,(920,558163445755069507947101113923691226)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,831827,(997,516291136393893902143728464435464224)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,828262,(555,900008011569267588594790622783673122)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,824761,(617,815727567934304466051997687527035988)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,821271,(686,738629319881239936231122687170169495)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,818609,(744,684081467385313357334060263578576115)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,814260,(850,602422197342842865224055572260513246)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨2,809081,(997,516291136393893902143728464435464224)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨3,803754,(784,650860281180491178854769901044075446)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨3,801160,(850,602422197342842865224055572260513246)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨3,796064,(997,516291136393893902143728464435464224)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨4,791994,(850,602422197342842865224055572260513246)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨4,786956,(997,516291136393893902143728464435464224)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨5,779964,(997,516291136393893902143728464435464224)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨6,774296,(997,516291136393893902143728464435464224)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨7,769536,(997,516291136393893902143728464435464224)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨9,761839,(997,516291136393893902143728464435464224)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨13,750715,(997,516291136393893902143728464435464224)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨21,736452,(997,516291136393893902143728464435464224)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,905953,(118,3329220268442371102537396718964676154)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,917489,(86,4174400755048415579471641076444801722)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,910893,(103,3676949620906334358165218648014348215)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨2,811686,(920,558163445755069507947101113923691226)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,938368,(49,5988109417756147901731498688598588256)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,893454,(167,2546573038152459458366406041959022488)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,896355,(154,2715861182381503177795335903048798188)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,925608,(69,4839374683961814844635562411341906174)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,889611,(186,2334734875506024793799363717679918084)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,857011,(473,1042089654054990161434879130757444945)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,899268,(142,2893465067029068331909419922068884779)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,914622,(93,3953443211354383157755342579602305315)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,903010,(128,3132434148872023723152135154146561982)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨17,742703,(997,516291136393893902143728464435464224)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,891580,(176,2441995347547367516894261079298115427)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨11,755749,(997,516291136393893902143728464435464224)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨3,807176,(705,719868301986786993314731332547189241)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,887750,(196,2236953706602668681575136399200942855)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨2,816897,(784,650860281180491178854769901044075446)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,884968,(212,2096635876473681573620480778742758113)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,830042,(526,945590344025801682342093264292643661)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨5,784118,(873,587115379857476197769438764091189782)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,882088,(230,1958679352192555150552238242965927773)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,879292,(249,1831849783781728458967758301659774022)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,826520,(585,857148857042198896489797044157775318)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨3,798628,(920,558163445755069507947101113923691226)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,876448,(270,1709683791836761066812671607740843206)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,843438,(705,719868301986786993314731332547189241)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,822994,(651,775827916960777018372733912338841316)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,869022,(334,1421980897184108208083489732974260180)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,873587,(293,1593510251856287555386736381898246034)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,838933,(806,633854558389309189437879902468050931)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨8,765437,(997,516291136393893902143728464435464224)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,870840,(317,1488454894024364256841093696274893310)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,866229,(362,1324572056595555104890684345007972562)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,862519,(403,1203978252562555285152997719886469220)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,864367,(382,1262934890307997650378267574063927471)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨4,789491,(920,558163445755069507947101113923691226)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,836258,(873,587115379857476197769438764091189782)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,833611,(945,543882100223544530855542231229141977)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,858875,(448,1094615203762064628512174944609763812)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,860687,(425,1147963950820306383564925131698534175)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,856153,(485,1018496270167901568048043215150915827)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,776789,(920,558163445755069507947101113923691226)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,854299,(512,969373827218737671006717442074131075)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,852482,(540,923054880566452370339332024414981751)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,805440,(744,684081467385313357334060263578576115)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,850640,(570,878092634464476320846177809134737323)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,848840,(601,835946422495491138096800648590912519)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,793679,(806,633854558389309189437879902468050931)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,847027,(634,795370549550126082591271785930798688)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨15,746431,(997,516291136393893902143728464435464224)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,845259,(668,757359004315454167652361995619985660)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,820374,(705,719868301986786993314731332547189241)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨1,842542,(724,701958328066283770270836581843906337)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨10,758635,(997,516291136393893902143728464435464224)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,840731,(764,667068914256898672427092955544697870)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,815993,(806,633854558389309189437879902468050931)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,838071,(827,618464517965343516653761034437464590)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,782475,(920,558163445755069507947101113923691226)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,813391,(873,587115379857476197769438764091189782)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,835389,(896,572593868695654571615443217786579379)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,832707,(971,529705940538618072256695720190738035)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨7,771187,(945,543882100223544530855542231229141977)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨2,810816,(945,543882100223544530855542231229141977)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,829171,(540,923054880566452370339332024414981751)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,830939,(512,969373827218737671006717442074131075)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,802865,(806,633854558389309189437879902468050931)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,827379,(570,878092634464476320846177809134737323)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,825629,(601,835946422495491138096800648590912519)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,823865,(634,795370549550126082591271785930798688)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,753123,(997,516291136393893902143728464435464224)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨8,767079,(945,543882100223544530855542231229141977)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨19,739406,(997,516291136393893902143728464435464224)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,800305,(873,587115379857476197769438764091189782)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,822145,(668,757359004315454167652361995619985660)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨3,797772,(945,543882100223544530855542231229141977)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,819502,(724,701958328066283770270836581843906337)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨6,778421,(873,587115379857476197769438764091189782)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨2,817741,(764,667068914256898672427092955544697870)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨5,785818,(827,618464517965343516653761034437464590)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨2,815154,(827,618464517965343516653761034437464590)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨4,794558,(784,650860281180491178854769901044075446)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,791148,(873,587115379857476197769438764091189782)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨2,812545,(896,572593868695654571615443217786579379)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨3,808059,(686,738629319881239936231122687170169495)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨2,809936,(971,529705940538618072256695720190738035)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨9,763473,(945,543882100223544530855542231229141977)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨4,788644,(945,543882100223544530855542231229141977)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨7,772831,(896,572593868695654571615443217786579379)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨14,748493,(997,516291136393893902143728464435464224)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨3,806318,(724,701958328066283770270836581843906337)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨5,781636,(945,543882100223544530855542231229141977)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨3,804586,(764,667068914256898672427092955544697870)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨3,802040,(827,618464517965343516653761034437464590)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨10,760263,(945,543882100223544530855542231229141977)⟩ :: xs
def a217 (xs : List Step) : List Step := a91 (a130 xs)
def a218 (xs : List Step) : List Step := a85 (a86 xs)
def a219 (xs : List Step) : List Step := a82 (a83 xs)
def a220 (xs : List Step) : List Step := a80 (a81 xs)
def a221 (xs : List Step) : List Step := a78 (a79 xs)
def a222 (xs : List Step) : List Step := a76 (a77 xs)
def a223 (xs : List Step) : List Step := a74 (a75 xs)
def a224 (xs : List Step) : List Step := a98 (a148 xs)
def a225 (xs : List Step) : List Step := a72 (a73 xs)
def a226 (xs : List Step) : List Step := a109 (a137 xs)
def a227 (xs : List Step) : List Step := a100 (a152 xs)
def a228 (xs : List Step) : List Step := a110 (a111 xs)
def a229 (xs : List Step) : List Step := a67 (a68 xs)
def a230 (xs : List Step) : List Step := a129 (a71 xs)
def a231 (xs : List Step) : List Step := a126 (a69 xs)
def a232 (xs : List Step) : List Step := a107 (a139 xs)
def a233 (xs : List Step) : List Step := a65 (a66 xs)
def a234 (xs : List Step) : List Step := a134 (a120 xs)
def a235 (xs : List Step) : List Step := a116 (a117 xs)
def a236 (xs : List Step) : List Step := a63 (a64 xs)
def a237 (xs : List Step) : List Step := a114 (a142 xs)
def a238 (xs : List Step) : List Step := a101 (a159 xs)
def a239 (xs : List Step) : List Step := a102 (a160 xs)
def a240 (xs : List Step) : List Step := a60 (a61 xs)
def a241 (xs : List Step) : List Step := a136 (a119 xs)
def a242 (xs : List Step) : List Step := a135 (a70 xs)
def a243 (xs : List Step) : List Step := a84 (a150 xs)
def a244 (xs : List Step) : List Step := a108 (a124 xs)
def a245 (xs : List Step) : List Step := a153 (a118 xs)
def a246 (xs : List Step) : List Step := a156 (a89 xs)
def a247 (xs : List Step) : List Step := a58 (a59 xs)
def a248 (xs : List Step) : List Step := a56 (a57 xs)
def a249 (xs : List Step) : List Step := a155 (a87 xs)
def a250 (xs : List Step) : List Step := a157 (a88 xs)
def a251 (xs : List Step) : List Step := a163 (a92 xs)
def a252 (xs : List Step) : List Step := a166 (a94 xs)
def a253 (xs : List Step) : List Step := a54 (a55 xs)
def a254 (xs : List Step) : List Step := a90 (a161 xs)
def a255 (xs : List Step) : List Step := a165 (a93 xs)
def a256 (xs : List Step) : List Step := a146 (a112 xs)
def a257 (xs : List Step) : List Step := a133 (a62 xs)
def a258 (xs : List Step) : List Step := a168 (a95 xs)
def a259 (xs : List Step) : List Step := a51 (a52 xs)
def a260 (xs : List Step) : List Step := a169 (a96 xs)
def a261 (xs : List Step) : List Step := a170 (a113 xs)
def a262 (xs : List Step) : List Step := a103 (a141 xs)
def a263 (xs : List Step) : List Step := a49 (a50 xs)
def a264 (xs : List Step) : List Step := a149 (a106 xs)
def a265 (xs : List Step) : List Step := a171 (a97 xs)
def a266 (xs : List Step) : List Step := a145 (a105 xs)
def a267 (xs : List Step) : List Step := a47 (a48 xs)
def a268 (xs : List Step) : List Step := a45 (a46 xs)
def a269 (xs : List Step) : List Step := a132 (a53 xs)
def a270 (xs : List Step) : List Step := a175 (a99 xs)
def a271 (xs : List Step) : List Step := a42 (a43 xs)
def a272 (xs : List Step) : List Step := a40 (a41 xs)
def a273 (xs : List Step) : List Step := a38 (a39 xs)
def a274 (xs : List Step) : List Step := a128 (a44 xs)
def a275 (xs : List Step) : List Step := a36 (a37 xs)
def a276 (xs : List Step) : List Step := a34 (a35 xs)
def a277 (xs : List Step) : List Step := a32 (a33 xs)
def a278 (xs : List Step) : List Step := a115 (a164 xs)
def a279 (xs : List Step) : List Step := a30 (a31 xs)
def a280 (xs : List Step) : List Step := a186 (a104 xs)
def a281 (xs : List Step) : List Step := a27 (a28 xs)
def a282 (xs : List Step) : List Step := a25 (a26 xs)
def a283 (xs : List Step) : List Step := a23 (a24 xs)
def a284 (xs : List Step) : List Step := a21 (a22 xs)
def a285 (xs : List Step) : List Step := a19 (a20 xs)
def a286 (xs : List Step) : List Step := a17 (a18 xs)
def a287 (xs : List Step) : List Step := a15 (a16 xs)
def a288 (xs : List Step) : List Step := a13 (a14 xs)
def a289 (xs : List Step) : List Step := a174 (a198 xs)
def a290 (xs : List Step) : List Step := a11 (a12 xs)
def a291 (xs : List Step) : List Step := a9 (a10 xs)
def a292 (xs : List Step) : List Step := a178 (a202 xs)
def a293 (xs : List Step) : List Step := a7 (a8 xs)
def a294 (xs : List Step) : List Step := a204 (a158 xs)
def a295 (xs : List Step) : List Step := a181 (a205 xs)
def a296 (xs : List Step) : List Step := a5 (a6 xs)
def a297 (xs : List Step) : List Step := a185 (a207 xs)
def a298 (xs : List Step) : List Step := a3 (a4 xs)
def a299 (xs : List Step) : List Step := a1 (a2 xs)
def a300 (xs : List Step) : List Step := a210 (a184 xs)
def a301 (xs : List Step) : List Step := a211 (a172 xs)
def a302 (xs : List Step) : List Step := a212 (a167 xs)
def a303 (xs : List Step) : List Step := a180 (a213 xs)
def a304 (xs : List Step) : List Step := a229 (a231 xs)
def a305 (xs : List Step) : List Step := a233 (a127 xs)
def a306 (xs : List Step) : List Step := a242 (a230 xs)
def a307 (xs : List Step) : List Step := a138 (a225 xs)
def a308 (xs : List Step) : List Step := a243 (a218 xs)
def a309 (xs : List Step) : List Step := a121 (a240 xs)
def a310 (xs : List Step) : List Step := a140 (a223 xs)
def a311 (xs : List Step) : List Step := a144 (a221 xs)
def a312 (xs : List Step) : List Step := a143 (a222 xs)
def a313 (xs : List Step) : List Step := a248 (a247 xs)
def a314 (xs : List Step) : List Step := a147 (a220 xs)
def a315 (xs : List Step) : List Step := a236 (a131 xs)
def a316 (xs : List Step) : List Step := a250 (a246 xs)
def a317 (xs : List Step) : List Step := a151 (a219 xs)
def a318 (xs : List Step) : List Step := a254 (a217 xs)
def a319 (xs : List Step) : List Step := a255 (a252 xs)
def a320 (xs : List Step) : List Step := a253 (a123 xs)
def a321 (xs : List Step) : List Step := a258 (a260 xs)
def a322 (xs : List Step) : List Step := a122 (a259 xs)
def a323 (xs : List Step) : List Step := a262 (a104 xs)
def a324 (xs : List Step) : List Step := a96 (a97 xs)
def a325 (xs : List Step) : List Step := a267 (a263 xs)
def a326 (xs : List Step) : List Step := a244 (a226 xs)
def a327 (xs : List Step) : List Step := a265 (a173 xs)
def a328 (xs : List Step) : List Step := a158 (a237 xs)
def a329 (xs : List Step) : List Step := a228 (a256 xs)
def a330 (xs : List Step) : List Step := a224 (a270 xs)
def a331 (xs : List Step) : List Step := a94 (a95 xs)
def a332 (xs : List Step) : List Step := a266 (a264 xs)
def a333 (xs : List Step) : List Step := a115 (a235 xs)
def a334 (xs : List Step) : List Step := a177 (a227 xs)
def a335 (xs : List Step) : List Step := a272 (a271 xs)
def a336 (xs : List Step) : List Step := a92 (a93 xs)
def a337 (xs : List Step) : List Step := a179 (a238 xs)
def a338 (xs : List Step) : List Step := a274 (a268 xs)
def a339 (xs : List Step) : List Step := a275 (a273 xs)
def a340 (xs : List Step) : List Step := a241 (a234 xs)
def a341 (xs : List Step) : List Step := a101 (a102 xs)
def a342 (xs : List Step) : List Step := a182 (a239 xs)
def a343 (xs : List Step) : List Step := a277 (a276 xs)
def a344 (xs : List Step) : List Step := a29 (a279 xs)
def a345 (xs : List Step) : List Step := a88 (a89 xs)
def a346 (xs : List Step) : List Step := a245 (a176 xs)
def a347 (xs : List Step) : List Step := a183 (a103 xs)
def a348 (xs : List Step) : List Step := a187 (a141 xs)
def a349 (xs : List Step) : List Step := a282 (a281 xs)
def a350 (xs : List Step) : List Step := a110 (a188 xs)
def a351 (xs : List Step) : List Step := a280 (a189 xs)
def a352 (xs : List Step) : List Step := a99 (a100 xs)
def a353 (xs : List Step) : List Step := a145 (a190 xs)
def a354 (xs : List Step) : List Step := a284 (a283 xs)
def a355 (xs : List Step) : List Step := a105 (a191 xs)
def a356 (xs : List Step) : List Step := a116 (a184 xs)
def a357 (xs : List Step) : List Step := a136 (a192 xs)
def a358 (xs : List Step) : List Step := a117 (a193 xs)
def a359 (xs : List Step) : List Step := a134 (a194 xs)
def a360 (xs : List Step) : List Step := a286 (a285 xs)
def a361 (xs : List Step) : List Step := a174 (a232 xs)
def a362 (xs : List Step) : List Step := a108 (a181 xs)
def a363 (xs : List Step) : List Step := a111 (a195 xs)
def a364 (xs : List Step) : List Step := a149 (a196 xs)
def a365 (xs : List Step) : List Step := a112 (a113 xs)
def a366 (xs : List Step) : List Step := a124 (a185 xs)
def a367 (xs : List Step) : List Step := a146 (a197 xs)
def a368 (xs : List Step) : List Step := a288 (a287 xs)
def a369 (xs : List Step) : List Step := a106 (a289 xs)
def a370 (xs : List Step) : List Step := a119 (a172 xs)
def a371 (xs : List Step) : List Step := a199 (a164 xs)
def a372 (xs : List Step) : List Step := a180 (a278 xs)
def a373 (xs : List Step) : List Step := a107 (a200 xs)
def a374 (xs : List Step) : List Step := a114 (a201 xs)
def a375 (xs : List Step) : List Step := a291 (a290 xs)
def a376 (xs : List Step) : List Step := a139 (a292 xs)
def a377 (xs : List Step) : List Step := a203 (a261 xs)
def a378 (xs : List Step) : List Step := a296 (a293 xs)
def a379 (xs : List Step) : List Step := a109 (a206 xs)
def a380 (xs : List Step) : List Step := a153 (a208 xs)
def a381 (xs : List Step) : List Step := a294 (a209 xs)
def a382 (xs : List Step) : List Step := a299 (a298 xs)
def a383 (xs : List Step) : List Step := a137 (a167 xs)
def a384 (xs : List Step) : List Step := a90 (a91 xs)
def a385 (xs : List Step) : List Step := a70 (a71 xs)
def a386 (xs : List Step) : List Step := a142 (a303 xs)
def a387 (xs : List Step) : List Step := a305 (a304 xs)
def a388 (xs : List Step) : List Step := a306 (a307 xs)
def a389 (xs : List Step) : List Step := a313 (a309 xs)
def a390 (xs : List Step) : List Step := a312 (a311 xs)
def a391 (xs : List Step) : List Step := a154 (a308 xs)
def a392 (xs : List Step) : List Step := a249 (a316 xs)
def a393 (xs : List Step) : List Step := a257 (a315 xs)
def a394 (xs : List Step) : List Step := a314 (a317 xs)
def a395 (xs : List Step) : List Step := a162 (a318 xs)
def a396 (xs : List Step) : List Step := a251 (a319 xs)
def a397 (xs : List Step) : List Step := a321 (a327 xs)
def a398 (xs : List Step) : List Step := a325 (a322 xs)
def a399 (xs : List Step) : List Step := a269 (a320 xs)
def a400 (xs : List Step) : List Step := a331 (a324 xs)
def a401 (xs : List Step) : List Step := a330 (a334 xs)
def a402 (xs : List Step) : List Step := a339 (a335 xs)
def a403 (xs : List Step) : List Step := a323 (a332 xs)
def a404 (xs : List Step) : List Step := a232 (a326 xs)
def a405 (xs : List Step) : List Step := a337 (a342 xs)
def a406 (xs : List Step) : List Step := a87 (a345 xs)
def a407 (xs : List Step) : List Step := a125 (a343 xs)
def a408 (xs : List Step) : List Step := a90 (a217 xs)
def a409 (xs : List Step) : List Step := a347 (a348 xs)
def a410 (xs : List Step) : List Step := a261 (a328 xs)
def a411 (xs : List Step) : List Step := a349 (a344 xs)
def a412 (xs : List Step) : List Step := a352 (a341 xs)
def a413 (xs : List Step) : List Step := a333 (a118 xs)
def a414 (xs : List Step) : List Step := a351 (a353 xs)
def a415 (xs : List Step) : List Step := a219 (a84 xs)
def a416 (xs : List Step) : List Step := a329 (a113 xs)
def a417 (xs : List Step) : List Step := a226 (a167 xs)
def a418 (xs : List Step) : List Step := a359 (a120 xs)
def a419 (xs : List Step) : List Step := a360 (a354 xs)
def a420 (xs : List Step) : List Step := a224 (a99 xs)
def a421 (xs : List Step) : List Step := a355 (a364 xs)
def a422 (xs : List Step) : List Step := a228 (a365 xs)
def a423 (xs : List Step) : List Step := a350 (a363 xs)
def a424 (xs : List Step) : List Step := a367 (a112 xs)
def a425 (xs : List Step) : List Step := a105 (a106 xs)
def a426 (xs : List Step) : List Step := a178 (a362 xs)
def a427 (xs : List Step) : List Step := a221 (a220 xs)
def a428 (xs : List Step) : List Step := a245 (a340 xs)
def a429 (xs : List Step) : List Step := a357 (a370 xs)
def a430 (xs : List Step) : List Step := a238 (a239 xs)
def a431 (xs : List Step) : List Step := a241 (a172 xs)
def a432 (xs : List Step) : List Step := a115 (a371 xs)
def a433 (xs : List Step) : List Step := a369 (a373 xs)
def a434 (xs : List Step) : List Step := a356 (a358 xs)
def a435 (xs : List Step) : List Step := a375 (a368 xs)
def a436 (xs : List Step) : List Step := a103 (a104 xs)
def a437 (xs : List Step) : List Step := a278 (a235 xs)
def a438 (xs : List Step) : List Step := a223 (a222 xs)
def a439 (xs : List Step) : List Step := a376 (a108 xs)
def a440 (xs : List Step) : List Step := a374 (a142 xs)
def a441 (xs : List Step) : List Step := a295 (a124 xs)
def a442 (xs : List Step) : List Step := a297 (a379 xs)
def a443 (xs : List Step) : List Step := a107 (a244 xs)
def a444 (xs : List Step) : List Step := a117 (a346 xs)
def a445 (xs : List Step) : List Step := a377 (a381 xs)
def a446 (xs : List Step) : List Step := a382 (a378 xs)
def a447 (xs : List Step) : List Step := a116 (a300 xs)
def a448 (xs : List Step) : List Step := a62 (a236 xs)
def a449 (xs : List Step) : List Step := a384 (a336 xs)
def a450 (xs : List Step) : List Step := a111 (a256 xs)
def a451 (xs : List Step) : List Step := a119 (a301 xs)
def a452 (xs : List Step) : List Step := a70 (a230 xs)
def a453 (xs : List Step) : List Step := a44 (a268 xs)
def a454 (xs : List Step) : List Step := a385 (a225 xs)
def a455 (xs : List Step) : List Step := a264 (a361 xs)
def a456 (xs : List Step) : List Step := a137 (a302 xs)
def a457 (xs : List Step) : List Step := a388 (a310 xs)
def a458 (xs : List Step) : List Step := a393 (a387 xs)
def a459 (xs : List Step) : List Step := a391 (a392 xs)
def a460 (xs : List Step) : List Step := a395 (a396 xs)
def a461 (xs : List Step) : List Step := a390 (a394 xs)
def a462 (xs : List Step) : List Step := a399 (a389 xs)
def a463 (xs : List Step) : List Step := a397 (a401 xs)
def a464 (xs : List Step) : List Step := a338 (a398 xs)
def a465 (xs : List Step) : List Step := a336 (a400 xs)
def a466 (xs : List Step) : List Step := a407 (a402 xs)
def a467 (xs : List Step) : List Step := a405 (a409 xs)
def a468 (xs : List Step) : List Step := a415 (a218 xs)
def a469 (xs : List Step) : List Step := a403 (a404 xs)
def a470 (xs : List Step) : List Step := a406 (a408 xs)
def a471 (xs : List Step) : List Step := a419 (a411 xs)
def a472 (xs : List Step) : List Step := a98 (a412 xs)
def a473 (xs : List Step) : List Step := a420 (a227 xs)
def a474 (xs : List Step) : List Step := a414 (a421 xs)
def a475 (xs : List Step) : List Step := a366 (a417 xs)
def a476 (xs : List Step) : List Step := a431 (a234 xs)
def a477 (xs : List Step) : List Step := a423 (a424 xs)
def a478 (xs : List Step) : List Step := a329 (a410 xs)
def a479 (xs : List Step) : List Step := a429 (a418 xs)
def a480 (xs : List Step) : List Step := a422 (a114 xs)
def a481 (xs : List Step) : List Step := a413 (a340 xs)
def a482 (xs : List Step) : List Step := a436 (a425 xs)
def a483 (xs : List Step) : List Step := a438 (a427 xs)
def a484 (xs : List Step) : List Step := a434 (a346 xs)
def a485 (xs : List Step) : List Step := a180 (a432 xs)
def a486 (xs : List Step) : List Step := a433 (a439 xs)
def a487 (xs : List Step) : List Step := a416 (a328 xs)
def a488 (xs : List Step) : List Step := a333 (a428 xs)
def a489 (xs : List Step) : List Step := a361 (a426 xs)
def a490 (xs : List Step) : List Step := a441 (a442 xs)
def a491 (xs : List Step) : List Step := a443 (a109 xs)
def a492 (xs : List Step) : List Step := a380 (a118 xs)
def a493 (xs : List Step) : List Step := a119 (a120 xs)
def a494 (xs : List Step) : List Step := a372 (a356 xs)
def a495 (xs : List Step) : List Step := a446 (a435 xs)
def a496 (xs : List Step) : List Step := a447 (a358 xs)
def a497 (xs : List Step) : List Step := a53 (a320 xs)
def a498 (xs : List Step) : List Step := a326 (a167 xs)
def a499 (xs : List Step) : List Step := a350 (a450 xs)
def a500 (xs : List Step) : List Step := a176 (a357 xs)
def a501 (xs : List Step) : List Step := a377 (a294 xs)
def a502 (xs : List Step) : List Step := a452 (a225 xs)
def a503 (xs : List Step) : List Step := a323 (a266 xs)
def a504 (xs : List Step) : List Step := a355 (a455 xs)
def a505 (xs : List Step) : List Step := a445 (a440 xs)
def a506 (xs : List Step) : List Step := a374 (a386 xs)
def a507 (xs : List Step) : List Step := a448 (a233 xs)
def a508 (xs : List Step) : List Step := a437 (a245 xs)
def a509 (xs : List Step) : List Step := a458 (a457 xs)
def a510 (xs : List Step) : List Step := a461 (a459 xs)
def a511 (xs : List Step) : List Step := a464 (a462 xs)
def a512 (xs : List Step) : List Step := a460 (a463 xs)
def a513 (xs : List Step) : List Step := a470 (a465 xs)
def a514 (xs : List Step) : List Step := a467 (a474 xs)
def a515 (xs : List Step) : List Step := a471 (a466 xs)
def a516 (xs : List Step) : List Step := a472 (a482 xs)
def a517 (xs : List Step) : List Step := a483 (a468 xs)
def a518 (xs : List Step) : List Step := a473 (a430 xs)
def a519 (xs : List Step) : List Step := a484 (a479 xs)
def a520 (xs : List Step) : List Step := a416 (a237 xs)
def a521 (xs : List Step) : List Step := a480 (a413 xs)
def a522 (xs : List Step) : List Step := a486 (a490 xs)
def a523 (xs : List Step) : List Step := a469 (a487 xs)
def a524 (xs : List Step) : List Step := a426 (a475 xs)
def a525 (xs : List Step) : List Step := a494 (a444 xs)
def a526 (xs : List Step) : List Step := a440 (a485 xs)
def a527 (xs : List Step) : List Step := a437 (a428 xs)
def a528 (xs : List Step) : List Step := a346 (a476 xs)
def a529 (xs : List Step) : List Step := a496 (a492 xs)
def a530 (xs : List Step) : List Step := a0 (a495 xs)
def a531 (xs : List Step) : List Step := a497 (a389 xs)
def a532 (xs : List Step) : List Step := a403 (a361 xs)
def a533 (xs : List Step) : List Step := a498 (a478 xs)
def a534 (xs : List Step) : List Step := a383 (a477 xs)
def a535 (xs : List Step) : List Step := a406 (a449 xs)
def a536 (xs : List Step) : List Step := a499 (a410 xs)
def a537 (xs : List Step) : List Step := a500 (a451 xs)
def a538 (xs : List Step) : List Step := a378 (a435 xs)
def a539 (xs : List Step) : List Step := a323 (a425 xs)
def a540 (xs : List Step) : List Step := a404 (a422 xs)
def a541 (xs : List Step) : List Step := a503 (a106 xs)
def a542 (xs : List Step) : List Step := a224 (a412 xs)
def a543 (xs : List Step) : List Step := a414 (a504 xs)
def a544 (xs : List Step) : List Step := a445 (a506 xs)
def a545 (xs : List Step) : List Step := a453 (a398 xs)
def a546 (xs : List Step) : List Step := a390 (a314 xs)
def a547 (xs : List Step) : List Step := a489 (a124 xs)
def a548 (xs : List Step) : List Step := a405 (a183 xs)
def a549 (xs : List Step) : List Step := a511 (a509 xs)
def a550 (xs : List Step) : List Step := a510 (a512 xs)
def a551 (xs : List Step) : List Step := a514 (a522 xs)
def a552 (xs : List Step) : List Step := a516 (a491 xs)
def a553 (xs : List Step) : List Step := a468 (a513 xs)
def a554 (xs : List Step) : List Step := a521 (a493 xs)
def a555 (xs : List Step) : List Step := a469 (a520 xs)
def a556 (xs : List Step) : List Step := a525 (a476 xs)
def a557 (xs : List Step) : List Step := a473 (a341 xs)
def a558 (xs : List Step) : List Step := a523 (a488 xs)
def a559 (xs : List Step) : List Step := a489 (a475 xs)
def a560 (xs : List Step) : List Step := a526 (a519 xs)
def a561 (xs : List Step) : List Step := a517 (a535 xs)
def a562 (xs : List Step) : List Step := a480 (a481 xs)
def a563 (xs : List Step) : List Step := a408 (a465 xs)
def a564 (xs : List Step) : List Step := a537 (a418 xs)
def a565 (xs : List Step) : List Step := a411 (a466 xs)
def a566 (xs : List Step) : List Step := a530 (a515 xs)
def a567 (xs : List Step) : List Step := a472 (a539 xs)
def a568 (xs : List Step) : List Step := a540 (a237 xs)
def a569 (xs : List Step) : List Step := a532 (a533 xs)
def a570 (xs : List Step) : List Step := a437 (a528 xs)
def a571 (xs : List Step) : List Step := a524 (a536 xs)
def a572 (xs : List Step) : List Step := a467 (a543 xs)
def a573 (xs : List Step) : List Step := a505 (a485 xs)
def a574 (xs : List Step) : List Step := a544 (a432 xs)
def a575 (xs : List Step) : List Step := a324 (a518 xs)
def a576 (xs : List Step) : List Step := a460 (a321 xs)
def a577 (xs : List Step) : List Step := a167 (a478 xs)
def a578 (xs : List Step) : List Step := a403 (a547 xs)
def a579 (xs : List Step) : List Step := a410 (a372 xs)
def a580 (xs : List Step) : List Step := a394 (a459 xs)
def a581 (xs : List Step) : List Step := a176 (a479 xs)
def a582 (xs : List Step) : List Step := a509 (a510 xs)
def a583 (xs : List Step) : List Step := a512 (a514 xs)
def a584 (xs : List Step) : List Step := a517 (a513 xs)
def a585 (xs : List Step) : List Step := a515 (a549 xs)
def a586 (xs : List Step) : List Step := a457 (a550 xs)
def a587 (xs : List Step) : List Step := a552 (a554 xs)
def a588 (xs : List Step) : List Step := a511 (a458 xs)
def a589 (xs : List Step) : List Step := a561 (a400 xs)
def a590 (xs : List Step) : List Step := a551 (a534 xs)
def a591 (xs : List Step) : List Step := a529 (a564 xs)
def a592 (xs : List Step) : List Step := a557 (a555 xs)
def a593 (xs : List Step) : List Step := a427 (a553 xs)
def a594 (xs : List Step) : List Step := a568 (a481 xs)
def a595 (xs : List Step) : List Step := a518 (a558 xs)
def a596 (xs : List Step) : List Step := a478 (a556 xs)
def a597 (xs : List Step) : List Step := a524 (a477 xs)
def a598 (xs : List Step) : List Step := a501 (a560 xs)
def a599 (xs : List Step) : List Step := a516 (a107 xs)
def a600 (xs : List Step) : List Step := a469 (a577 xs)
def a601 (xs : List Step) : List Step := a508 (a476 xs)
def a602 (xs : List Step) : List Step := a460 (a397 xs)
def a603 (xs : List Step) : List Step := a578 (a417 xs)
def a604 (xs : List Step) : List Step := a332 (a559 xs)
def a605 (xs : List Step) : List Step := a572 (a571 xs)
def a606 (xs : List Step) : List Step := a579 (a519 xs)
def a607 (xs : List Step) : List Step := a549 (a510 xs)
def a608 (xs : List Step) : List Step := a462 (a582 xs)
def a609 (xs : List Step) : List Step := a515 (a588 xs)
def a610 (xs : List Step) : List Step := a454 (a589 xs)
def a611 (xs : List Step) : List Step := a592 (a488 xs)
def a612 (xs : List Step) : List Step := a512 (a590 xs)
def a613 (xs : List Step) : List Step := a463 (a551 xs)
def a614 (xs : List Step) : List Step := a308 (a513 xs)
def a615 (xs : List Step) : List Step := a509 (a550 xs)
def a616 (xs : List Step) : List Step := a583 (a433 xs)
def a617 (xs : List Step) : List Step := a502 (a584 xs)
def a618 (xs : List Step) : List Step := a593 (a567 xs)
def a619 (xs : List Step) : List Step := a368 (a585 xs)
def a620 (xs : List Step) : List Step := a518 (a600 xs)
def a621 (xs : List Step) : List Step := a586 (a548 xs)
def a622 (xs : List Step) : List Step := a475 (a477 xs)
def a623 (xs : List Step) : List Step := a574 (a591 xs)
def a624 (xs : List Step) : List Step := a549 (a461 xs)
def a625 (xs : List Step) : List Step := a613 (a456 xs)
def a626 (xs : List Step) : List Step := a310 (a550 xs)
def a627 (xs : List Step) : List Step := a538 (a609 xs)
def a628 (xs : List Step) : List Step := a402 (a607 xs)
def a629 (xs : List Step) : List Step := a608 (a576 xs)
def a630 (xs : List Step) : List Step := a459 (a616 xs)
def a631 (xs : List Step) : List Step := a466 (a624 xs)
def a632 (xs : List Step) : List Step := a628 (a563 xs)
def a633 (xs : List Step) : List Step := a626 (a605 xs)
end R26
open R26 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row26 : Row := ⟨26, 16, 10477, 684205, [⟨(16,79973429766275178683633272109886429663565),1000000,a530 (a471 (a343 (a402 (a453 (a325 (a259 (a53 (a253 (a313 (a240 (a507 (a229 (a69 (a610 (a599 (a108 (a109 (a554 []))))))))))))))))))⟩,
  ⟨(17,78161074301149045212426334112582036928698),998160,a530 (a471 (a343 (a402 (a453 (a325 (a259 (a53 (a253 (a389 (a507 (a229 (a69 (a610 (a599 (a108 (a109 (a554 [])))))))))))))))))⟩,
  ⟨(18,76003255332407197211958856021540385937142),995965,a530 (a471 (a343 (a402 (a545 (a531 (a507 (a229 (a69 (a610 (a599 (a108 (a109 (a554 [])))))))))))))⟩,
  ⟨(19,73960315014344408432486280694986301980590),993892,a530 (a471 (a343 (a402 (a545 (a531 (a507 (a229 (a69 (a610 (a587 []))))))))))⟩,
  ⟨(20,72027043877656085484911216837161676265988),991930,a566 (a545 (a531 (a507 (a229 (a69 (a610 (a587 [])))))))⟩,
  ⟨(21,70190380332314672118454388882462014290739),990066,a566 (a545 (a531 (a507 (a304 (a610 (a587 []))))))⟩,
  ⟨(22,68443611119763252430966196708833936534768),988293,a566 (a545 (a531 (a448 (a387 (a610 (a587 []))))))⟩,
  ⟨(23,66776608782727235029597756347510270935332),986601,a566 (a464 (a531 (a448 (a387 (a610 (a587 []))))))⟩,
  ⟨(24,65183674933606874818349827001463477466070),984984,a566 (a464 (a531 (a448 (a387 (a502 (a589 (a587 [])))))))⟩,
  ⟨(25,63653109539807569872944019920057087751946),983435,a566 (a464 (a531 (a448 (a387 (a502 (a589 (a587 [])))))))⟩,
  ⟨(26,62189542925029842225279591335141067337384),981949,a566 (a464 (a531 (a448 (a387 (a617 (a587 []))))))⟩,
  ⟨(27,60803938490069705456253029308825896896581),980527,a495 (a515 (a464 (a531 (a62 (a315 (a387 (a617 (a587 []))))))))⟩,
  ⟨(28,59476375186978676096707015728038958056502),979158,a2 (a298 (a538 (a515 (a511 (a62 (a315 (a387 (a617 (a587 [])))))))))⟩,
  ⟨(29,58222694575975720515361603696905003364569),977834,a2 (a298 (a627 (a617 (a587 []))))⟩,
  ⟨(30,57022261827262934511866984414082119280121),976562,a298 (a627 (a617 (a552 (a521 (a119 (a234 []))))))⟩,
  ⟨(31,55873235029435579874286119165163863361899),975328,a298 (a627 (a617 (a552 (a521 (a119 (a234 []))))))⟩,
  ⟨(32,54780994397772245357455293458262381278423),974140,a4 (a627 (a306 (a225 (a584 (a552 (a521 (a119 (a234 []))))))))⟩,
  ⟨(33,53730019898822326958989843671067825431436),972984,a4 (a627 (a306 (a225 (a584 (a552 (a562 []))))))⟩,
  ⟨(34,52726740233096301893428424542064443863396),971870,a627 (a306 (a225 (a584 (a552 (a562 [])))))⟩,
  ⟨(35,51761607162364814581819663039846005889643),970788,a6 (a293 (a435 (a609 (a306 (a225 (a584 (a599 (a326 (a562 [])))))))))⟩,
  ⟨(36,50839325334335522182285608142271113279939),969734,a6 (a293 (a435 (a609 (a388 (a584 (a599 (a326 (a562 []))))))))⟩,
  ⟨(37,49947444437288131879011030062520408358934),968715,a293 (a435 (a609 (a388 (a584 (a599 (a326 (a562 [])))))))⟩,
  ⟨(38,49091759909956723989695937507473158092521),967719,a293 (a435 (a609 (a388 (a584 (a516 (a404 (a562 [])))))))⟩,
  ⟨(39,48265964531257930132701232105704969292539),966754,a8 (a435 (a609 (a388 (a584 (a516 (a404 (a562 [])))))))⟩,
  ⟨(40,47470320478935373451338241624647062864281),965815,a435 (a585 (a222 (a593 (a516 (a404 (a562 []))))))⟩,
  ⟨(41,46707970399552485849183034197591090618744),964896,a435 (a585 (a222 (a618 (a404 (a562 [])))))⟩,
  ⟨(42,45963531534233630687260298005905358020759),964003,a10 (a290 (a619 (a222 (a618 (a404 (a562 []))))))⟩,
  ⟨(43,45250831819642420838957362018429493804550),963129,a10 (a290 (a619 (a222 (a618 (a594 [])))))⟩,
  ⟨(44,44556867894083368225958187119234273412145),962279,a290 (a619 (a222 (a618 (a594 []))))⟩,
  ⟨(45,43888797048314025156628078063215534520507),961446,a290 (a619 (a312 (a618 (a594 []))))⟩,
  ⟨(46,43239917128647161827758599419484429763425),960635,a12 (a619 (a312 (a618 (a594 []))))⟩,
  ⟨(48,42002869015159831287235104669342610743698),959063,a619 (a390 (a220 (a553 (a567 (a594 [])))))⟩,
  ⟨(49,41413360558045500919023607071632473999556),958304,a14 (a287 (a585 (a390 (a220 (a553 (a472 (a541 (a594 []))))))))⟩,
  ⟨(50,40838416423919548396660582982181336835193),957557,a14 (a287 (a585 (a390 (a220 (a553 (a472 (a541 (a594 []))))))))⟩,
  ⟨(52,39741681621023397400181082084318074657692),956114,a287 (a585 (a390 (a220 (a553 (a472 (a541 (a404 (a520 (a481 [])))))))))⟩,
  ⟨(53,39214811335268820543017756690548046722571),955414,a16 (a585 (a390 (a220 (a553 (a472 (a541 (a404 (a520 (a481 [])))))))))⟩,
  ⟨(55,38207565746017893482325357514580372081663),954054,a585 (a546 (a553 (a472 (a541 (a404 (a520 (a481 [])))))))⟩,
  ⟨(56,37724709093804153101275875016001983346941),953394,a18 (a285 (a354 (a565 (a549 (a546 (a553 (a542 (a541 (a404 (a520 (a481 [])))))))))))⟩,
  ⟨(58,36791857625223800332622651674344495843849),952107,a285 (a354 (a565 (a549 (a546 (a553 (a542 (a541 (a404 (a520 (a481 []))))))))))⟩,
  ⟨(59,36346390661252696057697469284978139559148),951480,a285 (a354 (a565 (a549 (a546 (a553 (a542 (a555 (a481 []))))))))⟩,
  ⟨(61,35485084116060426367004672942983334936922),950263,a354 (a565 (a549 (a546 (a219 (a614 (a542 (a555 (a481 []))))))))⟩,
  ⟨(62,35070075936108388237938908681765338778454),949667,a354 (a565 (a549 (a546 (a219 (a614 (a542 (a555 (a481 []))))))))⟩,
  ⟨(64,34270906820409722122248820374696137441601),948508,a22 (a283 (a565 (a624 (a614 (a542 (a555 (a481 [])))))))⟩,
  ⟨(66,33505679932149644912152620796261945254244),947386,a283 (a565 (a624 (a614 (a542 (a555 (a481 []))))))⟩,
  ⟨(68,32778238716903843791560394386551588399235),946298,a565 (a624 (a614 (a611 [])))⟩,
  ⟨(69,32428121531084051978799678302958013106700),945768,a565 (a624 (a614 (a611 [])))⟩,
  ⟨(71,31744470512677804886078621464083280826020),944728,a26 (a281 (a344 (a631 (a614 (a611 [])))))⟩,
  ⟨(73,31093315604051232241636537849278324891074),943719,a281 (a344 (a631 (a391 (a513 (a611 [])))))⟩,
  ⟨(75,30466835412922439620724064301625628671681),942738,a344 (a631 (a391 (a249 (a345 (a563 (a611 []))))))⟩,
  ⟨(77,29868937945617049136707852725089381463704),941784,a279 (a631 (a391 (a249 (a88 (a246 (a563 (a611 [])))))))⟩,
  ⟨(79,29293793267941240639664929423135093642978),940859,a31 (a631 (a391 (a249 (a88 (a246 (a563 (a611 [])))))))⟩,
  ⟨(81,28744794913156512228317518181317822747221),939953,a31 (a631 (a391 (a249 (a88 (a246 (a563 (a611 [])))))))⟩,
  ⟨(84,27955026911860581416480667296225890967072),938637,a343 (a632 (a557 (a558 [])))⟩,
  ⟨(86,27453080479613627844300813031209822683138),937792,a33 (a276 (a632 (a557 (a558 []))))⟩,
  ⟨(88,26972530749441898031333272203691688501384),936961,a33 (a276 (a632 (a557 (a558 []))))⟩,
  ⟨(91,26278828882337276783481878295284309415143),935752,a276 (a632 (a473 (a238 (a102 (a558 [])))))⟩,
  ⟨(93,25841193636032074712581610584206929267505),934971,a35 (a632 (a595 []))⟩,
  ⟨(95,25412292759649899770453155280429125000633),934205,a632 (a595 [])⟩,
  ⟨(98,24802273607159241731633152233337105749946),933090,a37 (a273 (a335 (a607 (a318 (a465 (a595 []))))))⟩,
  ⟨(101,24217666881615006449384405992628713331184),932008,a273 (a335 (a607 (a318 (a465 (a595 [])))))⟩,
  ⟨(103,23846268161365753422718102343026083561152),931306,a39 (a335 (a607 (a395 (a465 (a595 [])))))⟩,
  ⟨(106,23309193958727355594588701010377671232995),930277,a335 (a607 (a395 (a251 (a93 (a400 (a595 []))))))⟩,
  ⟨(109,22795848064850380847564664251872696477658),929280,a41 (a271 (a607 (a395 (a251 (a93 (a400 (a595 [])))))))⟩,
  ⟨(112,22306541971835850848598133759038269519110),928310,a271 (a607 (a395 (a251 (a93 (a400 (a518 (a523 (a527 []))))))))⟩,
  ⟨(115,21838273663135110521503319160109883261543),927367,a43 (a607 (a395 (a251 (a255 (a400 (a518 (a523 (a527 []))))))))⟩,
  ⟨(118,21389262639308269773154416763077611332797),926446,a607 (a460 (a95 (a575 (a523 (a527 [])))))⟩,
  ⟨(121,20958506159153237360895606701442934732534),925554,a545 (a608 (a460 (a95 (a575 (a523 (a527 []))))))⟩,
  ⟨(125,20412657770448015355331281966496609852444),924397,a268 (a398 (a608 (a460 (a95 (a575 (a469 (a167 (a487 (a527 [])))))))))⟩,
  ⟨(128,20019689146965937436685061102742915758681),923554,a46 (a398 (a608 (a460 (a95 (a575 (a469 (a167 (a487 (a527 [])))))))))⟩,
  ⟨(131,19643858472625031405678885303573350087685),922732,a398 (a608 (a460 (a258 (a575 (a469 (a167 (a487 (a527 []))))))))⟩,
  ⟨(135,19162756213349912988933641702297851367101),921664,a48 (a263 (a322 (a608 (a460 (a258 (a575 (a469 (a167 (a487 (a527 []))))))))))⟩,
  ⟨(139,18707438653043764898402365921606351759074),920630,a263 (a322 (a629 (a97 (a518 (a469 (a167 (a487 (a527 []))))))))⟩,
  ⟨(142,18378182781561379930014444201192802760251),919872,a50 (a322 (a629 (a97 (a620 (a527 [])))))⟩,
  ⟨(146,17961567146830205993183869595894505251879),918890,a50 (a322 (a629 (a97 (a620 (a527 [])))))⟩,
  ⟨(150,17561378752122366955436705889566706183478),917935,a322 (a629 (a265 (a620 (a527 []))))⟩,
  ⟨(154,17178754501100917606118662564224535406636),917006,a259 (a629 (a265 (a620 (a601 []))))⟩,
  ⟨(158,16813326437978394188620492033611106581929),916103,a52 (a629 (a265 (a620 (a601 []))))⟩,
  ⟨(163,16377002702865654626914231301250347758288),915005,a608 (a602 (a620 (a601 [])))⟩,
  ⟨(167,16044415280553953447041711867023034507458),914152,a531 (a582 (a602 (a518 (a569 (a601 [])))))⟩,
  ⟨(172,15647485814926104081182445142004504080702),913116,a320 (a389 (a582 (a602 (a518 (a569 (a601 []))))))⟩,
  ⟨(176,15345240647396820656642382422134783576936),912309,a55 (a123 (a389 (a582 (a602 (a330 (a227 (a430 (a569 (a601 [])))))))))⟩,
  ⟨(181,14981884277433207160745210930485049025296),911326,a123 (a389 (a582 (a602 (a330 (a227 (a430 (a569 (a570 []))))))))⟩,
  ⟨(186,14635030944348369367090380409201836405374),910371,a389 (a582 (a602 (a330 (a227 (a430 (a569 (a570 [])))))))⟩,
  ⟨(191,14305529134658640868746406193159070586371),909443,a57 (a247 (a309 (a615 (a430 (a569 (a570 []))))))⟩,
  ⟨(196,13989191678906202604128978612832010785928),908540,a247 (a309 (a615 (a430 (a569 (a570 [])))))⟩,
  ⟨(201,13687684429356625655963213368570806053347),907660,a59 (a309 (a615 (a430 (a532 (a178 (a533 (a570 [])))))))⟩,
  ⟨(207,13342825359155036994427529418734227836157),906634,a309 (a615 (a337 (a239 (a532 (a178 (a533 (a570 [])))))))⟩,
  ⟨(212,13067056945786650937779381963389671010750),905802,a240 (a615 (a337 (a239 (a532 (a178 (a533 (a570 [])))))))⟩,
  ⟨(218,12752863589629882317268900966864989448551),904830,a61 (a615 (a337 (a239 (a532 (a178 (a533 (a372 (a235 (a528 [])))))))))⟩,
  ⟨(224,12453237836730718777067899631109863006192),903886,a615 (a337 (a239 (a603 (a478 (a372 (a235 (a528 [])))))))⟩,
  ⟨(230,12165860670709596466465411988984088910058),902967,a62 (a315 (a387 (a586 (a337 (a239 (a603 (a478 (a372 (a235 (a528 []))))))))))⟩,
  ⟨(236,11892968693312672680423980358839540885334),902073,a315 (a387 (a586 (a405 (a603 (a478 (a372 (a235 (a528 []))))))))⟩,
  ⟨(243,11589954465172619605980973448241032452108),901060,a64 (a131 (a387 (a621 (a603 (a478 (a372 (a235 (a528 []))))))))⟩,
  ⟨(249,11341403555870558608684942188813253174347),900213,a131 (a387 (a621 (a603 (a596 []))))⟩,
  ⟨(256,11064583918182767648080689232606660669196),899255,a387 (a621 (a603 (a596 [])))⟩,
  ⟨(263,10801826960510629508449651356718263544205),898323,a66 (a127 (a304 (a621 (a403 (a559 (a596 []))))))⟩,
  ⟨(270,10549969963561968802992249875648169149215),897416,a127 (a304 (a621 (a403 (a559 (a596 [])))))⟩,
  ⟨(277,10310455098153939180548630202577067576896),896533,a304 (a621 (a262 (a280 (a604 (a596 [])))))⟩,
  ⟨(285,10049916222561743271256512857740230210350),895552,a68 (a231 (a586 (a467 (a280 (a604 (a596 []))))))⟩,
  ⟨(293,9801686386026130909983260957272740347657),894596,a68 (a231 (a586 (a467 (a280 (a604 (a596 []))))))⟩,
  ⟨(300,9594700324142479995748429986627595194150),893784,a231 (a586 (a467 (a280 (a604 (a536 (a556 []))))))⟩,
  ⟨(309,9341502794547993633346481152637394015297),892769,a69 (a586 (a467 (a351 (a604 (a536 (a556 []))))))⟩,
  ⟨(317,9125645285103457630183143022392804758438),891891,a586 (a467 (a351 (a604 (a536 (a556 [])))))⟩,
  ⟨(325,8921245914995895484308196231023053982497),891037,a452 (a307 (a626 (a467 (a414 (a105 (a455 (a571 (a556 []))))))))⟩,
  ⟨(334,8701459935283209600355079887594325983952),890101,a230 (a307 (a633 (a556 [])))⟩,
  ⟨(343,8492175213537841517495753366605593955614),889191,a71 (a307 (a633 (a525 (a429 (a234 [])))))⟩,
  ⟨(353,8270219417083822221507297965972766511968),888209,a307 (a633 (a525 (a429 (a234 []))))⟩,
  ⟨(362,8080724395517734448386337819927984545290),887349,a225 (a633 (a372 (a484 (a429 (a234 [])))))⟩,
  ⟨(372,7880532027037820465220273712288740074549),886420,a73 (a633 (a372 (a519 [])))⟩,
  ⟨(382,7688647093702386668449894485551943573656),885516,a633 (a372 (a519 []))⟩,
  ⟨(392,7506792679197184706132902268058737721094),884636,a223 (a550 (a572 (a524 (a423 (a256 (a606 []))))))⟩,
  ⟨(403,7316342111659994065833856676673096772863),883695,a75 (a550 (a514 (a106 (a559 (a423 (a256 (a606 [])))))))⟩,
  ⟨(414,7134365688134660640145006622069674757334),882780,a550 (a514 (a106 (a559 (a423 (a256 (a606 []))))))⟩,
  ⟨(425,6961859599749104505587860890265514652312),881890,a222 (a311 (a580 (a583 (a106 (a559 (a477 (a606 [])))))))⟩,
  ⟨(436,6797594340898880657376071445872284141805),881024,a77 (a311 (a580 (a583 (a369 (a232 (a597 (a606 [])))))))⟩,
  ⟨(448,6625898364038019328747851299400954254709),880104,a311 (a580 (a583 (a369 (a232 (a597 (a606 []))))))⟩,
  ⟨(460,6463403872278965988862230607776201471576),879210,a221 (a580 (a583 (a369 (a232 (a597 (a410 (a485 (a519 []))))))))⟩,
  ⟨(473,6295241240571951214271968182444433665745),878268,a79 (a580 (a583 (a369 (a232 (a597 (a410 (a485 (a519 []))))))))⟩,
  ⟨(485,6147994259559917093110705455071113822910),877422,a580 (a616 (a139 (a597 (a410 (a485 (a519 []))))))⟩,
  ⟨(499,5984673193469576369803712499989945214039),876462,a220 (a317 (a630 (a139 (a597 (a261 (a158 (a560 [])))))))⟩,
  ⟨(512,5839835333993763775048867663018376964277),875596,a81 (a317 (a630 (a139 (a597 (a261 (a158 (a560 [])))))))⟩,
  ⟨(526,5692275098719182379680958511206713604815),874686,a317 (a630 (a376 (a362 (a622 (a377 (a158 (a560 [])))))))⟩,
  ⟨(540,5551483564095182822581332875832738836246),873802,a219 (a630 (a376 (a362 (a622 (a598 [])))))⟩,
  ⟨(555,5407395343121091503112345523662527508029),872885,a83 (a630 (a376 (a362 (a622 (a377 (a158 (a560 [])))))))⟩,
  ⟨(570,5271349814765047067591910571001208909658),871987,a83 (a630 (a376 (a362 (a622 (a598 [])))))⟩,
  ⟨(585,5141621249038715914701581672108958112812),871116,a459 (a583 (a486 (a295 (a622 (a598 [])))))⟩,
  ⟨(601,5009374658281852957189327115197808112657),870213,a308 (a392 (a583 (a486 (a295 (a622 (a598 []))))))⟩,
  ⟨(617,4884329468940202273053506766575311275179),869334,a150 (a218 (a392 (a583 (a486 (a295 (a366 (a379 (a534 (a598 [])))))))))⟩,
  ⟨(634,4757188315582355041293765900388936544165),868425,a218 (a392 (a583 (a486 (a295 (a366 (a379 (a534 (a598 []))))))))⟩,
  ⟨(651,4637218011266230925062114033051574316453),867542,a86 (a392 (a612 (a598 [])))⟩,
  ⟨(668,4522719137968685038966664123581740960704),866682,a392 (a612 (a501 (a526 (a434 (a492 (a581 []))))))⟩,
  ⟨(686,4407010079364200909146506461586945961211),865797,a87 (a316 (a612 (a501 (a526 (a434 (a492 (a581 [])))))))⟩,
  ⟨(705,4291272341624471728940646246594581404447),864887,a316 (a612 (a573 (a434 (a492 (a581 [])))))⟩,
  ⟨(724,4180813114719470666625205110410642490642),864003,a88 (a246 (a612 (a573 (a434 (a492 (a581 []))))))⟩,
  ⟨(744,4070981228833747070502165837614027921152),863098,a246 (a612 (a573 (a529 (a581 []))))⟩,
  ⟨(764,3966030803714184992557652340869334978897),862218,a89 (a612 (a573 (a529 (a581 []))))⟩,
  ⟨(784,3866597904658266848153320083685313232353),861361,a612 (a573 (a591 []))⟩,
  ⟨(806,3762203331851070842198148654827509695837),860445,a318 (a396 (a463 (a590 (a573 (a591 [])))))⟩,
  ⟨(827,3667962738070219439996055467305053658432),859594,a161 (a217 (a396 (a625 (a477 (a573 (a591 []))))))⟩,
  ⟨(850,3569860821913955697055911762134536910694),858688,a217 (a396 (a625 (a477 (a623 []))))⟩,
  ⟨(873,3476153902206475883121077123556418643053),857806,a130 (a396 (a625 (a477 (a623 []))))⟩,
  ⟨(896,3387567099675098752189949758617630298270),856949,a396 (a625 (a214 (a477 (a623 []))))⟩,
  ⟨(920,3299176107457655303387955371959698216134),856078,a92 (a319 (a625 (a214 (a477 (a623 [])))))⟩,
  ⟨(945,3212156741439358189795331670235563720647),855196,a319 (a625 (a214 (a350 (a215 (a363 (a424 (a623 [])))))))⟩,
  ⟨(971,3125506530514807780950222189186818465617),854301,a93 (a252 (a625 (a214 (a350 (a215 (a363 (a424 (a623 []))))))))⟩,
  ⟨(997,3043649946131691385469737153615683019005),853431,a252 (a625 (a214 (a350 (a215 (a363 (a424 (a574 (a529 (a216 (a564 []))))))))))⟩]⟩

namespace R27
def a0 (xs : List Step) : List Step := ⟨1,980619,(16,10609350926943554093535981124999805553)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,978335,(17,10417161294573592037219592422330437807)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,976187,(18,10192500168591122950219515880900254964)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,974159,(19,9980409182425277686539525054275795066)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,972239,(20,9778843203278786201278832924400465072)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,970416,(21,9588118758846410041748208743468623162)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968682,(22,9406536277997195700786555933367899432)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,967027,(23,9233297327332279944771805882731557158)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,965445,(24,9067717706701642594042264328082585720)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,963931,(25,8908454286990319486289488300336508192)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,962478,(26,8756237557452934096447130768285399626)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,961082,(27,8609963455981873455585413996678738287)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,959738,(28,8468535709978351069160299893073642880)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,958444,(29,8332871946442665772351609088921484539)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,957195,(30,8201391018468493788205383366087321469)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,955988,(31,8074873679716038058966779754019622377)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,954822,(32,7952573237695440338119436101558083073)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,953692,(33,7833554415068385524644461338540375459)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,952598,(34,7718797790839071279333359629549742695)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,951537,(35,7606867505198450085873224862023963873)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,950506,(36,7498740204861403760126767396597697892)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,949505,(37,7393098137515199487647539076685726868)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,948532,(38,7290892626847943329219222285240927690)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,947584,(39,7190967121587572621268090735886963757)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,946662,(40,7094118708684028981403748091475609144)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,945764,(41,6999223778059191810237341700212691450)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,944887,(42,6907167385242172000356298468846489098)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,944033,(43,6816845704286001680812369494029977076)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,943198,(44,6729231546412113446267188300044250854)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,942383,(45,6643025790157743293183489000029503937)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,941587,(46,6559401918122560718056717440288545769)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,940047,(48,6396887533291897504670734740126641119)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,938572,(50,6240825388348641193053692903893047562)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,937158,(52,6091571712118046609454809057256872486)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,936471,(53,6019353926042092148090319640983891859)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,935138,(55,5878504049850896854026388347843238330)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,934490,(56,5809905304820894079689227101147153250)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,933230,(58,5676704372871639406611052719929805620)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,932616,(59,5612321385559988461998368263520999521)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,931421,(61,5489156165235578352521117439343003190)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,930839,(62,5428963807490784065174889172399884584)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,929703,(64,5314198944201073889994828192387941685)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,928603,(66,5203863195546515250228340635648057744)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,927538,(68,5099131163727404562333641221941178222)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,925999,(71,4949353049417271958684516157570377676)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,925010,(73,4854540322368523664721425619437515205)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,924049,(75,4763827374560845737202583254287360763)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,923114,(77,4676706848543531839405143978551358106)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,922204,(79,4592609499977631645989051707742229691)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,921318,(81,4511940453971320303393033285688025639)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,920030,(84,4396465638087772106189574681199946295)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,918385,(88,4251661394050215418923456090267712426)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,917202,(91,4149630433272158603726441067477271220)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,915686,(95,4021231534371172004922829866219915982)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,914591,(98,3930306986774943813574401742588100958)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,913531,(101,3843400739678798459000264064472214177)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,911835,(106,3708071817859978812972366893468463053)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,910857,(109,3631090897750547568402568924218992383)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,909906,(112,3557951510695627515055304974648997892)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,908982,(115,3487832564222500719975957913528538728)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,907205,(121,3355434998817481622246476914254804198)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,906071,(125,3273134865285380240092883090629626033)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,904439,(131,3157283717347947813873002452979761513)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,903393,(135,3084694676981001546535949868727527395)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,902379,(139,3015230056447713325211800694464887732)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,900676,(146,2901786360617209951876250263676573355)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,899740,(150,2840546807683047668940804814166263091)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,897944,(158,2725973345238584045570898121345248908)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,896868,(163,2659221045917463312922006153118465592)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,895016,(172,2547134600350881350983562965686273641)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,893262,(181,2444899748883724107187942534307890973)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,891417,(191,2340014128269911306797114744187410375)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,889669,(201,2244704851361189553329641726832955120)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,888663,(207,2191043854028265964956065127450890964)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,886895,(218,2099373313171587211615367892980304372)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,885969,(224,2052301052160129020938504810621144059)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,884193,(236,1964842629796669721435602201435615580)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,883199,(243,1917054992247038195074233986954152075)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,881431,(256,1834561854789126869285125369545173208)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,880517,(263,1792948990690283476521752131165921840)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,878762,(277,1715323414774783002094682127434556253)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,877800,(285,1673814263661702965914004897025092521)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,876070,(300,1601482464925097437484784555872307572)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,875075,(309,1560878725564091535974999976143359237)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,873377,(325,1494096539686556010088457285950291900)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,871568,(343,1425006542922029579631310214557222292)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,868852,(372,1326463647083746126843865744162073916)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,867104,(392,1266206969243896359855775481697597031)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,865284,(414,1205862061657038674835443561253344783)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,863563,(436,1150944603850404073675977421498758931)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,861785,(460,1096518250716050967995514283468477902)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,860033,(485,1044972516343391913609413606182306434)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,857353,(526,970066619960597797838373375852516295)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,855585,(555,923264148678524613947411741521106831)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,853854,(585,879211789536227681549365673885364291)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,852107,(617,836580032370782703256679427457861279)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,850351,(651,795647159235293964905094571504029009)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,848640,(686,757354808895583163523234289418464352)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,845995,(744,701241065657426598619161048012188498)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,844292,(784,667138935074833056429043401561099109)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,841672,(850,617344087033085938113457648782062110)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,839114,(920,571920345805587125662882485817556932)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,836524,(997,528926059940431206465790424360483324)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨2,833077,(555,923264148678524613947411741521106831)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,829690,(617,836580032370782703256679427457861279)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,826314,(686,757354808895583163523234289418464352)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,823739,(744,701241065657426598619161048012188498)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,819530,(850,617344087033085938113457648782062110)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,814517,(997,528926059940431206465790424360483324)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨3,809361,(784,667138935074833056429043401561099109)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨3,806849,(850,617344087033085938113457648782062110)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨3,801914,(997,528926059940431206465790424360483324)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨4,797970,(850,617344087033085938113457648782062110)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨4,793089,(997,528926059940431206465790424360483324)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨5,786312,(997,528926059940431206465790424360483324)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨6,780817,(997,528926059940431206465790424360483324)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨7,776202,(997,528926059940431206465790424360483324)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨9,768735,(997,528926059940431206465790424360483324)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨13,757939,(997,528926059940431206465790424360483324)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨21,744087,(997,528926059940431206465790424360483324)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,870606,(353,1389616931579913604449661747136481723)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,919198,(86,4322377502876494456693220427930591535)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,908082,(118,3420234298313262481254083066145674381)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,939302,(49,6318113307749110985473561241837303419)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,912843,(103,3788209758717750830047232174203315900)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨2,817039,(920,571920345805587125662882485817556932)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,927017,(69,5047999798697075215192156701230422080)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,898830,(154,2782144353925685831840410691629789069)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,896032,(167,2608220265670710438535571106564996346)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,892326,(186,2391436705800078587594827701020000980)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,916435,(93,4083972608841429677817190983084279292)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,901638,(142,2965503549313690677503110558362076683)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,905245,(128,3213924622645060723164274722000813636)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,859092,(499,1018156285810657563822352397377917908)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨17,750159,(997,528926059940431206465790424360483324)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,894225,(176,2500185635641463480143185325512693839)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨11,762825,(997,528926059940431206465790424360483324)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨3,812674,(705,738010768470243562632803221812441552)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,890531,(196,2291585461851399290962157977810185130)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨2,822081,(784,667138935074833056429043401561099109)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,887847,(212,2148307371776536161744578777021129616)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨5,790339,(873,601631978043828753923592801691726337)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,834798,(526,970066619960597797838373375852516295)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,885069,(230,2007627606938026478474524945600824127)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,882371,(249,1878040335556680081898322258956826378)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,831392,(585,879211789536227681549365673885364291)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨3,804396,(920,571920345805587125662882485817556932)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,879627,(270,1753253712711253024483203315894359749)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,847748,(705,738010768470243562632803221812441552)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,827980,(651,795647159235293964905094571504029009)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,872460,(334,1458678035393310502928471127101005033)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,876866,(293,1634455182367872351569314695414618325)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,843394,(806,649634434347270990460609437806308547)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨8,772225,(997,528926059940431206465790424360483324)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,874215,(317,1526633517973884262084016568734892775)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,869763,(362,1358892091128557594263568060881342523)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,866181,(403,1235240436999803086439565350276239071)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,867966,(382,1295714656605320335577672355295970570)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨4,795545,(920,571920345805587125662882485817556932)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,840808,(873,601631978043828753923592801691726337)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,838249,(945,557187335847792361794959897181541724)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,862662,(448,1123090766458768377757506946009104277)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,864412,(425,1177853160552428405055257295381264113)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,860862,(473,1069018175992177600031008252206117357)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,783235,(920,571920345805587125662882485817556932)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,858243,(512,994353815692516429671189262675787682)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,856487,(540,946900131518895572204443812862962939)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,810993,(744,701241065657426598619161048012188498)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,854708,(570,900649134766819650098605054189331958)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,852968,(601,857413635587083356037501180686453986)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,799603,(806,649634434347270990460609437806308547)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,851217,(634,815585254456641324454188015898340898)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨15,753779,(997,528926059940431206465790424360483324)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,849508,(668,776518823179438541570448683253277310)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,846882,(724,719688083539814190868445543923935614)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,825447,(705,738010768470243562632803221812441552)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨10,765626,(997,528926059940431206465790424360483324)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,845132,(764,683770295605719305253629755517725994)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,821207,(806,649634434347270990460609437806308547)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,842560,(827,633840427434500384404264420865219401)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,788747,(920,571920345805587125662882485817556932)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,818689,(873,601631978043828753923592801691726337)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,839967,(896,586724900203380918528555126146983024)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,837374,(971,542711537053593428949046364078843644)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨2,816197,(945,557187335847792361794959897181541724)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨7,777802,(945,557187335847792361794959897181541724)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,833955,(540,946900131518895572204443812862962939)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,835665,(512,994353815692516429671189262675787682)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,808500,(806,649634434347270990460609437806308547)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,832223,(570,900649134766819650098605054189331958)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,830529,(601,857413635587083356037501180686453986)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,828823,(634,815585254456641324454188015898340898)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,760276,(997,528926059940431206465790424360483324)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨3,806020,(873,601631978043828753923592801691726337)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨8,773818,(945,557187335847792361794959897181541724)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨19,746957,(997,528926059940431206465790424360483324)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,827160,(668,776518823179438541570448683253277310)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨3,803567,(945,557187335847792361794959897181541724)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,824603,(724,719688083539814190868445543923935614)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨6,784816,(873,601631978043828753923592801691726337)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨2,822899,(764,683770295605719305253629755517725994)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,820395,(827,633840427434500384404264420865219401)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨5,791986,(827,633840427434500384404264420865219401)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨4,797151,(873,601631978043828753923592801691726337)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,800455,(784,667138935074833056429043401561099109)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨2,817870,(896,586724900203380918528555126146983024)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨3,813528,(686,757354808895583163523234289418464352)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨2,815345,(971,542711537053593428949046364078843644)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨4,794725,(945,557187335847792361794959897181541724)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨9,770321,(945,557187335847792361794959897181541724)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨7,779397,(896,586724900203380918528555126146983024)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨14,755782,(997,528926059940431206465790424360483324)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨3,811843,(724,719688083539814190868445543923935614)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨5,787934,(945,557187335847792361794959897181541724)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨3,810166,(764,683770295605719305253629755517725994)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨3,807700,(827,633840427434500384404264420865219401)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨10,767205,(945,557187335847792361794959897181541724)⟩ :: xs
def a217 (xs : List Step) : List Step := a85 (a120 xs)
def a218 (xs : List Step) : List Step := a91 (a133 xs)
def a219 (xs : List Step) : List Step := a82 (a83 xs)
def a220 (xs : List Step) : List Step := a80 (a81 xs)
def a221 (xs : List Step) : List Step := a78 (a79 xs)
def a222 (xs : List Step) : List Step := a76 (a77 xs)
def a223 (xs : List Step) : List Step := a74 (a75 xs)
def a224 (xs : List Step) : List Step := a72 (a73 xs)
def a225 (xs : List Step) : List Step := a108 (a137 xs)
def a226 (xs : List Step) : List Step := a97 (a148 xs)
def a227 (xs : List Step) : List Step := a109 (a110 xs)
def a228 (xs : List Step) : List Step := a67 (a68 xs)
def a229 (xs : List Step) : List Step := a99 (a152 xs)
def a230 (xs : List Step) : List Step := a65 (a66 xs)
def a231 (xs : List Step) : List Step := a115 (a116 xs)
def a232 (xs : List Step) : List Step := a129 (a71 xs)
def a233 (xs : List Step) : List Step := a106 (a139 xs)
def a234 (xs : List Step) : List Step := a63 (a64 xs)
def a235 (xs : List Step) : List Step := a134 (a119 xs)
def a236 (xs : List Step) : List Step := a113 (a141 xs)
def a237 (xs : List Step) : List Step := a128 (a69 xs)
def a238 (xs : List Step) : List Step := a100 (a159 xs)
def a239 (xs : List Step) : List Step := a60 (a61 xs)
def a240 (xs : List Step) : List Step := a101 (a160 xs)
def a241 (xs : List Step) : List Step := a136 (a118 xs)
def a242 (xs : List Step) : List Step := a153 (a117 xs)
def a243 (xs : List Step) : List Step := a58 (a59 xs)
def a244 (xs : List Step) : List Step := a135 (a70 xs)
def a245 (xs : List Step) : List Step := a84 (a150 xs)
def a246 (xs : List Step) : List Step := a56 (a57 xs)
def a247 (xs : List Step) : List Step := a107 (a125 xs)
def a248 (xs : List Step) : List Step := a156 (a88 xs)
def a249 (xs : List Step) : List Step := a155 (a86 xs)
def a250 (xs : List Step) : List Step := a54 (a55 xs)
def a251 (xs : List Step) : List Step := a157 (a87 xs)
def a252 (xs : List Step) : List Step := a161 (a90 xs)
def a253 (xs : List Step) : List Step := a165 (a92 xs)
def a254 (xs : List Step) : List Step := a166 (a93 xs)
def a255 (xs : List Step) : List Step := a146 (a111 xs)
def a256 (xs : List Step) : List Step := a51 (a52 xs)
def a257 (xs : List Step) : List Step := a132 (a62 xs)
def a258 (xs : List Step) : List Step := a162 (a89 xs)
def a259 (xs : List Step) : List Step := a95 (a96 xs)
def a260 (xs : List Step) : List Step := a168 (a94 xs)
def a261 (xs : List Step) : List Step := a49 (a50 xs)
def a262 (xs : List Step) : List Step := a47 (a48 xs)
def a263 (xs : List Step) : List Step := a149 (a105 xs)
def a264 (xs : List Step) : List Step := a170 (a112 xs)
def a265 (xs : List Step) : List Step := a45 (a46 xs)
def a266 (xs : List Step) : List Step := a102 (a142 xs)
def a267 (xs : List Step) : List Step := a145 (a104 xs)
def a268 (xs : List Step) : List Step := a130 (a53 xs)
def a269 (xs : List Step) : List Step := a42 (a43 xs)
def a270 (xs : List Step) : List Step := a174 (a98 xs)
def a271 (xs : List Step) : List Step := a40 (a41 xs)
def a272 (xs : List Step) : List Step := a37 (a38 xs)
def a273 (xs : List Step) : List Step := a126 (a44 xs)
def a274 (xs : List Step) : List Step := a35 (a36 xs)
def a275 (xs : List Step) : List Step := a33 (a34 xs)
def a276 (xs : List Step) : List Step := a114 (a164 xs)
def a277 (xs : List Step) : List Step := a30 (a31 xs)
def a278 (xs : List Step) : List Step := a28 (a29 xs)
def a279 (xs : List Step) : List Step := a123 (a32 xs)
def a280 (xs : List Step) : List Step := a26 (a27 xs)
def a281 (xs : List Step) : List Step := a186 (a103 xs)
def a282 (xs : List Step) : List Step := a24 (a25 xs)
def a283 (xs : List Step) : List Step := a22 (a23 xs)
def a284 (xs : List Step) : List Step := a20 (a21 xs)
def a285 (xs : List Step) : List Step := a18 (a19 xs)
def a286 (xs : List Step) : List Step := a16 (a17 xs)
def a287 (xs : List Step) : List Step := a14 (a15 xs)
def a288 (xs : List Step) : List Step := a12 (a13 xs)
def a289 (xs : List Step) : List Step := a175 (a198 xs)
def a290 (xs : List Step) : List Step := a10 (a11 xs)
def a291 (xs : List Step) : List Step := a8 (a9 xs)
def a292 (xs : List Step) : List Step := a178 (a201 xs)
def a293 (xs : List Step) : List Step := a6 (a7 xs)
def a294 (xs : List Step) : List Step := a203 (a158 xs)
def a295 (xs : List Step) : List Step := a4 (a5 xs)
def a296 (xs : List Step) : List Step := a181 (a205 xs)
def a297 (xs : List Step) : List Step := a184 (a207 xs)
def a298 (xs : List Step) : List Step := a2 (a3 xs)
def a299 (xs : List Step) : List Step := a0 (a1 xs)
def a300 (xs : List Step) : List Step := a210 (a185 xs)
def a301 (xs : List Step) : List Step := a211 (a172 xs)
def a302 (xs : List Step) : List Step := a212 (a167 xs)
def a303 (xs : List Step) : List Step := a127 (a228 xs)
def a304 (xs : List Step) : List Step := a244 (a232 xs)
def a305 (xs : List Step) : List Step := a122 (a239 xs)
def a306 (xs : List Step) : List Step := a138 (a224 xs)
def a307 (xs : List Step) : List Step := a140 (a223 xs)
def a308 (xs : List Step) : List Step := a245 (a217 xs)
def a309 (xs : List Step) : List Step := a246 (a243 xs)
def a310 (xs : List Step) : List Step := a144 (a221 xs)
def a311 (xs : List Step) : List Step := a143 (a222 xs)
def a312 (xs : List Step) : List Step := a131 (a230 xs)
def a313 (xs : List Step) : List Step := a147 (a220 xs)
def a314 (xs : List Step) : List Step := a251 (a248 xs)
def a315 (xs : List Step) : List Step := a151 (a219 xs)
def a316 (xs : List Step) : List Step := a163 (a218 xs)
def a317 (xs : List Step) : List Step := a253 (a254 xs)
def a318 (xs : List Step) : List Step := a257 (a234 xs)
def a319 (xs : List Step) : List Step := a258 (a252 xs)
def a320 (xs : List Step) : List Step := a250 (a124 xs)
def a321 (xs : List Step) : List Step := a121 (a256 xs)
def a322 (xs : List Step) : List Step := a260 (a169 xs)
def a323 (xs : List Step) : List Step := a262 (a261 xs)
def a324 (xs : List Step) : List Step := a94 (a259 xs)
def a325 (xs : List Step) : List Step := a95 (a171 xs)
def a326 (xs : List Step) : List Step := a247 (a225 xs)
def a327 (xs : List Step) : List Step := a266 (a103 xs)
def a328 (xs : List Step) : List Step := a96 (a173 xs)
def a329 (xs : List Step) : List Step := a158 (a236 xs)
def a330 (xs : List Step) : List Step := a92 (a93 xs)
def a331 (xs : List Step) : List Step := a226 (a270 xs)
def a332 (xs : List Step) : List Step := a227 (a255 xs)
def a333 (xs : List Step) : List Step := a114 (a231 xs)
def a334 (xs : List Step) : List Step := a271 (a269 xs)
def a335 (xs : List Step) : List Step := a267 (a263 xs)
def a336 (xs : List Step) : List Step := a177 (a229 xs)
def a337 (xs : List Step) : List Step := a272 (a39 xs)
def a338 (xs : List Step) : List Step := a89 (a90 xs)
def a339 (xs : List Step) : List Step := a273 (a265 xs)
def a340 (xs : List Step) : List Step := a179 (a238 xs)
def a341 (xs : List Step) : List Step := a241 (a235 xs)
def a342 (xs : List Step) : List Step := a275 (a274 xs)
def a343 (xs : List Step) : List Step := a100 (a101 xs)
def a344 (xs : List Step) : List Step := a182 (a240 xs)
def a345 (xs : List Step) : List Step := a87 (a88 xs)
def a346 (xs : List Step) : List Step := a242 (a176 xs)
def a347 (xs : List Step) : List Step := a278 (a277 xs)
def a348 (xs : List Step) : List Step := a282 (a280 xs)
def a349 (xs : List Step) : List Step := a98 (a99 xs)
def a350 (xs : List Step) : List Step := a183 (a102 xs)
def a351 (xs : List Step) : List Step := a187 (a142 xs)
def a352 (xs : List Step) : List Step := a109 (a188 xs)
def a353 (xs : List Step) : List Step := a281 (a189 xs)
def a354 (xs : List Step) : List Step := a284 (a283 xs)
def a355 (xs : List Step) : List Step := a145 (a190 xs)
def a356 (xs : List Step) : List Step := a104 (a191 xs)
def a357 (xs : List Step) : List Step := a136 (a192 xs)
def a358 (xs : List Step) : List Step := a115 (a185 xs)
def a359 (xs : List Step) : List Step := a110 (a193 xs)
def a360 (xs : List Step) : List Step := a286 (a285 xs)
def a361 (xs : List Step) : List Step := a107 (a181 xs)
def a362 (xs : List Step) : List Step := a111 (a112 xs)
def a363 (xs : List Step) : List Step := a116 (a194 xs)
def a364 (xs : List Step) : List Step := a175 (a233 xs)
def a365 (xs : List Step) : List Step := a125 (a184 xs)
def a366 (xs : List Step) : List Step := a134 (a195 xs)
def a367 (xs : List Step) : List Step := a149 (a196 xs)
def a368 (xs : List Step) : List Step := a288 (a287 xs)
def a369 (xs : List Step) : List Step := a146 (a197 xs)
def a370 (xs : List Step) : List Step := a118 (a172 xs)
def a371 (xs : List Step) : List Step := a105 (a289 xs)
def a372 (xs : List Step) : List Step := a180 (a276 xs)
def a373 (xs : List Step) : List Step := a199 (a164 xs)
def a374 (xs : List Step) : List Step := a106 (a200 xs)
def a375 (xs : List Step) : List Step := a291 (a290 xs)
def a376 (xs : List Step) : List Step := a139 (a292 xs)
def a377 (xs : List Step) : List Step := a113 (a202 xs)
def a378 (xs : List Step) : List Step := a264 (a294 xs)
def a379 (xs : List Step) : List Step := a295 (a293 xs)
def a380 (xs : List Step) : List Step := a108 (a206 xs)
def a381 (xs : List Step) : List Step := a299 (a298 xs)
def a382 (xs : List Step) : List Step := a153 (a209 xs)
def a383 (xs : List Step) : List Step := a70 (a71 xs)
def a384 (xs : List Step) : List Step := a137 (a167 xs)
def a385 (xs : List Step) : List Step := a303 (a237 xs)
def a386 (xs : List Step) : List Step := a306 (a307 xs)
def a387 (xs : List Step) : List Step := a309 (a305 xs)
def a388 (xs : List Step) : List Step := a311 (a310 xs)
def a389 (xs : List Step) : List Step := a249 (a314 xs)
def a390 (xs : List Step) : List Step := a154 (a308 xs)
def a391 (xs : List Step) : List Step := a318 (a312 xs)
def a392 (xs : List Step) : List Step := a313 (a315 xs)
def a393 (xs : List Step) : List Step := a319 (a316 xs)
def a394 (xs : List Step) : List Step := a317 (a322 xs)
def a395 (xs : List Step) : List Step := a323 (a321 xs)
def a396 (xs : List Step) : List Step := a325 (a328 xs)
def a397 (xs : List Step) : List Step := a268 (a320 xs)
def a398 (xs : List Step) : List Step := a330 (a324 xs)
def a399 (xs : List Step) : List Step := a331 (a336 xs)
def a400 (xs : List Step) : List Step := a337 (a334 xs)
def a401 (xs : List Step) : List Step := a233 (a326 xs)
def a402 (xs : List Step) : List Step := a327 (a335 xs)
def a403 (xs : List Step) : List Step := a340 (a344 xs)
def a404 (xs : List Step) : List Step := a345 (a338 xs)
def a405 (xs : List Step) : List Step := a279 (a342 xs)
def a406 (xs : List Step) : List Step := a264 (a329 xs)
def a407 (xs : List Step) : List Step := a333 (a117 xs)
def a408 (xs : List Step) : List Step := a348 (a347 xs)
def a409 (xs : List Step) : List Step := a349 (a343 xs)
def a410 (xs : List Step) : List Step := a350 (a351 xs)
def a411 (xs : List Step) : List Step := a219 (a84 xs)
def a412 (xs : List Step) : List Step := a217 (a86 xs)
def a413 (xs : List Step) : List Step := a353 (a355 xs)
def a414 (xs : List Step) : List Step := a225 (a167 xs)
def a415 (xs : List Step) : List Step := a332 (a112 xs)
def a416 (xs : List Step) : List Step := a360 (a354 xs)
def a417 (xs : List Step) : List Step := a352 (a359 xs)
def a418 (xs : List Step) : List Step := a227 (a362 xs)
def a419 (xs : List Step) : List Step := a366 (a119 xs)
def a420 (xs : List Step) : List Step := a104 (a105 xs)
def a421 (xs : List Step) : List Step := a226 (a98 xs)
def a422 (xs : List Step) : List Step := a221 (a220 xs)
def a423 (xs : List Step) : List Step := a356 (a367 xs)
def a424 (xs : List Step) : List Step := a361 (a365 xs)
def a425 (xs : List Step) : List Step := a369 (a111 xs)
def a426 (xs : List Step) : List Step := a102 (a103 xs)
def a427 (xs : List Step) : List Step := a242 (a341 xs)
def a428 (xs : List Step) : List Step := a238 (a240 xs)
def a429 (xs : List Step) : List Step := a241 (a172 xs)
def a430 (xs : List Step) : List Step := a364 (a178 xs)
def a431 (xs : List Step) : List Step := a357 (a370 xs)
def a432 (xs : List Step) : List Step := a114 (a373 xs)
def a433 (xs : List Step) : List Step := a371 (a374 xs)
def a434 (xs : List Step) : List Step := a375 (a368 xs)
def a435 (xs : List Step) : List Step := a223 (a222 xs)
def a436 (xs : List Step) : List Step := a276 (a231 xs)
def a437 (xs : List Step) : List Step := a358 (a363 xs)
def a438 (xs : List Step) : List Step := a377 (a141 xs)
def a439 (xs : List Step) : List Step := a204 (a378 xs)
def a440 (xs : List Step) : List Step := a376 (a107 xs)
def a441 (xs : List Step) : List Step := a296 (a125 xs)
def a442 (xs : List Step) : List Step := a297 (a380 xs)
def a443 (xs : List Step) : List Step := a62 (a234 xs)
def a444 (xs : List Step) : List Step := a106 (a247 xs)
def a445 (xs : List Step) : List Step := a116 (a346 xs)
def a446 (xs : List Step) : List Step := a381 (a379 xs)
def a447 (xs : List Step) : List Step := a115 (a300 xs)
def a448 (xs : List Step) : List Step := a383 (a224 xs)
def a449 (xs : List Step) : List Step := a70 (a232 xs)
def a450 (xs : List Step) : List Step := a118 (a301 xs)
def a451 (xs : List Step) : List Step := a44 (a265 xs)
def a452 (xs : List Step) : List Step := a230 (a228 xs)
def a453 (xs : List Step) : List Step := a110 (a255 xs)
def a454 (xs : List Step) : List Step := a137 (a302 xs)
def a455 (xs : List Step) : List Step := a385 (a304 xs)
def a456 (xs : List Step) : List Step := a386 (a388 xs)
def a457 (xs : List Step) : List Step := a390 (a389 xs)
def a458 (xs : List Step) : List Step := a387 (a391 xs)
def a459 (xs : List Step) : List Step := a394 (a396 xs)
def a460 (xs : List Step) : List Step := a339 (a395 xs)
def a461 (xs : List Step) : List Step := a399 (a403 xs)
def a462 (xs : List Step) : List Step := a405 (a400 xs)
def a463 (xs : List Step) : List Step := a218 (a398 xs)
def a464 (xs : List Step) : List Step := a411 (a412 xs)
def a465 (xs : List Step) : List Step := a410 (a413 xs)
def a466 (xs : List Step) : List Step := a402 (a401 xs)
def a467 (xs : List Step) : List Step := a97 (a409 xs)
def a468 (xs : List Step) : List Step := a416 (a408 xs)
def a469 (xs : List Step) : List Step := a421 (a229 xs)
def a470 (xs : List Step) : List Step := a424 (a414 xs)
def a471 (xs : List Step) : List Step := a417 (a425 xs)
def a472 (xs : List Step) : List Step := a426 (a420 xs)
def a473 (xs : List Step) : List Step := a429 (a235 xs)
def a474 (xs : List Step) : List Step := a406 (a372 xs)
def a475 (xs : List Step) : List Step := a418 (a113 xs)
def a476 (xs : List Step) : List Step := a407 (a341 xs)
def a477 (xs : List Step) : List Step := a423 (a433 xs)
def a478 (xs : List Step) : List Step := a435 (a422 xs)
def a479 (xs : List Step) : List Step := a431 (a419 xs)
def a480 (xs : List Step) : List Step := a437 (a346 xs)
def a481 (xs : List Step) : List Step := a438 (a180 xs)
def a482 (xs : List Step) : List Step := a415 (a236 xs)
def a483 (xs : List Step) : List Step := a118 (a119 xs)
def a484 (xs : List Step) : List Step := a333 (a427 xs)
def a485 (xs : List Step) : List Step := a167 (a332 xs)
def a486 (xs : List Step) : List Step := a440 (a441 xs)
def a487 (xs : List Step) : List Step := a404 (a91 xs)
def a488 (xs : List Step) : List Step := a444 (a108 xs)
def a489 (xs : List Step) : List Step := a439 (a208 xs)
def a490 (xs : List Step) : List Step := a358 (a445 xs)
def a491 (xs : List Step) : List Step := a446 (a434 xs)
def a492 (xs : List Step) : List Step := a382 (a117 xs)
def a493 (xs : List Step) : List Step := a432 (a447 xs)
def a494 (xs : List Step) : List Step := a329 (a436 xs)
def a495 (xs : List Step) : List Step := a69 (a448 xs)
def a496 (xs : List Step) : List Step := a263 (a430 xs)
def a497 (xs : List Step) : List Step := a442 (a384 xs)
def a498 (xs : List Step) : List Step := a176 (a357 xs)
def a499 (xs : List Step) : List Step := a443 (a452 xs)
def a500 (xs : List Step) : List Step := a53 (a320 xs)
def a501 (xs : List Step) : List Step := a449 (a224 xs)
def a502 (xs : List Step) : List Step := a327 (a267 xs)
def a503 (xs : List Step) : List Step := a352 (a453 xs)
def a504 (xs : List Step) : List Step := a106 (a107 xs)
def a505 (xs : List Step) : List Step := a308 (a86 xs)
def a506 (xs : List Step) : List Step := a392 (a457 xs)
def a507 (xs : List Step) : List Step := a458 (a455 xs)
def a508 (xs : List Step) : List Step := a393 (a459 xs)
def a509 (xs : List Step) : List Step := a460 (a397 xs)
def a510 (xs : List Step) : List Step := a461 (a465 xs)
def a511 (xs : List Step) : List Step := a404 (a463 xs)
def a512 (xs : List Step) : List Step := a468 (a462 xs)
def a513 (xs : List Step) : List Step := a467 (a472 xs)
def a514 (xs : List Step) : List Step := a478 (a464 xs)
def a515 (xs : List Step) : List Step := a428 (a466 xs)
def a516 (xs : List Step) : List Step := a480 (a479 xs)
def a517 (xs : List Step) : List Step := a475 (a407 xs)
def a518 (xs : List Step) : List Step := a477 (a486 xs)
def a519 (xs : List Step) : List Step := a487 (a398 xs)
def a520 (xs : List Step) : List Step := a485 (a406 xs)
def a521 (xs : List Step) : List Step := a346 (a473 xs)
def a522 (xs : List Step) : List Step := a489 (a481 xs)
def a523 (xs : List Step) : List Step := a474 (a490 xs)
def a524 (xs : List Step) : List Step := a470 (a471 xs)
def a525 (xs : List Step) : List Step := a402 (a430 xs)
def a526 (xs : List Step) : List Step := a482 (a476 xs)
def a527 (xs : List Step) : List Step := a493 (a363 xs)
def a528 (xs : List Step) : List Step := a469 (a343 xs)
def a529 (xs : List Step) : List Step := a415 (a494 xs)
def a530 (xs : List Step) : List Step := a329 (a484 xs)
def a531 (xs : List Step) : List Step := a498 (a450 xs)
def a532 (xs : List Step) : List Step := a499 (a495 xs)
def a533 (xs : List Step) : List Step := a385 (a501 xs)
def a534 (xs : List Step) : List Step := a401 (a418 xs)
def a535 (xs : List Step) : List Step := a500 (a387 xs)
def a536 (xs : List Step) : List Step := a379 (a434 xs)
def a537 (xs : List Step) : List Step := a502 (a105 xs)
def a538 (xs : List Step) : List Step := a226 (a409 xs)
def a539 (xs : List Step) : List Step := a356 (a496 xs)
def a540 (xs : List Step) : List Step := a442 (a454 xs)
def a541 (xs : List Step) : List Step := a342 (a400 xs)
def a542 (xs : List Step) : List Step := a504 (a108 xs)
def a543 (xs : List Step) : List Step := a451 (a395 xs)
def a544 (xs : List Step) : List Step := a456 (a313 xs)
def a545 (xs : List Step) : List Step := a436 (a242 xs)
def a546 (xs : List Step) : List Step := a417 (a255 xs)
def a547 (xs : List Step) : List Step := a456 (a506 xs)
def a548 (xs : List Step) : List Step := a509 (a507 xs)
def a549 (xs : List Step) : List Step := a508 (a510 xs)
def a550 (xs : List Step) : List Step := a469 (a515 xs)
def a551 (xs : List Step) : List Step := a517 (a483 xs)
def a552 (xs : List Step) : List Step := a464 (a511 xs)
def a553 (xs : List Step) : List Step := a432 (a516 xs)
def a554 (xs : List Step) : List Step := a519 (a513 xs)
def a555 (xs : List Step) : List Step := a471 (a522 xs)
def a556 (xs : List Step) : List Step := a527 (a492 xs)
def a557 (xs : List Step) : List Step := a528 (a466 xs)
def a558 (xs : List Step) : List Step := a529 (a427 xs)
def a559 (xs : List Step) : List Step := a523 (a473 xs)
def a560 (xs : List Step) : List Step := a408 (a462 xs)
def a561 (xs : List Step) : List Step := a415 (a530 xs)
def a562 (xs : List Step) : List Step := a520 (a436 xs)
def a563 (xs : List Step) : List Step := a518 (a497 xs)
def a564 (xs : List Step) : List Step := a531 (a419 xs)
def a565 (xs : List Step) : List Step := a491 (a512 xs)
def a566 (xs : List Step) : List Step := a533 (a514 xs)
def a567 (xs : List Step) : List Step := a475 (a476 xs)
def a568 (xs : List Step) : List Step := a534 (a236 xs)
def a569 (xs : List Step) : List Step := a482 (a484 xs)
def a570 (xs : List Step) : List Step := a338 (a463 xs)
def a571 (xs : List Step) : List Step := a474 (a231 xs)
def a572 (xs : List Step) : List Step := a391 (a455 xs)
def a573 (xs : List Step) : List Step := a430 (a470 xs)
def a574 (xs : List Step) : List Step := a439 (a481 xs)
def a575 (xs : List Step) : List Step := a393 (a394 xs)
def a576 (xs : List Step) : List Step := a461 (a183 xs)
def a577 (xs : List Step) : List Step := a477 (a376 xs)
def a578 (xs : List Step) : List Step := a547 (a508 xs)
def a579 (xs : List Step) : List Step := a512 (a548 xs)
def a580 (xs : List Step) : List Step := a397 (a507 xs)
def a581 (xs : List Step) : List Step := a506 (a549 xs)
def a582 (xs : List Step) : List Step := a488 (a551 xs)
def a583 (xs : List Step) : List Step := a511 (a513 xs)
def a584 (xs : List Step) : List Step := a514 (a554 xs)
def a585 (xs : List Step) : List Step := a552 (a467 xs)
def a586 (xs : List Step) : List Step := a456 (a392 xs)
def a587 (xs : List Step) : List Step := a568 (a476 xs)
def a588 (xs : List Step) : List Step := a557 (a569 xs)
def a589 (xs : List Step) : List Step := a571 (a521 xs)
def a590 (xs : List Step) : List Step := a556 (a564 xs)
def a591 (xs : List Step) : List Step := a539 (a470 xs)
def a592 (xs : List Step) : List Step := a474 (a516 xs)
def a593 (xs : List Step) : List Step := a574 (a553 xs)
def a594 (xs : List Step) : List Step := a563 (a555 xs)
def a595 (xs : List Step) : List Step := a459 (a510 xs)
def a596 (xs : List Step) : List Step := a518 (a540 xs)
def a597 (xs : List Step) : List Step := a550 (a561 xs)
def a598 (xs : List Step) : List Step := a520 (a545 xs)
def a599 (xs : List Step) : List Step := a326 (a562 xs)
def a600 (xs : List Step) : List Step := a335 (a573 xs)
def a601 (xs : List Step) : List Step := a503 (a559 xs)
def a602 (xs : List Step) : List Step := a577 (a524 xs)
def a603 (xs : List Step) : List Step := a548 (a547 xs)
def a604 (xs : List Step) : List Step := a514 (a583 xs)
def a605 (xs : List Step) : List Step := a578 (a399 xs)
def a606 (xs : List Step) : List Step := a532 (a584 xs)
def a607 (xs : List Step) : List Step := a434 (a579 xs)
def a608 (xs : List Step) : List Step := a332 (a589 xs)
def a609 (xs : List Step) : List Step := a457 (a549 xs)
def a610 (xs : List Step) : List Step := a542 (a551 xs)
def a611 (xs : List Step) : List Step := a536 (a512 xs)
def a612 (xs : List Step) : List Step := a505 (a511 xs)
def a613 (xs : List Step) : List Step := a598 (a473 xs)
def a614 (xs : List Step) : List Step := a599 (a521 xs)
def a615 (xs : List Step) : List Step := a388 (a581 xs)
def a616 (xs : List Step) : List Step := a595 (a596 xs)
def a617 (xs : List Step) : List Step := a580 (a547 xs)
def a618 (xs : List Step) : List Step := a560 (a548 xs)
def a619 (xs : List Step) : List Step := a579 (a386 xs)
def a620 (xs : List Step) : List Step := a603 (a570 xs)
def a621 (xs : List Step) : List Step := a572 (a605 xs)
def a622 (xs : List Step) : List Step := a455 (a578 xs)
def a623 (xs : List Step) : List Step := a611 (a509 xs)
def a624 (xs : List Step) : List Step := a609 (a602 xs)
def a625 (xs : List Step) : List Step := a549 (a594 xs)
def a626 (xs : List Step) : List Step := a462 (a548 xs)
def a627 (xs : List Step) : List Step := a368 (a619 xs)
def a628 (xs : List Step) : List Step := a618 (a544 xs)
def a629 (xs : List Step) : List Step := a617 (a575 xs)
def a630 (xs : List Step) : List Step := a626 (a586 xs)
end R27
open R27 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row27 : Row := ⟨27, 16, 7156, 599778, [⟨(16,82822811357194138553493194142631342431235),1000000,a491 (a468 (a32 (a541 (a451 (a323 (a256 (a53 (a250 (a309 (a239 (a532 (a478 (a411 (a85 (a86 (a554 (a610 [])))))))))))))))))⟩,
  ⟨(17,80920264471405524483411748713730015443284),998201,a491 (a468 (a32 (a541 (a451 (a323 (a256 (a53 (a250 (a309 (a239 (a606 (a610 []))))))))))))⟩,
  ⟨(18,78680148460425920497752625902461108149582),996084,a491 (a468 (a32 (a541 (a543 (a53 (a250 (a309 (a239 (a606 (a610 []))))))))))⟩,
  ⟨(19,76567293017269913022584175025468825297118),994087,a491 (a468 (a32 (a541 (a543 (a53 (a250 (a387 (a606 (a610 [])))))))))⟩,
  ⟨(20,74565761771887527587622447587795709147837),992195,a565 (a543 (a53 (a250 (a387 (a606 (a610 []))))))⟩,
  ⟨(21,72664774900646785631788782510947801965837),990398,a565 (a543 (a535 (a606 (a610 []))))⟩,
  ⟨(22,70855930830443943051530127554827313734150),988688,a565 (a543 (a535 (a606 (a582 []))))⟩,
  ⟨(23,69130685189896927128538457105664533761904),987057,a565 (a460 (a535 (a606 (a582 []))))⟩,
  ⟨(24,67480738007084258952497369694060457250287),985497,a565 (a460 (a535 (a443 (a230 (a303 (a495 (a584 (a582 []))))))))⟩,
  ⟨(25,65900807740219629682642441994562947518807),984003,a565 (a460 (a535 (a443 (a230 (a385 (a448 (a584 (a582 []))))))))⟩,
  ⟨(26,64385300905645442038521401832110005863690),982570,a565 (a460 (a535 (a443 (a230 (a566 (a554 (a582 [])))))))⟩,
  ⟨(27,62923332347912620284432143633085032658487),981192,a565 (a460 (a535 (a443 (a230 (a566 (a554 (a582 [])))))))⟩,
  ⟨(28,61546534836464848165182169745446079647850),979875,a1 (a298 (a623 (a387 (a443 (a230 (a566 (a554 (a582 []))))))))⟩,
  ⟨(29,60223780684895969420291384599965580476656),978605,a298 (a623 (a387 (a443 (a312 (a566 (a554 (a582 [])))))))⟩,
  ⟨(30,58971723952886225486836777381271717944954),977372,a298 (a623 (a458 (a566 (a554 (a582 [])))))⟩,
  ⟨(31,57771915912489567331406161662396785753073),976189,a3 (a623 (a458 (a566 (a583 (a582 [])))))⟩,
  ⟨(32,56622172774674175341916808376144214161470),975037,a3 (a623 (a458 (a566 (a583 (a582 [])))))⟩,
  ⟨(33,55527810771125161294956839505696354474678),973930,a623 (a458 (a566 (a583 (a488 (a517 (a118 (a235 [])))))))⟩,
  ⟨(34,54475090934493261690999357371352964107096),972849,a536 (a579 (a224 (a604 (a488 (a517 (a118 (a235 [])))))))⟩,
  ⟨(35,53466666199678873001562097357659130882035),971808,a5 (a293 (a607 (a224 (a604 (a488 (a517 (a118 (a235 []))))))))⟩,
  ⟨(36,52495926430045419905063293733923583105207),970797,a293 (a607 (a224 (a604 (a488 (a567 [])))))⟩,
  ⟨(37,51570749474850530123222500472907774275252),969809,a293 (a607 (a224 (a604 (a106 (a326 (a567 []))))))⟩,
  ⟨(38,50670655995785415293889617866332533684739),968854,a7 (a607 (a224 (a604 (a106 (a326 (a567 []))))))⟩,
  ⟨(39,49811496317769279701807694956133715669352),967919,a7 (a607 (a306 (a604 (a106 (a326 (a567 []))))))⟩,
  ⟨(40,48981383084650987224250547858351589653122),967014,a607 (a306 (a604 (a401 (a567 []))))⟩,
  ⟨(41,48176169752295881361899594786017856041186),966126,a607 (a306 (a604 (a401 (a567 []))))⟩,
  ⟨(42,47405193505735852495476145256025376896098),965267,a9 (a290 (a627 (a222 (a422 (a552 (a513 (a401 (a567 []))))))))⟩,
  ⟨(43,46653319963913869530833312443476975604693),964423,a9 (a290 (a627 (a222 (a422 (a552 (a513 (a401 (a567 []))))))))⟩,
  ⟨(44,45933655829178115037744599269207122611405),963604,a290 (a627 (a222 (a422 (a552 (a513 (a587 []))))))⟩,
  ⟨(45,45229410327034006605138286007924001389297),962804,a11 (a627 (a222 (a422 (a552 (a513 (a587 []))))))⟩,
  ⟨(46,44556542744870330076466575866434017920466),962018,a11 (a627 (a222 (a422 (a585 (a327 (a420 (a587 [])))))))⟩,
  ⟨(48,43264313918132629190360248326980995668130),960502,a627 (a311 (a422 (a585 (a327 (a420 (a587 []))))))⟩,
  ⟨(49,42645764169518237127385367781628742715729),959771,a13 (a287 (a619 (a311 (a422 (a585 (a327 (a420 (a587 []))))))))⟩,
  ⟨(50,42048564120387274331203189468760788562943),959050,a13 (a287 (a579 (a456 (a220 (a585 (a327 (a420 (a587 []))))))))⟩,
  ⟨(52,40902653008952303871850082593280907369374),957657,a287 (a579 (a456 (a220 (a585 (a537 (a587 []))))))⟩,
  ⟨(53,40354252904077847979555737559617918469729),956984,a15 (a579 (a456 (a220 (a585 (a537 (a587 []))))))⟩,
  ⟨(55,39302268944141643004000162892449735058018),955671,a579 (a456 (a220 (a585 (a537 (a401 (a526 []))))))⟩,
  ⟨(56,38794781786913681093835399980935413184831),955035,a17 (a285 (a354 (a618 (a456 (a220 (a585 (a537 (a401 (a526 [])))))))))⟩,
  ⟨(58,37825644783971831644757778942430614084744),953794,a285 (a354 (a628 (a585 (a537 (a401 (a526 []))))))⟩,
  ⟨(59,37361165495337887198420194230782882249843),953188,a285 (a354 (a628 (a552 (a538 (a537 (a401 (a526 [])))))))⟩,
  ⟨(61,36460015376108424568716683691211850497315),952011,a19 (a354 (a628 (a552 (a538 (a537 (a401 (a526 [])))))))⟩,
  ⟨(62,36030741573309462794582118178460196566656),951440,a354 (a628 (a552 (a538 (a466 (a526 [])))))⟩,
  ⟨(64,35194325058932006763074966520022315059515),950321,a21 (a283 (a628 (a552 (a538 (a466 (a526 []))))))⟩,
  ⟨(66,34400183218218976453952781639057073962282),949238,a283 (a628 (a219 (a612 (a538 (a466 (a526 []))))))⟩,
  ⟨(68,33642573872162333065179028320879713473493),948189,a23 (a618 (a586 (a612 (a538 (a466 (a526 []))))))⟩,
  ⟨(69,33274881770941695842367590303248015923262),947678,a618 (a586 (a612 (a538 (a466 (a526 [])))))⟩,
  ⟨(71,32566781018752160178627977973466923643581),946675,a25 (a280 (a347 (a630 (a612 (a557 (a526 []))))))⟩,
  ⟨(73,31889150042224898258293052084121168166162),945701,a280 (a347 (a630 (a612 (a588 []))))⟩,
  ⟨(75,31236873659759244312020535602370873531406),944754,a27 (a347 (a630 (a612 (a588 []))))⟩,
  ⟨(77,30614204806392027271497406772160300594087),943833,a347 (a630 (a390 (a86 (a511 (a588 [])))))⟩,
  ⟨(79,30016851679907613838197051409183172471862),942937,a29 (a277 (a630 (a390 (a249 (a511 (a588 []))))))⟩,
  ⟨(81,29439511481759906400392905059037168646271),942063,a277 (a630 (a390 (a249 (a511 (a588 [])))))⟩,
  ⟨(84,28625137281970945832800284407217078109409),940796,a31 (a630 (a390 (a249 (a87 (a248 (a570 (a588 [])))))))⟩,
  ⟨(86,28104316589172818064929606573001259047394),939976,a462 (a620 (a588 []))⟩,
  ⟨(88,27600381374133034307491443067940043274258),939176,a32 (a541 (a620 (a588 [])))⟩,
  ⟨(91,26885347733084489596906518240462402023389),938011,a541 (a620 (a557 (a561 [])))⟩,
  ⟨(93,26427798015587224196474641199456710566656),937256,a34 (a274 (a400 (a620 (a469 (a238 (a101 (a466 (a561 []))))))))⟩,
  ⟨(95,25985067540556021074134000444732983597165),936520,a274 (a400 (a620 (a469 (a238 (a101 (a466 (a561 [])))))))⟩,
  ⟨(98,25349879349663364243318728150950996821412),935438,a36 (a400 (a620 (a597 [])))⟩,
  ⟨(101,24747237670145236278559776044415595334123),934397,a400 (a620 (a597 []))⟩,
  ⟨(103,24363048286021096473589118893083286007789),933716,a400 (a603 (a89 (a252 (a463 (a597 [])))))⟩,
  ⟨(106,23806601490657276642070747422502622060896),932726,a39 (a334 (a603 (a319 (a463 (a597 [])))))⟩,
  ⟨(109,23276405574823341660043989207757006122854),931759,a334 (a603 (a393 (a398 (a597 []))))⟩,
  ⟨(112,22770302904598736964574936695992077248389),930825,a41 (a269 (a603 (a393 (a398 (a597 [])))))⟩,
  ⟨(115,22287297436949334212212679941444687497514),929915,a269 (a603 (a393 (a398 (a550 (a558 [])))))⟩,
  ⟨(118,21824153612545694354942357624872010358298),929025,a269 (a603 (a393 (a398 (a550 (a558 [])))))⟩,
  ⟨(121,21382472662042563462752341330817945727052),928162,a43 (a603 (a393 (a253 (a93 (a324 (a550 (a558 [])))))))⟩,
  ⟨(125,20818732609072302805384042343093925391838),927046,a543 (a617 (a393 (a317 (a324 (a550 (a558 []))))))⟩,
  ⟨(128,20414794058486013655704019328038523565152),926233,a265 (a395 (a617 (a393 (a317 (a324 (a550 (a558 [])))))))⟩,
  ⟨(131,20029312596811316792073302489063552560500),925435,a265 (a395 (a617 (a393 (a317 (a324 (a550 (a167 (a558 []))))))))⟩,
  ⟨(135,19535416901347485232885376686334837472293),924405,a46 (a395 (a617 (a393 (a317 (a324 (a550 (a167 (a558 []))))))))⟩,
  ⟨(139,19067133504574279408004174215099332908142),923405,a395 (a617 (a393 (a317 (a260 (a259 (a550 (a167 (a558 []))))))))⟩,
  ⟨(142,18732318496683097800769964741189171059742),922676,a48 (a261 (a321 (a629 (a259 (a550 (a167 (a558 [])))))))⟩,
  ⟨(146,18300440220797336713459403190509223893537),921726,a261 (a321 (a629 (a259 (a550 (a167 (a558 []))))))⟩,
  ⟨(150,17893870019224636809968436563652326206431),920806,a50 (a321 (a629 (a259 (a550 (a562 (a427 []))))))⟩,
  ⟨(154,17502263435092534540721851529855629693701),919908,a321 (a629 (a325 (a96 (a550 (a562 (a427 []))))))⟩,
  ⟨(158,17126141489137019358090414557457335455123),919034,a256 (a629 (a325 (a96 (a550 (a562 (a427 []))))))⟩,
  ⟨(163,16682454501300517124677487933709215253568),917975,a52 (a629 (a325 (a96 (a550 (a613 [])))))⟩,
  ⟨(167,16342934095559033477750434870639528079519),917151,a580 (a578 (a550 (a613 [])))⟩,
  ⟨(172,15935550692629969479581619614171682675628),916148,a500 (a507 (a578 (a550 (a613 []))))⟩,
  ⟨(176,15627411878885752354059011694258906530473),915369,a320 (a507 (a578 (a331 (a229 (a515 (a613 []))))))⟩,
  ⟨(181,15258113035716126117921325215372851410103),914420,a55 (a124 (a507 (a578 (a331 (a229 (a428 (a402 (a364 (a326 (a613 []))))))))))⟩,
  ⟨(186,14903940424091512966309755459552480143926),913497,a124 (a507 (a578 (a331 (a229 (a428 (a402 (a364 (a326 (a613 [])))))))))⟩,
  ⟨(191,14568106636272158127682368040956660116991),912600,a507 (a578 (a331 (a229 (a428 (a402 (a364 (a614 [])))))))⟩,
  ⟨(196,14247559632761304898526254776230890921439),911728,a57 (a243 (a305 (a621 (a428 (a402 (a364 (a614 [])))))))⟩,
  ⟨(201,13939274349143933660700253557659691559848),910878,a243 (a305 (a621 (a428 (a402 (a364 (a614 []))))))⟩,
  ⟨(207,13588018033249073523389800130914381151328),909885,a59 (a305 (a621 (a428 (a525 (a614 [])))))⟩,
  ⟨(212,13307741414477696601485897895797674125997),909082,a305 (a621 (a428 (a525 (a614 []))))⟩,
  ⟨(218,12987679151443117244101091873469669812311),908142,a239 (a621 (a340 (a240 (a525 (a614 [])))))⟩,
  ⟨(224,12683401710134949140206501678119242734291),907230,a61 (a621 (a340 (a240 (a525 (a326 (a485 (a589 [])))))))⟩,
  ⟨(230,12391841643742094458878207495640837467247),906339,a621 (a340 (a240 (a525 (a361 (a125 (a414 (a608 [])))))))⟩,
  ⟨(236,12114198758781030329266148180747651997401),905478,a443 (a312 (a455 (a605 (a340 (a240 (a525 (a361 (a125 (a414 (a608 []))))))))))⟩,
  ⟨(243,11806108932220492259113955217104999225955),904498,a234 (a312 (a622 (a461 (a525 (a361 (a125 (a414 (a608 []))))))))⟩,
  ⟨(249,11553163968708050132298007327869341979565),903678,a234 (a312 (a622 (a461 (a525 (a361 (a125 (a414 (a608 []))))))))⟩,
  ⟨(256,11273363989320203023357179054397088444775),902751,a64 (a312 (a622 (a576 (a525 (a361 (a125 (a414 (a608 []))))))))⟩,
  ⟨(263,11005534293448710068875608226550087736914),901852,a230 (a622 (a576 (a525 (a470 (a608 [])))))⟩,
  ⟨(270,10750177093714395593110498203346549281674),900972,a230 (a622 (a576 (a525 (a470 (a608 [])))))⟩,
  ⟨(277,10507398639281088340043880620119363593827),900118,a66 (a622 (a576 (a525 (a470 (a332 (a559 []))))))⟩,
  ⟨(285,10242569850352480632314621176307231474256),899169,a622 (a576 (a266 (a281 (a600 (a332 (a559 []))))))⟩,
  ⟨(293,9989723385633971300465753039908944195936),898247,a228 (a237 (a304 (a578 (a576 (a266 (a281 (a600 (a332 (a559 [])))))))))⟩,
  ⟨(300,9780642554863215126402909758846372662634),897463,a68 (a237 (a304 (a578 (a461 (a410 (a281 (a600 (a332 (a559 [])))))))))⟩,
  ⟨(309,9522763861095722177114321501187396377652),896481,a237 (a304 (a578 (a461 (a410 (a281 (a600 (a601 [])))))))⟩,
  ⟨(317,9304450914931999154774944842209187888792),895633,a69 (a304 (a578 (a461 (a410 (a281 (a600 (a601 [])))))))⟩,
  ⟨(325,9096032225544135170363402300709417769947),894806,a304 (a578 (a461 (a410 (a353 (a600 (a601 []))))))⟩,
  ⟨(334,8872841948661224479841306552210794881000),893901,a449 (a547 (a549 (a104 (a496 (a470 (a601 []))))))⟩,
  ⟨(343,8659591927730647519318180597910277977526),893022,a232 (a547 (a549 (a104 (a496 (a470 (a601 []))))))⟩,
  ⟨(353,8434701186100273009446485683348619919443),892071,a71 (a547 (a549 (a591 (a601 []))))⟩,
  ⟨(362,8242282138834141564066258533270919944835),891240,a547 (a549 (a591 (a503 (a523 (a431 (a235 []))))))⟩,
  ⟨(372,8038307930410692268827033717328173924262),890341,a224 (a307 (a615 (a591 (a546 (a523 (a431 (a235 [])))))))⟩,
  ⟨(382,7843579615644921211260431271836973065448),889467,a73 (a307 (a615 (a591 (a546 (a523 (a431 (a235 [])))))))⟩,
  ⟨(392,7658438753897237079948105926879576646353),888616,a307 (a615 (a591 (a546 (a474 (a480 (a431 (a235 [])))))))⟩,
  ⟨(403,7464576608764804866428825238044375537125),887705,a223 (a615 (a591 (a546 (a592 []))))⟩,
  ⟨(414,7279464013156589754632876134762708336040),886820,a75 (a615 (a591 (a546 (a592 []))))⟩,
  ⟨(425,7104104193136517315740385028968134503662),885960,a615 (a423 (a105 (a573 (a546 (a592 [])))))⟩,
  ⟨(436,6936718137335426288470824224710544405517),885122,a222 (a310 (a581 (a423 (a105 (a430 (a524 (a592 [])))))))⟩,
  ⟨(448,6761994670585603655849383857129202609278),884232,a77 (a310 (a581 (a423 (a105 (a430 (a524 (a592 [])))))))⟩,
  ⟨(460,6596565032689445909794639680912847563703),883367,a310 (a581 (a423 (a371 (a233 (a178 (a524 (a592 [])))))))⟩,
  ⟨(473,6425226325239282573692644543071682653394),882455,a221 (a581 (a423 (a371 (a233 (a178 (a524 (a592 [])))))))⟩,
  ⟨(485,6275298905699836430179883554199613321089),881637,a79 (a581 (a423 (a371 (a233 (a178 (a524 (a406 (a180 (a553 [])))))))))⟩,
  ⟨(499,6108951638407298217050896303009458381484),880708,a581 (a477 (a139 (a178 (a524 (a406 (a180 (a553 [])))))))⟩,
  ⟨(512,5961372295482823606521264820859250019571),879870,a220 (a315 (a609 (a477 (a139 (a178 (a524 (a406 (a180 (a553 [])))))))))⟩,
  ⟨(526,5810604589585780226621057045053060038760),878991,a81 (a315 (a624 (a406 (a180 (a553 [])))))⟩,
  ⟨(540,5667656835144600505465407582423856955202),878133,a81 (a315 (a624 (a264 (a158 (a481 (a553 []))))))⟩,
  ⟨(555,5520991228543693847978883687140921461237),877242,a315 (a624 (a264 (a158 (a481 (a553 [])))))⟩,
  ⟨(570,5381901803688900672153240443974330294008),876376,a219 (a624 (a378 (a481 (a553 []))))⟩,
  ⟨(585,5249968856908010597031783025315326430635),875533,a83 (a624 (a593 []))⟩,
  ⟨(601,5115211933114412760199564459000241263280),874659,a624 (a593 [])⟩,
  ⟨(617,4987453262795134219161308634623344768221),873808,a308 (a389 (a549 (a477 (a440 (a296 (a365 (a414 (a471 (a593 [])))))))))⟩,
  ⟨(634,4857956400126589341710728135586380991275),872929,a150 (a217 (a389 (a549 (a477 (a440 (a296 (a365 (a414 (a471 (a593 []))))))))))⟩,
  ⟨(651,4735367070601094868598211057798958114464),872074,a217 (a389 (a549 (a477 (a440 (a296 (a365 (a380 (a384 (a471 (a593 []))))))))))⟩,
  ⟨(668,4618794761183121517761421548503886141974),871242,a120 (a389 (a549 (a563 (a471 (a593 [])))))⟩,
  ⟨(686,4500462398785616308451946345167916478246),870384,a389 (a549 (a563 (a471 (a593 []))))⟩,
  ⟨(705,4382525729820235830351221083370663393075),869504,a86 (a314 (a625 (a553 [])))⟩,
  ⟨(724,4269822568649366747527014965387286485820),868648,a314 (a625 (a553 []))⟩,
  ⟨(744,4157545909990069361333869833540403933356),867771,a87 (a248 (a625 (a432 (a437 (a492 (a176 (a479 [])))))))⟩,
  ⟨(764,4051024031942470126234644443104682217166),866919,a248 (a625 (a556 (a176 (a479 []))))⟩,
  ⟨(784,3949095213859695799440646546374998876503),866090,a88 (a625 (a556 (a176 (a479 []))))⟩,
  ⟨(806,3843083507442296029493925087491317281760),865203,a625 (a590 [])⟩,
  ⟨(827,3746305219201136490788475772889056770396),864379,a89 (a252 (a316 (a595 (a594 (a590 [])))))⟩,
  ⟨(850,3646130577933458421091307034512271905356),863501,a252 (a316 (a616 (a555 (a590 []))))⟩,
  ⟨(873,3550553803061352296605268491964233646194),862648,a90 (a316 (a616 (a555 (a590 []))))⟩,
  ⟨(896,3459996811506623219421166061124060543331),861817,a316 (a616 (a555 (a213 (a590 []))))⟩,
  ⟨(920,3369777278360677746698070078583178613040),860974,a218 (a616 (a555 (a213 (a590 []))))⟩,
  ⟨(945,3280949164286321260464817161544848412199),860120,a133 (a616 (a214 (a555 (a213 (a590 [])))))⟩,
  ⟨(971,3192656976578849010040604985131227109548),859255,a616 (a214 (a555 (a213 (a590 []))))⟩,
  ⟨(997,3109347741144298042666457564502070955916),858411,a92 (a254 (a322 (a396 (a510 (a596 (a214 (a352 (a215 (a359 (a425 (a522 (a213 (a556 (a216 (a564 [])))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step26 : link row26 state26 state27 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step27 : link row27 state27 state28 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step26
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step27
