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
namespace R20
def a0 (xs : List Step) : List Step := ⟨1,989074,(16,6588925918611657336106727097293572917966193901630)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,985923,(17,6427215046687672949305671887825938672941102641823)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,982961,(18,6228605977009533883240974036186483530449025356178)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,980168,(19,6041239095613396710626386987311026290205261285349)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,977525,(20,5863898931400825226919503080721469722450216533020)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,975018,(21,5695616894236360929253548729326339596407933153253)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,972634,(22,5535426923116912467128175426998586124708780263655)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,970361,(23,5382707255194252320029634361525236559160226604247)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,968190,(24,5238541698942872124320440311554585044355079325060)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,966112,(25,5101862789476762370588649491355708948812251390921)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,964120,(26,4973441320997101100493061242848028722339567656813)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,962207,(27,4851700091313254410077447905889027757730317054022)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,960367,(28,4735756760463085226743260711836659468127102410898)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,958595,(29,4626385563227868110344119758402234283313847746436)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,956886,(30,4522031505756866827534205057631741822637890816510)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,955236,(31,4422226505456875175742499536462563868717437312672)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,953641,(32,4327423300280798957544327085988078318865175923802)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,952098,(33,4236761044327757076597038980236508636055391601631)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,950603,(34,4149714477451475759807282312491398621895883323412)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,949154,(35,4066810965825796787218741849243220612818924523126)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,947748,(36,3987232967504082425282699844308341139514807539626)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,946382,(37,3910823044007135708782473628422751587418437321868)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,945054,(38,3837322296285697357922062688567105588215323613054)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,943763,(39,3766761648874045875422637360033587517226343483046)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,942507,(40,3698959718548566867750716615365886728220663312076)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,941282,(41,3633451336736199456390661085912695159748391642947)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,940089,(42,3570348086301633709168764285643194514123298012743)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,938926,(43,3509494793745164086238501212995769198564729996953)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,937790,(44,3450876951591553866105861679954567798606107116034)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,936682,(45,3394102286695729490492184888295272897843833519887)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,935599,(46,3339305097402201176624642639915662530520856972170)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,933506,(48,3234941547358776555963424584755628218191386090376)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,932493,(49,3185125962210185174388415741124866977237480593451)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,931502,(50,3137014602681089782203764535788307520528803542763)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,929581,(52,3045095892928027897175906284179939787871097059166)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,928650,(53,3000916282184344652305520812928069736857972538572)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,926841,(55,2916956654025453697965310884312766968915393986532)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,925963,(56,2876677736296604701729949948221331273011844729774)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,924254,(58,2799640240559988170554838502889802806429559250392)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,923423,(59,2762534672739601175152654240991055516708769131600)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,921804,(61,2691321824237602705070352407798336746902347242840)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,921015,(62,2657106177982744604351628842073427667357720703374)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,919478,(64,2591293563645170797373118278434886344732013339710)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,917990,(66,2528875732907676349952776321595539037395417264746)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,916549,(68,2469471009398988749641521111398388397465967731277)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,914468,(71,2385594711436193343019644912594224643050752600036)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,913132,(73,2332988624934568290408038981277588847251805804834)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,911834,(75,2282642665410030184374397294679687928892113534680)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,910572,(77,2234383814306898398869272035620744464349267130110)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,909344,(79,2188506244808255050389344016176627360590076578897)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,908148,(81,2144335265759129495600389539603069046798721529957)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,906412,(84,2081768091238178565169626894902033158106069963815)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,905290,(86,2041717305947499578694692526278955368733099889833)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,904195,(88,2003742694265229953714371851685697387531204625022)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,902601,(91,1948973820214195664473634316008053129036982385068)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,900560,(95,1880786075939865850096518078370196042677729744367)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,899088,(98,1832891074597428605479188256452114142580214381791)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,897662,(101,1787262865247108713618235267238149615602723428734)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,895382,(106,1716442200342471801620990583869478840198298772498)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,894068,(109,1676511342008634022458785770588543930037425187483)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,892791,(112,1638608328275178744079449092723263301191497921125)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,891550,(115,1602421280338303555113765604211186462751183094925)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,889166,(121,1534619736381234116122110387665350003140652572510)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,887646,(125,1492691236871779612688916755647098867641636170100)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,885458,(131,1434101958379707151243141815689840621667225104162)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,884058,(135,1397421554762178027257296274807525809966120808917)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,882700,(139,1362632831215827074811751834348297060121295263096)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,880420,(146,1306131227817844581522144675556539714808923506421)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,879169,(150,1275725034903823962786557421322463350736169153898)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,876768,(158,1219471738994430449080406969061446433832011008268)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,875331,(163,1186540581469299780523554851171598095049173583303)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,872859,(172,1131951891024928249415263834201202900965610210166)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,870519,(181,1082137611454599070313797904471901047939050851974)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,868058,(191,1031741538337229418895913935372470957483999300784)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,865730,(201,986014886210130371549426688629369759571061166063)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,864391,(207,960348159064511474605366136388292250452820322813)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,862039,(218,916868474856004782959688273457563528814061380337)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,860808,(224,894673249791779488197581212797573498797768024445)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,858447,(236,853561413315686793955811781106811303574213618083)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,857127,(243,831219937564400458757789857495947033930606882353)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,854779,(256,792800086240742307976432282952436279238665019467)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,853566,(263,773550938703696841211790849962115740912281675379)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,851240,(277,737766998057349123570558987695314814154243736297)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,849965,(285,718725442682744397405214775802281992919088239283)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,847673,(300,685572493286437345896753020860009855016416297087)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,846356,(309,667121871545075475617316045131607362638442888718)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,844110,(325,636593225091859832732577352245072122560015523619)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,841718,(343,605488199675525255733845713938131613131262070340)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,838130,(372,561215632890245117150259911481627879569310053741)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,835824,(392,534222359329509735677982545908906443435846691708)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,833425,(414,507344465585710947456000695564554351966022975955)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,831157,(436,483007951783480938172732670581784217018549272290)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,828816,(460,459009397315294591593333933303876526024378073350)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,826511,(485,436398161146273834924673249029372036907652806829)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,822988,(526,403666232171940843710673672493654924198287574277)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,820667,(555,383272359642354208920370530151854418566732041478)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,818396,(585,364206067025736984729823756987571721471648128185)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,816105,(617,345844837796145564883015642085773868893820806025)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,811565,(686,311736711471074951740147854599031792627844896624)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,808105,(744,287736066615304101185562461211315704500749709958)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,805881,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,802460,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,799125,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,795751,(997,214761263292544217387444338545153900342112314278)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,791267,(555,383272359642354208920370530151854418566732041478)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,786869,(617,345844837796145564883015642085773868893820806025)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,782491,(686,311736711471074951740147854599031792627844896624)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,779156,(744,287736066615304101185562461211315704500749709958)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,773713,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨2,770497,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨3,764869,(705,303450802337702016447726228639713686748367723686)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨3,757376,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨4,748085,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨5,737285,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨6,729219,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨8,717278,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨11,707316,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨16,690621,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨21,677933,(997,214761263292544217387444338545153900342112314278)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,890342,(118,1567677317374984710538434506153169694952172873856)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,915845,(69,2440657643670326328796595398882293780515442662476)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨4,741847,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,896736,(103,1758214071229762795525660783482153411412435394556)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,813805,(651,328173914495718819652035955072115279224581622342)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,840446,(353,589414703931158886622226123191007915966953867828)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨3,752090,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,901569,(93,1914282132230020763419800080194773943093469367950)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,877952,(154,1246933899306246844713466930064781859161870797529)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,874215,(167,1161660073831479021564240189374964610011872669764)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,886538,(128,1462672855865530357555395695635737346059142088324)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,881708,(142,1337935322277927320507412790297650974697519586585)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨14,699404,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,869271,(186,1056380734734447849271517664148349146884936973112)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨3,760605,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨7,724344,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,871803,(176,1109221123107969078133793429633027105347458960218)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,866879,(196,1008385038379105249437058160420855289930322935351)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,825274,(499,424611775531349326104888333701802984650559150107)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,863306,(212,940096175160268253406969276749647323455615089834)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,859611,(230,873628873014358337674173013811833176950626466781)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨2,793505,(526,403666232171940843710673672493654924198287574277)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,777011,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,856027,(249,813029770501974837339022616637083236631874959418)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,852387,(270,755189159759668909969440365602770620043026212590)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,767244,(997,214761263292544217387444338545153900342112314278)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,789078,(585,364206067025736984729823756987571721471648128185)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,848727,(293,700620079363686256040076278124074171240750407474)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,842897,(334,620669007956812570297042394541159497248931514304)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,810399,(705,303450802337702016447726228639713686748367723686)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,784651,(651,328173914495718819652035955072115279224581622342)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨5,734221,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,845218,(317,651458243883179076705433673350166722052648854756)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨9,712846,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,839333,(362,575713340356841453458204233128129982671425432306)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,804708,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,834607,(403,520469849533104836558809396145861683251879286755)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,836961,(382,547354677535018181952715477352832872583862978047)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨4,744948,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,801333,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,829970,(448,470716071970783038481538766146777476608522646064)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,832275,(425,494918818128759330732716844611932340579909414628)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,797998,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,827601,(473,446970383093703654598463086010191515911350224561)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨3,754228,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨19,684403,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,824157,(512,414276586720062249939697861883948265231592752696)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,821851,(540,393579108243205058861608496548860559110772459936)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,819516,(570,373518143019176491616652007067845484763572650909)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,762705,(744,287736066615304101185562461211315704500749709958)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,817235,(601,354790099362015790963771649517175493396365252363)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨7,721333,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,814939,(634,336766003329237400964082745416523849805794229856)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨1,812701,(668,319965476150382560219822678550435504068308217975)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,809265,(724,295610548293102976556566471019998752169966557538)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,781367,(705,303450802337702016447726228639713686748367723686)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨11,703383,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨15,694886,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,806978,(764,280291737862979352597758276495468549033689831683)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,775880,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,803619,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨4,750195,(764,280291737862979352597758276495468549033689831683)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,800237,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨5,739351,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨2,772626,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨5,732139,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨1,796859,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,794633,(512,414276586720062249939697861883948265231592752696)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,769410,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,792409,(540,393579108243205058861608496548860559110772459936)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨7,726373,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,790157,(570,373518143019176491616652007067845484763572650909)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨3,759498,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨2,787958,(601,354790099362015790963771649517175493396365252363)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨2,785744,(634,336766003329237400964082745416523849805794229856)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨9,709836,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,756313,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,783587,(668,319965476150382560219822678550435504068308217975)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,780274,(724,295610548293102976556566471019998752169966557538)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,778069,(764,280291737862979352597758276495468549033689831683)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨2,774831,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨9,714826,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨3,765970,(686,311736711471074951740147854599031792627844896624)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨4,745995,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨19,687259,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨8,719271,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨2,771570,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨2,768312,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨4,742895,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨20,680622,(971,220559579544528075682711502661292195890037591996)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨3,763799,(724,295610548293102976556566471019998752169966557538)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨5,736250,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨3,761640,(764,280291737862979352597758276495468549033689831683)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨3,758471,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨15,696869,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨3,753165,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨12,705101,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨3,755278,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a217 (xs : List Step) : List Step := ⟨5,740428,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a218 (xs : List Step) : List Step := ⟨6,730244,(850,252087164576299181838026964396851531352926367056)⟩ :: xs
def a219 (xs : List Step) : List Step := ⟨7,727432,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a220 (xs : List Step) : List Step := ⟨12,701157,(920,232865930850262678876051999392632928847822611631)⟩ :: xs
def a221 (xs : List Step) : List Step := ⟨4,749176,(784,273209965852014391328607159324427216809161329096)⟩ :: xs
def a222 (xs : List Step) : List Step := ⟨16,692530,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a223 (xs : List Step) : List Step := ⟨7,723326,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a224 (xs : List Step) : List Step := ⟨4,747073,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a225 (xs : List Step) : List Step := ⟨4,743929,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a226 (xs : List Step) : List Step := ⟨4,751243,(744,287736066615304101185562461211315704500749709958)⟩ :: xs
def a227 (xs : List Step) : List Step := ⟨11,711298,(764,280291737862979352597758276495468549033689831683)⟩ :: xs
def a228 (xs : List Step) : List Step := ⟨5,738351,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a229 (xs : List Step) : List Step := ⟨5,735243,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a230 (xs : List Step) : List Step := ⟨5,733185,(945,226693748153919683770872846975779874912226078355)⟩ :: xs
def a231 (xs : List Step) : List Step := ⟨21,682689,(873,245424855404416977265268690897275201035281304856)⟩ :: xs
def a232 (xs : List Step) : List Step := ⟨5,731121,(997,214761263292544217387444338545153900342112314278)⟩ :: xs
def a233 (xs : List Step) : List Step := ⟨7,725390,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a234 (xs : List Step) : List Step := ⟨7,722337,(896,239124571604294181252676586334401161572866147854)⟩ :: xs
def a235 (xs : List Step) : List Step := ⟨8,720310,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a236 (xs : List Step) : List Step := ⟨9,715859,(827,259069288524677104253682326320268214754472740160)⟩ :: xs
def a237 (xs : List Step) : List Step := ⟨9,708850,(997,214761263292544217387444338545153900342112314278)⟩ :: xs
def a238 (xs : List Step) : List Step := ⟨19,689185,(806,265778282447375188932909962812725036004923510001)⟩ :: xs
def a239 (xs : List Step) : List Step := a93 (a137 xs)
def a240 (xs : List Step) : List Step := a84 (a85 xs)
def a241 (xs : List Step) : List Step := a87 (a124 xs)
def a242 (xs : List Step) : List Step := a82 (a83 xs)
def a243 (xs : List Step) : List Step := a80 (a81 xs)
def a244 (xs : List Step) : List Step := a98 (a148 xs)
def a245 (xs : List Step) : List Step := a78 (a79 xs)
def a246 (xs : List Step) : List Step := a76 (a77 xs)
def a247 (xs : List Step) : List Step := a100 (a154 xs)
def a248 (xs : List Step) : List Step := a74 (a75 xs)
def a249 (xs : List Step) : List Step := a101 (a158 xs)
def a250 (xs : List Step) : List Step := a102 (a161 xs)
def a251 (xs : List Step) : List Step := a69 (a70 xs)
def a252 (xs : List Step) : List Step := a86 (a147 xs)
def a253 (xs : List Step) : List Step := a67 (a68 xs)
def a254 (xs : List Step) : List Step := a155 (a90 xs)
def a255 (xs : List Step) : List Step := a128 (a71 xs)
def a256 (xs : List Step) : List Step := a132 (a73 xs)
def a257 (xs : List Step) : List Step := a65 (a66 xs)
def a258 (xs : List Step) : List Step := a159 (a92 xs)
def a259 (xs : List Step) : List Step := a153 (a88 xs)
def a260 (xs : List Step) : List Step := a156 (a89 xs)
def a261 (xs : List Step) : List Step := a166 (a95 xs)
def a262 (xs : List Step) : List Step := a167 (a96 xs)
def a263 (xs : List Step) : List Step := a108 (a109 xs)
def a264 (xs : List Step) : List Step := a113 (a150 xs)
def a265 (xs : List Step) : List Step := a160 (a91 xs)
def a266 (xs : List Step) : List Step := a165 (a94 xs)
def a267 (xs : List Step) : List Step := a62 (a63 xs)
def a268 (xs : List Step) : List Step := a135 (a72 xs)
def a269 (xs : List Step) : List Step := a169 (a97 xs)
def a270 (xs : List Step) : List Step := a133 (a111 xs)
def a271 (xs : List Step) : List Step := a107 (a141 xs)
def a272 (xs : List Step) : List Step := a60 (a61 xs)
def a273 (xs : List Step) : List Step := a171 (a123 xs)
def a274 (xs : List Step) : List Step := a144 (a110 xs)
def a275 (xs : List Step) : List Step := a58 (a59 xs)
def a276 (xs : List Step) : List Step := a114 (a134 xs)
def a277 (xs : List Step) : List Step := a173 (a99 xs)
def a278 (xs : List Step) : List Step := a106 (a174 xs)
def a279 (xs : List Step) : List Step := a129 (a64 xs)
def a280 (xs : List Step) : List Step := a56 (a57 xs)
def a281 (xs : List Step) : List Step := a125 (a112 xs)
def a282 (xs : List Step) : List Step := a53 (a54 xs)
def a283 (xs : List Step) : List Step := a157 (a121 xs)
def a284 (xs : List Step) : List Step := a51 (a52 xs)
def a285 (xs : List Step) : List Step := a140 (a104 xs)
def a286 (xs : List Step) : List Step := a115 (a152 xs)
def a287 (xs : List Step) : List Step := a126 (a55 xs)
def a288 (xs : List Step) : List Step := a145 (a105 xs)
def a289 (xs : List Step) : List Step := a49 (a50 xs)
def a290 (xs : List Step) : List Step := a47 (a48 xs)
def a291 (xs : List Step) : List Step := a131 (a117 xs)
def a292 (xs : List Step) : List Step := a45 (a46 xs)
def a293 (xs : List Step) : List Step := a185 (a103 xs)
def a294 (xs : List Step) : List Step := a164 (a118 xs)
def a295 (xs : List Step) : List Step := a43 (a44 xs)
def a296 (xs : List Step) : List Step := a40 (a41 xs)
def a297 (xs : List Step) : List Step := a38 (a39 xs)
def a298 (xs : List Step) : List Step := a116 (a175 xs)
def a299 (xs : List Step) : List Step := a36 (a37 xs)
def a300 (xs : List Step) : List Step := a193 (a149 xs)
def a301 (xs : List Step) : List Step := a34 (a35 xs)
def a302 (xs : List Step) : List Step := a32 (a33 xs)
def a303 (xs : List Step) : List Step := a30 (a31 xs)
def a304 (xs : List Step) : List Step := a178 (a199 xs)
def a305 (xs : List Step) : List Step := a28 (a29 xs)
def a306 (xs : List Step) : List Step := a26 (a27 xs)
def a307 (xs : List Step) : List Step := a24 (a25 xs)
def a308 (xs : List Step) : List Step := a170 (a204 xs)
def a309 (xs : List Step) : List Step := a22 (a23 xs)
def a310 (xs : List Step) : List Step := a183 (a205 xs)
def a311 (xs : List Step) : List Step := a187 (a206 xs)
def a312 (xs : List Step) : List Step := a20 (a21 xs)
def a313 (xs : List Step) : List Step := a18 (a19 xs)
def a314 (xs : List Step) : List Step := a209 (a168 xs)
def a315 (xs : List Step) : List Step := a16 (a17 xs)
def a316 (xs : List Step) : List Step := a195 (a163 xs)
def a317 (xs : List Step) : List Step := a14 (a15 xs)
def a318 (xs : List Step) : List Step := a191 (a212 xs)
def a319 (xs : List Step) : List Step := a213 (a176 xs)
def a320 (xs : List Step) : List Step := a12 (a13 xs)
def a321 (xs : List Step) : List Step := a10 (a11 xs)
def a322 (xs : List Step) : List Step := a217 (a182 xs)
def a323 (xs : List Step) : List Step := a184 (a218 xs)
def a324 (xs : List Step) : List Step := a219 (a189 xs)
def a325 (xs : List Step) : List Step := a8 (a9 xs)
def a326 (xs : List Step) : List Step := a180 (a221 xs)
def a327 (xs : List Step) : List Step := a6 (a7 xs)
def a328 (xs : List Step) : List Step := a4 (a5 xs)
def a329 (xs : List Step) : List Step := a224 (a202 xs)
def a330 (xs : List Step) : List Step := a225 (a207 xs)
def a331 (xs : List Step) : List Step := a2 (a3 xs)
def a332 (xs : List Step) : List Step := a227 (a194 xs)
def a333 (xs : List Step) : List Step := a252 (a241 xs)
def a334 (xs : List Step) : List Step := a143 (a242 xs)
def a335 (xs : List Step) : List Step := a139 (a245 xs)
def a336 (xs : List Step) : List Step := a146 (a240 xs)
def a337 (xs : List Step) : List Step := a142 (a243 xs)
def a338 (xs : List Step) : List Step := a127 (a251 xs)
def a339 (xs : List Step) : List Step := a138 (a246 xs)
def a340 (xs : List Step) : List Step := a136 (a248 xs)
def a341 (xs : List Step) : List Step := a260 (a254 xs)
def a342 (xs : List Step) : List Step := a162 (a239 xs)
def a343 (xs : List Step) : List Step := a265 (a258 xs)
def a344 (xs : List Step) : List Step := a268 (a256 xs)
def a345 (xs : List Step) : List Step := a266 (a261 xs)
def a346 (xs : List Step) : List Step := a262 (a269 xs)
def a347 (xs : List Step) : List Step := a119 (a267 xs)
def a348 (xs : List Step) : List Step := a130 (a253 xs)
def a349 (xs : List Step) : List Step := a172 (a244 xs)
def a350 (xs : List Step) : List Step := a275 (a272 xs)
def a351 (xs : List Step) : List Step := a279 (a257 xs)
def a352 (xs : List Step) : List Step := a277 (a177 xs)
def a353 (xs : List Step) : List Step := a280 (a122 xs)
def a354 (xs : List Step) : List Step := a247 (a179 xs)
def a355 (xs : List Step) : List Step := a284 (a282 xs)
def a356 (xs : List Step) : List Step := a249 (a181 xs)
def a357 (xs : List Step) : List Step := a103 (a285 xs)
def a358 (xs : List Step) : List Step := a290 (a289 xs)
def a359 (xs : List Step) : List Step := a96 (a97 xs)
def a360 (xs : List Step) : List Step := a116 (a291 xs)
def a361 (xs : List Step) : List Step := a288 (a149 xs)
def a362 (xs : List Step) : List Step := a250 (a293 xs)
def a363 (xs : List Step) : List Step := a94 (a95 xs)
def a364 (xs : List Step) : List Step := a120 (a292 xs)
def a365 (xs : List Step) : List Step := a186 (a140 xs)
def a366 (xs : List Step) : List Step := a188 (a104 xs)
def a367 (xs : List Step) : List Step := a42 (a295 xs)
def a368 (xs : List Step) : List Step := a263 (a274 xs)
def a369 (xs : List Step) : List Step := a125 (a180 xs)
def a370 (xs : List Step) : List Step := a297 (a296 xs)
def a371 (xs : List Step) : List Step := a298 (a131 xs)
def a372 (xs : List Step) : List Step := a190 (a145 xs)
def a373 (xs : List Step) : List Step := a192 (a105 xs)
def a374 (xs : List Step) : List Step := a91 (a92 xs)
def a375 (xs : List Step) : List Step := a176 (a117 xs)
def a376 (xs : List Step) : List Step := a301 (a299 xs)
def a377 (xs : List Step) : List Step := a101 (a102 xs)
def a378 (xs : List Step) : List Step := a264 (a276 xs)
def a379 (xs : List Step) : List Step := a106 (a271 xs)
def a380 (xs : List Step) : List Step := a300 (a196 xs)
def a381 (xs : List Step) : List Step := a278 (a197 xs)
def a382 (xs : List Step) : List Step := a89 (a90 xs)
def a383 (xs : List Step) : List Step := a303 (a302 xs)
def a384 (xs : List Step) : List Step := a99 (a100 xs)
def a385 (xs : List Step) : List Step := a107 (a198 xs)
def a386 (xs : List Step) : List Step := a281 (a121 xs)
def a387 (xs : List Step) : List Step := a141 (a304 xs)
def a388 (xs : List Step) : List Step := a270 (a163 xs)
def a389 (xs : List Step) : List Step := a170 (a286 xs)
def a390 (xs : List Step) : List Step := a200 (a152 xs)
def a391 (xs : List Step) : List Step := a144 (a201 xs)
def a392 (xs : List Step) : List Step := a306 (a305 xs)
def a393 (xs : List Step) : List Step := a114 (a189 xs)
def a394 (xs : List Step) : List Step := a308 (a115 xs)
def a395 (xs : List Step) : List Step := a309 (a307 xs)
def a396 (xs : List Step) : List Step := a108 (a310 xs)
def a397 (xs : List Step) : List Step := a283 (a182 xs)
def a398 (xs : List Step) : List Step := a109 (a311 xs)
def a399 (xs : List Step) : List Step := a313 (a312 xs)
def a400 (xs : List Step) : List Step := a123 (a98 xs)
def a401 (xs : List Step) : List Step := a203 (a164 xs)
def a402 (xs : List Step) : List Step := a208 (a118 xs)
def a403 (xs : List Step) : List Step := a110 (a314 xs)
def a404 (xs : List Step) : List Step := a112 (a202 xs)
def a405 (xs : List Step) : List Step := a133 (a191 xs)
def a406 (xs : List Step) : List Step := a113 (a210 xs)
def a407 (xs : List Step) : List Step := a111 (a316 xs)
def a408 (xs : List Step) : List Step := a317 (a315 xs)
def a409 (xs : List Step) : List Step := a157 (a207 xs)
def a410 (xs : List Step) : List Step := a215 (a175 xs)
def a411 (xs : List Step) : List Step := a195 (a216 xs)
def a412 (xs : List Step) : List Step := a321 (a320 xs)
def a413 (xs : List Step) : List Step := a324 (a134 xs)
def a414 (xs : List Step) : List Step := a327 (a325 xs)
def a415 (xs : List Step) : List Step := a150 (a323 xs)
def a416 (xs : List Step) : List Step := a319 (a222 xs)
def a417 (xs : List Step) : List Step := a72 (a73 xs)
def a418 (xs : List Step) : List Step := a226 (a326 xs)
def a419 (xs : List Step) : List Step := a331 (a328 xs)
def a420 (xs : List Step) : List Step := a322 (a228 xs)
def a421 (xs : List Step) : List Step := a337 (a334 xs)
def a422 (xs : List Step) : List Step := a338 (a255 xs)
def a423 (xs : List Step) : List Step := a339 (a335 xs)
def a424 (xs : List Step) : List Step := a151 (a333 xs)
def a425 (xs : List Step) : List Step := a259 (a341 xs)
def a426 (xs : List Step) : List Step := a344 (a340 xs)
def a427 (xs : List Step) : List Step := a343 (a342 xs)
def a428 (xs : List Step) : List Step := a346 (a273 xs)
def a429 (xs : List Step) : List Step := a350 (a347 xs)
def a430 (xs : List Step) : List Step := a351 (a348 xs)
def a431 (xs : List Step) : List Step := a349 (a352 xs)
def a432 (xs : List Step) : List Step := a354 (a356 xs)
def a433 (xs : List Step) : List Step := a287 (a353 xs)
def a434 (xs : List Step) : List Step := a358 (a355 xs)
def a435 (xs : List Step) : List Step := a363 (a359 xs)
def a436 (xs : List Step) : List Step := a362 (a365 xs)
def a437 (xs : List Step) : List Step := a367 (a364 xs)
def a438 (xs : List Step) : List Step := a357 (a361 xs)
def a439 (xs : List Step) : List Step := a366 (a372 xs)
def a440 (xs : List Step) : List Step := a371 (a375 xs)
def a441 (xs : List Step) : List Step := a376 (a370 xs)
def a442 (xs : List Step) : List Step := a360 (a118 xs)
def a443 (xs : List Step) : List Step := a373 (a380 xs)
def a444 (xs : List Step) : List Step := a382 (a374 xs)
def a445 (xs : List Step) : List Step := a384 (a377 xs)
def a446 (xs : List Step) : List Step := a381 (a385 xs)
def a447 (xs : List Step) : List Step := a379 (a368 xs)
def a448 (xs : List Step) : List Step := a392 (a383 xs)
def a449 (xs : List Step) : List Step := a393 (a134 xs)
def a450 (xs : List Step) : List Step := a283 (a378 xs)
def a451 (xs : List Step) : List Step := a264 (a184 xs)
def a452 (xs : List Step) : List Step := a394 (a390 xs)
def a453 (xs : List Step) : List Step := a387 (a396 xs)
def a454 (xs : List Step) : List Step := a270 (a386 xs)
def a455 (xs : List Step) : List Step := a398 (a391 xs)
def a456 (xs : List Step) : List Step := a123 (a244 xs)
def a457 (xs : List Step) : List Step := a168 (a388 xs)
def a458 (xs : List Step) : List Step := a240 (a86 xs)
def a459 (xs : List Step) : List Step := a278 (a271 xs)
def a460 (xs : List Step) : List Step := a399 (a395 xs)
def a461 (xs : List Step) : List Step := a247 (a249 xs)
def a462 (xs : List Step) : List Step := a263 (a110 xs)
def a463 (xs : List Step) : List Step := a369 (a112 xs)
def a464 (xs : List Step) : List Step := a108 (a183 xs)
def a465 (xs : List Step) : List Step := a401 (a402 xs)
def a466 (xs : List Step) : List Step := a241 (a88 xs)
def a467 (xs : List Step) : List Step := a243 (a242 xs)
def a468 (xs : List Step) : List Step := a109 (a187 xs)
def a469 (xs : List Step) : List Step := a403 (a211 xs)
def a470 (xs : List Step) : List Step := a133 (a318 xs)
def a471 (xs : List Step) : List Step := a105 (a106 xs)
def a472 (xs : List Step) : List Step := a103 (a104 xs)
def a473 (xs : List Step) : List Step := a113 (a276 xs)
def a474 (xs : List Step) : List Step := a405 (a407 xs)
def a475 (xs : List Step) : List Step := a409 (a121 xs)
def a476 (xs : List Step) : List Step := a116 (a410 xs)
def a477 (xs : List Step) : List Step := a111 (a411 xs)
def a478 (xs : List Step) : List Step := a163 (a214 xs)
def a479 (xs : List Step) : List Step := a246 (a245 xs)
def a480 (xs : List Step) : List Step := a412 (a408 xs)
def a481 (xs : List Step) : List Step := a220 (a131 xs)
def a482 (xs : List Step) : List Step := a114 (a413 xs)
def a483 (xs : List Step) : List Step := a406 (a415 xs)
def a484 (xs : List Step) : List Step := a416 (a117 xs)
def a485 (xs : List Step) : List Step := a417 (a248 xs)
def a486 (xs : List Step) : List Step := a64 (a257 xs)
def a487 (xs : List Step) : List Step := a329 (a157 xs)
def a488 (xs : List Step) : List Step := a389 (a194 xs)
def a489 (xs : List Step) : List Step := a125 (a418 xs)
def a490 (xs : List Step) : List Step := a419 (a414 xs)
def a491 (xs : List Step) : List Step := a253 (a251 xs)
def a492 (xs : List Step) : List Step := a404 (a397 xs)
def a493 (xs : List Step) : List Step := a203 (a294 xs)
def a494 (xs : List Step) : List Step := a421 (a336 xs)
def a495 (xs : List Step) : List Step := a426 (a423 xs)
def a496 (xs : List Step) : List Step := a424 (a425 xs)
def a497 (xs : List Step) : List Step := a427 (a345 xs)
def a498 (xs : List Step) : List Step := a430 (a422 xs)
def a499 (xs : List Step) : List Step := a428 (a431 xs)
def a500 (xs : List Step) : List Step := a433 (a429 xs)
def a501 (xs : List Step) : List Step := a432 (a436 xs)
def a502 (xs : List Step) : List Step := a437 (a434 xs)
def a503 (xs : List Step) : List Step := a439 (a443 xs)
def a504 (xs : List Step) : List Step := a448 (a441 xs)
def a505 (xs : List Step) : List Step := a438 (a447 xs)
def a506 (xs : List Step) : List Step := a239 (a435 xs)
def a507 (xs : List Step) : List Step := a440 (a294 xs)
def a508 (xs : List Step) : List Step := a446 (a453 xs)
def a509 (xs : List Step) : List Step := a281 (a450 xs)
def a510 (xs : List Step) : List Step := a400 (a445 xs)
def a511 (xs : List Step) : List Step := a452 (a194 xs)
def a512 (xs : List Step) : List Step := a115 (a442 xs)
def a513 (xs : List Step) : List Step := a451 (a449 xs)
def a514 (xs : List Step) : List Step := a466 (a444 xs)
def a515 (xs : List Step) : List Step := a467 (a458 xs)
def a516 (xs : List Step) : List Step := a461 (a250 xs)
def a517 (xs : List Step) : List Step := a459 (a178 xs)
def a518 (xs : List Step) : List Step := a463 (a397 xs)
def a519 (xs : List Step) : List Step := a455 (a469 xs)
def a520 (xs : List Step) : List Step := a464 (a468 xs)
def a521 (xs : List Step) : List Step := a471 (a107 xs)
def a522 (xs : List Step) : List Step := a456 (a99 xs)
def a523 (xs : List Step) : List Step := a454 (a473 xs)
def a524 (xs : List Step) : List Step := a404 (a475 xs)
def a525 (xs : List Step) : List Step := a470 (a477 xs)
def a526 (xs : List Step) : List Step := a480 (a460 xs)
def a527 (xs : List Step) : List Step := a168 (a474 xs)
def a528 (xs : List Step) : List Step := a476 (a481 xs)
def a529 (xs : List Step) : List Step := a113 (a114 xs)
def a530 (xs : List Step) : List Step := a462 (a111 xs)
def a531 (xs : List Step) : List Step := a485 (a479 xs)
def a532 (xs : List Step) : List Step := a368 (a457 xs)
def a533 (xs : List Step) : List Step := a483 (a482 xs)
def a534 (xs : List Step) : List Step := a116 (a117 xs)
def a535 (xs : List Step) : List Step := a484 (a465 xs)
def a536 (xs : List Step) : List Step := a406 (a150 xs)
def a537 (xs : List Step) : List Step := a112 (a487 xs)
def a538 (xs : List Step) : List Step := a330 (a121 xs)
def a539 (xs : List Step) : List Step := a286 (a360 xs)
def a540 (xs : List Step) : List Step := a478 (a489 xs)
def a541 (xs : List Step) : List Step := a486 (a491 xs)
def a542 (xs : List Step) : List Step := a276 (a389 xs)
def a543 (xs : List Step) : List Step := a369 (a492 xs)
def a544 (xs : List Step) : List Step := a1 (a490 xs)
def a545 (xs : List Step) : List Step := a357 (a105 xs)
def a546 (xs : List Step) : List Step := a333 (a88 xs)
def a547 (xs : List Step) : List Step := a391 (a110 xs)
def a548 (xs : List Step) : List Step := a125 (a326 xs)
def a549 (xs : List Step) : List Step := a494 (a496 xs)
def a550 (xs : List Step) : List Step := a498 (a495 xs)
def a551 (xs : List Step) : List Step := a497 (a499 xs)
def a552 (xs : List Step) : List Step := a502 (a500 xs)
def a553 (xs : List Step) : List Step := a501 (a503 xs)
def a554 (xs : List Step) : List Step := a508 (a519 xs)
def a555 (xs : List Step) : List Step := a472 (a521 xs)
def a556 (xs : List Step) : List Step := a523 (a512 xs)
def a557 (xs : List Step) : List Step := a515 (a514 xs)
def a558 (xs : List Step) : List Step := a520 (a274 xs)
def a559 (xs : List Step) : List Step := a526 (a504 xs)
def a560 (xs : List Step) : List Step := a93 (a435 xs)
def a561 (xs : List Step) : List Step := a516 (a505 xs)
def a562 (xs : List Step) : List Step := a286 (a442 xs)
def a563 (xs : List Step) : List Step := a389 (a507 xs)
def a564 (xs : List Step) : List Step := a518 (a513 xs)
def a565 (xs : List Step) : List Step := a369 (a524 xs)
def a566 (xs : List Step) : List Step := a506 (a510 xs)
def a567 (xs : List Step) : List Step := a511 (a440 xs)
def a568 (xs : List Step) : List Step := a525 (a478 xs)
def a569 (xs : List Step) : List Step := a529 (a115 xs)
def a570 (xs : List Step) : List Step := a534 (a118 xs)
def a571 (xs : List Step) : List Step := a528 (a535 xs)
def a572 (xs : List Step) : List Step := a454 (a378 xs)
def a573 (xs : List Step) : List Step := a438 (a517 xs)
def a574 (xs : List Step) : List Step := a319 (a117 xs)
def a575 (xs : List Step) : List Step := a322 (a533 xs)
def a576 (xs : List Step) : List Step := a536 (a184 xs)
def a577 (xs : List Step) : List Step := a537 (a538 xs)
def a578 (xs : List Step) : List Step := a71 (a531 xs)
def a579 (xs : List Step) : List Step := a88 (a444 xs)
def a580 (xs : List Step) : List Step := a530 (a386 xs)
def a581 (xs : List Step) : List Step := a456 (a445 xs)
def a582 (xs : List Step) : List Step := a388 (a509 xs)
def a583 (xs : List Step) : List Step := a539 (a294 xs)
def a584 (xs : List Step) : List Step := a451 (a542 xs)
def a585 (xs : List Step) : List Step := a446 (a387 xs)
def a586 (xs : List Step) : List Step := a527 (a543 xs)
def a587 (xs : List Step) : List Step := a408 (a460 xs)
def a588 (xs : List Step) : List Step := a428 (a349 xs)
def a589 (xs : List Step) : List Step := a432 (a250 xs)
def a590 (xs : List Step) : List Step := a223 (a452 xs)
def a591 (xs : List Step) : List Step := a550 (a549 xs)
def a592 (xs : List Step) : List Step := a551 (a553 xs)
def a593 (xs : List Step) : List Step := a504 (a552 xs)
def a594 (xs : List Step) : List Step := a560 (a510 xs)
def a595 (xs : List Step) : List Step := a462 (a556 xs)
def a596 (xs : List Step) : List Step := a522 (a561 xs)
def a597 (xs : List Step) : List Step := a517 (a558 xs)
def a598 (xs : List Step) : List Step := a565 (a182 xs)
def a599 (xs : List Step) : List Step := a554 (a568 xs)
def a600 (xs : List Step) : List Step := a569 (a570 xs)
def a601 (xs : List Step) : List Step := a505 (a572 xs)
def a602 (xs : List Step) : List Step := a574 (a465 xs)
def a603 (xs : List Step) : List Step := a513 (a567 xs)
def a604 (xs : List Step) : List Step := a576 (a449 xs)
def a605 (xs : List Step) : List Step := a555 (a580 xs)
def a606 (xs : List Step) : List Step := a506 (a581 xs)
def a607 (xs : List Step) : List Step := a457 (a509 xs)
def a608 (xs : List Step) : List Step := a422 (a495 xs)
def a609 (xs : List Step) : List Step := a564 (a488 xs)
def a610 (xs : List Step) : List Step := a525 (a540 xs)
def a611 (xs : List Step) : List Step := a541 (a578 xs)
def a612 (xs : List Step) : List Step := a479 (a557 xs)
def a613 (xs : List Step) : List Step := a389 (a360 xs)
def a614 (xs : List Step) : List Step := a573 (a532 xs)
def a615 (xs : List Step) : List Step := a518 (a584 xs)
def a616 (xs : List Step) : List Step := a508 (a455 xs)
def a617 (xs : List Step) : List Step := a345 (a499 xs)
def a618 (xs : List Step) : List Step := a544 (a559 xs)
def a619 (xs : List Step) : List Step := a566 (a545 xs)
def a620 (xs : List Step) : List Step := a494 (a546 xs)
def a621 (xs : List Step) : List Step := a434 (a500 xs)
def a622 (xs : List Step) : List Step := a497 (a588 xs)
def a623 (xs : List Step) : List Step := a501 (a366 xs)
def a624 (xs : List Step) : List Step := a336 (a496 xs)
def a625 (xs : List Step) : List Step := a511 (a571 xs)
def a626 (xs : List Step) : List Step := a590 (a332 xs)
def a627 (xs : List Step) : List Step := a577 (a420 xs)
def a628 (xs : List Step) : List Step := a593 (a550 xs)
def a629 (xs : List Step) : List Step := a549 (a551 xs)
def a630 (xs : List Step) : List Step := a559 (a552 xs)
def a631 (xs : List Step) : List Step := a506 (a522 xs)
def a632 (xs : List Step) : List Step := a591 (a497 xs)
def a633 (xs : List Step) : List Step := a594 (a605 xs)
def a634 (xs : List Step) : List Step := a555 (a595 xs)
def a635 (xs : List Step) : List Step := a596 (a582 xs)
def a636 (xs : List Step) : List Step := a361 (a597 xs)
def a637 (xs : List Step) : List Step := a609 (a507 xs)
def a638 (xs : List Step) : List Step := a598 (a604 xs)
def a639 (xs : List Step) : List Step := a592 (a599 xs)
def a640 (xs : List Step) : List Step := a553 (a554 xs)
def a641 (xs : List Step) : List Step := a601 (a562 xs)
def a642 (xs : List Step) : List Step := a270 (a509 xs)
def a643 (xs : List Step) : List Step := a613 (a294 xs)
def a644 (xs : List Step) : List Step := a457 (a615 xs)
def a645 (xs : List Step) : List Step := a620 (a444 xs)
def a646 (xs : List Step) : List Step := a494 (a424 xs)
def a647 (xs : List Step) : List Step := a564 (a563 xs)
def a648 (xs : List Step) : List Step := a603 (a493 xs)
def a649 (xs : List Step) : List Step := a610 (a627 xs)
def a650 (xs : List Step) : List Step := a552 (a591 xs)
def a651 (xs : List Step) : List Step := a549 (a592 xs)
def a652 (xs : List Step) : List Step := a630 (a498 xs)
def a653 (xs : List Step) : List Step := a608 (a629 xs)
def a654 (xs : List Step) : List Step := a557 (a633 xs)
def a655 (xs : List Step) : List Step := a642 (a562 xs)
def a656 (xs : List Step) : List Step := a644 (a507 xs)
def a657 (xs : List Step) : List Step := a628 (a645 xs)
def a658 (xs : List Step) : List Step := a550 (a646 xs)
def a659 (xs : List Step) : List Step := a374 (a631 xs)
def a660 (xs : List Step) : List Step := a500 (a632 xs)
def a661 (xs : List Step) : List Step := a527 (a637 xs)
def a662 (xs : List Step) : List Step := a640 (a649 xs)
def a663 (xs : List Step) : List Step := a591 (a551 xs)
def a664 (xs : List Step) : List Step := a651 (a585 xs)
def a665 (xs : List Step) : List Step := a592 (a616 xs)
def a666 (xs : List Step) : List Step := a654 (a600 xs)
def a667 (xs : List Step) : List Step := a441 (a552 xs)
def a668 (xs : List Step) : List Step := a667 (a658 xs)
def a669 (xs : List Step) : List Step := a591 (a622 xs)
end R20
open R20 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row20 : Row := ⟨20, 16, 645474, 528510, [⟨(16,51014402609907722045883867105920146324468424053273150),1000000,a0 (a618 (a367 (a292 (a434 (a55 (a280 (a350 (a267 (a611 (a515 (a87 (a579 (a560 (a98 (a445 (a555 (a530 (a112 (a600 [])))))))))))))))))))⟩,
  ⟨(17,49495695185900613107315094427248930241897268295009054),997689,a0 (a618 (a367 (a292 (a434 (a55 (a280 (a429 (a611 (a515 (a87 (a579 (a560 (a98 (a445 (a555 (a530 (a112 (a600 []))))))))))))))))))⟩,
  ⟨(18,47627606902673221914682161913291851773870777634975982),994842,a0 (a618 (a502 (a55 (a280 (a429 (a611 (a515 (a87 (a579 (a560 (a98 (a445 (a555 (a530 (a112 (a121 (a600 [])))))))))))))))))⟩,
  ⟨(19,45861689476178293900239467475442931753399487004200734),992156,a0 (a618 (a502 (a55 (a353 (a429 (a611 (a515 (a87 (a579 (a560 (a98 (a445 (a555 (a530 (a112 (a121 (a600 [])))))))))))))))))⟩,
  ⟨(20,44191223956954739860754482383129444076861526580711691),989615,a0 (a618 (a502 (a55 (a353 (a429 (a611 (a515 (a87 (a579 (a594 (a555 (a530 (a112 (a121 (a600 [])))))))))))))))⟩,
  ⟨(21,42639570575770284432174918348534481812501478907449428),987203,a618 (a502 (a55 (a353 (a429 (a611 (a666 []))))))⟩,
  ⟨(22,41189401442078254210748147987959904780519890875098233),984910,a490 (a630 (a611 (a666 [])))⟩,
  ⟨(23,39835021305491866906204188790422174959124230830889496),982723,a3 (a328 (a414 (a630 (a486 (a253 (a338 (a578 (a666 []))))))))⟩,
  ⟨(24,38576321891619439399526162310010293373829914638871227),980634,a3 (a328 (a414 (a630 (a486 (a253 (a422 (a531 (a666 []))))))))⟩,
  ⟨(25,37399043836225841365143707728441865435018622882057917),978635,a328 (a414 (a630 (a351 (a253 (a422 (a531 (a666 [])))))))⟩,
  ⟨(26,36291113211496046233629966496999121349687031177602240),976717,a5 (a414 (a652 (a531 (a666 []))))⟩,
  ⟨(27,35247962224953611322263825976843501006490753414230198),974876,a414 (a652 (a531 (a654 (a529 (a512 [])))))⟩,
  ⟨(28,34270713088579978984446301454073281001842065451043432),973105,a414 (a652 (a72 (a256 (a248 (a612 (a633 (a529 (a512 []))))))))⟩,
  ⟨(29,33348244218679580734300049468878858425968648146092836),971399,a7 (a325 (a652 (a72 (a256 (a248 (a612 (a594 (a555 (a462 (a454 (a529 (a512 []))))))))))))⟩,
  ⟨(30,32474534834474449024323096803162587541280476962716998),969754,a325 (a652 (a72 (a256 (a248 (a612 (a594 (a634 [])))))))⟩,
  ⟨(31,31645342862100418050427859048485337577083230576558023),968165,a9 (a652 (a344 (a248 (a612 (a594 (a634 []))))))⟩,
  ⟨(32,30861696737636787350305442486613100682545668762912558),966629,a9 (a652 (a344 (a248 (a612 (a594 (a634 []))))))⟩,
  ⟨(33,30118651356199029890850934644674852027045965921132759),965143,a652 (a426 (a612 (a594 (a634 []))))⟩,
  ⟨(34,29410637979350351921478066033579116914403241079778953),963704,a11 (a320 (a587 (a593 (a498 (a426 (a612 (a566 (a634 []))))))))⟩,
  ⟨(35,28734698805699374108799594361169245323813990698044757),962308,a320 (a587 (a593 (a498 (a426 (a339 (a245 (a557 (a566 (a634 [])))))))))⟩,
  ⟨(36,28095879415258603352881644700341352750072737649598319),960954,a320 (a587 (a628 (a557 (a566 (a634 [])))))⟩,
  ⟨(37,27480635458021437797923438409225859476908694055722059),959638,a13 (a587 (a628 (a557 (a566 (a634 [])))))⟩,
  ⟨(38,26893681025767647041886151426891300151368010715916206),958359,a587 (a628 (a557 (a566 (a357 (a521 (a595 []))))))⟩,
  ⟨(39,26333405726888313264758761043627893960897038298021152),957115,a587 (a628 (a557 (a619 (a379 (a595 [])))))⟩,
  ⟨(40,25796038516361401134898787983500365914760581251377961),955905,a15 (a315 (a460 (a628 (a557 (a619 (a379 (a595 [])))))))⟩,
  ⟨(41,25281292841459638065884992724742947819548632952166006),954725,a315 (a460 (a628 (a337 (a242 (a458 (a514 (a619 (a379 (a595 [])))))))))⟩,
  ⟨(42,24786298628602166401073343058365792987401895606233185),953575,a17 (a460 (a628 (a421 (a458 (a514 (a619 (a379 (a595 []))))))))⟩,
  ⟨(43,24311357715533024832786814988681280369300086207690350),952454,a17 (a460 (a628 (a421 (a458 (a514 (a619 (a379 (a595 []))))))))⟩,
  ⟨(44,23856313574234096633252512265446373319579166048043011),951360,a460 (a628 (a421 (a458 (a514 (a619 (a447 (a556 [])))))))⟩,
  ⟨(45,23417718425702467898043341152201822078196443330968897),950292,a19 (a312 (a395 (a628 (a421 (a458 (a514 (a566 (a357 (a288 (a447 (a556 [])))))))))))⟩,
  ⟨(46,22994264383149424328800488170634929291902750890201730),949248,a312 (a395 (a628 (a494 (a86 (a514 (a566 (a357 (a288 (a447 (a556 []))))))))))⟩,
  ⟨(48,22195446155288942582627626597819685445220134954683465),947230,a21 (a395 (a657 (a566 (a357 (a288 (a447 (a556 [])))))))⟩,
  ⟨(49,21814696329312966105803960044848130719871916706691926),946254,a395 (a657 (a566 (a357 (a288 (a447 (a556 []))))))⟩,
  ⟨(50,21450164003957661855089656969700353019535397545201800),945299,a23 (a307 (a657 (a606 (a505 (a556 [])))))⟩,
  ⟨(52,20754707539688379157249652063865504758341645751003993),943447,a307 (a657 (a606 (a505 (a556 []))))⟩,
  ⟨(53,20424007891158967165312126103165117829346105825269520),942549,a25 (a657 (a606 (a601 (a512 []))))⟩,
  ⟨(55,19792991856401903395589350326645409517075197088674355),940804,a657 (a606 (a601 (a512 [])))⟩,
  ⟨(56,19493082989937724823863895585944878135015324529563206),939957,a27 (a305 (a383 (a668 (a579 (a606 (a601 (a512 [])))))))⟩,
  ⟨(58,18919957962199575006617819151705148349276647164280595),938309,a305 (a383 (a668 (a579 (a606 (a641 [])))))⟩,
  ⟨(59,18645148161832018727688535439954175197870952432457430),937508,a29 (a383 (a668 (a579 (a606 (a641 [])))))⟩,
  ⟨(61,18120640297347933798477234680157131959106791041211279),935946,a383 (a668 (a259 (a444 (a606 (a641 [])))))⟩,
  ⟨(62,17872777376945126309697279298710690721097087619385377),935186,a31 (a302 (a668 (a259 (a444 (a631 (a247 (a377 (a641 []))))))))⟩,
  ⟨(64,17393336883912039807900935376129379782239272972114306),933702,a302 (a668 (a259 (a89 (a254 (a659 (a247 (a377 (a641 []))))))))⟩,
  ⟨(66,16938897519882431654309594388796781252338748690889910),932267,a33 (a441 (a650 (a659 (a247 (a377 (a641 []))))))⟩,
  ⟨(68,16508300020128854998239825382146867398451071711293223),930876,a441 (a650 (a659 (a247 (a377 (a641 [])))))⟩,
  ⟨(69,16303006996085162154263879339510592757805824827114428),930197,a441 (a650 (a659 (a247 (a377 (a505 (a655 []))))))⟩,
  ⟨(71,15903182662847586184343736747931510948592006303719758),928869,a35 (a299 (a370 (a650 (a659 (a461 (a102 (a505 (a655 []))))))))⟩,
  ⟨(73,15525354738005855288022193693131144779969992160673802),927580,a299 (a370 (a650 (a659 (a461 (a102 (a505 (a655 [])))))))⟩,
  ⟨(75,15163323108013144925969790217311185689839015137306165),926327,a37 (a370 (a650 (a91 (a258 (a631 (a461 (a102 (a505 (a655 [])))))))))⟩,
  ⟨(77,14820898479011298351108456581524417460019443236141146),925109,a370 (a650 (a343 (a631 (a461 (a102 (a505 (a655 [])))))))⟩,
  ⟨(79,14491713259575228061117772520652345515493307413023563),923924,a39 (a296 (a650 (a343 (a506 (a596 (a655 []))))))⟩,
  ⟨(81,14177572473670256218230426683376453317664987957843939),922770,a296 (a650 (a343 (a506 (a596 (a655 [])))))⟩,
  ⟨(84,13730740817667321750904329281891918130553613353317240),921093,a650 (a427 (a435 (a635 (a562 []))))⟩,
  ⟨(86,13450103724724549753548820572337419939419136308626647),920010,a650 (a427 (a435 (a635 (a562 []))))⟩,
  ⟨(88,13179485766199312731627104399437863636372858354355615),918953,a295 (a364 (a621 (a591 (a427 (a435 (a635 (a562 [])))))))⟩,
  ⟨(91,12794979498264316280576348143149839634518490487158770),917414,a44 (a364 (a621 (a591 (a427 (a435 (a635 (a583 [])))))))⟩,
  ⟨(93,12550340983611896467118369528730825992679222467563134),916417,a364 (a621 (a591 (a427 (a266 (a95 (a359 (a635 (a583 []))))))))⟩,
  ⟨(95,12316010601619988030179256687766002525673391154027168),915443,a292 (a621 (a632 (a359 (a635 (a583 [])))))⟩,
  ⟨(98,11979134600716937023333453641677591019263433373853966),914021,a46 (a621 (a632 (a359 (a635 (a583 [])))))⟩,
  ⟨(101,11661414669756660482720362669301214448673715286821614),912644,a621 (a632 (a262 (a97 (a635 (a583 [])))))⟩,
  ⟨(103,11458803344135693242936776821871043360583276951870038),911750,a48 (a289 (a355 (a660 (a262 (a97 (a596 (a607 (a583 []))))))))⟩,
  ⟨(106,11168184448284745390174665969361322616859652486076508),910442,a289 (a355 (a660 (a346 (a596 (a607 (a583 []))))))⟩,
  ⟨(109,10891007317626172414505970931697215483030129708140582),909172,a50 (a355 (a660 (a346 (a596 (a607 (a583 []))))))⟩,
  ⟨(112,10628939790531394320216022119826309956932620769916328),907939,a355 (a660 (a346 (a596 (a607 (a643 [])))))⟩,
  ⟨(115,10380337633949924976833168510881714220605472371291042),906740,a355 (a660 (a428 (a244 (a99 (a561 (a607 (a643 [])))))))⟩,
  ⟨(118,10140758661020428688574011370162760293701379966970730),905573,a52 (a282 (a660 (a428 (a244 (a99 (a561 (a607 (a643 []))))))))⟩,
  ⟨(121,9912970206668494548103252771937050930664133203504505),904437,a282 (a500 (a669 (a99 (a561 (a607 (a643 []))))))⟩,
  ⟨(125,9626042857098619141428920806303521232904248469966182),902967,a54 (a500 (a669 (a277 (a561 (a607 (a643 []))))))⟩,
  ⟨(128,9420830808620667753548770740999047508111802982824055),901897,a500 (a669 (a277 (a516 (a438 (a459 (a532 (a509 (a643 []))))))))⟩,
  ⟨(131,9223380666332946512512911077748847553444642969141643),900853,a55 (a353 (a429 (a669 (a277 (a516 (a438 (a459 (a532 (a509 (a643 []))))))))))⟩,
  ⟨(135,8974634936767462331196503135377974289959683042077737),899499,a353 (a429 (a669 (a277 (a516 (a438 (a459 (a532 (a509 (a389 (a298 (a291 (a294 []))))))))))))⟩,
  ⟨(139,8739090768822004641476399975619621243335844669555877),898187,a57 (a122 (a429 (a669 (a277 (a516 (a438 (a459 (a532 (a509 (a563 []))))))))))⟩,
  ⟨(142,8569753343601664310007322977072831039208412710997386),897228,a122 (a429 (a663 (a516 (a438 (a459 (a532 (a509 (a563 []))))))))⟩,
  ⟨(146,8354778582078606154444196625493918794227245372611658),895983,a429 (a663 (a516 (a614 (a509 (a563 [])))))⟩,
  ⟨(150,8149523958251972599025627759355496704022346224824849),894773,a59 (a272 (a347 (a663 (a516 (a614 (a509 (a563 [])))))))⟩,
  ⟨(154,7954750884904209659311302909642306034003920553324857),893596,a272 (a347 (a663 (a354 (a249 (a250 (a614 (a509 (a563 []))))))))⟩,
  ⟨(158,7769050687972436100253377840778812643220196464737478),892451,a61 (a347 (a663 (a354 (a249 (a250 (a614 (a463 (a450 (a563 [])))))))))⟩,
  ⟨(163,7548858515905328585670676462352895652529836645983904),891062,a347 (a663 (a589 (a614 (a463 (a450 (a563 []))))))⟩,
  ⟨(167,7380895461239588761308717237755371099694363050031217),889983,a267 (a663 (a589 (a614 (a463 (a450 (a563 []))))))⟩,
  ⟨(172,7182315308931157822737325872403848509035466509634013),888671,a63 (a663 (a589 (a614 (a518 (a378 (a563 []))))))⟩,
  ⟨(176,7030584429141121217942339113544320905195046178473226),887650,a663 (a589 (a573 (a464 (a109 (a274 (a457 (a518 (a378 (a563 [])))))))))⟩,
  ⟨(181,6849961953691469694103070766007997312564119941110483),886408,a486 (a348 (a653 (a589 (a573 (a464 (a109 (a274 (a656 []))))))))⟩,
  ⟨(186,6677811375042085577286022030061361532064699228473433),885201,a257 (a348 (a653 (a589 (a573 (a464 (a109 (a274 (a656 []))))))))⟩,
  ⟨(191,6514661315880117747788605297013760723507611494076036),884028,a66 (a348 (a653 (a432 (a362 (a285 (a361 (a517 (a464 (a109 (a274 (a656 [])))))))))))⟩,
  ⟨(196,6359832424438079569171399345299198754587545293000037),882886,a348 (a653 (a432 (a362 (a186 (a285 (a636 (a656 [])))))))⟩,
  ⟨(201,6210977186323321779677112730995841915572915527691603),881775,a253 (a653 (a432 (a362 (a186 (a285 (a636 (a656 [])))))))⟩,
  ⟨(207,6042090347821581380530000192384995457708977376054912),880479,a68 (a653 (a623 (a636 (a656 []))))⟩,
  ⟨(212,5908139219156679864437411663146136805881679614895622),879429,a68 (a653 (a623 (a636 (a656 []))))⟩,
  ⟨(218,5754950580646641817181953468289037038394476355338785),878202,a653 (a623 (a636 (a457 (a647 []))))⟩,
  ⟨(224,5609543890028574115793133432830992186909366299952915),877011,a251 (a255 (a495 (a629 (a623 (a190 (a636 (a457 (a647 []))))))))⟩,
  ⟨(230,5471344814494841789538532163850814695993254998496772),875853,a70 (a255 (a495 (a629 (a623 (a190 (a636 (a457 (a647 []))))))))⟩,
  ⟨(236,5339634091229959676615115194762354981837418774994059),874726,a255 (a495 (a629 (a623 (a190 (a636 (a168 (a405 (a111 (a163 (a647 []))))))))))⟩,
  ⟨(243,5193955787331990382715296823398096839213806738240938),873448,a71 (a495 (a629 (a501 (a439 (a373 (a149 (a597 (a168 (a405 (a111 (a163 (a647 []))))))))))))⟩,
  ⟨(249,5075080883380941980920047160890244711904091806196145),872384,a495 (a629 (a501 (a439 (a373 (a300 (a597 (a168 (a405 (a111 (a163 (a647 [])))))))))))⟩,
  ⟨(256,4943157463185655360274803017835359768701342633565671),871175,a72 (a256 (a340 (a423 (a629 (a501 (a439 (a373 (a300 (a597 (a168 (a405 (a111 (a163 (a637 []))))))))))))))⟩,
  ⟨(263,4817450709005866056407659370865951905304621194095257),870001,a256 (a340 (a423 (a629 (a501 (a439 (a373 (a300 (a597 (a168 (a405 (a111 (a163 (a637 [])))))))))))))⟩,
  ⟨(270,4698274077163409294657554247497951198683943270459235),868859,a73 (a340 (a423 (a629 (a501 (a439 (a373 (a300 (a597 (a661 [])))))))))⟩,
  ⟨(277,4584811223285586526239507780366651647328359762796021),867748,a340 (a423 (a651 (a597 (a661 []))))⟩,
  ⟨(285,4461526491885725428748747266806598802315905783271811),866513,a248 (a423 (a651 (a381 (a271 (a178 (a558 (a661 [])))))))⟩,
  ⟨(293,4344469065901964522504574569398754401390343524751876),865315,a75 (a423 (a651 (a381 (a271 (a178 (a558 (a661 [])))))))⟩,
  ⟨(300,4247000426182515555482199816952066825530366286812041),864294,a423 (a651 (a446 (a141 (a178 (a558 (a661 []))))))⟩,
  ⟨(309,4127989436829100086069405101368811444098561485164676),863017,a246 (a335 (a664 (a558 (a661 []))))⟩,
  ⟨(317,4027580518063194665936331838970191526776869233236154),861915,a77 (a335 (a664 (a558 (a527 (a564 (a170 (a115 (a390 (a194 (a507 []))))))))))⟩,
  ⟨(325,3931863818620806174309945382911490015961097115418664),860842,a335 (a664 (a520 (a547 (a527 (a564 (a170 (a115 (a390 (a194 (a507 []))))))))))⟩,
  ⟨(334,3829449708396210127328825495671009821544806151257970),859667,a245 (a664 (a520 (a547 (a586 (a513 (a170 (a115 (a390 (a194 (a507 []))))))))))⟩,
  ⟨(343,3732140341689545529118765714462911140942913300573351),858525,a79 (a664 (a520 (a547 (a586 (a513 (a170 (a115 (a390 (a194 (a440 (a493 [])))))))))))⟩,
  ⟨(353,3629686180005874105149516122652590896118606167807558),857292,a664 (a520 (a547 (a586 (a648 []))))⟩,
  ⟨(362,3541960267768711020200635582317449614886026859686355),856213,a664 (a520 (a547 (a586 (a648 []))))⟩,
  ⟨(372,3449554808867203959459660792852579509874390564009359),855048,a243 (a334 (a624 (a592 (a508 (a468 (a547 (a586 (a648 []))))))))⟩,
  ⟨(382,3361636148997896766066497204776073038014225344151014),853914,a81 (a334 (a624 (a665 (a110 (a586 (a648 []))))))⟩,
  ⟨(392,3277776736033584945787242837074647390968104676986068),852812,a334 (a624 (a665 (a110 (a586 (a648 [])))))⟩,
  ⟨(403,3190297925230757513013753385485762058349401660774522),851632,a242 (a624 (a665 (a110 (a527 (a598 (a648 []))))))⟩,
  ⟨(414,3107489926906619913449663293640264829754671990820640),850486,a83 (a624 (a665 (a110 (a527 (a598 (a603 (a465 [])))))))⟩,
  ⟨(425,3028779819635629486606752692274494773256995554962114),849372,a624 (a665 (a403 (a474 (a598 (a603 (a465 []))))))⟩,
  ⟨(436,2953494357684340669661064162934945610217654116199357),848288,a240 (a496 (a665 (a403 (a474 (a598 (a603 (a465 [])))))))⟩,
  ⟨(448,2875835316001116684121084664192641294612679075252512),847137,a85 (a496 (a665 (a403 (a474 (a638 (a567 (a465 [])))))))⟩,
  ⟨(460,2801966425439620520022428220150129691567087659920606),846018,a496 (a592 (a554 (a474 (a638 (a567 (a465 []))))))⟩,
  ⟨(473,2726026714877826930297445244474140036390566795794058),844840,a333 (a425 (a592 (a554 (a470 (a407 (a638 (a567 (a465 []))))))))⟩,
  ⟨(485,2659429219971721781493568047106829483597907539391803),843782,a147 (a241 (a425 (a592 (a554 (a470 (a407 (a638 (a511 (a371 (a602 []))))))))))⟩,
  ⟨(499,2585645664461486657419066892484971385837828017856798),842582,a241 (a425 (a592 (a554 (a470 (a407 (a214 (a638 (a511 (a371 (a602 []))))))))))⟩,
  ⟨(512,2520700612134840059084561378864181026904477917154635),841500,a124 (a425 (a592 (a554 (a470 (a407 (a214 (a638 (a511 (a476 (a131 (a602 [])))))))))))⟩,
  ⟨(526,2454130008730864491687629386112909942963538796572911),840365,a425 (a639 (a638 (a511 (a476 (a131 (a602 []))))))⟩,
  ⟨(540,2390732884040514704433465924235242033310980279517480),839262,a88 (a341 (a639 (a638 (a511 (a476 (a131 (a602 [])))))))⟩,
  ⟨(555,2326484641188882275848648523295454874959632760221285),838113,a341 (a639 (a565 (a322 (a604 (a511 (a476 (a131 (a602 []))))))))⟩,
  ⟨(570,2265510509774304740825854000749488766875870485756053),836996,a89 (a254 (a639 (a565 (a322 (a483 (a449 (a511 (a476 (a131 (a602 []))))))))))⟩,
  ⟨(585,2207766784862467030289888276064687141357292185368777),835910,a254 (a639 (a565 (a575 (a511 (a528 (a602 []))))))⟩,
  ⟨(601,2149109832820086115209710457119048529654805389751489),834783,a254 (a639 (a565 (a575 (a511 (a528 (a602 []))))))⟩,
  ⟨(617,2093464211493600828915211674566500991987353304057069),833687,a90 (a639 (a548 (a524 (a575 (a511 (a528 (a602 [])))))))⟩,
  ⟨(634,2037299681200437295171669642692094193714031274686309),832555,a639 (a548 (a524 (a575 (a625 []))))⟩,
  ⟨(651,1983787924096344007600347341579665914780492505238356),831454,a91 (a258 (a342 (a617 (a553 (a599 (a548 (a524 (a575 (a625 [])))))))))⟩,
  ⟨(668,1933192758762668935836872657688556615232524119241521),830383,a258 (a342 (a617 (a553 (a599 (a548 (a524 (a575 (a223 (a625 [])))))))))⟩,
  ⟨(686,1882258091139160622643348370552148707959604088396964),829280,a92 (a342 (a617 (a553 (a599 (a548 (a112 (a329 (a475 (a575 (a223 (a625 [])))))))))))⟩,
  ⟨(705,1831262804957865228170122103928972550249131020010383),828148,a342 (a617 (a553 (a599 (a548 (a577 (a575 (a223 (a625 []))))))))⟩,
  ⟨(724,1782795375322728992470527737343472650749096154103769),827047,a239 (a617 (a640 (a610 (a577 (a575 (a223 (a625 [])))))))⟩,
  ⟨(744,1734503945580738890681248868059752357923898858513779),825921,a137 (a617 (a640 (a610 (a577 (a575 (a626 (a571 [])))))))⟩,
  ⟨(764,1688612415686856703045988606955326251596081033940864),824826,a617 (a662 (a533 (a626 (a571 []))))⟩,
  ⟨(784,1644912951145376242980726128629773307471382806714517),823761,a94 (a261 (a499 (a662 (a533 (a626 (a571 []))))))⟩,
  ⟨(806,1599558486408529502410610458098121593559961765421163),822622,a261 (a499 (a662 (a406 (a229 (a150 (a230 (a323 (a482 (a626 (a571 []))))))))))⟩,
  ⟨(827,1558252746063245914906123364677282494456838714973409),821565,a95 (a499 (a662 (a406 (a229 (a150 (a230 (a323 (a482 (a626 (a571 []))))))))))⟩,
  ⟨(850,1515432266708449986904328526081357570488068214726723),820439,a499 (a662 (a406 (a229 (a150 (a230 (a323 (a482 (a626 (a528 (a484 (a401 (a231 (a402 [])))))))))))))⟩,
  ⟨(997,1287900053314221388721552811238070590880651057354823),813921,a123 (a431 (a662 (a406 (a229 (a150 (a230 (a184 (a232 (a218 (a114 (a324 (a233 (a134 (a223 (a234 (a170 (a235 (a204 (a115 (a236 (a390 (a332 (a237 (a528 (a484 (a238 (a401 (a231 (a402 [])))))))))))))))))))))))))))))⟩]⟩

namespace R21
def a0 (xs : List Step) : List Step := ⟨1,987206,(16,9565571457259420086646295380300686582321741950731)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,984218,(17,9387481500219193051313189159938274357344249131758)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,981409,(18,9167977953874933110812963247934733716963309729145)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,978760,(19,8960950348430071731236893974948490253819621367790)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,976253,(20,8764410904812772345752694826561297943021290547762)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,973874,(21,8578456025174955347716459621588277472998317291469)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,971611,(22,8401562300908159086957279556768714171549665045272)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,969454,(23,8232914333771653123005800676127674881222619552645)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,967393,(24,8071831430732882666668748974293904697963130390361)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,965421,(25,7917031116361298678361341254046033937598182110399)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,963530,(26,7769124447103742156383075899789478870440174463987)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,961713,(27,7627071650461576683171511607580468750765722715238)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,959966,(28,7490457310543970651240332468249438594086497426086)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,958283,(29,7358269233197560381159048006423277675707862294104)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,956660,(30,7231319237768404314673752788023801492085620083937)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,955093,(31,7108227060277984976360119411352238141724035729525)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,953578,(32,6989682835580502848635359898223731543089360612460)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,952112,(33,6875045467607278383861775035259466564484025982669)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,950692,(34,6763429425449184052918542560418470239190683263509)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,949315,(35,6655673145848960467296256688757635257852524867269)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,947979,(36,6550602751250784844260586209775554939449957006735)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,946681,(37,6449117318010060967900026576014109579843164180516)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,945419,(38,6350420085341690655764251463687851549392094321103)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,944192,(39,6253850531730422445595544615691376434743779523719)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,942998,(40,6160417213510263163177057658654301301054171444594)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,941834,(41,6068863156081270326599859352939333256620865954469)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,940700,(42,5980087606892078311335452432623060793052569442437)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,939594,(43,5893038995186146403577744851330463506609018075781)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,938515,(44,5808565049607950911729972214799283548040040288034)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,937461,(45,5725596841575734562148407176379776759398530391690)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,936431,(46,5644757169572098531413269647184825535766053103912)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,934440,(48,5491485061919865313970571097199902060202683566018)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,933478,(49,5417260387281780246874701841532485336734356589599)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,932535,(50,5346242245423895221815843349082335089515457831502)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,930708,(52,5208499393960212211877813809655591321238446260493)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,929822,(53,5143153964170387499448335414221792959516585709446)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,928102,(55,5016812593607287222136872473385176676658499500016)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,927266,(56,4956148739944495206050937804829362592750813306744)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,925640,(58,4839311673022827926389572005133224626452627228313)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,924850,(59,4783472812375354468528174496715035204660837496970)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,923309,(61,4674711547588207179567536251942333210044555520836)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,922559,(62,4622867234596070678108759984232581037426927959214)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,921096,(64,4522004688040434743318281498220465830915862130850)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,919680,(66,4425573376574454449358932060796379781751646140494)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,918308,(68,4333451911161753624588595062605135334180107125374)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,916328,(71,4202571236474470521448089644797330812881663418255)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,915056,(73,4120004313503419746397468219244605615835623080608)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,913820,(75,4040871468595157685160605513723228245900727619306)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,912618,(77,3964143338432279675390396302222004141937994942755)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,911449,(79,3891058890251640640691360443101910731347579978347)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,910310,(81,3820308543449242656739856632785087847432957827958)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,908657,(84,3719308799136919695458447231376456551677153939656)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,907588,(86,3654899104648112791128920043904837796183772939357)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,906545,(88,3592764668378076586973340866619444237253124454608)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,905027,(91,3503630920569672744871539414500844029107545532748)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,903083,(95,3391576270747675335974204763413106153642768185357)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,901680,(98,3312271127866819156295413054614164105586615399678)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,900322,(101,3236673366750528329641231849210861038145158910531)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,898149,(106,3118094403175653671143345378287653614152371819530)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,896897,(109,3051214385035716502511725312406642075576786568575)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,895680,(112,2987212163236203124853773171351715431648898928516)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,894497,(115,2925625030514336315798190836736597564133428495137)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,892225,(121,2810390449107739555581594864265508653833877650851)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,890775,(125,2738362004694745392794390922772460052545020612570)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,888690,(131,2637502263366101782567134837052402298483825407050)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,887354,(135,2574081465280217867641644686685122406392433409791)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,886060,(139,2513998407734766706182226945479153409700403965450)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,883886,(146,2415869334149329276326906650211945775722035141707)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,882692,(150,2363150823878872317375838026478168993944017268410)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,880402,(158,2264905447078388120780692129674548217553488532833)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,879031,(163,2207479405867180992375040330278313710613262034095)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,876672,(172,2111415660170866996416797919048640550999994166429)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,874440,(181,2023795369087153703538581298097585582893824568194)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,872092,(191,1934742239593857093382247766651833087492281603150)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,869869,(201,1853631827749009862299827943944404223609508060654)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,868591,(207,1808231759199690313762116118263415775834059961327)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,866345,(218,1730397830080064448863311718015265207937430162606)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,865170,(224,1690937347200244562686633966000227116278967124363)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,862915,(236,1617120792951662492830508269145938076443263287356)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,861655,(243,1577111351863504930121826352550327426431083124165)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,859413,(256,1507931756636808556250130690750081546064289741456)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,858254,(263,1473204217788433426747801041762136353800191430499)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,856032,(277,1408365167656882822920159605594841928656289058442)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,854814,(285,1373917478440886821480881149168470794470136838912)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,852624,(300,1313640825235740446766587518903935629705750070021)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,851365,(309,1280078564437368898085637812548551172973713419672)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,849219,(325,1224373121242775498406830730986682355216714364446)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,846933,(343,1167418118692387490041283987882498970359352838359)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,843503,(372,1086193340959684043612524823436672326987473098895)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,841297,(392,1036549208531794639489793594369775295785827482387)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,839003,(414,986847266958227230971173864969539524062779919842)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,836834,(436,941945814750128721094004323534034674657061384195)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,834595,(460,897254428691691922829836260269600908462288532329)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,831206,(499,833134314905466871559989687952994613522345940438)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,829019,(526,793874443350878896987295040858186672431856024367)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,826797,(555,755686132645830569409680139473835497111425693121)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,824624,(585,719849685902797115030745371244535538543086542171)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,822431,(617,685197905107713697343836450827568615909276694993)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,820228,(651,651785721532713299615680462723745584087389750586)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,818083,(686,620720631154432127635627493584216995174445760748)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,814770,(744,575177215114875550089354104217754086013760826795)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,812640,(784,547444848182097811202534833363392266006905683421)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,809362,(850,507061454831313773188908488342684245246683789026)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,806166,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,802932,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,798634,(555,755686132645830569409680139473835497111425693121)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,794416,(617,685197905107713697343836450827568615909276694993)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,790216,(686,620720631154432127635627493584216995174445760748)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,787016,(744,575177215114875550089354104217754086013760826795)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨2,781792,(850,507061454831313773188908488342684245246683789026)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨2,775582,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨3,769205,(784,547444848182097811202534833363392266006905683421)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨3,766102,(850,507061454831313773188908488342684245246683789026)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨3,760016,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨4,752179,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨5,745787,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨5,740850,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨6,734127,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨7,728491,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨9,719394,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨13,706288,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨21,689554,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,893346,(118,2866848380598604562255634759744580266391165526158)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,899439,(103,3188042487155203711645794140451585834850935275595)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,845717,(353,1138076532064734857813588989361996439761213653610)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,917638,(69,4289309471638690629561909045348060548301403729817)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,881531,(154,2313060976962867935278482443374659144237558475456)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,877966,(167,2163752165085057128286721189766287265591456701427)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,904044,(93,3446769093660611161283991102281864631878999561402)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨2,778705,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,889720,(128,2686952457386983316857229883288758825232664370792)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,885114,(142,2471317367661916951603198725753636106240330516866)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,873249,(186,1978385697964299767079081714849010170108373714003)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,833433,(473,874857612534511235251863473791692044642063694766)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,875665,(176,2071751036582437782958090347207119801600566066967)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨17,696878,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨4,757171,(806,533301936749547054139069542125526463599521131966)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,870965,(196,1893354285756024517954526752340087063245750800286)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨3,773300,(705,604997311779657538720761578717830734339354436678)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨11,712212,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,867555,(212,1771968698843474759550822951733149664356378924696)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,784958,(784,547444848182097811202534833363392266006905683421)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,864027,(230,1653258640313308707402675387310810797373294900227)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨2,800780,(526,793874443350878896987295040858186672431856024367)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,860605,(249,1544397402620437488088331701245057961810296260973)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,796534,(585,719849685902797115030745371244535538543086542171)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,857128,(270,1440081513470654651456715872461141632773383145853)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨3,763077,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,816967,(705,604997311779657538720761578717830734339354436678)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,792288,(651,651785721532713299615680462723745584087389750586)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,853631,(293,1341124713141556244561344077541586709243862338082)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,848060,(334,1195210058169928540470660746530112121474660345802)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨4,749162,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,850278,(317,1251657559505177366644867235061879513163769131066)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,811516,(806,533301936749547054139069542125526463599521131966)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨8,723643,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,844653,(362,1112875469797712578220594954317772521362661393189)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,840134,(403,1011142986707250165127972218541112929347411719470)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,842385,(382,1060670027735027196605262828224402989540847274877)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,808282,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,805086,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,835699,(448,918986977156320818856858897041670390246543078831)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,837904,(425,963863105459556550806790994303579792363457449213)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,832390,(485,855045416503652501421000145273927856017345272871)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,737084,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,830138,(512,813822093929071690097849905830645031197057698440)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,827931,(540,774962038972258729835405300613422373910008748835)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,825696,(570,737337639823446622616655303504900678536453275355)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,771221,(744,575177215114875550089354104217754086013760826795)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,823512,(601,702104831376768405432813651341772786758357039388)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,755161,(850,507061454831313773188908488342684245246683789026)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,821314,(634,668042620296551094806643500734065508429173997717)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨15,701253,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,819172,(668,636348619092397903519173054463129090524174801808)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,815881,(724,590099909919492215837346952782469755456878062593)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,789138,(705,604997311779657538720761578717830734339354436678)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨10,715614,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,813690,(764,560937915236954519935902597906923003895336166122)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,783873,(806,533301936749547054139069542125526463599521131966)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,810473,(827,520425965468374452859899797466653453085307076218)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,743834,(920,470193033694115715512176427149645785102440034576)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,807232,(896,482202650073027851315919624809612741362612106991)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨2,780749,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,803994,(971,446489195284978179465580558226818617265386641803)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨7,730445,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨2,777662,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,801860,(512,813822093929071690097849905830645031197057698440)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,799728,(540,774962038972258729835405300613422373910008748835)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,797569,(570,737337639823446622616655303504900678536453275355)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,795460,(601,702104831376768405432813651341772786758357039388)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨3,768141,(806,533301936749547054139069542125526463599521131966)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,793337,(634,668042620296551094806643500734065508429173997717)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,709120,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨19,693013,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨8,725584,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,765080,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,791268,(668,636348619092397903519173054463129090524174801808)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,788089,(724,590099909919492215837346952782469755456878062593)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨3,762055,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨6,739019,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨5,747808,(827,520425965468374452859899797466653453085307076218)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,785973,(764,560937915236954519935902597906923003895336166122)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨2,782865,(827,520425965468374452859899797466653453085307076218)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨3,774357,(686,620720631154432127635627493584216995174445760748)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,758220,(784,547444848182097811202534833363392266006905683421)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨2,779735,(896,482202650073027851315919624809612741362612106991)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨4,754154,(873,494357007453428707816971619561149473559416384148)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨7,732392,(896,482202650073027851315919624809612741362612106991)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨9,721323,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨2,776607,(971,446489195284978179465580558226818617265386641803)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨4,751172,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨14,703676,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨3,772273,(724,590099909919492215837346952782469755456878062593)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨3,770199,(764,560937915236954519935902597906923003895336166122)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨5,742837,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨3,767154,(827,520425965468374452859899797466653453085307076218)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨10,717534,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a217 (xs : List Step) : List Step := ⟨3,764086,(896,482202650073027851315919624809612741362612106991)⟩ :: xs
def a218 (xs : List Step) : List Step := ⟨3,761021,(971,446489195284978179465580558226818617265386641803)⟩ :: xs
def a219 (xs : List Step) : List Step := ⟨6,736096,(945,458251148023996966814499065128917290419659889923)⟩ :: xs
def a220 (xs : List Step) : List Step := ⟨16,698993,(997,435307089413366119089901696578697942949953704443)⟩ :: xs
def a221 (xs : List Step) : List Step := a92 (a133 xs)
def a222 (xs : List Step) : List Step := a87 (a124 xs)
def a223 (xs : List Step) : List Step := a84 (a85 xs)
def a224 (xs : List Step) : List Step := a82 (a83 xs)
def a225 (xs : List Step) : List Step := a99 (a148 xs)
def a226 (xs : List Step) : List Step := a80 (a81 xs)
def a227 (xs : List Step) : List Step := a78 (a79 xs)
def a228 (xs : List Step) : List Step := a76 (a77 xs)
def a229 (xs : List Step) : List Step := a101 (a154 xs)
def a230 (xs : List Step) : List Step := a113 (a136 xs)
def a231 (xs : List Step) : List Step := a74 (a75 xs)
def a232 (xs : List Step) : List Step := a110 (a138 xs)
def a233 (xs : List Step) : List Step := a102 (a159 xs)
def a234 (xs : List Step) : List Step := a103 (a160 xs)
def a235 (xs : List Step) : List Step := a111 (a112 xs)
def a236 (xs : List Step) : List Step := a69 (a70 xs)
def a237 (xs : List Step) : List Step := a108 (a141 xs)
def a238 (xs : List Step) : List Step := a114 (a152 xs)
def a239 (xs : List Step) : List Step := a67 (a68 xs)
def a240 (xs : List Step) : List Step := a127 (a71 xs)
def a241 (xs : List Step) : List Step := a132 (a73 xs)
def a242 (xs : List Step) : List Step := a117 (a118 xs)
def a243 (xs : List Step) : List Step := a135 (a121 xs)
def a244 (xs : List Step) : List Step := a65 (a66 xs)
def a245 (xs : List Step) : List Step := a134 (a72 xs)
def a246 (xs : List Step) : List Step := a86 (a151 xs)
def a247 (xs : List Step) : List Step := a157 (a90 xs)
def a248 (xs : List Step) : List Step := a62 (a63 xs)
def a249 (xs : List Step) : List Step := a115 (a116 xs)
def a250 (xs : List Step) : List Step := a139 (a120 xs)
def a251 (xs : List Step) : List Step := a155 (a119 xs)
def a252 (xs : List Step) : List Step := a163 (a93 xs)
def a253 (xs : List Step) : List Step := a166 (a95 xs)
def a254 (xs : List Step) : List Step := a167 (a96 xs)
def a255 (xs : List Step) : List Step := a156 (a88 xs)
def a256 (xs : List Step) : List Step := a158 (a89 xs)
def a257 (xs : List Step) : List Step := a91 (a161 xs)
def a258 (xs : List Step) : List Step := a169 (a97 xs)
def a259 (xs : List Step) : List Step := a60 (a61 xs)
def a260 (xs : List Step) : List Step := a165 (a94 xs)
def a261 (xs : List Step) : List Step := a171 (a98 xs)
def a262 (xs : List Step) : List Step := a109 (a129 xs)
def a263 (xs : List Step) : List Step := a58 (a59 xs)
def a264 (xs : List Step) : List Step := a130 (a64 xs)
def a265 (xs : List Step) : List Step := a174 (a100 xs)
def a266 (xs : List Step) : List Step := a107 (a175 xs)
def a267 (xs : List Step) : List Step := a56 (a57 xs)
def a268 (xs : List Step) : List Step := a53 (a54 xs)
def a269 (xs : List Step) : List Step := a143 (a105 xs)
def a270 (xs : List Step) : List Step := a145 (a106 xs)
def a271 (xs : List Step) : List Step := a51 (a52 xs)
def a272 (xs : List Step) : List Step := a49 (a50 xs)
def a273 (xs : List Step) : List Step := a128 (a55 xs)
def a274 (xs : List Step) : List Step := a47 (a48 xs)
def a275 (xs : List Step) : List Step := a45 (a46 xs)
def a276 (xs : List Step) : List Step := a183 (a104 xs)
def a277 (xs : List Step) : List Step := a43 (a44 xs)
def a278 (xs : List Step) : List Step := a41 (a42 xs)
def a279 (xs : List Step) : List Step := a38 (a39 xs)
def a280 (xs : List Step) : List Step := a36 (a37 xs)
def a281 (xs : List Step) : List Step := a191 (a149 xs)
def a282 (xs : List Step) : List Step := a34 (a35 xs)
def a283 (xs : List Step) : List Step := a32 (a33 xs)
def a284 (xs : List Step) : List Step := a30 (a31 xs)
def a285 (xs : List Step) : List Step := a28 (a29 xs)
def a286 (xs : List Step) : List Step := a26 (a27 xs)
def a287 (xs : List Step) : List Step := a147 (a198 xs)
def a288 (xs : List Step) : List Step := a24 (a25 xs)
def a289 (xs : List Step) : List Step := a199 (a164 xs)
def a290 (xs : List Step) : List Step := a22 (a23 xs)
def a291 (xs : List Step) : List Step := a20 (a21 xs)
def a292 (xs : List Step) : List Step := a178 (a202 xs)
def a293 (xs : List Step) : List Step := a18 (a19 xs)
def a294 (xs : List Step) : List Step := a16 (a17 xs)
def a295 (xs : List Step) : List Step := a182 (a205 xs)
def a296 (xs : List Step) : List Step := a170 (a206 xs)
def a297 (xs : List Step) : List Step := a14 (a15 xs)
def a298 (xs : List Step) : List Step := a207 (a184 xs)
def a299 (xs : List Step) : List Step := a12 (a13 xs)
def a300 (xs : List Step) : List Step := a185 (a209 xs)
def a301 (xs : List Step) : List Step := a10 (a11 xs)
def a302 (xs : List Step) : List Step := a8 (a9 xs)
def a303 (xs : List Step) : List Step := a211 (a172 xs)
def a304 (xs : List Step) : List Step := a212 (a168 xs)
def a305 (xs : List Step) : List Step := a6 (a7 xs)
def a306 (xs : List Step) : List Step := a180 (a214 xs)
def a307 (xs : List Step) : List Step := a4 (a5 xs)
def a308 (xs : List Step) : List Step := a190 (a215 xs)
def a309 (xs : List Step) : List Step := a216 (a176 xs)
def a310 (xs : List Step) : List Step := a2 (a3 xs)
def a311 (xs : List Step) : List Step := a0 (a1 xs)
def a312 (xs : List Step) : List Step := a195 (a217 xs)
def a313 (xs : List Step) : List Step := a126 (a236 xs)
def a314 (xs : List Step) : List Step := a137 (a231 xs)
def a315 (xs : List Step) : List Step := a245 (a241 xs)
def a316 (xs : List Step) : List Step := a140 (a228 xs)
def a317 (xs : List Step) : List Step := a142 (a227 xs)
def a318 (xs : List Step) : List Step := a144 (a226 xs)
def a319 (xs : List Step) : List Step := a246 (a222 xs)
def a320 (xs : List Step) : List Step := a146 (a224 xs)
def a321 (xs : List Step) : List Step := a122 (a248 xs)
def a322 (xs : List Step) : List Step := a131 (a239 xs)
def a323 (xs : List Step) : List Step := a150 (a223 xs)
def a324 (xs : List Step) : List Step := a256 (a247 xs)
def a325 (xs : List Step) : List Step := a257 (a221 xs)
def a326 (xs : List Step) : List Step := a253 (a254 xs)
def a327 (xs : List Step) : List Step := a147 (a230 xs)
def a328 (xs : List Step) : List Step := a263 (a259 xs)
def a329 (xs : List Step) : List Step := a252 (a260 xs)
def a330 (xs : List Step) : List Step := a258 (a261 xs)
def a331 (xs : List Step) : List Step := a264 (a244 xs)
def a332 (xs : List Step) : List Step := a173 (a225 xs)
def a333 (xs : List Step) : List Step := a267 (a123 xs)
def a334 (xs : List Step) : List Step := a265 (a177 xs)
def a335 (xs : List Step) : List Step := a262 (a232 xs)
def a336 (xs : List Step) : List Step := a271 (a268 xs)
def a337 (xs : List Step) : List Step := a229 (a179 xs)
def a338 (xs : List Step) : List Step := a97 (a98 xs)
def a339 (xs : List Step) : List Step := a269 (a270 xs)
def a340 (xs : List Step) : List Step := a233 (a181 xs)
def a341 (xs : List Step) : List Step := a274 (a272 xs)
def a342 (xs : List Step) : List Step := a95 (a96 xs)
def a343 (xs : List Step) : List Step := a234 (a276 xs)
def a344 (xs : List Step) : List Step := a249 (a242 xs)
def a345 (xs : List Step) : List Step := a125 (a275 xs)
def a346 (xs : List Step) : List Step := a93 (a94 xs)
def a347 (xs : List Step) : List Step := a278 (a277 xs)
def a348 (xs : List Step) : List Step := a170 (a238 xs)
def a349 (xs : List Step) : List Step := a186 (a143 xs)
def a350 (xs : List Step) : List Step := a187 (a105 xs)
def a351 (xs : List Step) : List Step := a115 (a180 xs)
def a352 (xs : List Step) : List Step := a279 (a40 xs)
def a353 (xs : List Step) : List Step := a107 (a237 xs)
def a354 (xs : List Step) : List Step := a250 (a243 xs)
def a355 (xs : List Step) : List Step := a188 (a145 xs)
def a356 (xs : List Step) : List Step := a189 (a106 xs)
def a357 (xs : List Step) : List Step := a102 (a103 xs)
def a358 (xs : List Step) : List Step := a251 (a176 xs)
def a359 (xs : List Step) : List Step := a282 (a280 xs)
def a360 (xs : List Step) : List Step := a139 (a192 xs)
def a361 (xs : List Step) : List Step := a89 (a90 xs)
def a362 (xs : List Step) : List Step := a135 (a193 xs)
def a363 (xs : List Step) : List Step := a118 (a194 xs)
def a364 (xs : List Step) : List Step := a284 (a283 xs)
def a365 (xs : List Step) : List Step := a100 (a101 xs)
def a366 (xs : List Step) : List Step := a111 (a190 xs)
def a367 (xs : List Step) : List Step := a281 (a196 xs)
def a368 (xs : List Step) : List Step := a266 (a197 xs)
def a369 (xs : List Step) : List Step := a286 (a285 xs)
def a370 (xs : List Step) : List Step := a112 (a195 xs)
def a371 (xs : List Step) : List Step := a116 (a289 xs)
def a372 (xs : List Step) : List Step := a129 (a185 xs)
def a373 (xs : List Step) : List Step := a290 (a288 xs)
def a374 (xs : List Step) : List Step := a109 (a182 xs)
def a375 (xs : List Step) : List Step := a117 (a184 xs)
def a376 (xs : List Step) : List Step := a108 (a201 xs)
def a377 (xs : List Step) : List Step := a168 (a235 xs)
def a378 (xs : List Step) : List Step := a141 (a292 xs)
def a379 (xs : List Step) : List Step := a110 (a203 xs)
def a380 (xs : List Step) : List Step := a293 (a291 xs)
def a381 (xs : List Step) : List Step := a120 (a172 xs)
def a382 (xs : List Step) : List Step := a113 (a204 xs)
def a383 (xs : List Step) : List Step := a136 (a296 xs)
def a384 (xs : List Step) : List Step := a297 (a294 xs)
def a385 (xs : List Step) : List Step := a155 (a208 xs)
def a386 (xs : List Step) : List Step := a301 (a299 xs)
def a387 (xs : List Step) : List Step := a114 (a210 xs)
def a388 (xs : List Step) : List Step := a152 (a200 xs)
def a389 (xs : List Step) : List Step := a138 (a304 xs)
def a390 (xs : List Step) : List Step := a305 (a302 xs)
def a391 (xs : List Step) : List Step := a91 (a92 xs)
def a392 (xs : List Step) : List Step := a72 (a73 xs)
def a393 (xs : List Step) : List Step := a119 (a309 xs)
def a394 (xs : List Step) : List Step := a310 (a307 xs)
def a395 (xs : List Step) : List Step := a312 (a287 xs)
def a396 (xs : List Step) : List Step := a313 (a240 xs)
def a397 (xs : List Step) : List Step := a315 (a314 xs)
def a398 (xs : List Step) : List Step := a316 (a317 xs)
def a399 (xs : List Step) : List Step := a318 (a320 xs)
def a400 (xs : List Step) : List Step := a153 (a319 xs)
def a401 (xs : List Step) : List Step := a255 (a324 xs)
def a402 (xs : List Step) : List Step := a162 (a325 xs)
def a403 (xs : List Step) : List Step := a328 (a321 xs)
def a404 (xs : List Step) : List Step := a331 (a322 xs)
def a405 (xs : List Step) : List Step := a329 (a326 xs)
def a406 (xs : List Step) : List Step := a330 (a332 xs)
def a407 (xs : List Step) : List Step := a334 (a337 xs)
def a408 (xs : List Step) : List Step := a273 (a333 xs)
def a409 (xs : List Step) : List Step := a341 (a336 xs)
def a410 (xs : List Step) : List Step := a342 (a338 xs)
def a411 (xs : List Step) : List Step := a340 (a343 xs)
def a412 (xs : List Step) : List Step := a104 (a339 xs)
def a413 (xs : List Step) : List Step := a349 (a350 xs)
def a414 (xs : List Step) : List Step := a352 (a347 xs)
def a415 (xs : List Step) : List Step := a353 (a335 xs)
def a416 (xs : List Step) : List Step := a355 (a356 xs)
def a417 (xs : List Step) : List Step := a362 (a121 xs)
def a418 (xs : List Step) : List Step := a88 (a361 xs)
def a419 (xs : List Step) : List Step := a364 (a359 xs)
def a420 (xs : List Step) : List Step := a344 (a119 xs)
def a421 (xs : List Step) : List Step := a365 (a357 xs)
def a422 (xs : List Step) : List Step := a327 (a348 xs)
def a423 (xs : List Step) : List Step := a91 (a221 xs)
def a424 (xs : List Step) : List Step := a367 (a368 xs)
def a425 (xs : List Step) : List Step := a223 (a86 xs)
def a426 (xs : List Step) : List Step := a168 (a366 xs)
def a427 (xs : List Step) : List Step := a373 (a369 xs)
def a428 (xs : List Step) : List Step := a237 (a178 xs)
def a429 (xs : List Step) : List Step := a233 (a234 xs)
def a430 (xs : List Step) : List Step := a370 (a287 xs)
def a431 (xs : List Step) : List Step := a376 (a378 xs)
def a432 (xs : List Step) : List Step := a100 (a229 xs)
def a433 (xs : List Step) : List Step := a164 (a242 xs)
def a434 (xs : List Step) : List Step := a250 (a172 xs)
def a435 (xs : List Step) : List Step := a374 (a372 xs)
def a436 (xs : List Step) : List Step := a360 (a381 xs)
def a437 (xs : List Step) : List Step := a351 (a116 xs)
def a438 (xs : List Step) : List Step := a109 (a295 xs)
def a439 (xs : List Step) : List Step := a226 (a224 xs)
def a440 (xs : List Step) : List Step := a251 (a354 xs)
def a441 (xs : List Step) : List Step := a382 (a383 xs)
def a442 (xs : List Step) : List Step := a384 (a380 xs)
def a443 (xs : List Step) : List Step := a105 (a106 xs)
def a444 (xs : List Step) : List Step := a149 (a266 xs)
def a445 (xs : List Step) : List Step := a117 (a298 xs)
def a446 (xs : List Step) : List Step := a363 (a358 xs)
def a447 (xs : List Step) : List Step := a107 (a108 xs)
def a448 (xs : List Step) : List Step := a129 (a300 xs)
def a449 (xs : List Step) : List Step := a228 (a227 xs)
def a450 (xs : List Step) : List Step := a387 (a388 xs)
def a451 (xs : List Step) : List Step := a110 (a235 xs)
def a452 (xs : List Step) : List Step := a230 (a114 xs)
def a453 (xs : List Step) : List Step := a379 (a138 xs)
def a454 (xs : List Step) : List Step := a120 (a303 xs)
def a455 (xs : List Step) : List Step := a375 (a118 xs)
def a456 (xs : List Step) : List Step := a390 (a386 xs)
def a457 (xs : List Step) : List Step := a389 (a213 xs)
def a458 (xs : List Step) : List Step := a115 (a306 xs)
def a459 (xs : List Step) : List Step := a391 (a346 xs)
def a460 (xs : List Step) : List Step := a232 (a377 xs)
def a461 (xs : List Step) : List Step := a392 (a231 xs)
def a462 (xs : List Step) : List Step := a111 (a308 xs)
def a463 (xs : List Step) : List Step := a64 (a244 xs)
def a464 (xs : List Step) : List Step := a238 (a249 xs)
def a465 (xs : List Step) : List Step := a385 (a393 xs)
def a466 (xs : List Step) : List Step := a311 (a394 xs)
def a467 (xs : List Step) : List Step := a112 (a395 xs)
def a468 (xs : List Step) : List Step := a404 (a396 xs)
def a469 (xs : List Step) : List Step := a323 (a400 xs)
def a470 (xs : List Step) : List Step := a398 (a399 xs)
def a471 (xs : List Step) : List Step := a401 (a402 xs)
def a472 (xs : List Step) : List Step := a408 (a403 xs)
def a473 (xs : List Step) : List Step := a405 (a406 xs)
def a474 (xs : List Step) : List Step := a407 (a411 xs)
def a475 (xs : List Step) : List Step := a345 (a409 xs)
def a476 (xs : List Step) : List Step := a413 (a416 xs)
def a477 (xs : List Step) : List Step := a346 (a410 xs)
def a478 (xs : List Step) : List Step := a419 (a414 xs)
def a479 (xs : List Step) : List Step := a415 (a235 xs)
def a480 (xs : List Step) : List Step := a412 (a149 xs)
def a481 (xs : List Step) : List Step := a222 (a418 xs)
def a482 (xs : List Step) : List Step := a99 (a421 xs)
def a483 (xs : List Step) : List Step := a424 (a431 xs)
def a484 (xs : List Step) : List Step := a434 (a243 xs)
def a485 (xs : List Step) : List Step := a225 (a432 xs)
def a486 (xs : List Step) : List Step := a436 (a417 xs)
def a487 (xs : List Step) : List Step := a422 (a437 xs)
def a488 (xs : List Step) : List Step := a439 (a425 xs)
def a489 (xs : List Step) : List Step := a442 (a427 xs)
def a490 (xs : List Step) : List Step := a104 (a443 xs)
def a491 (xs : List Step) : List Step := a420 (a354 xs)
def a492 (xs : List Step) : List Step := a351 (a371 xs)
def a493 (xs : List Step) : List Step := a428 (a435 xs)
def a494 (xs : List Step) : List Step := a426 (a430 xs)
def a495 (xs : List Step) : List Step := a445 (a363 xs)
def a496 (xs : List Step) : List Step := a438 (a448 xs)
def a497 (xs : List Step) : List Step := a375 (a446 xs)
def a498 (xs : List Step) : List Step := a327 (a238 xs)
def a499 (xs : List Step) : List Step := a441 (a450 xs)
def a500 (xs : List Step) : List Step := a360 (a454 xs)
def a501 (xs : List Step) : List Step := a249 (a433 xs)
def a502 (xs : List Step) : List Step := a164 (a455 xs)
def a503 (xs : List Step) : List Step := a451 (a113 xs)
def a504 (xs : List Step) : List Step := a344 (a440 xs)
def a505 (xs : List Step) : List Step := a120 (a121 xs)
def a506 (xs : List Step) : List Step := a385 (a119 xs)
def a507 (xs : List Step) : List Step := a379 (a457 xs)
def a508 (xs : List Step) : List Step := a335 (a377 xs)
def a509 (xs : List Step) : List Step := a461 (a449 xs)
def a510 (xs : List Step) : List Step := a447 (a262 xs)
def a511 (xs : List Step) : List Step := a348 (a200 xs)
def a512 (xs : List Step) : List Step := a463 (a239 xs)
def a513 (xs : List Step) : List Step := a229 (a429 xs)
def a514 (xs : List Step) : List Step := a281 (a266 xs)
def a515 (xs : List Step) : List Step := a466 (a456 xs)
def a516 (xs : List Step) : List Step := a339 (a444 xs)
def a517 (xs : List Step) : List Step := a372 (a453 xs)
def a518 (xs : List Step) : List Step := a462 (a467 xs)
def a519 (xs : List Step) : List Step := a468 (a397 xs)
def a520 (xs : List Step) : List Step := a470 (a469 xs)
def a521 (xs : List Step) : List Step := a475 (a472 xs)
def a522 (xs : List Step) : List Step := a471 (a473 xs)
def a523 (xs : List Step) : List Step := a474 (a476 xs)
def a524 (xs : List Step) : List Step := a423 (a477 xs)
def a525 (xs : List Step) : List Step := a480 (a479 xs)
def a526 (xs : List Step) : List Step := a489 (a478 xs)
def a527 (xs : List Step) : List Step := a482 (a490 xs)
def a528 (xs : List Step) : List Step := a488 (a481 xs)
def a529 (xs : List Step) : List Step := a358 (a484 xs)
def a530 (xs : List Step) : List Step := a485 (a429 xs)
def a531 (xs : List Step) : List Step := a483 (a496 xs)
def a532 (xs : List Step) : List Step := a497 (a486 xs)
def a533 (xs : List Step) : List Step := a493 (a232 xs)
def a534 (xs : List Step) : List Step := a500 (a417 xs)
def a535 (xs : List Step) : List Step := a422 (a501 xs)
def a536 (xs : List Step) : List Step := a487 (a502 xs)
def a537 (xs : List Step) : List Step := a503 (a114 xs)
def a538 (xs : List Step) : List Step := a498 (a504 xs)
def a539 (xs : List Step) : List Step := a420 (a505 xs)
def a540 (xs : List Step) : List Step := a452 (a491 xs)
def a541 (xs : List Step) : List Step := a412 (a444 xs)
def a542 (xs : List Step) : List Step := a495 (a506 xs)
def a543 (xs : List Step) : List Step := a499 (a458 xs)
def a544 (xs : List Step) : List Step := a459 (a410 xs)
def a545 (xs : List Step) : List Step := a453 (a494 xs)
def a546 (xs : List Step) : List Step := a415 (a377 xs)
def a547 (xs : List Step) : List Step := a225 (a421 xs)
def a548 (xs : List Step) : List Step := a327 (a464 xs)
def a549 (xs : List Step) : List Step := a433 (a440 xs)
def a550 (xs : List Step) : List Step := a511 (a492 xs)
def a551 (xs : List Step) : List Step := a426 (a112 xs)
def a552 (xs : List Step) : List Step := a447 (a109 xs)
def a553 (xs : List Step) : List Step := a441 (a238 xs)
def a554 (xs : List Step) : List Step := a333 (a403 xs)
def a555 (xs : List Step) : List Step := a380 (a427 xs)
def a556 (xs : List Step) : List Step := a428 (a508 xs)
def a557 (xs : List Step) : List Step := a438 (a517 xs)
def a558 (xs : List Step) : List Step := a507 (a518 xs)
def a559 (xs : List Step) : List Step := a521 (a519 xs)
def a560 (xs : List Step) : List Step := a520 (a522 xs)
def a561 (xs : List Step) : List Step := a523 (a531 xs)
def a562 (xs : List Step) : List Step := a528 (a524 xs)
def a563 (xs : List Step) : List Step := a525 (a538 xs)
def a564 (xs : List Step) : List Step := a537 (a539 xs)
def a565 (xs : List Step) : List Step := a542 (a176 xs)
def a566 (xs : List Step) : List Step := a536 (a529 xs)
def a567 (xs : List Step) : List Step := a543 (a371 xs)
def a568 (xs : List Step) : List Step := a544 (a527 xs)
def a569 (xs : List Step) : List Step := a479 (a540 xs)
def a570 (xs : List Step) : List Step := a425 (a481 xs)
def a571 (xs : List Step) : List Step := a480 (a546 xs)
def a572 (xs : List Step) : List Step := a548 (a549 xs)
def a573 (xs : List Step) : List Step := a471 (a405 xs)
def a574 (xs : List Step) : List Step := a550 (a532 xs)
def a575 (xs : List Step) : List Step := a495 (a465 xs)
def a576 (xs : List Step) : List Step := a456 (a526 xs)
def a577 (xs : List Step) : List Step := a485 (a357 xs)
def a578 (xs : List Step) : List Step := a533 (a551 xs)
def a579 (xs : List Step) : List Step := a327 (a114 xs)
def a580 (xs : List Step) : List Step := a513 (a541 xs)
def a581 (xs : List Step) : List Step := a396 (a397 xs)
def a582 (xs : List Step) : List Step := a553 (a200 xs)
def a583 (xs : List Step) : List Step := a499 (a492 xs)
def a584 (xs : List Step) : List Step := a555 (a478 xs)
def a585 (xs : List Step) : List Step := a535 (a251 xs)
def a586 (xs : List Step) : List Step := a487 (a433 xs)
def a587 (xs : List Step) : List Step := a493 (a460 xs)
def a588 (xs : List Step) : List Step := a399 (a469 xs)
def a589 (xs : List Step) : List Step := a494 (a230 xs)
def a590 (xs : List Step) : List Step := a483 (a557 xs)
def a591 (xs : List Step) : List Step := a402 (a473 xs)
def a592 (xs : List Step) : List Step := a522 (a523 xs)
def a593 (xs : List Step) : List Step := a559 (a520 xs)
def a594 (xs : List Step) : List Step := a562 (a527 xs)
def a595 (xs : List Step) : List Step := a519 (a560 xs)
def a596 (xs : List Step) : List Step := a570 (a524 xs)
def a597 (xs : List Step) : List Step := a528 (a568 xs)
def a598 (xs : List Step) : List Step := a406 (a561 xs)
def a599 (xs : List Step) : List Step := a576 (a521 xs)
def a600 (xs : List Step) : List Step := a547 (a525 xs)
def a601 (xs : List Step) : List Step := a530 (a571 xs)
def a602 (xs : List Step) : List Step := a565 (a534 xs)
def a603 (xs : List Step) : List Step := a552 (a564 xs)
def a604 (xs : List Step) : List Step := a579 (a491 xs)
def a605 (xs : List Step) : List Step := a577 (a563 xs)
def a606 (xs : List Step) : List Step := a164 (a532 xs)
def a607 (xs : List Step) : List Step := a582 (a492 xs)
def a608 (xs : List Step) : List Step := a515 (a526 xs)
def a609 (xs : List Step) : List Step := a585 (a484 xs)
def a610 (xs : List Step) : List Step := a535 (a529 xs)
def a611 (xs : List Step) : List Step := a587 (a566 xs)
def a612 (xs : List Step) : List Step := a514 (a578 xs)
def a613 (xs : List Step) : List Step := a424 (a533 xs)
def a614 (xs : List Step) : List Step := a590 (a494 xs)
def a615 (xs : List Step) : List Step := a430 (a567 xs)
def a616 (xs : List Step) : List Step := a519 (a520 xs)
def a617 (xs : List Step) : List Step := a526 (a559 xs)
def a618 (xs : List Step) : List Step := a449 (a594 xs)
def a619 (xs : List Step) : List Step := a414 (a593 xs)
def a620 (xs : List Step) : List Step := a560 (a474 xs)
def a621 (xs : List Step) : List Step := a509 (a597 xs)
def a622 (xs : List Step) : List Step := a418 (a524 xs)
def a623 (xs : List Step) : List Step := a575 (a534 xs)
def a624 (xs : List Step) : List Step := a596 (a482 xs)
def a625 (xs : List Step) : List Step := a530 (a563 xs)
def a626 (xs : List Step) : List Step := a510 (a564 xs)
def a627 (xs : List Step) : List Step := a599 (a468 xs)
def a628 (xs : List Step) : List Step := a525 (a572 xs)
def a629 (xs : List Step) : List Step := a586 (a529 xs)
def a630 (xs : List Step) : List Step := a523 (a612 xs)
def a631 (xs : List Step) : List Step := a487 (a606 xs)
def a632 (xs : List Step) : List Step := a588 (a592 xs)
def a633 (xs : List Step) : List Step := a561 (a545 xs)
def a634 (xs : List Step) : List Step := a472 (a616 xs)
def a635 (xs : List Step) : List Step := a559 (a470 xs)
def a636 (xs : List Step) : List Step := a593 (a471 xs)
def a637 (xs : List Step) : List Step := a530 (a628 xs)
def a638 (xs : List Step) : List Step := a560 (a630 xs)
def a639 (xs : List Step) : List Step := a469 (a592 xs)
def a640 (xs : List Step) : List Step := a478 (a635 xs)
def a641 (xs : List Step) : List Step := a634 (a573 xs)
end R21
open R21 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row21 : Row := ⟨21, 16, 341138, 356631, [⟨(16,81725282280876619214250166822755148924545014685568229),1000000,a608 (a275 (a409 (a55 (a267 (a328 (a248 (a512 (a236 (a71 (a509 (a488 (a87 (a418 (a568 (a603 [])))))))))))))))⟩,
  ⟨(17,79625441753902693473438834571982578881723110942465098),997798,a608 (a275 (a409 (a55 (a267 (a403 (a512 (a236 (a71 (a509 (a488 (a87 (a418 (a568 (a603 []))))))))))))))⟩,
  ⟨(18,77043744186547707193523574893120627307798424530050735),995086,a608 (a275 (a409 (a55 (a554 (a512 (a236 (a71 (a621 (a603 [])))))))))⟩,
  ⟨(19,74601725912391024340594413805138580503655413365733326),992527,a608 (a475 (a55 (a554 (a512 (a236 (a71 (a621 (a603 []))))))))⟩,
  ⟨(20,72290535362462380902071874519450337092005107985604808),990105,a608 (a475 (a55 (a554 (a512 (a313 (a71 (a621 (a603 []))))))))⟩,
  ⟨(21,70097940879357527415204702669388668690491562445304111),987807,a608 (a475 (a55 (a554 (a512 (a396 (a621 (a603 [])))))))⟩,
  ⟨(22,68041524521967376700024605713547635348530912343350008),985622,a1 (a394 (a599 (a512 (a396 (a621 (a603 []))))))⟩,
  ⟨(23,66105516436223710018393021383817820714965223322582687),983538,a394 (a599 (a512 (a396 (a621 (a626 [])))))⟩,
  ⟨(24,64286911672730755460130364538993645315851995112088817),981546,a3 (a307 (a627 (a621 (a626 []))))⟩,
  ⟨(25,62578954536319983788156612547368463073473975279388043),979640,a3 (a307 (a627 (a621 (a626 []))))⟩,
  ⟨(26,60964751494216304327822121220654889884564202601227339),977812,a307 (a627 (a72 (a241 (a231 (a449 (a597 (a626 [])))))))⟩,
  ⟨(27,59435117598328527126026385658220684393840365674036102),976057,a5 (a627 (a72 (a241 (a231 (a618 (a626 []))))))⟩,
  ⟨(28,57991045511393252274594620189379754424474718752433429),974368,a5 (a627 (a315 (a231 (a618 (a626 [])))))⟩,
  ⟨(29,56619985466904668593734437376702805381290564880063908),972741,a627 (a315 (a231 (a618 (a510 (a537 (a420 (a120 (a243 []))))))))⟩,
  ⟨(30,55313695014376476342163679154683715168838080025798760),971172,a7 (a302 (a386 (a526 (a521 (a468 (a315 (a231 (a618 (a510 (a451 (a452 (a420 (a120 (a243 []))))))))))))))⟩,
  ⟨(31,54066831657392060961367168673482807450163600061726850),969656,a302 (a386 (a617 (a618 (a510 (a451 (a452 (a420 (a120 (a243 [])))))))))⟩,
  ⟨(32,52885115535932766938966863823646179802381797772578000),968192,a302 (a386 (a617 (a618 (a510 (a451 (a452 (a420 (a120 (a243 [])))))))))⟩,
  ⟨(33,51754509679602117385551218070353195506222398636382484),966774,a9 (a386 (a617 (a618 (a447 (a335 (a235 (a452 (a420 (a120 (a243 []))))))))))⟩,
  ⟨(34,50672189567578622798297376126379161429727408902059754),965401,a386 (a617 (a618 (a447 (a335 (a235 (a540 []))))))⟩,
  ⟨(35,49637342191224404343067150416527202844184777663456685),964069,a386 (a617 (a618 (a447 (a335 (a235 (a540 []))))))⟩,
  ⟨(36,48647832743514548554634380957247047851057789658739563),962776,a11 (a299 (a617 (a316 (a227 (a594 (a447 (a335 (a235 (a540 [])))))))))⟩,
  ⟨(37,47697433721208693777525144349226605366823104791250140),961521,a299 (a617 (a316 (a227 (a594 (a569 [])))))⟩,
  ⟨(38,46783597929322329358073823788100173858344552105267648),960301,a299 (a617 (a316 (a227 (a594 (a569 [])))))⟩,
  ⟨(39,45909893001279406340539400659983509125158678083261069),959114,a13 (a617 (a398 (a594 (a569 []))))⟩,
  ⟨(40,45063421559612006855383012256208048122090768546026077),957958,a617 (a398 (a594 (a569 [])))⟩,
  ⟨(41,44251182133026521789351945585736234789431566537006007),956832,a15 (a294 (a584 (a559 (a398 (a562 (a482 (a104 (a269 (a106 (a569 []))))))))))⟩,
  ⟨(42,43475238517342307875288251592412866788937770502026399),955735,a15 (a294 (a584 (a559 (a398 (a318 (a224 (a624 (a104 (a269 (a106 (a569 [])))))))))))⟩,
  ⟨(43,42719749289529292429673662016206802250309923933261689),954665,a294 (a584 (a559 (a398 (a318 (a224 (a624 (a104 (a269 (a106 (a569 []))))))))))⟩,
  ⟨(44,41992501195447645938229188878122111348884113615711451),953620,a17 (a584 (a559 (a398 (a318 (a224 (a624 (a412 (a569 []))))))))⟩,
  ⟨(45,41291246557751703543075287824525645759306742965479213),952600,a17 (a584 (a559 (a398 (a318 (a224 (a624 (a412 (a569 []))))))))⟩,
  ⟨(46,40615749744026360016667575836590248291513927698561451),951604,a584 (a635 (a624 (a412 (a569 []))))⟩,
  ⟨(48,39326907615819466088616369787543459862681415875933704),949677,a19 (a291 (a427 (a640 (a624 (a412 (a479 (a604 [])))))))⟩,
  ⟨(49,38712603291102404149525341929597816719290765567705171),948745,a291 (a427 (a640 (a624 (a412 (a479 (a604 []))))))⟩,
  ⟨(50,38120012804843886013198635311184880063089187915352412),947833,a21 (a427 (a640 (a596 (a547 (a412 (a479 (a604 [])))))))⟩,
  ⟨(52,36988573362040561747591068803928117393208305329454978),946064,a427 (a640 (a596 (a600 (a604 []))))⟩,
  ⟨(53,36445778404240734628187613153050890434017655441382282),945206,a23 (a288 (a369 (a640 (a596 (a600 (a604 []))))))⟩,
  ⟨(55,35413859838021043684615029032192571695213457127764495),943541,a288 (a369 (a640 (a323 (a86 (a481 (a524 (a600 (a604 []))))))))⟩,
  ⟨(56,34920545041763580219285165427989449865228510531249491),942731,a25 (a369 (a640 (a323 (a319 (a622 (a600 (a604 [])))))))⟩,
  ⟨(58,33974332632742733536825354698170383750371630135758160),941157,a369 (a640 (a323 (a319 (a622 (a600 (a498 (a491 [])))))))⟩,
  ⟨(59,33519549786618799505992616104607706387161227600118740),940392,a27 (a285 (a640 (a323 (a319 (a622 (a600 (a498 (a491 []))))))))⟩,
  ⟨(61,32649149059997732391487688380821356173679427058008250),938900,a285 (a478 (a593 (a622 (a600 (a498 (a491 []))))))⟩,
  ⟨(62,32229716054111073701403650387084702614614316960045867),938173,a29 (a478 (a593 (a622 (a600 (a498 (a491 []))))))⟩,
  ⟨(64,31427059457232992577568997262509167497370786823704397),936756,a478 (a593 (a622 (a577 (a525 (a498 (a491 []))))))⟩,
  ⟨(66,30671599009657365109469078549432899020800423865477870),935384,a31 (a283 (a359 (a619 (a622 (a605 [])))))⟩,
  ⟨(68,29945190899921250113504213978432074064488536879145767),934056,a283 (a359 (a619 (a622 (a605 []))))⟩,
  ⟨(69,29596429692882516779378989932198656251313819557748490),933406,a33 (a359 (a619 (a255 (a361 (a524 (a605 []))))))⟩,
  ⟨(71,28926319498362113319997945767098743984534835397519126),932137,a359 (a619 (a255 (a89 (a247 (a524 (a605 []))))))⟩,
  ⟨(73,28286051353211630320279447707798653334217923021176475),930905,a35 (a280 (a619 (a401 (a524 (a605 [])))))⟩,
  ⟨(75,27671874632958563086790542082703514049013754648837657),929708,a280 (a619 (a401 (a524 (a605 []))))⟩,
  ⟨(77,27087415965803314125411596439554140966183039457085793),928543,a280 (a619 (a401 (a524 (a605 []))))⟩,
  ⟨(79,26526640267352831555805385587969157319419900064992208),927410,a619 (a401 (a524 (a625 [])))⟩,
  ⟨(81,25992864189818413635524615795802962643122175281709284),926307,a619 (a401 (a524 (a625 [])))⟩,
  ⟨(84,25226427729858580247311401742383422630042535470737522),924704,a40 (a347 (a593 (a401 (a325 (a477 (a625 []))))))⟩,
  ⟨(86,24742682711671268490883793841083121478964846813064522),923668,a347 (a636 (a477 (a625 [])))⟩,
  ⟨(88,24274789365013201772654839442388312220126339312809859),922658,a42 (a277 (a636 (a477 (a625 []))))⟩,
  ⟨(91,23610581854795807197539696745092869135143405183401629),921186,a277 (a636 (a252 (a94 (a410 (a625 [])))))⟩,
  ⟨(93,23188824712008261688515790519698974141942473306212551),920233,a277 (a636 (a252 (a94 (a410 (a625 [])))))⟩,
  ⟨(95,22782055001173441984103787527049448225629155827911639),919301,a44 (a636 (a252 (a94 (a410 (a637 [])))))⟩,
  ⟨(98,22194332038666094424560463272875249626543748061959147),917941,a636 (a252 (a94 (a410 (a637 []))))⟩,
  ⟨(101,21640368360450102173781486676308885352264094177529978),916624,a275 (a409 (a634 (a471 (a329 (a410 (a637 []))))))⟩,
  ⟨(103,21287361330592069710316749559931184590958643374500298),915768,a46 (a409 (a634 (a471 (a329 (a253 (a96 (a338 (a637 []))))))))⟩,
  ⟨(106,20776225649676019847668469552676770516450356663591417),914517,a409 (a634 (a471 (a329 (a253 (a96 (a338 (a637 [])))))))⟩,
  ⟨(109,20291567367352490314194124011773163307163531516523565),913303,a48 (a272 (a336 (a641 (a338 (a637 [])))))⟩,
  ⟨(112,19829348698490607513597810190127637021774296848900666),912123,a272 (a336 (a641 (a338 (a601 (a572 [])))))⟩,
  ⟨(115,19386019074082739304526962901500187555046526422569163),910975,a50 (a336 (a641 (a338 (a601 (a572 [])))))⟩,
  ⟨(118,18966122582659280924007384913245365272169504842953878),909859,a336 (a641 (a258 (a98 (a601 (a572 [])))))⟩,
  ⟨(121,18562955083284887525141922627921809345214226569243476),908772,a52 (a268 (a641 (a258 (a98 (a601 (a535 (a440 [])))))))⟩,
  ⟨(125,18050105484125369077499987012940875653109991178590073),907365,a268 (a641 (a258 (a98 (a601 (a535 (a440 []))))))⟩,
  ⟨(128,17685853670308184989679004239816510695634890783996757),906341,a54 (a641 (a330 (a601 (a535 (a440 [])))))⟩,
  ⟨(131,17337558976755997568761311765397926190402377292580140),905342,a54 (a641 (a330 (a601 (a609 []))))⟩,
  ⟨(135,16889071939759401997008833103929714786809336836749525),904046,a55 (a554 (a616 (a573 (a330 (a601 (a609 []))))))⟩,
  ⟨(139,16467075539982237358431765490067675863042163167968464),902790,a554 (a595 (a432 (a429 (a571 (a609 [])))))⟩,
  ⟨(142,16164796561528267889828173346485258257126356421915927),901872,a57 (a123 (a403 (a595 (a265 (a580 (a237 (a508 (a609 []))))))))⟩,
  ⟨(146,15777377793001373163747705647183769490034703984207884),900680,a57 (a123 (a403 (a595 (a265 (a513 (a571 (a609 [])))))))⟩,
  ⟨(150,15407505601523782648400487931870225258363018239893931),899522,a403 (a595 (a265 (a580 (a237 (a508 (a609 []))))))⟩,
  ⟨(154,15057591655718609402152084839997967934335316288068279),898395,a403 (a595 (a265 (a580 (a237 (a508 (a610 []))))))⟩,
  ⟨(158,14721543113159736148465069309086955317947289138201626),897299,a59 (a259 (a321 (a595 (a265 (a580 (a237 (a508 (a610 []))))))))⟩,
  ⟨(163,14322838916852289059834281520910919795347724435546727),895968,a259 (a321 (a595 (a334 (a580 (a237 (a508 (a610 [])))))))⟩,
  ⟨(167,14020280714640157918700507695252334753818998835615561),894935,a61 (a321 (a595 (a334 (a580 (a556 (a610 []))))))⟩,
  ⟨(172,13657352070723380401933242338938975667054562642070978),893678,a321 (a595 (a334 (a580 (a556 (a610 [])))))⟩,
  ⟨(176,13382304713919775056850045257296263272937465273844972),892701,a248 (a595 (a407 (a429 (a541 (a556 (a610 []))))))⟩,
  ⟨(181,13054384283473765740487867018032543014036069804029405),891511,a63 (a595 (a407 (a429 (a541 (a556 (a629 []))))))⟩,
  ⟨(186,12739727676479672629936672086061370042166634354192992),890354,a595 (a407 (a429 (a541 (a556 (a629 [])))))⟩,
  ⟨(191,12441405537324632528734074627586841923668465685840364),889230,a463 (a322 (a581 (a560 (a407 (a340 (a234 (a541 (a556 (a629 [])))))))))⟩,
  ⟨(196,12157903156779865837300913253237558776253570032542642),888137,a244 (a322 (a581 (a560 (a407 (a340 (a234 (a541 (a428 (a374 (a129 (a460 (a629 []))))))))))))⟩,
  ⟨(201,11885466629218961828783628285641355349924678100820512),887072,a66 (a322 (a581 (a560 (a407 (a340 (a234 (a541 (a428 (a374 (a129 (a460 (a629 []))))))))))))⟩,
  ⟨(207,11575684164283318709574495846787910372866626979995223),885831,a322 (a581 (a620 (a516 (a428 (a374 (a129 (a460 (a629 []))))))))⟩,
  ⟨(212,11329645002325762410048590913618055679409846236703603),884824,a239 (a581 (a620 (a516 (a428 (a374 (a129 (a460 (a566 []))))))))⟩,
  ⟨(218,11047037511116470226991260381967979793044887818952949),883649,a68 (a581 (a620 (a516 (a428 (a374 (a129 (a460 (a566 []))))))))⟩,
  ⟨(224,10779296223435247409467568349642947610305043504355048),882507,a581 (a620 (a516 (a611 [])))⟩,
  ⟨(230,10524266529389473897158436622926293564381483521649586),881397,a236 (a240 (a397 (a620 (a186 (a516 (a611 []))))))⟩,
  ⟨(236,10280153279289723798826976155235580591930732229905321),880317,a70 (a240 (a397 (a620 (a186 (a516 (a611 []))))))⟩,
  ⟨(243,10010707012816703055004443776083681011404250607664256),879093,a240 (a397 (a620 (a413 (a270 (a444 (a611 []))))))⟩,
  ⟨(249,9790172054225690140203308952091050047519240772422925),878072,a71 (a397 (a620 (a413 (a188 (a270 (a444 (a611 [])))))))⟩,
  ⟨(256,9545670120777903742018243753065217471713441447950447),876914,a71 (a397 (a620 (a413 (a188 (a270 (a444 (a611 [])))))))⟩,
  ⟨(263,9312692622176517953296673444115876715775209693376332),875788,a72 (a241 (a314 (a560 (a523 (a444 (a578 (a566 [])))))))⟩,
  ⟨(270,9091087029261474622759198791974191094448335903159089),874693,a72 (a241 (a314 (a560 (a523 (a444 (a578 (a566 [])))))))⟩,
  ⟨(277,8880123803053251220994444677415033428212081429120158),873628,a241 (a314 (a638 (a566 [])))⟩,
  ⟨(285,8649402631558458477861020505381345752379133076381213),872444,a73 (a314 (a638 (a566 [])))⟩,
  ⟨(293,8431267826296209235694905471177697808507101416550408),871295,a314 (a638 (a536 (a358 (a436 (a243 [])))))⟩,
  ⟨(300,8249334950974041838610864470273302206154980448492227),870316,a231 (a638 (a536 (a358 (a486 []))))⟩,
  ⟨(309,8025803831616566462563581117769830803158023960250023),869091,a75 (a638 (a536 (a358 (a486 []))))⟩,
  ⟨(317,7837532211515277900448173009385411638112226645834864),868034,a638 (a631 [])⟩,
  ⟨(325,7658312309195198539817283466154222441537171466951052),867005,a228 (a317 (a632 (a514 (a533 (a426 (a370 (a631 [])))))))⟩,
  ⟨(334,7465145061949621060901614039468249047417923498684566),865878,a77 (a317 (a632 (a514 (a533 (a426 (a370 (a631 [])))))))⟩,
  ⟨(343,7282082812410690917911777764322881813349489924912873),864782,a317 (a632 (a367 (a266 (a533 (a426 (a370 (a631 [])))))))⟩,
  ⟨(353,7088837007132288780393972752089897925440122042245354),863599,a227 (a632 (a613 (a426 (a370 (a631 [])))))⟩,
  ⟨(362,6923032911692975041754304099961835863188750328508779),862565,a79 (a632 (a613 (a426 (a370 (a631 [])))))⟩,
  ⟨(372,6748024295381620708742788270605319061288112755975078),861446,a632 (a613 (a589 (a348 (a437 (a606 [])))))⟩,
  ⟨(382,6581787510967922097463015781900763151219050838547898),860359,a226 (a320 (a639 (a613 (a589 (a348 (a492 (a532 [])))))))⟩,
  ⟨(392,6422642369505479113419446707906336009747839842073925),859301,a81 (a320 (a639 (a613 (a589 (a348 (a492 (a532 [])))))))⟩,
  ⟨(403,6256867232982097429758243080048322965246880009348070),858169,a320 (a639 (a613 (a589 (a574 []))))⟩,
  ⟨(414,6099353704996870588889501763917127092007795037535653),857069,a224 (a639 (a424 (a376 (a141 (a178 (a435 (a232 (a589 (a574 [])))))))))⟩,
  ⟨(425,5948914750117399409185892583158953751763117900400005),856000,a83 (a639 (a424 (a376 (a141 (a178 (a435 (a232 (a589 (a574 [])))))))))⟩,
  ⟨(436,5806734090590554991269832860524265781956945063753373),854959,a639 (a483 (a435 (a545 (a230 (a574 [])))))⟩,
  ⟨(448,5657930947353493592940757517101972901330982706642177),853854,a223 (a400 (a592 (a483 (a435 (a545 (a230 (a574 [])))))))⟩,
  ⟨(460,5516961769114457797430554733616143657151383404950859),852780,a85 (a400 (a592 (a483 (a435 (a545 (a382 (a136 (a574 []))))))))⟩,
  ⟨(473,5372184883476591375057069097016902519488056417185956),851649,a85 (a400 (a592 (a483 (a435 (a545 (a382 (a136 (a574 []))))))))⟩,
  ⟨(485,5244213484507774885835063195143249969304884502097943),850633,a400 (a592 (a483 (a435 (a545 (a382 (a136 (a574 [])))))))⟩,
  ⟨(499,5102809989965097594248798126084990967185901505505043),849481,a319 (a592 (a614 (a382 (a136 (a574 [])))))⟩,
  ⟨(512,4978476195087271699112132930091360711688244180916459),848442,a151 (a222 (a592 (a614 (a607 (a532 [])))))⟩,
  ⟨(526,4850286783289588969174116533841958559730931425150051),847353,a222 (a592 (a614 (a607 (a532 []))))⟩,
  ⟨(540,4729015778379647469864897459981177959260172049964453),846293,a124 (a592 (a614 (a607 (a445 (a446 (a486 []))))))⟩,
  ⟨(555,4604817726549998396740195019056150009296564531568248),845190,a592 (a614 (a607 (a445 (a446 (a486 [])))))⟩,
  ⟨(570,4487431334691281004025058471643562132889709870291449),844117,a88 (a324 (a591 (a523 (a614 (a607 (a565 (a486 [])))))))⟩,
  ⟨(585,4375829916358629615224535511871506289874382083187448),843074,a324 (a591 (a633 (a607 (a565 (a486 [])))))⟩,
  ⟨(601,4261913247977816156118628268806508828336764441086621),841991,a89 (a247 (a591 (a633 (a607 (a565 (a486 []))))))⟩,
  ⟨(617,4154258040103938582524706126776199132235192814388217),840938,a247 (a591 (a633 (a583 (a565 (a486 [])))))⟩,
  ⟨(634,4045037927298907552647624771243778391916640901908939),839851,a90 (a591 (a633 (a583 (a565 (a486 [])))))⟩,
  ⟨(651,3941656657878150300192573130791193494586163710622717),838793,a591 (a633 (a583 (a602 [])))⟩,
  ⟨(668,3842785198775259240898575724727207722666745239847500),837764,a325 (a473 (a633 (a583 (a602 []))))⟩,
  ⟨(686,3743751625922613611877326056647270840692934065230273),836704,a161 (a221 (a473 (a561 (a379 (a389 (a366 (a430 (a583 (a602 [])))))))))⟩,
  ⟨(705,3643949408261879946016639025776583327681781279260816),835616,a221 (a473 (a561 (a379 (a389 (a366 (a430 (a583 (a602 []))))))))⟩,
  ⟨(724,3549653190167174239208165200705333646082188507542908),834559,a133 (a473 (a561 (a507 (a366 (a430 (a583 (a602 [])))))))⟩,
  ⟨(744,3455281326654370111341199561308413814633711552064250),833476,a473 (a561 (a507 (a366 (a615 (a602 [])))))⟩,
  ⟨(764,3365259262564590147379413457999465190145600351413553),832424,a93 (a260 (a326 (a598 (a507 (a366 (a615 (a602 [])))))))⟩,
  ⟨(784,3280014174589738459708065356118131426151019330146204),831400,a260 (a326 (a598 (a507 (a462 (a615 (a602 []))))))⟩,
  ⟨(806,3191076263879544277597645250956208874583461925722714),830306,a94 (a326 (a598 (a507 (a462 (a615 (a623 []))))))⟩,
  ⟨(827,3110339232990759893774037345300931289997142168044591),829289,a94 (a326 (a598 (a507 (a462 (a615 (a623 []))))))⟩,
  ⟨(850,3025902981209872973596824567093234935995838652614321),828206,a326 (a598 (a507 (a462 (a615 (a623 [])))))⟩,
  ⟨(873,2946275456490118938534266056490790234793562118627830),827154,a95 (a254 (a598 (a558 (a567 (a623 [])))))⟩,
  ⟨(896,2870119730284939841955820375419423597479306864334659),826130,a254 (a598 (a558 (a567 (a623 []))))⟩,
  ⟨(920,2794956343814010486201940856129527388431824967561798),825091,a96 (a598 (a558 (a218 (a567 (a623 [])))))⟩,
  ⟨(945,2720576433361084581789682892187170422903030759950294),824038,a598 (a558 (a218 (a567 (a219 (a623 [])))))⟩,
  ⟨(971,2646784549954484130387938652245265904107375102584532),822974,a97 (a261 (a332 (a561 (a558 (a218 (a567 (a219 (a623 []))))))))⟩,
  ⟨(997,2577074575620431310809738289448709051230886927469195),821939,a261 (a332 (a561 (a558 (a218 (a567 (a219 (a575 (a500 (a220 (a417 []))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step20 : link row20 state20 state21 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step21 : link row21 state21 state22 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step20
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step21
