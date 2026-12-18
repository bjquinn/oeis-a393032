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
namespace R30
def a0 (xs : List Step) : List Step := ⟨1,955920,(16,113726210160354842258631571759)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,953924,(17,110513499976728637351582360943)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,952045,(18,107487955491919825031979772907)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,950272,(19,104625576836524224916381018389)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,948593,(20,101912580123410695773966397379)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,946998,(21,99333774864960491683557991762)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,945480,(22,96875202549287678656257968579)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,944032,(23,94526748925440129148341053433)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,942648,(24,92277856273069525136277954710)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,941322,(25,90121625142365302452690341405)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,940050,(26,88044661591763159541033513726)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,938827,(27,86050133392159870957562376515)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,937650,(28,84131301401619072292229463754)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,936516,(29,82277808663973911625008702767)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,935422,(30,80515670673353630882709345122)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,934365,(31,78825016432085139118034086221)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,933343,(32,77220497063044469562463115424)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,932353,(33,75682193991224921706463584719)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,931394,(34,74214834391495910682311763122)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,930463,(35,72796321957818023584866455214)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,929560,(36,71449000395980943364577932306)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,928682,(37,70147259188165318105046546279)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,927828,(38,68896847893930516037769841357)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,926998,(39,67692968080566502127116805628)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,926189,(40,66534263384113521762621534317)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,925400,(41,65416372674073925846380587942)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,924632,(42,64339061383006881327225079800)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,923882,(43,63299055122995365534112943873)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,923150,(44,62294618214155387876232792894)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,921736,(46,60384983248154914782967868177)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,920384,(48,58595831465693063928079992689)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,919089,(50,56915208275821233355119531142)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,917847,(52,55335004997842669646768077764)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,917245,(53,54580407009316971714257246363)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,916074,(55,53127895677209069315364958848)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,915505,(56,52440420104152595459739835740)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,914398,(58,51109833604922770943371236044)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,912809,(61,49237372146866466972848987156)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,911299,(64,47509276019258627590742111030)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,910332,(66,46425460849997204839216559920)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,909396,(68,45387062053181454536752723000)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,908043,(71,43919820133193067924950131586)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,907174,(73,42997733899259444215535394487)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,905506,(77,41264096034159131583691428256)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,903926,(81,39667587330179097303393760384)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,902794,(84,38552925783674694493783592964)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,901347,(88,37162628298581254674305947756)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,900305,(91,36186887801993977365247081764)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,898971,(95,34959212725859828689019495070)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,898007,(98,34096152666862815992180146949)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,897074,(101,33274078346293412869442817193)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,895581,(106,31989524394239418982924301861)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,894719,(109,31262748659465496500993283197)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,893068,(115,29905466228348013422890306243)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,891503,(121,28660707622101085248473919176)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,890504,(125,27888857949867684249719013069)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,889065,(131,26803674832594146932498951036)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,887250,(139,25477811343494013921537420579)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,885748,(146,24419298078717944586675944037)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,884923,(150,23852702044611399021360495063)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,883339,(158,22790866440999167709812026213)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,882390,(163,22175795412642134433890466935)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,880756,(172,21140604475426482375421881907)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,879209,(181,20195905285526862787407428728)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,877580,(191,19238377347975571511205299923)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,876037,(201,18363856157151376947942874249)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,875149,(207,17874256452353416484180303073)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,873588,(218,17039469275629585950980406393)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,871201,(236,15823103053127537366632495504)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,868761,(256,14652217728596043334103833361)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,866402,(277,13589747936892276099890588907)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,864022,(300,12579720110754493313817521108)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,861641,(325,11632276182258103569500742784)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,860041,(343,11030315438017204860764833422)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,857637,(372,10174355384569617617430538128)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,856090,(392,9653320234026919740647022683)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,854479,(414,9136268805151152129125323540)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,851380,(460,8207223632959953398739588918)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,848242,(512,7351096230795537273384929270)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,845109,(570,6575025705279409726203931726)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨2,842756,(309,12222752144974697505971682447)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨2,839728,(343,11030315438017204860764833422)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨2,837381,(372,10174355384569617617430538128)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨2,834298,(414,9136268805151152129125323540)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨2,831272,(460,8207223632959953398739588918)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨2,826689,(540,6956059717083659829721342867)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨3,821247,(436,8667725838164075794622476182)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨3,817434,(499,7548791424289793162934215075)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨3,814441,(555,6760467396647647307686797686)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨4,810159,(485,7772938254602398993604386810)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨4,807164,(540,6956059717083659829721342867)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨5,800977,(540,6956059717083659829721342867)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨5,795123,(668,5562974446349414218169548569)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨6,787950,(724,5105174644887310576151973932)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨7,783036,(744,4958165031017136604876284567)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨7,776883,(945,3817416645726684452260578632)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,906328,(75,42114801906558685135934323010)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,823479,(403,9387993685899716475430648232)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,852955,(436,8667725838164075794622476182)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨2,828943,(499,7548791424289793162934215075)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,922435,(45,61322218284449445340812432647)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,913859,(59,50466051070096811032782513470)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,849828,(485,7772938254602398993604386810)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,870323,(243,15393315043309459111421268935)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,872770,(224,16614978324859436333557923843)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,904706,(79,40451677475270356804407110750)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,888143,(135,26123697011662686396012874052)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,846686,(540,6956059717083659829721342867)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,912297,(62,48646846950580491225690358821)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,893882,(112,30573566864821762746058702499)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,867953,(263,14280043968790901994271011274)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,865552,(285,13220287475423252935013734185)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,919730,(49,57742212297011335543768192959)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,863142,(309,12222752144974697505971682447)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,902061,(86,37844313194127484861653260263)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨4,804191,(601,6220359025964230154484780259)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,892275,(118,29273762512445663365787017930)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,859189,(353,10719875799826542046681275652)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,896468,(103,32744140677485911591423696914)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,908938,(69,44888545581368976724138139382)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨2,841290,(325,11632276182258103569500742784)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,884120,(154,23308777858346546224178943854)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,881653,(167,21702518296220538135761238157)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨6,790843,(651,5717343308918740081327863642)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,899631,(93,35564452264621816229651273917)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨2,835870,(392,9653320234026919740647022683)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,889776,(128,27337586373084755414539405556)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨5,798026,(601,6220359025964230154484780259)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,886597,(142,25012872934280083321819680004)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,878383,(186,19705796497227368447032388595)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,880058,(176,20709332999384021703165745272)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨2,832810,(436,8667725838164075794622476182)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,876798,(196,18789638279524991800266590491)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨3,819731,(460,8207223632959953398739588918)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,874429,(212,17484460582318444733150430882)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,871975,(230,16210852408298995746577574752)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,869592,(249,15044661762324277275833297535)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨4,811639,(460,8207223632959953398739588918)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,867167,(270,13926946195192698414868104305)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨8,779439,(744,4958165031017136604876284567)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨3,825000,(382,9906743621025925679871936419)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,864726,(293,12871202762497959652802234312)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,860830,(334,11323718120352579126381326639)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨2,838896,(353,10719875799826542046681275652)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,843616,(300,12579720110754493313817521108)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,862382,(317,11921157949752820822550021994)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,858443,(362,10454793747913866280130092655)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,855273,(403,9387993685899716475430648232)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,856853,(382,9906743621025925679871936419)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨3,815950,(526,7148690291985705959259207670)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,852157,(448,8431797923629549772432255327)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,853707,(425,8896202057262619147525487214)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨2,830474,(473,7975526631239518548798566349)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,850563,(473,7975526631239518548798566349)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,848995,(499,7548791424289793162934215075)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨7,785231,(686,5408135447426532873643332648)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,847453,(526,7148690291985705959259207670)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨4,808647,(512,7351096230795537273384929270)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,845887,(555,6760467396647647307686797686)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨2,828208,(512,7351096230795537273384929270)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨6,792307,(617,6050160861535276142821855910)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨4,805661,(570,6575025705279409726203931726)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨4,813140,(436,8667725838164075794622476182)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨3,822714,(414,9136268805151152129125323540)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨5,802449,(512,7351096230795537273384929270)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨2,840498,(334,11323718120352579126381326639)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨3,818943,(473,7975526631239518548798566349)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨2,842014,(317,11921157949752820822550021994)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨5,799485,(570,6575025705279409726203931726)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨2,838168,(362,10454793747913866280130092655)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨2,835073,(403,9387993685899716475430648232)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨2,836616,(382,9906743621025925679871936419)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨5,796557,(634,5879750765180085598695543291)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨2,832030,(448,8431797923629549772432255327)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,833544,(425,8896202057262619147525487214)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨1,844352,(585,6398465972071499925361927402)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨2,829757,(485,7772938254602398993604386810)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,827438,(526,7148690291985705959259207670)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨6,789416,(686,5408135447426532873643332648)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨7,781624,(784,4685776164772993118712767660)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨3,824265,(392,9653320234026919740647022683)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨6,793763,(585,6398465972071499925361927402)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨3,825755,(372,10174355384569617617430538128)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨3,820478,(448,8431797923629549772432255327)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨8,778033,(784,4685776164772993118712767660)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨3,821971,(425,8896202057262619147525487214)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨3,818236,(485,7772938254602398993604386810)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨3,816709,(512,7351096230795537273384929270)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,815211,(540,6956059717083659829721342867)⟩ :: xs
def a189 (xs : List Step) : List Step := a65 (a66 xs)
def a190 (xs : List Step) : List Step := a68 (a103 xs)
def a191 (xs : List Step) : List Step := a67 (a104 xs)
def a192 (xs : List Step) : List Step := a60 (a61 xs)
def a193 (xs : List Step) : List Step := a58 (a59 xs)
def a194 (xs : List Step) : List Step := a69 (a110 xs)
def a195 (xs : List Step) : List Step := a70 (a111 xs)
def a196 (xs : List Step) : List Step := a54 (a55 xs)
def a197 (xs : List Step) : List Step := a71 (a113 xs)
def a198 (xs : List Step) : List Step := a51 (a52 xs)
def a199 (xs : List Step) : List Step := a49 (a50 xs)
def a200 (xs : List Step) : List Step := a73 (a117 xs)
def a201 (xs : List Step) : List Step := a106 (a57 xs)
def a202 (xs : List Step) : List Step := a46 (a47 xs)
def a203 (xs : List Step) : List Step := a97 (a86 xs)
def a204 (xs : List Step) : List Step := a44 (a45 xs)
def a205 (xs : List Step) : List Step := a89 (a90 xs)
def a206 (xs : List Step) : List Step := a96 (a43 xs)
def a207 (xs : List Step) : List Step := a41 (a42 xs)
def a208 (xs : List Step) : List Step := a99 (a85 xs)
def a209 (xs : List Step) : List Step := a93 (a94 xs)
def a210 (xs : List Step) : List Step := a39 (a40 xs)
def a211 (xs : List Step) : List Step := a109 (a53 xs)
def a212 (xs : List Step) : List Step := a35 (a36 xs)
def a213 (xs : List Step) : List Step := a33 (a34 xs)
def a214 (xs : List Step) : List Step := a87 (a88 xs)
def a215 (xs : List Step) : List Step := a122 (a62 xs)
def a216 (xs : List Step) : List Step := a76 (a98 xs)
def a217 (xs : List Step) : List Step := a74 (a75 xs)
def a218 (xs : List Step) : List Step := a102 (a78 xs)
def a219 (xs : List Step) : List Step := a31 (a32 xs)
def a220 (xs : List Step) : List Step := a101 (a37 xs)
def a221 (xs : List Step) : List Step := a107 (a79 xs)
def a222 (xs : List Step) : List Step := a29 (a30 xs)
def a223 (xs : List Step) : List Step := a129 (a64 xs)
def a224 (xs : List Step) : List Step := a27 (a28 xs)
def a225 (xs : List Step) : List Step := a81 (a82 xs)
def a226 (xs : List Step) : List Step := a25 (a26 xs)
def a227 (xs : List Step) : List Step := a115 (a91 xs)
def a228 (xs : List Step) : List Step := a130 (a63 xs)
def a229 (xs : List Step) : List Step := a23 (a24 xs)
def a230 (xs : List Step) : List Step := a108 (a38 xs)
def a231 (xs : List Step) : List Step := a21 (a22 xs)
def a232 (xs : List Step) : List Step := a80 (a120 xs)
def a233 (xs : List Step) : List Step := a19 (a20 xs)
def a234 (xs : List Step) : List Step := a126 (a56 xs)
def a235 (xs : List Step) : List Step := a72 (a142 xs)
def a236 (xs : List Step) : List Step := a125 (a83 xs)
def a237 (xs : List Step) : List Step := a127 (a92 xs)
def a238 (xs : List Step) : List Step := a17 (a18 xs)
def a239 (xs : List Step) : List Step := a139 (a95 xs)
def a240 (xs : List Step) : List Step := a15 (a16 xs)
def a241 (xs : List Step) : List Step := a131 (a84 xs)
def a242 (xs : List Step) : List Step := a13 (a14 xs)
def a243 (xs : List Step) : List Step := a124 (a48 xs)
def a244 (xs : List Step) : List Step := a11 (a12 xs)
def a245 (xs : List Step) : List Step := a150 (a77 xs)
def a246 (xs : List Step) : List Step := a9 (a10 xs)
def a247 (xs : List Step) : List Step := a7 (a8 xs)
def a248 (xs : List Step) : List Step := a5 (a6 xs)
def a249 (xs : List Step) : List Step := a3 (a4 xs)
def a250 (xs : List Step) : List Step := a160 (a123 xs)
def a251 (xs : List Step) : List Step := a1 (a2 xs)
def a252 (xs : List Step) : List Step := a162 (a137 xs)
def a253 (xs : List Step) : List Step := a133 (a166 xs)
def a254 (xs : List Step) : List Step := a143 (a169 xs)
def a255 (xs : List Step) : List Step := a175 (a144 xs)
def a256 (xs : List Step) : List Step := a152 (a176 xs)
def a257 (xs : List Step) : List Step := a159 (a177 xs)
def a258 (xs : List Step) : List Step := a140 (a180 xs)
def a259 (xs : List Step) : List Step := a163 (a185 xs)
def a260 (xs : List Step) : List Step := a207 (a206 xs)
def a261 (xs : List Step) : List Step := a198 (a211 xs)
def a262 (xs : List Step) : List Step := a105 (a204 xs)
def a263 (xs : List Step) : List Step := a213 (a212 xs)
def a264 (xs : List Step) : List Step := a121 (a192 xs)
def a265 (xs : List Step) : List Step := a216 (a77 xs)
def a266 (xs : List Step) : List Step := a116 (a196 xs)
def a267 (xs : List Step) : List Step := a136 (a194 xs)
def a268 (xs : List Step) : List Step := a135 (a190 xs)
def a269 (xs : List Step) : List Step := a226 (a224 xs)
def a270 (xs : List Step) : List Step := a218 (a221 xs)
def a271 (xs : List Step) : List Step := a228 (a223 xs)
def a272 (xs : List Step) : List Step := a132 (a189 xs)
def a273 (xs : List Step) : List Step := a134 (a191 xs)
def a274 (xs : List Step) : List Step := a138 (a195 xs)
def a275 (xs : List Step) : List Step := a100 (a222 xs)
def a276 (xs : List Step) : List Step := a230 (a210 xs)
def a277 (xs : List Step) : List Step := a114 (a202 xs)
def a278 (xs : List Step) : List Step := a231 (a229 xs)
def a279 (xs : List Step) : List Step := a209 (a95 xs)
def a280 (xs : List Step) : List Step := a199 (a118 xs)
def a281 (xs : List Step) : List Step := a128 (a193 xs)
def a282 (xs : List Step) : List Step := a141 (a197 xs)
def a283 (xs : List Step) : List Step := a234 (a201 xs)
def a284 (xs : List Step) : List Step := a235 (a200 xs)
def a285 (xs : List Step) : List Step := a214 (a205 xs)
def a286 (xs : List Step) : List Step := a238 (a233 xs)
def a287 (xs : List Step) : List Step := a208 (a203 xs)
def a288 (xs : List Step) : List Step := a242 (a240 xs)
def a289 (xs : List Step) : List Step := a146 (a74 xs)
def a290 (xs : List Step) : List Step := a148 (a75 xs)
def a291 (xs : List Step) : List Step := a236 (a241 xs)
def a292 (xs : List Step) : List Step := a246 (a244 xs)
def a293 (xs : List Step) : List Step := a227 (a237 xs)
def a294 (xs : List Step) : List Step := a149 (a88 xs)
def a295 (xs : List Step) : List Step := a112 (a219 xs)
def a296 (xs : List Step) : List Step := a147 (a76 xs)
def a297 (xs : List Step) : List Step := a151 (a98 xs)
def a298 (xs : List Step) : List Step := a63 (a64 xs)
def a299 (xs : List Step) : List Step := a245 (a153 xs)
def a300 (xs : List Step) : List Step := a102 (a154 xs)
def a301 (xs : List Step) : List Step := a248 (a247 xs)
def a302 (xs : List Step) : List Step := a93 (a155 xs)
def a303 (xs : List Step) : List Step := a225 (a83 xs)
def a304 (xs : List Step) : List Step := a78 (a156 xs)
def a305 (xs : List Step) : List Step := a89 (a157 xs)
def a306 (xs : List Step) : List Step := a107 (a158 xs)
def a307 (xs : List Step) : List Step := a251 (a249 xs)
def a308 (xs : List Step) : List Step := a90 (a161 xs)
def a309 (xs : List Step) : List Step := a81 (a143 xs)
def a310 (xs : List Step) : List Step := a115 (a164 xs)
def a311 (xs : List Step) : List Step := a72 (a73 xs)
def a312 (xs : List Step) : List Step := a94 (a239 xs)
def a313 (xs : List Step) : List Step := a144 (a232 xs)
def a314 (xs : List Step) : List Step := a91 (a92 xs)
def a315 (xs : List Step) : List Step := a97 (a163 xs)
def a316 (xs : List Step) : List Step := a80 (a167 xs)
def a317 (xs : List Step) : List Step := a120 (a165 xs)
def a318 (xs : List Step) : List Step := a85 (a140 xs)
def a319 (xs : List Step) : List Step := a253 (a87 xs)
def a320 (xs : List Step) : List Step := a254 (a82 xs)
def a321 (xs : List Step) : List Step := a125 (a170 xs)
def a322 (xs : List Step) : List Step := a99 (a159 xs)
def a323 (xs : List Step) : List Step := a70 (a71 xs)
def a324 (xs : List Step) : List Step := a168 (a127 xs)
def a325 (xs : List Step) : List Step := a131 (a173 xs)
def a326 (xs : List Step) : List Step := a79 (a255 xs)
def a327 (xs : List Step) : List Step := a84 (a256 xs)
def a328 (xs : List Step) : List Step := a56 (a57 xs)
def a329 (xs : List Step) : List Step := a250 (a178 xs)
def a330 (xs : List Step) : List Step := a67 (a68 xs)
def a331 (xs : List Step) : List Step := a220 (a38 xs)
def a332 (xs : List Step) : List Step := a182 (a258 xs)
def a333 (xs : List Step) : List Step := a86 (a183 xs)
def a334 (xs : List Step) : List Step := a179 (a139 xs)
def a335 (xs : List Step) : List Step := a260 (a262 xs)
def a336 (xs : List Step) : List Step := a264 (a215 xs)
def a337 (xs : List Step) : List Step := a217 (a265 xs)
def a338 (xs : List Step) : List Step := a261 (a266 xs)
def a339 (xs : List Step) : List Step := a268 (a267 xs)
def a340 (xs : List Step) : List Step := a278 (a269 xs)
def a341 (xs : List Step) : List Step := a272 (a273 xs)
def a342 (xs : List Step) : List Step := a220 (a276 xs)
def a343 (xs : List Step) : List Step := a274 (a282 xs)
def a344 (xs : List Step) : List Step := a283 (a281 xs)
def a345 (xs : List Step) : List Step := a145 (a284 xs)
def a346 (xs : List Step) : List Step := a288 (a286 xs)
def a347 (xs : List Step) : List Step := a243 (a280 xs)
def a348 (xs : List Step) : List Step := a289 (a290 xs)
def a349 (xs : List Step) : List Step := a287 (a285 xs)
def a350 (xs : List Step) : List Step := a295 (a263 xs)
def a351 (xs : List Step) : List Step := a296 (a297 xs)
def a352 (xs : List Step) : List Step := a298 (a189 xs)
def a353 (xs : List Step) : List Step := a191 (a190 xs)
def a354 (xs : List Step) : List Step := a299 (a300 xs)
def a355 (xs : List Step) : List Step := a301 (a292 xs)
def a356 (xs : List Step) : List Step := a293 (a123 xs)
def a357 (xs : List Step) : List Step := a303 (a84 xs)
def a358 (xs : List Step) : List Step := a304 (a306 xs)
def a359 (xs : List Step) : List Step := a193 (a192 xs)
def a360 (xs : List Step) : List Step := a194 (a195 xs)
def a361 (xs : List Step) : List Step := a305 (a308 xs)
def a362 (xs : List Step) : List Step := a0 (a307 xs)
def a363 (xs : List Step) : List Step := a72 (a200 xs)
def a364 (xs : List Step) : List Step := a309 (a82 xs)
def a365 (xs : List Step) : List Step := a48 (a199 xs)
def a366 (xs : List Step) : List Step := a270 (a232 xs)
def a367 (xs : List Step) : List Step := a294 (a252 xs)
def a368 (xs : List Step) : List Step := a310 (a91 xs)
def a369 (xs : List Step) : List Step := a56 (a201 xs)
def a370 (xs : List Step) : List Step := a302 (a312 xs)
def a371 (xs : List Step) : List Step := a203 (a133 xs)
def a372 (xs : List Step) : List Step := a314 (a279 xs)
def a373 (xs : List Step) : List Step := a316 (a317 xs)
def a374 (xs : List Step) : List Step := a137 (a205 xs)
def a375 (xs : List Step) : List Step := a208 (a140 xs)
def a376 (xs : List Step) : List Step := a315 (a86 xs)
def a377 (xs : List Step) : List Step := a81 (a320 xs)
def a378 (xs : List Step) : List Step := a321 (a83 xs)
def a379 (xs : List Step) : List Step := a291 (a152 xs)
def a380 (xs : List Step) : List Step := a322 (a318 xs)
def a381 (xs : List Step) : List Step := a323 (a311 xs)
def a382 (xs : List Step) : List Step := a324 (a172 xs)
def a383 (xs : List Step) : List Step := a209 (a239 xs)
def a384 (xs : List Step) : List Step := a174 (a325 xs)
def a385 (xs : List Step) : List Step := a198 (a53 xs)
def a386 (xs : List Step) : List Step := a275 (a219 xs)
def a387 (xs : List Step) : List Step := a227 (a92 xs)
def a388 (xs : List Step) : List Step := a79 (a80 xs)
def a389 (xs : List Step) : List Step := a327 (a99 xs)
def a390 (xs : List Step) : List Step := a196 (a328 xs)
def a391 (xs : List Step) : List Step := a204 (a202 xs)
def a392 (xs : List Step) : List Step := a257 (a85 xs)
def a393 (xs : List Step) : List Step := a237 (a250 xs)
def a394 (xs : List Step) : List Step := a181 (a329 xs)
def a395 (xs : List Step) : List Step := a330 (a69 xs)
def a396 (xs : List Step) : List Step := a331 (a210 xs)
def a397 (xs : List Step) : List Step := a225 (a236 xs)
def a398 (xs : List Step) : List Step := a37 (a38 xs)
def a399 (xs : List Step) : List Step := a94 (a179 xs)
def a400 (xs : List Step) : List Step := a334 (a184 xs)
def a401 (xs : List Step) : List Step := a221 (a313 xs)
def a402 (xs : List Step) : List Step := a332 (a97 xs)
def a403 (xs : List Step) : List Step := a259 (a333 xs)
def a404 (xs : List Step) : List Step := a336 (a271 xs)
def a405 (xs : List Step) : List Step := a341 (a339 xs)
def a406 (xs : List Step) : List Step := a335 (a277 xs)
def a407 (xs : List Step) : List Step := a343 (a345 xs)
def a408 (xs : List Step) : List Step := a346 (a340 xs)
def a409 (xs : List Step) : List Step := a347 (a338 xs)
def a410 (xs : List Step) : List Step := a350 (a342 xs)
def a411 (xs : List Step) : List Step := a348 (a351 xs)
def a412 (xs : List Step) : List Step := a354 (a358 xs)
def a413 (xs : List Step) : List Step := a62 (a352 xs)
def a414 (xs : List Step) : List Step := a357 (a349 xs)
def a415 (xs : List Step) : List Step := a362 (a355 xs)
def a416 (xs : List Step) : List Step := a363 (a337 xs)
def a417 (xs : List Step) : List Step := a353 (a360 xs)
def a418 (xs : List Step) : List Step := a367 (a361 xs)
def a419 (xs : List Step) : List Step := a374 (a356 xs)
def a420 (xs : List Step) : List Step := a375 (a371 xs)
def a421 (xs : List Step) : List Step := a373 (a377 xs)
def a422 (xs : List Step) : List Step := a369 (a359 xs)
def a423 (xs : List Step) : List Step := a313 (a364 xs)
def a424 (xs : List Step) : List Step := a171 (a378 xs)
def a425 (xs : List Step) : List Step := a376 (a319 xs)
def a426 (xs : List Step) : List Step := a368 (a382 xs)
def a427 (xs : List Step) : List Step := a270 (a80 xs)
def a428 (xs : List Step) : List Step := a365 (a385 xs)
def a429 (xs : List Step) : List Step := a386 (a263 xs)
def a430 (xs : List Step) : List Step := a366 (a225 xs)
def a431 (xs : List Step) : List Step := a87 (a294 xs)
def a432 (xs : List Step) : List Step := a384 (a389 xs)
def a433 (xs : List Step) : List Step := a379 (a380 xs)
def a434 (xs : List Step) : List Step := a250 (a370 xs)
def a435 (xs : List Step) : List Step := a260 (a391 xs)
def a436 (xs : List Step) : List Step := a261 (a196 xs)
def a437 (xs : List Step) : List Step := a387 (a279 xs)
def a438 (xs : List Step) : List Step := a69 (a381 xs)
def a439 (xs : List Step) : List Step := a79 (a144 xs)
def a440 (xs : List Step) : List Step := a92 (a394 xs)
def a441 (xs : List Step) : List Step := a291 (a287 xs)
def a442 (xs : List Step) : List Step := a48 (a280 xs)
def a443 (xs : List Step) : List Step := a397 (a84 xs)
def a444 (xs : List Step) : List Step := a78 (a388 xs)
def a445 (xs : List Step) : List Step := a398 (a210 xs)
def a446 (xs : List Step) : List Step := a197 (a311 xs)
def a447 (xs : List Step) : List Step := a133 (a285 xs)
def a448 (xs : List Step) : List Step := a302 (a399 xs)
def a449 (xs : List Step) : List Step := a94 (a400 xs)
def a450 (xs : List Step) : List Step := a222 (a219 xs)
def a451 (xs : List Step) : List Step := a137 (a305 xs)
def a452 (xs : List Step) : List Step := a168 (a393 xs)
def a453 (xs : List Step) : List Step := a392 (a402 xs)
def a454 (xs : List Step) : List Step := a344 (a404 xs)
def a455 (xs : List Step) : List Step := a119 (a406 xs)
def a456 (xs : List Step) : List Step := a405 (a407 xs)
def a457 (xs : List Step) : List Step := a275 (a410 xs)
def a458 (xs : List Step) : List Step := a411 (a412 xs)
def a459 (xs : List Step) : List Step := a415 (a408 xs)
def a460 (xs : List Step) : List Step := a197 (a416 xs)
def a461 (xs : List Step) : List Step := a414 (a372 xs)
def a462 (xs : List Step) : List Step := a422 (a413 xs)
def a463 (xs : List Step) : List Step := a421 (a424 xs)
def a464 (xs : List Step) : List Step := a425 (a418 xs)
def a465 (xs : List Step) : List Step := a419 (a383 xs)
def a466 (xs : List Step) : List Step := a337 (a427 xs)
def a467 (xs : List Step) : List Step := a291 (a420 xs)
def a468 (xs : List Step) : List Step := a335 (a202 xs)
def a469 (xs : List Step) : List Step := a356 (a279 xs)
def a470 (xs : List Step) : List Step := a428 (a390 xs)
def a471 (xs : List Step) : List Step := a270 (a423 xs)
def a472 (xs : List Step) : List Step := a365 (a436 xs)
def a473 (xs : List Step) : List Step := a426 (a92 xs)
def a474 (xs : List Step) : List Step := a395 (a381 xs)
def a475 (xs : List Step) : List Step := a429 (a396 xs)
def a476 (xs : List Step) : List Step := a353 (a438 xs)
def a477 (xs : List Step) : List Step := a336 (a352 xs)
def a478 (xs : List Step) : List Step := a430 (a441 xs)
def a479 (xs : List Step) : List Step := a442 (a338 xs)
def a480 (xs : List Step) : List Step := a366 (a443 xs)
def a481 (xs : List Step) : List Step := a152 (a380 xs)
def a482 (xs : List Step) : List Step := a218 (a388 xs)
def a483 (xs : List Step) : List Step := a369 (a193 xs)
def a484 (xs : List Step) : List Step := a445 (a435 xs)
def a485 (xs : List Step) : List Step := a417 (a446 xs)
def a486 (xs : List Step) : List Step := a277 (a409 xs)
def a487 (xs : List Step) : List Step := a448 (a239 xs)
def a488 (xs : List Step) : List Step := a432 (a392 xs)
def a489 (xs : List Step) : List Step := a440 (a302 xs)
def a490 (xs : List Step) : List Step := a449 (a95 xs)
def a491 (xs : List Step) : List Step := a450 (a263 xs)
def a492 (xs : List Step) : List Step := a387 (a123 xs)
def a493 (xs : List Step) : List Step := a401 (a364 xs)
def a494 (xs : List Step) : List Step := a431 (a451 xs)
def a495 (xs : List Step) : List Step := a433 (a371 xs)
def a496 (xs : List Step) : List Step := a293 (a434 xs)
def a497 (xs : List Step) : List Step := a368 (a393 xs)
def a498 (xs : List Step) : List Step := a452 (a370 xs)
def a499 (xs : List Step) : List Step := a453 (a403 xs)
def a500 (xs : List Step) : List Step := a455 (a409 xs)
def a501 (xs : List Step) : List Step := a454 (a456 xs)
def a502 (xs : List Step) : List Step := a417 (a460 xs)
def a503 (xs : List Step) : List Step := a408 (a457 xs)
def a504 (xs : List Step) : List Step := a458 (a326 xs)
def a505 (xs : List Step) : List Step := a470 (a359 xs)
def a506 (xs : List Step) : List Step := a466 (a461 xs)
def a507 (xs : List Step) : List Step := a214 (a465 xs)
def a508 (xs : List Step) : List Step := a472 (a462 xs)
def a509 (xs : List Step) : List Step := a414 (a437 xs)
def a510 (xs : List Step) : List Step := a464 (a473 xs)
def a511 (xs : List Step) : List Step := a471 (a467 xs)
def a512 (xs : List Step) : List Step := a413 (a474 xs)
def a513 (xs : List Step) : List Step := a459 (a475 xs)
def a514 (xs : List Step) : List Step := a379 (a420 xs)
def a515 (xs : List Step) : List Step := a79 (a423 xs)
def a516 (xs : List Step) : List Step := a480 (a349 xs)
def a517 (xs : List Step) : List Step := a463 (a432 xs)
def a518 (xs : List Step) : List Step := a337 (a482 xs)
def a519 (xs : List Step) : List Step := a429 (a342 xs)
def a520 (xs : List Step) : List Step := a87 (a418 xs)
def a521 (xs : List Step) : List Step := a483 (a477 xs)
def a522 (xs : List Step) : List Step := a478 (a447 xs)
def a523 (xs : List Step) : List Step := a339 (a407 xs)
def a524 (xs : List Step) : List Step := a426 (a489 xs)
def a525 (xs : List Step) : List Step := a492 (a279 xs)
def a526 (xs : List Step) : List Step := a405 (a343 xs)
def a527 (xs : List Step) : List Step := a411 (a354 xs)
def a528 (xs : List Step) : List Step := a494 (a90 xs)
def a529 (xs : List Step) : List Step := a497 (a370 xs)
def a530 (xs : List Step) : List Step := a364 (a433 xs)
def a531 (xs : List Step) : List Step := a368 (a498 xs)
def a532 (xs : List Step) : List Step := a500 (a454 xs)
def a533 (xs : List Step) : List Step := a501 (a458 xs)
def a534 (xs : List Step) : List Step := a459 (a457 xs)
def a535 (xs : List Step) : List Step := a505 (a512 xs)
def a536 (xs : List Step) : List Step := a355 (a503 xs)
def a537 (xs : List Step) : List Step := a456 (a504 xs)
def a538 (xs : List Step) : List Step := a468 (a508 xs)
def a539 (xs : List Step) : List Step := a502 (a516 xs)
def a540 (xs : List Step) : List Step := a431 (a465 xs)
def a541 (xs : List Step) : List Step := a510 (a434 xs)
def a542 (xs : List Step) : List Step := a518 (a461 xs)
def a543 (xs : List Step) : List Step := a455 (a479 xs)
def a544 (xs : List Step) : List Step := a511 (a507 xs)
def a545 (xs : List Step) : List Step := a522 (a469 xs)
def a546 (xs : List Step) : List Step := a463 (a488 xs)
def a547 (xs : List Step) : List Step := a524 (a490 xs)
def a548 (xs : List Step) : List Step := a513 (a435 xs)
def a549 (xs : List Step) : List Step := a476 (a506 xs)
def a550 (xs : List Step) : List Step := a493 (a514 xs)
def a551 (xs : List Step) : List Step := a515 (a495 xs)
def a552 (xs : List Step) : List Step := a464 (a531 xs)
def a553 (xs : List Step) : List Step := a517 (a499 xs)
def a554 (xs : List Step) : List Step := a457 (a532 xs)
def a555 (xs : List Step) : List Step := a500 (a501 xs)
def a556 (xs : List Step) : List Step := a459 (a519 xs)
def a557 (xs : List Step) : List Step := a534 (a406 xs)
def a558 (xs : List Step) : List Step := a502 (a366 xs)
def a559 (xs : List Step) : List Step := a484 (a535 xs)
def a560 (xs : List Step) : List Step := a536 (a543 xs)
def a561 (xs : List Step) : List Step := a539 (a469 xs)
def a562 (xs : List Step) : List Step := a533 (a439 xs)
def a563 (xs : List Step) : List Step := a523 (a504 xs)
def a564 (xs : List Step) : List Step := a292 (a503 xs)
def a565 (xs : List Step) : List Step := a467 (a507 xs)
def a566 (xs : List Step) : List Step := a481 (a541 xs)
def a567 (xs : List Step) : List Step := a340 (a554 xs)
def a568 (xs : List Step) : List Step := a342 (a555 xs)
def a569 (xs : List Step) : List Step := a459 (a491 xs)
def a570 (xs : List Step) : List Step := a556 (a538 xs)
def a571 (xs : List Step) : List Step := a564 (a500 xs)
def a572 (xs : List Step) : List Step := a503 (a532 xs)
def a573 (xs : List Step) : List Step := a533 (a551 xs)
def a574 (xs : List Step) : List Step := a567 (a405 xs)
end R30
open R30 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row30 : Row := ⟨30, 8, 1991, 775125, [⟨(16,1003863372774110711755813402261887),1000000,a569 (a445 (a207 (a43 (a391 (a535 (a217 (a76 (a77 (a444 (a357 (a85 (a86 (a285 (a372 []))))))))))))))⟩,
  ⟨(17,984795221320927994034205457631035),998317,a569 (a559 (a217 (a76 (a77 (a444 (a357 (a85 (a86 (a285 (a372 []))))))))))⟩,
  ⟨(18,963155927096820589322591301505291),996408,a569 (a559 (a217 (a76 (a77 (a444 (a357 (a85 (a203 (a285 (a372 []))))))))))⟩,
  ⟨(19,942662464025924646747585892274319),994606,a569 (a559 (a217 (a76 (a77 (a444 (a357 (a85 (a203 (a285 (a372 []))))))))))⟩,
  ⟨(20,923308207866609147942944171836915),992898,a569 (a559 (a337 (a444 (a357 (a85 (a203 (a285 (a372 []))))))))⟩,
  ⟨(21,904942212806919782239472633023403),991277,a569 (a559 (a337 (a444 (a461 []))))⟩,
  ⟨(22,887438525642240018045399941546243),989732,a459 (a429 (a559 (a337 (a444 (a461 [])))))⟩,
  ⟨(23,870686654885619749780703511026142),988259,a459 (a429 (a559 (a337 (a444 (a461 [])))))⟩,
  ⟨(24,854717485046971832567066876476448),986849,a548 (a535 (a337 (a444 (a461 []))))⟩,
  ⟨(25,839429916557418753801129674099191),985499,a548 (a535 (a542 []))⟩,
  ⟨(26,824690999720636766244411022399224),984203,a548 (a535 (a542 []))⟩,
  ⟨(27,810597154899904426288459862558626),982958,a548 (a505 (a413 (a67 (a190 (a438 (a542 []))))))⟩,
  ⟨(28,797014785077889514552918573985676),981758,a548 (a505 (a413 (a476 (a542 []))))⟩,
  ⟨(29,783868035183352494787820764290336),980602,a548 (a505 (a413 (a476 (a542 []))))⟩,
  ⟨(30,771250289962080230636064412068487),979487,a513 (a468 (a505 (a413 (a476 (a542 [])))))⟩,
  ⟨(31,758979231885777943156358065475691),978408,a513 (a468 (a505 (a413 (a476 (a542 [])))))⟩,
  ⟨(32,747177138824658084710929429351438),977365,a513 (a468 (a428 (a196 (a462 (a476 (a542 []))))))⟩,
  ⟨(33,735750080490698986958914949777319),976355,a513 (a468 (a428 (a196 (a462 (a549 [])))))⟩,
  ⟨(34,724616284516000247901794918902112),975376,a513 (a468 (a428 (a196 (a462 (a549 [])))))⟩,
  ⟨(35,713870538182450217305334269871907),974426,a556 (a468 (a428 (a196 (a462 (a549 [])))))⟩,
  ⟨(36,703373608984649465364862575798551),973503,a556 (a468 (a428 (a196 (a462 (a549 [])))))⟩,
  ⟨(37,693228287956538488832612518578396),972606,a570 (a549 [])⟩,
  ⟨(38,683299989809539511103433982363835),971733,a570 (a549 [])⟩,
  ⟨(39,673700410486302793967942100048750),970884,a570 (a353 (a194 (a381 (a506 []))))⟩,
  ⟨(40,664295252906041448513153269064280),970057,a570 (a353 (a194 (a381 (a506 []))))⟩,
  ⟨(41,655183368593113692794909242492050),969251,a570 (a417 (a71 (a311 (a506 []))))⟩,
  ⟨(42,646233115853493766709154937794617),968464,a570 (a417 (a71 (a311 (a506 []))))⟩,
  ⟨(43,637564401597180382991055518723533),967697,a534 (a538 (a417 (a71 (a311 (a506 [])))))⟩,
  ⟨(44,629034935835153769821658150841608),966947,a534 (a538 (a417 (a71 (a311 (a506 [])))))⟩,
  ⟨(45,620762139136134855634735762479193),966215,a534 (a538 (a485 (a506 [])))⟩,
  ⟨(46,612619342488653448929017741941249),965499,a534 (a538 (a485 (a506 [])))⟩,
  ⟨(48,596918229884287841948929827259391),964114,a557 (a508 (a485 (a506 [])))⟩,
  ⟨(49,589298573803544067517601511951538),963444,a557 (a508 (a485 (a506 [])))⟩,
  ⟨(50,581875482669835751373966267932746),962787,a557 (a508 (a485 (a466 (a509 []))))⟩,
  ⟨(52,567435378748210869514919534421841),961513,a557 (a365 (a338 (a462 (a485 (a466 (a509 []))))))⟩,
  ⟨(53,560395726339284904779110240129959),960894,a557 (a365 (a338 (a462 (a485 (a466 (a509 []))))))⟩,
  ⟨(55,546772314217390142700994888041572),959692,a557 (a365 (a338 (a462 (a502 (a427 (a509 []))))))⟩,
  ⟨(56,540130703544025419913090804250846),959108,a557 (a365 (a338 (a462 (a502 (a427 (a509 []))))))⟩,
  ⟨(58,527234390574541776316133594724884),957970,a557 (a479 (a462 (a502 (a427 (a509 [])))))⟩,
  ⟨(59,520978326157184574678008216406492),957416,a534 (a543 (a462 (a502 (a427 (a509 [])))))⟩,
  ⟨(61,508974468034430470598608486248359),956366,a307 (a560 (a462 (a502 (a427 (a509 [])))))⟩,
  ⟨(62,503205581658207402149265596218992),955840,a307 (a560 (a462 (a558 (a509 []))))⟩,
  ⟨(64,491963821105755625215247030049336),954841,a2 (a249 (a560 (a462 (a558 (a509 [])))))⟩,
  ⟨(66,481331855412220981084275102086244),953848,a2 (a249 (a560 (a483 (a264 (a413 (a558 (a509 [])))))))⟩,
  ⟨(68,471115185421592853169986868418671),952910,a249 (a560 (a521 (a558 (a509 []))))⟩,
  ⟨(69,466197783310276214598916960554388),952440,a249 (a560 (a521 (a558 (a509 []))))⟩,
  ⟨(71,456613336039869098506201220237847),951520,a249 (a560 (a521 (a558 (a414 (a525 [])))))⟩,
  ⟨(73,447517284233869490825670170938726),950650,a4 (a536 (a500 (a521 (a558 (a414 (a525 []))))))⟩,
  ⟨(75,438661081021145101362912491006491),949781,a4 (a536 (a500 (a521 (a558 (a414 (a525 []))))))⟩,
  ⟨(77,430293307456467418800248947405885),948959,a536 (a500 (a521 (a539 (a525 []))))⟩,
  ⟨(79,422118137785081170334692124683873),948136,a536 (a500 (a521 (a539 (a525 []))))⟩,
  ⟨(81,414392384884671631864889334526121),947357,a6 (a247 (a571 (a283 (a193 (a477 (a539 (a525 [])))))))⟩,
  ⟨(84,403235495636201736203679820112917),946213,a247 (a571 (a283 (a193 (a477 (a561 [])))))⟩,
  ⟨(86,396117631442116094478809738789412),945460,a247 (a571 (a283 (a193 (a477 (a561 [])))))⟩,
  ⟨(88,389293859746282288346136113836789),944745,a8 (a571 (a344 (a477 (a561 []))))⟩,
  ⟨(91,379453661385721169873221081753539),943693,a571 (a344 (a336 (a63 (a223 (a189 (a561 []))))))⟩,
  ⟨(93,373199220600841017883004372060032),942999,a571 (a344 (a336 (a63 (a223 (a189 (a561 []))))))⟩,
  ⟨(95,367127962206156164443561698398978),942339,a10 (a244 (a572 (a189 (a561 []))))⟩,
  ⟨(98,358402736242412435333045277188731),941348,a10 (a244 (a572 (a189 (a561 []))))⟩,
  ⟨(101,350122273884336417983458045000895),940406,a244 (a572 (a189 (a502 (a430 (a291 (a349 (a469 [])))))))⟩,
  ⟨(103,344769121092254160185340409306770),939800,a12 (a572 (a189 (a502 (a430 (a291 (a349 (a469 [])))))))⟩,
  ⟨(106,337121229436255955566511573876155),938887,a12 (a572 (a272 (a502 (a430 (a291 (a349 (a469 [])))))))⟩,
  ⟨(109,329813602584068038739457727410271),938017,a572 (a272 (a502 (a545 [])))⟩,
  ⟨(112,322789784086181879278202023769292),937172,a14 (a240 (a286 (a567 (a272 (a502 (a545 []))))))⟩,
  ⟨(115,316089000031720589144692802802577),936350,a240 (a286 (a567 (a341 (a190 (a360 (a460 (a545 [])))))))⟩,
  ⟨(118,309656878690862441792661221366943),935534,a240 (a286 (a567 (a341 (a190 (a360 (a460 (a545 [])))))))⟩,
  ⟨(121,303524954037761337547480095394709),934755,a16 (a286 (a567 (a341 (a268 (a360 (a460 (a545 [])))))))⟩,
  ⟨(125,295700890250353030715903099313311),933741,a286 (a574 (a195 (a460 (a545 []))))⟩,
  ⟨(128,290079280224292626017807135432062),933006,a18 (a233 (a574 (a195 (a460 (a545 [])))))⟩,
  ⟨(131,284687158355921473669856921375816),932288,a233 (a574 (a195 (a460 (a478 (a133 (a214 (a419 (a279 []))))))))⟩,
  ⟨(135,277821129714850817395976965824758),931353,a20 (a574 (a274 (a460 (a478 (a133 (a214 (a419 (a279 []))))))))⟩,
  ⟨(139,271258061745989572174632729797845),930446,a574 (a274 (a460 (a478 (a133 (a214 (a419 (a279 [])))))))⟩,
  ⟨(142,266569067697135824479600611887443),929774,a574 (a274 (a460 (a478 (a133 (a507 [])))))⟩,
  ⟨(146,260556768933810854318873105166100),928913,a22 (a229 (a269 (a554 (a405 (a274 (a460 (a430 (a565 []))))))))⟩,
  ⟨(150,254790479589749688033829257627275),928076,a229 (a269 (a554 (a405 (a274 (a460 (a430 (a565 [])))))))⟩,
  ⟨(154,249302857211974760812634682297221),927262,a24 (a269 (a554 (a526 (a416 (a430 (a565 []))))))⟩,
  ⟨(158,244047257742217096718114429363017),926469,a269 (a554 (a526 (a284 (a337 (a430 (a565 []))))))⟩,
  ⟨(163,237755486370242944892177717818297),925515,a224 (a554 (a526 (a284 (a337 (a430 (a565 []))))))⟩,
  ⟨(167,232979742462553247049804709622518),924767,a28 (a554 (a526 (a284 (a337 (a366 (a364 (a565 [])))))))⟩,
  ⟨(172,227276504362974649916033317562058),923855,a554 (a526 (a284 (a337 (a544 []))))⟩,
  ⟨(176,222891696965320432255535454306986),923147,a222 (a410 (a532 (a526 (a284 (a337 (a544 []))))))⟩,
  ⟨(181,217696190056817405662240145900288),922292,a30 (a410 (a555 (a337 (a544 []))))⟩,
  ⟨(186,212736465084138976178590733289437),921442,a30 (a410 (a555 (a146 (a337 (a544 [])))))⟩,
  ⟨(191,207948025763495470982740749709663),920634,a219 (a263 (a568 (a146 (a337 (a544 [])))))⟩,
  ⟨(196,203414802545386826293254094729330),919848,a32 (a263 (a568 (a146 (a217 (a147 (a265 (a544 [])))))))⟩,
  ⟨(201,199096406547096683058582710669535),919064,a32 (a263 (a568 (a348 (a147 (a265 (a544 []))))))⟩,
  ⟨(207,194078537322577910582897264480880),918158,a263 (a568 (a348 (a147 (a265 (a544 [])))))⟩,
  ⟨(212,190155144412967960221383610684671),917434,a34 (a212 (a568 (a348 (a147 (a265 (a511 (a540 [])))))))⟩,
  ⟨(218,185597445298427545283412202645869),916576,a212 (a568 (a348 (a147 (a216 (a245 (a511 (a540 [])))))))⟩,
  ⟨(224,181271793242070171297491962976691),915751,a36 (a568 (a348 (a147 (a216 (a245 (a511 (a540 [])))))))⟩,
  ⟨(230,177125698403731746964859810214600),914940,a568 (a411 (a245 (a511 (a540 []))))⟩,
  ⟨(236,173195322006507633633296310644932),914159,a37 (a276 (a555 (a411 (a245 (a471 (a514 (a540 [])))))))⟩,
  ⟨(243,168766808797838440414228278979395),913262,a276 (a555 (a411 (a245 (a471 (a514 (a540 []))))))⟩,
  ⟨(249,165191217004025268317481953687262),912523,a38 (a210 (a555 (a411 (a299 (a471 (a514 (a540 [])))))))⟩,
  ⟨(256,161197862639040711134785317194083),911682,a210 (a555 (a527 (a78 (a550 (a540 [])))))⟩,
  ⟨(263,157371094443371063869437583046082),910864,a40 (a555 (a527 (a78 (a550 (a540 [])))))⟩,
  ⟨(270,153721745098582861363928026568242),910061,a555 (a527 (a78 (a550 (a431 (a419 (a370 []))))))⟩,
  ⟨(277,150248697333241444632376035461946),909286,a406 (a409 (a501 (a527 (a304 (a550 (a431 (a419 (a370 []))))))))⟩,
  ⟨(285,146446533938323342480128297004374),908423,a42 (a206 (a262 (a486 (a501 (a527 (a304 (a550 (a431 (a419 (a370 []))))))))))⟩,
  ⟨(293,142844140791555249735155241953308),907585,a206 (a262 (a486 (a501 (a527 (a304 (a550 (a528 (a356 (a370 [])))))))))⟩,
  ⟨(300,139835384000740074360664644825457),906873,a43 (a262 (a486 (a533 (a515 (a514 (a528 (a356 (a370 []))))))))⟩,
  ⟨(309,136124303523909428945464199857323),905978,a262 (a486 (a533 (a515 (a514 (a528 (a356 (a370 [])))))))⟩,
  ⟨(317,132996437969951475973930706396552),905206,a204 (a486 (a573 (a528 (a356 (a370 [])))))⟩,
  ⟨(325,130016077469689266226377361053121),904459,a45 (a486 (a573 (a528 (a496 []))))⟩,
  ⟨(334,126797517460345284109508354481367),903635,a486 (a573 (a528 (a496 [])))⟩,
  ⟨(343,123736506964487867003579897253163),902832,a202 (a409 (a573 (a431 (a137 (a361 (a496 []))))))⟩,
  ⟨(353,120508890236906307428407968559965),901970,a47 (a409 (a573 (a520 (a496 []))))⟩,
  ⟨(362,117726118564932970569020467972313),901201,a47 (a409 (a573 (a520 (a496 []))))⟩,
  ⟨(372,114786407962731683073401634720592),900391,a479 (a533 (a515 (a433 (a376 (a133 (a520 (a496 [])))))))⟩,
  ⟨(382,111990071908305318206230648033796),899597,a280 (a338 (a533 (a515 (a433 (a376 (a133 (a520 (a529 []))))))))⟩,
  ⟨(392,109311248002432609263586122990632),898825,a50 (a118 (a338 (a533 (a515 (a433 (a376 (a133 (a520 (a529 [])))))))))⟩,
  ⟨(403,106521189351895184720897450914335),897983,a50 (a118 (a338 (a533 (a79 (a313 (a165 (a530 (a376 (a133 (a520 (a529 [])))))))))))⟩,
  ⟨(414,103855795434909157759876846394452),897187,a338 (a533 (a79 (a313 (a165 (a530 (a464 (a529 [])))))))⟩,
  ⟨(425,101309453557101213527724356515355),896404,a52 (a211 (a266 (a533 (a79 (a313 (a165 (a530 (a464 (a529 [])))))))))⟩,
  ⟨(436,98897308049566691558985505326279),895629,a52 (a211 (a266 (a562 (a373 (a530 (a464 (a529 [])))))))⟩,
  ⟨(448,96382966915521245492549529201459),894818,a211 (a266 (a562 (a373 (a530 (a552 [])))))⟩,
  ⟨(460,93980659974141770140948893657498),894030,a53 (a266 (a562 (a373 (a530 (a552 [])))))⟩,
  ⟨(473,91513312349124669283876080346309),893199,a266 (a562 (a421 (a433 (a552 []))))⟩,
  ⟨(485,89346870248603875010838798397399),892454,a196 (a562 (a421 (a378 (a241 (a481 (a552 []))))))⟩,
  ⟨(499,86936242315419835575157630435929),891609,a55 (a562 (a421 (a378 (a241 (a481 (a552 []))))))⟩,
  ⟨(512,84807538981011789675682684323351),890844,a562 (a463 (a241 (a481 (a552 []))))⟩,
  ⟨(526,82623577520235690407318763524060),890042,a369 (a281 (a404 (a456 (a458 (a439 (a463 (a241 (a566 []))))))))⟩,
  ⟨(540,80544408718147485948203237551766),889265,a201 (a281 (a404 (a456 (a458 (a439 (a463 (a241 (a566 []))))))))⟩,
  ⟨(555,78430668375857275479807973175325),888454,a57 (a281 (a404 (a456 (a458 (a439 (a463 (a325 (a84 (a566 [])))))))))⟩,
  ⟨(570,76413959810693380921815261993718),887662,a281 (a404 (a456 (a458 (a439 (a463 (a384 (a84 (a566 []))))))))⟩,
  ⟨(585,74490248446546400133735950952402),886894,a193 (a404 (a456 (a458 (a439 (a463 (a384 (a84 (a566 []))))))))⟩,
  ⟨(601,72546706587018370715552479925888),886097,a59 (a404 (a537 (a463 (a384 (a84 (a566 []))))))⟩,
  ⟨(617,70695783962343815907026378185251),885321,a404 (a537 (a463 (a384 (a327 (a380 (a541 []))))))⟩,
  ⟨(634,68818761626398253921392367528252),884519,a192 (a215 (a271 (a537 (a463 (a384 (a327 (a380 (a541 []))))))))⟩,
  ⟨(651,67043768923069161444057060064596),883741,a61 (a215 (a271 (a537 (a517 (a257 (a318 (a541 [])))))))⟩,
  ⟨(668,65351698875976925161502589600638),882982,a215 (a271 (a537 (a517 (a257 (a318 (a510 (a329 (a370 []))))))))⟩,
  ⟨(686,63640050666242045836758488602235),882201,a62 (a271 (a537 (a517 (a257 (a318 (a510 (a329 (a370 []))))))))⟩,
  ⟨(705,61928468342175697571686899664658),881396,a271 (a537 (a517 (a257 (a318 (a510 (a329 (a487 [])))))))⟩,
  ⟨(724,60301865726253035987976802696642),880615,a63 (a223 (a537 (a546 (a258 (a510 (a329 (a487 [])))))))⟩,
  ⟨(744,58677208480977990634767576710072),879816,a223 (a537 (a546 (a258 (a464 (a426 (a440 (a487 [])))))))⟩,
  ⟨(764,57125219860303891416043341802715),879038,a64 (a537 (a546 (a258 (a464 (a426 (a440 (a487 [])))))))⟩,
  ⟨(784,55654778741825320256203477272997),878281,a537 (a546 (a332 (a464 (a426 (a440 (a487 []))))))⟩,
  ⟨(806,54118775776457843572014411714237),877470,a189 (a273 (a563 (a546 (a332 (a315 (a333 (a319 (a418 (a426 (a440 (a487 [])))))))))))⟩,
  ⟨(827,52720342226400790115150356712443),876720,a66 (a273 (a563 (a546 (a332 (a315 (a333 (a319 (a418 (a426 (a440 (a487 [])))))))))))⟩,
  ⟨(850,51270569033510844548578875633608),875917,a273 (a563 (a546 (a332 (a315 (a333 (a319 (a418 (a547 []))))))))⟩,
  ⟨(873,49893813335348072815210569662826),875138,a191 (a563 (a553 (a319 (a418 (a547 [])))))⟩,
  ⟨(896,48587056594758961774394538751143),874368,a191 (a563 (a553 (a253 (a186 (a520 (a547 []))))))⟩,
  ⟨(920,47285253214455887530093123784720),873598,a104 (a563 (a553 (a253 (a186 (a520 (a547 []))))))⟩,
  ⟨(945,46000764309924282731250295625549),872817,a563 (a553 (a253 (a186 (a87 (a187 (a418 (a547 [])))))))⟩,
  ⟨(971,44732646316715699734627492987040),872027,a190 (a267 (a407 (a504 (a553 (a253 (a186 (a87 (a187 (a149 (a188 (a88 (a252 (a361 (a547 []))))))))))))))⟩,
  ⟨(997,43528811164747495088528179148288),871261,a103 (a267 (a407 (a504 (a553 (a253 (a186 (a87 (a187 (a149 (a188 (a88 (a252 (a361 (a547 []))))))))))))))⟩]⟩

namespace R31
def a0 (xs : List Step) : List Step := ⟨1,978664,(16,155430907355250418012028156315)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,976689,(17,152492990980179169768694702299)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,974830,(18,149368000051124935810771915039)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,973074,(19,146426144404855308790981575714)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,971412,(20,143639090061604185460991085219)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,969833,(21,140991002025654842382308233210)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,968331,(22,138459341779678277566730474044)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,966897,(23,136051240370303556240743213878)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,965526,(24,133749241362644830093849152489)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,964213,(25,131534256144000041770666686909)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,962954,(26,129416522785679923821234476255)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,961743,(27,127380209906742862381012664677)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,960578,(28,125410560835646318483257322150)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,959455,(29,123521782477144665161123299557)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,958371,(30,121687851274904596902965939996)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,957324,(31,119924253955654447845769185985)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,956312,(32,118208640895494383991363914138)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,955331,(33,116556394572810752332894382465)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,954381,(34,114943439900631868769979892604)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,953459,(35,113390355398510068171129156368)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,952564,(36,111869619278246482158197911343)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,951695,(37,110401613789100034359580681029)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,950849,(38,108964396357363510278709733214)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,950026,(39,107574683709840094429409876358)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,949225,(40,106212285103242396662676278126)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,948444,(41,104882945977519994244049880874)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,947682,(42,103593714949799221511519688415)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,946939,(43,102328754813149762665523103594)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,946214,(44,101100158200348179071465364892)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,944813,(46,98717795696145812784697477316)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,943474,(48,96429731625039845270962251678)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,942191,(50,94245639944338152209197336577)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,940960,(52,92146546192452883930146588433)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,940362,(53,91123442257996375262407947615)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,939202,(55,89142623173624726257574003884)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,938638,(56,88175198364852925544542227873)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,937541,(58,86300471331829807061306684243)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,937007,(59,85383505730709772932228004462)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,935966,(61,83634015735536148495853197549)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,934470,(64,81140746046708878427575822457)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,933512,(66,79566448516480742059323128236)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,932583,(68,78059656692607896133471158212)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,931242,(71,75908099882774038479155556881)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,930380,(73,74553087199785696218129903787)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,929542,(75,73231345158920805985565860259)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,928727,(77,71977619832005963544963211027)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,927934,(79,70749105584165763827654643450)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,927161,(81,69582607696312768833043149774)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,926037,(84,67888367676544444789726243026)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,924602,(88,65767215628768862730365807249)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,923570,(91,64263401823093894353692235925)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,922247,(95,62367722915996114976171488514)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,921291,(98,61018614622253911685718317991)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,920366,(101,59732310135706347690159126407)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,918885,(106,57701589373382547397267128745)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,918030,(109,56552759187949324612475948283)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,917200,(112,55441687085837911118607692377)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,916392,(115,54379927266604797059244526684)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,914840,(121,52372977498110749787637270015)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,913848,(125,51110515319015481901539981188)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,912421,(131,49330995855967552761685859766)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,911507,(135,48214698573606597246686672789)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,910620,(139,47146922774730262207524948387)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,909130,(146,45384515850116165831405903177)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,908311,(150,44432044933344281269622774267)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,906740,(158,42643474894727652201280886186)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,905798,(163,41596867524665535048141059619)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,904177,(172,39832223911913316206491293735)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,902641,(181,38207290189920310174277374263)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,901025,(191,36558595581840621750384598339)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,899493,(201,35039982244749545987353987592)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,898612,(207,34187646964386170364096117296)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,897062,(218,32725952121572069964177406396)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,896251,(224,31979541972647168994030230243)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,894693,(236,30583228691446993214677049989)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,893822,(243,29823144687481295013411412050)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,892270,(256,28505941894058641429267454948)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,891468,(263,27847653285530248970433754903)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,889929,(277,26609903330542240048660446127)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,889084,(285,25949227911234968385447838152)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,887566,(300,24801270271618540368252227304)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,886691,(309,24154825624283831395222399954)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,885201,(325,23086318349353251905796162756)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,883611,(343,21993935767752028697589867951)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,881224,(372,20429227082805327676948740137)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,879687,(392,19470899725150014597625738485)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,878088,(414,18512608008436514849218831994)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,876573,(436,17642228876656938492788008423)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,875009,(460,16781085347630545707716583943)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,873467,(485,15963953255563167736178146005)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,871107,(526,14777640102897726685673842585)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,869550,(555,14036804117335402724334117896)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,868026,(585,13341238341588893834170732072)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,866486,(617,12669037622083341240502225680)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,864938,(651,12022818216061534762296938432)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,863430,(686,11419263072703749895642131842)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,861097,(744,10534558612865298172654609002)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,859595,(784,9997958370398204598911388217)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,857282,(850,9213754090204862849943223872)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,855024,(920,8499538505592834118135937941)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,852736,(997,7824448416424166387709467226)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨2,849690,(555,14036804117335402724334117896)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨2,846696,(617,12669037622083341240502225680)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨2,843709,(686,11419263072703749895642131842)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,841430,(744,10534558612865298172654609002)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,837702,(850,9213754090204862849943223872)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,833260,(997,7824448416424166387709467226)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨3,830134,(744,10534558612865298172654609002)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨3,826456,(850,9213754090204862849943223872)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨3,822073,(997,7824448416424166387709467226)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨4,818569,(850,9213754090204862849943223872)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨4,814228,(997,7824448416424166387709467226)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨5,808194,(997,7824448416424166387709467226)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨6,803297,(997,7824448416424166387709467226)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨7,799180,(997,7824448416424166387709467226)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨9,792513,(997,7824448416424166387709467226)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨13,782858,(997,7824448416424166387709467226)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨21,770443,(997,7824448416424166387709467226)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,882765,(353,21428116950440695466278985768)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,935459,(62,82783549694380346384482707649)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,945505,(45,99890877189383428180175644878)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,915606,(118,53355541229872201363826818587)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,925311,(86,66813160417106840187053959922)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨2,835495,(920,8499538505592834118135937941)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,919764,(103,58897164974904249149336686623)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,942825,(49,95331382895189957325981200302)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,905067,(167,40792947320068812965637450158)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,907515,(154,43522188301835584023017627994)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,901822,(186,37371754935844972872061567402)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,932129,(69,77329742749631509247302540701)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,909972,(142,46373715903696095121576542596)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,913126,(128,50207439966373427175956543117)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,872639,(499,15538659009940712711278812297)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,922901,(93,63301393235453616419110115444)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,903485,(176,39092409542290009392906775166)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,900249,(196,35782429813160798087287091632)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨2,839962,(784,9997958370398204598911388217)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,897897,(212,33505428889462707484634345387)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,895461,(230,31265691971167251491989209741)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨11,787230,(997,7824448416424166387709467226)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,893095,(249,29202061527271249723248833844)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,848200,(585,13341238341588893834170732072)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨17,775889,(997,7824448416424166387709467226)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨3,824279,(920,8499538505592834118135937941)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨5,810362,(920,8499538505592834118135937941)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,890688,(270,27215364395516225127047060474)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨2,845183,(651,12022818216061534762296938432)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,862644,(705,11114263923323604195101837180)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨2,851211,(526,14777640102897726685673842585)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,884395,(334,22530136842224399192551386069)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,888264,(293,25323924305788504719331538441)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,858803,(806,9722415894168542189698321554)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,885936,(317,23610035316216181482384749719)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,882025,(362,20946015016657357948939197242)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,878876,(403,18981572198557088564050326023)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨3,828686,(784,9997958370398204598911388217)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,880445,(382,19939032707917263678234097426)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨4,816412,(920,8499538505592834118135937941)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,856520,(873,8967342953804382400411393406)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨8,795631,(997,7824448416424166387709467226)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,854260,(945,8267994493943242629479316159)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,875780,(448,17201502054231673824249542158)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,877320,(425,18068431442992837783273139634)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,874197,(473,16345608692436113266223814730)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,871891,(512,15164697248448112368353247637)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,870345,(540,14411725345913995190629130873)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨6,805452,(920,8499538505592834118135937941)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,868778,(570,13682407493752565993958457397)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,867245,(601,12997466396599224752955857540)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨3,831625,(705,11114263923323604195101837180)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,865702,(634,12337954145881151052824950396)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,864195,(668,11722374549573619235798772790)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨2,842941,(705,11114263923323604195101837180)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,861879,(724,10825146369591582433450267035)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨4,820020,(806,9722415894168542189698321554)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨5,812503,(850,9213754090204862849943223872)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨1,860336,(764,10259686502298683137082370935)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,839187,(806,9722415894168542189698321554)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨1,858067,(827,9473717818098604748318151003)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨15,779133,(997,7824448416424166387709467226)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨10,789735,(997,7824448416424166387709467226)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,836957,(873,8967342953804382400411393406)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,855778,(896,8732011096493057297415108955)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,853488,(971,8040502207907672003846877981)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨2,834749,(945,8267994493943242629479316159)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨7,800608,(945,8267994493943242629479316159)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,850466,(540,14411725345913995190629130873)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨3,827922,(806,9722415894168542189698321554)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,848935,(570,13682407493752565993958457397)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,847438,(601,12997466396599224752955857540)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,845929,(634,12337954145881151052824950396)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨3,825721,(873,8967342953804382400411393406)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨2,844457,(668,11722374549573619235798772790)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨3,823543,(945,8267994493943242629479316159)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨2,842194,(724,10825146369591582433450267035)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨8,797053,(945,8267994493943242629479316159)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨12,784950,(997,7824448416424166387709467226)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,840686,(764,10259686502298683137082370935)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,838468,(827,9473717818098604748318151003)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨19,773018,(997,7824448416424166387709467226)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨4,817841,(873,8967342953804382400411393406)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,836232,(896,8732011096493057297415108955)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨2,851977,(512,15164697248448112368353247637)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨2,833994,(971,8040502207907672003846877981)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,815683,(945,8267994493943242629479316159)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨6,806862,(873,8967342953804382400411393406)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨3,830888,(724,10825146369591582433450267035)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨9,793930,(945,8267994493943242629479316159)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨5,811780,(873,8967342953804382400411393406)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨4,820777,(784,9997958370398204598911388217)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨5,809638,(945,8267994493943242629479316159)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨3,829400,(764,10259686502298683137082370935)⟩ :: xs
def a212 (xs : List Step) : List Step := a83 (a118 xs)
def a213 (xs : List Step) : List Step := a89 (a132 xs)
def a214 (xs : List Step) : List Step := a80 (a81 xs)
def a215 (xs : List Step) : List Step := a78 (a79 xs)
def a216 (xs : List Step) : List Step := a76 (a77 xs)
def a217 (xs : List Step) : List Step := a74 (a75 xs)
def a218 (xs : List Step) : List Step := a72 (a73 xs)
def a219 (xs : List Step) : List Step := a70 (a71 xs)
def a220 (xs : List Step) : List Step := a144 (a112 xs)
def a221 (xs : List Step) : List Step := a113 (a114 xs)
def a222 (xs : List Step) : List Step := a95 (a147 xs)
def a223 (xs : List Step) : List Step := a65 (a66 xs)
def a224 (xs : List Step) : List Step := a63 (a64 xs)
def a225 (xs : List Step) : List Step := a104 (a136 xs)
def a226 (xs : List Step) : List Step := a61 (a62 xs)
def a227 (xs : List Step) : List Step := a128 (a69 xs)
def a228 (xs : List Step) : List Step := a97 (a151 xs)
def a229 (xs : List Step) : List Step := a123 (a106 xs)
def a230 (xs : List Step) : List Step := a126 (a67 xs)
def a231 (xs : List Step) : List Step := a58 (a59 xs)
def a232 (xs : List Step) : List Step := a139 (a116 xs)
def a233 (xs : List Step) : List Step := a142 (a117 xs)
def a234 (xs : List Step) : List Step := a56 (a57 xs)
def a235 (xs : List Step) : List Step := a107 (a155 xs)
def a236 (xs : List Step) : List Step := a54 (a55 xs)
def a237 (xs : List Step) : List Step := a134 (a68 xs)
def a238 (xs : List Step) : List Step := a109 (a110 xs)
def a239 (xs : List Step) : List Step := a154 (a86 xs)
def a240 (xs : List Step) : List Step := a98 (a158 xs)
def a241 (xs : List Step) : List Step := a100 (a148 xs)
def a242 (xs : List Step) : List Step := a82 (a149 xs)
def a243 (xs : List Step) : List Step := a52 (a53 xs)
def a244 (xs : List Step) : List Step := a153 (a84 xs)
def a245 (xs : List Step) : List Step := a99 (a160 xs)
def a246 (xs : List Step) : List Step := a49 (a50 xs)
def a247 (xs : List Step) : List Step := a156 (a85 xs)
def a248 (xs : List Step) : List Step := a93 (a94 xs)
def a249 (xs : List Step) : List Step := a131 (a60 xs)
def a250 (xs : List Step) : List Step := a141 (a102 xs)
def a251 (xs : List Step) : List Step := a161 (a88 xs)
def a252 (xs : List Step) : List Step := a47 (a48 xs)
def a253 (xs : List Step) : List Step := a108 (a143 xs)
def a254 (xs : List Step) : List Step := a159 (a115 xs)
def a255 (xs : List Step) : List Step := a164 (a90 xs)
def a256 (xs : List Step) : List Step := a45 (a46 xs)
def a257 (xs : List Step) : List Step := a91 (a92 xs)
def a258 (xs : List Step) : List Step := a157 (a111 xs)
def a259 (xs : List Step) : List Step := a146 (a103 xs)
def a260 (xs : List Step) : List Step := a162 (a87 xs)
def a261 (xs : List Step) : List Step := a43 (a44 xs)
def a262 (xs : List Step) : List Step := a40 (a41 xs)
def a263 (xs : List Step) : List Step := a36 (a37 xs)
def a264 (xs : List Step) : List Step := a38 (a119 xs)
def a265 (xs : List Step) : List Step := a133 (a51 xs)
def a266 (xs : List Step) : List Step := a34 (a35 xs)
def a267 (xs : List Step) : List Step := a173 (a96 xs)
def a268 (xs : List Step) : List Step := a32 (a33 xs)
def a269 (xs : List Step) : List Step := a129 (a42 xs)
def a270 (xs : List Step) : List Step := a29 (a30 xs)
def a271 (xs : List Step) : List Step := a27 (a28 xs)
def a272 (xs : List Step) : List Step := a25 (a26 xs)
def a273 (xs : List Step) : List Step := a125 (a31 xs)
def a274 (xs : List Step) : List Step := a105 (a181 xs)
def a275 (xs : List Step) : List Step := a23 (a24 xs)
def a276 (xs : List Step) : List Step := a21 (a22 xs)
def a277 (xs : List Step) : List Step := a19 (a20 xs)
def a278 (xs : List Step) : List Step := a17 (a18 xs)
def a279 (xs : List Step) : List Step := a186 (a101 xs)
def a280 (xs : List Step) : List Step := a15 (a16 xs)
def a281 (xs : List Step) : List Step := a13 (a14 xs)
def a282 (xs : List Step) : List Step := a11 (a12 xs)
def a283 (xs : List Step) : List Step := a9 (a10 xs)
def a284 (xs : List Step) : List Step := a172 (a194 xs)
def a285 (xs : List Step) : List Step := a7 (a8 xs)
def a286 (xs : List Step) : List Step := a5 (a6 xs)
def a287 (xs : List Step) : List Step := a177 (a198 xs)
def a288 (xs : List Step) : List Step := a3 (a4 xs)
def a289 (xs : List Step) : List Step := a1 (a2 xs)
def a290 (xs : List Step) : List Step := a184 (a203 xs)
def a291 (xs : List Step) : List Step := a205 (a166 xs)
def a292 (xs : List Step) : List Step := a169 (a206 xs)
def a293 (xs : List Step) : List Step := a175 (a208 xs)
def a294 (xs : List Step) : List Step := a223 (a230 xs)
def a295 (xs : List Step) : List Step := a105 (a229 xs)
def a296 (xs : List Step) : List Step := a224 (a127 xs)
def a297 (xs : List Step) : List Step := a138 (a217 xs)
def a298 (xs : List Step) : List Step := a135 (a219 xs)
def a299 (xs : List Step) : List Step := a140 (a216 xs)
def a300 (xs : List Step) : List Step := a137 (a218 xs)
def a301 (xs : List Step) : List Step := a236 (a234 xs)
def a302 (xs : List Step) : List Step := a121 (a231 xs)
def a303 (xs : List Step) : List Step := a237 (a227 xs)
def a304 (xs : List Step) : List Step := a145 (a215 xs)
def a305 (xs : List Step) : List Step := a242 (a212 xs)
def a306 (xs : List Step) : List Step := a226 (a130 xs)
def a307 (xs : List Step) : List Step := a150 (a214 xs)
def a308 (xs : List Step) : List Step := a247 (a239 xs)
def a309 (xs : List Step) : List Step := a243 (a124 xs)
def a310 (xs : List Step) : List Step := a163 (a213 xs)
def a311 (xs : List Step) : List Step := a256 (a252 xs)
def a312 (xs : List Step) : List Step := a257 (a248 xs)
def a313 (xs : List Step) : List Step := a255 (a165 xs)
def a314 (xs : List Step) : List Step := a122 (a246 xs)
def a315 (xs : List Step) : List Step := a260 (a251 xs)
def a316 (xs : List Step) : List Step := a101 (a250 xs)
def a317 (xs : List Step) : List Step := a91 (a167 xs)
def a318 (xs : List Step) : List Step := a92 (a168 xs)
def a319 (xs : List Step) : List Step := a39 (a262 xs)
def a320 (xs : List Step) : List Step := a93 (a170 xs)
def a321 (xs : List Step) : List Step := a87 (a88 xs)
def a322 (xs : List Step) : List Step := a94 (a171 xs)
def a323 (xs : List Step) : List Step := a266 (a263 xs)
def a324 (xs : List Step) : List Step := a221 (a115 xs)
def a325 (xs : List Step) : List Step := a222 (a267 xs)
def a326 (xs : List Step) : List Step := a220 (a166 xs)
def a327 (xs : List Step) : List Step := a98 (a99 xs)
def a328 (xs : List Step) : List Step := a232 (a233 xs)
def a329 (xs : List Step) : List Step := a174 (a110 xs)
def a330 (xs : List Step) : List Step := a238 (a111 xs)
def a331 (xs : List Step) : List Step := a169 (a235 xs)
def a332 (xs : List Step) : List Step := a269 (a261 xs)
def a333 (xs : List Step) : List Step := a176 (a228 xs)
def a334 (xs : List Step) : List Step := a178 (a240 xs)
def a335 (xs : List Step) : List Step := a85 (a86 xs)
def a336 (xs : List Step) : List Step := a120 (a270 xs)
def a337 (xs : List Step) : List Step := a272 (a271 xs)
def a338 (xs : List Step) : List Step := a96 (a97 xs)
def a339 (xs : List Step) : List Step := a273 (a268 xs)
def a340 (xs : List Step) : List Step := a182 (a245 xs)
def a341 (xs : List Step) : List Step := a276 (a275 xs)
def a342 (xs : List Step) : List Step := a258 (a175 xs)
def a343 (xs : List Step) : List Step := a259 (a225 xs)
def a344 (xs : List Step) : List Step := a254 (a180 xs)
def a345 (xs : List Step) : List Step := a278 (a277 xs)
def a346 (xs : List Step) : List Step := a113 (a185 xs)
def a347 (xs : List Step) : List Step := a279 (a188 xs)
def a348 (xs : List Step) : List Step := a281 (a280 xs)
def a349 (xs : List Step) : List Step := a107 (a108 xs)
def a350 (xs : List Step) : List Step := a141 (a189 xs)
def a351 (xs : List Step) : List Step := a102 (a190 xs)
def a352 (xs : List Step) : List Step := a191 (a143 xs)
def a353 (xs : List Step) : List Step := a146 (a192 xs)
def a354 (xs : List Step) : List Step := a283 (a282 xs)
def a355 (xs : List Step) : List Step := a193 (a109 xs)
def a356 (xs : List Step) : List Step := a116 (a117 xs)
def a357 (xs : List Step) : List Step := a183 (a241 xs)
def a358 (xs : List Step) : List Step := a123 (a184 xs)
def a359 (xs : List Step) : List Step := a103 (a284 xs)
def a360 (xs : List Step) : List Step := a114 (a195 xs)
def a361 (xs : List Step) : List Step := a177 (a274 xs)
def a362 (xs : List Step) : List Step := a139 (a196 xs)
def a363 (xs : List Step) : List Step := a104 (a197 xs)
def a364 (xs : List Step) : List Step := a286 (a285 xs)
def a365 (xs : List Step) : List Step := a136 (a287 xs)
def a366 (xs : List Step) : List Step := a179 (a142 xs)
def a367 (xs : List Step) : List Step := a89 (a90 xs)
def a368 (xs : List Step) : List Step := a100 (a202 xs)
def a369 (xs : List Step) : List Step := a289 (a288 xs)
def a370 (xs : List Step) : List Step := a290 (a106 xs)
def a371 (xs : List Step) : List Step := a200 (a157 xs)
def a372 (xs : List Step) : List Step := a68 (a69 xs)
def a373 (xs : List Step) : List Step := a159 (a207 xs)
def a374 (xs : List Step) : List Step := a187 (a253 xs)
def a375 (xs : List Step) : List Step := a296 (a294 xs)
def a376 (xs : List Step) : List Step := a300 (a297 xs)
def a377 (xs : List Step) : List Step := a303 (a298 xs)
def a378 (xs : List Step) : List Step := a301 (a302 xs)
def a379 (xs : List Step) : List Step := a299 (a304 xs)
def a380 (xs : List Step) : List Step := a152 (a305 xs)
def a381 (xs : List Step) : List Step := a249 (a306 xs)
def a382 (xs : List Step) : List Step := a244 (a308 xs)
def a383 (xs : List Step) : List Step := a310 (a313 xs)
def a384 (xs : List Step) : List Step := a311 (a314 xs)
def a385 (xs : List Step) : List Step := a317 (a318 xs)
def a386 (xs : List Step) : List Step := a320 (a322 xs)
def a387 (xs : List Step) : List Step := a264 (a319 xs)
def a388 (xs : List Step) : List Step := a265 (a309 xs)
def a389 (xs : List Step) : List Step := a325 (a333 xs)
def a390 (xs : List Step) : List Step := a241 (a316 xs)
def a391 (xs : List Step) : List Step := a335 (a321 xs)
def a392 (xs : List Step) : List Step := a90 (a312 xs)
def a393 (xs : List Step) : List Step := a338 (a327 xs)
def a394 (xs : List Step) : List Step := a339 (a323 xs)
def a395 (xs : List Step) : List Step := a337 (a336 xs)
def a396 (xs : List Step) : List Step := a334 (a340 xs)
def a397 (xs : List Step) : List Step := a214 (a82 xs)
def a398 (xs : List Step) : List Step := a212 (a84 xs)
def a399 (xs : List Step) : List Step := a342 (a326 xs)
def a400 (xs : List Step) : List Step := a343 (a295 xs)
def a401 (xs : List Step) : List Step := a345 (a341 xs)
def a402 (xs : List Step) : List Step := a330 (a112 xs)
def a403 (xs : List Step) : List Step := a347 (a350 xs)
def a404 (xs : List Step) : List Step := a222 (a96 xs)
def a405 (xs : List Step) : List Step := a172 (a225 xs)
def a406 (xs : List Step) : List Step := a221 (a254 xs)
def a407 (xs : List Step) : List Step := a187 (a108 xs)
def a408 (xs : List Step) : List Step := a100 (a101 xs)
def a409 (xs : List Step) : List Step := a102 (a103 xs)
def a410 (xs : List Step) : List Step := a351 (a353 xs)
def a411 (xs : List Step) : List Step := a354 (a348 xs)
def a412 (xs : List Step) : List Step := a216 (a215 xs)
def a413 (xs : List Step) : List Step := a179 (a233 xs)
def a414 (xs : List Step) : List Step := a109 (a329 xs)
def a415 (xs : List Step) : List Step := a352 (a355 xs)
def a416 (xs : List Step) : List Step := a324 (a356 xs)
def a417 (xs : List Step) : List Step := a228 (a240 xs)
def a418 (xs : List Step) : List Step := a331 (a253 xs)
def a419 (xs : List Step) : List Step := a358 (a106 xs)
def a420 (xs : List Step) : List Step := a238 (a258 xs)
def a421 (xs : List Step) : List Step := a346 (a360 xs)
def a422 (xs : List Step) : List Step := a218 (a217 xs)
def a423 (xs : List Step) : List Step := a362 (a116 xs)
def a424 (xs : List Step) : List Step := a344 (a232 xs)
def a425 (xs : List Step) : List Step := a359 (a363 xs)
def a426 (xs : List Step) : List Step := a365 (a274 xs)
def a427 (xs : List Step) : List Step := a366 (a199 xs)
def a428 (xs : List Step) : List Step := a183 (a368 xs)
def a429 (xs : List Step) : List Step := a369 (a364 xs)
def a430 (xs : List Step) : List Step := a201 (a123 xs)
def a431 (xs : List Step) : List Step := a42 (a261 xs)
def a432 (xs : List Step) : List Step := a60 (a226 xs)
def a433 (xs : List Step) : List Step := a371 (a204 xs)
def a434 (xs : List Step) : List Step := a372 (a219 xs)
def a435 (xs : List Step) : List Step := a370 (a292 xs)
def a436 (xs : List Step) : List Step := a31 (a268 xs)
def a437 (xs : List Step) : List Step := a224 (a223 xs)
def a438 (xs : List Step) : List Step := a68 (a227 xs)
def a439 (xs : List Step) : List Step := a220 (a291 xs)
def a440 (xs : List Step) : List Step := a373 (a115 xs)
def a441 (xs : List Step) : List Step := a51 (a243 xs)
def a442 (xs : List Step) : List Step := a111 (a293 xs)
def a443 (xs : List Step) : List Step := a104 (a105 xs)
def a444 (xs : List Step) : List Step := a377 (a376 xs)
def a445 (xs : List Step) : List Step := a381 (a375 xs)
def a446 (xs : List Step) : List Step := a307 (a380 xs)
def a447 (xs : List Step) : List Step := a315 (a383 xs)
def a448 (xs : List Step) : List Step := a385 (a386 xs)
def a449 (xs : List Step) : List Step := a388 (a378 xs)
def a450 (xs : List Step) : List Step := a332 (a384 xs)
def a451 (xs : List Step) : List Step := a213 (a392 xs)
def a452 (xs : List Step) : List Step := a394 (a387 xs)
def a453 (xs : List Step) : List Step := a389 (a396 xs)
def a454 (xs : List Step) : List Step := a397 (a398 xs)
def a455 (xs : List Step) : List Step := a95 (a393 xs)
def a456 (xs : List Step) : List Step := a401 (a395 xs)
def a457 (xs : List Step) : List Step := a390 (a400 xs)
def a458 (xs : List Step) : List Step := a349 (a402 xs)
def a459 (xs : List Step) : List Step := a408 (a409 xs)
def a460 (xs : List Step) : List Step := a406 (a328 xs)
def a461 (xs : List Step) : List Step := a403 (a410 xs)
def a462 (xs : List Step) : List Step := a259 (a405 xs)
def a463 (xs : List Step) : List Step := a407 (a415 xs)
def a464 (xs : List Step) : List Step := a414 (a399 xs)
def a465 (xs : List Step) : List Step := a422 (a412 xs)
def a466 (xs : List Step) : List Step := a417 (a245 xs)
def a467 (xs : List Step) : List Step := a220 (a324 xs)
def a468 (xs : List Step) : List Step := a424 (a413 xs)
def a469 (xs : List Step) : List Step := a419 (a331 xs)
def a470 (xs : List Step) : List Step := a235 (a253 xs)
def a471 (xs : List Step) : List Step := a425 (a426 xs)
def a472 (xs : List Step) : List Step := a423 (a427 xs)
def a473 (xs : List Step) : List Step := a104 (a295 xs)
def a474 (xs : List Step) : List Step := a421 (a344 xs)
def a475 (xs : List Step) : List Step := a391 (a367 xs)
def a476 (xs : List Step) : List Step := a428 (a148 xs)
def a477 (xs : List Step) : List Step := a429 (a411 xs)
def a478 (xs : List Step) : List Step := a346 (a114 xs)
def a479 (xs : List Step) : List Step := a51 (a309 xs)
def a480 (xs : List Step) : List Step := a420 (a326 xs)
def a481 (xs : List Step) : List Step := a329 (a433 xs)
def a482 (xs : List Step) : List Step := a100 (a316 xs)
def a483 (xs : List Step) : List Step := a404 (a228 xs)
def a484 (xs : List Step) : List Step := a430 (a435 xs)
def a485 (xs : List Step) : List Step := a436 (a323 xs)
def a486 (xs : List Step) : List Step := a432 (a437 xs)
def a487 (xs : List Step) : List Step := a67 (a434 xs)
def a488 (xs : List Step) : List Step := a438 (a219 xs)
def a489 (xs : List Step) : List Step := a103 (a225 xs)
def a490 (xs : List Step) : List Step := a382 (a321 xs)
def a491 (xs : List Step) : List Step := a440 (a180 xs)
def a492 (xs : List Step) : List Step := a299 (a215 xs)
def a493 (xs : List Step) : List Step := a443 (a106 xs)
def a494 (xs : List Step) : List Step := a111 (a175 xs)
def a495 (xs : List Step) : List Step := a379 (a446 xs)
def a496 (xs : List Step) : List Step := a445 (a444 xs)
def a497 (xs : List Step) : List Step := a382 (a447 xs)
def a498 (xs : List Step) : List Step := a450 (a449 xs)
def a499 (xs : List Step) : List Step := a448 (a453 xs)
def a500 (xs : List Step) : List Step := a391 (a451 xs)
def a501 (xs : List Step) : List Step := a456 (a452 xs)
def a502 (xs : List Step) : List Step := a455 (a459 xs)
def a503 (xs : List Step) : List Step := a458 (a416 xs)
def a504 (xs : List Step) : List Step := a465 (a454 xs)
def a505 (xs : List Step) : List Step := a467 (a328 xs)
def a506 (xs : List Step) : List Step := a457 (a470 xs)
def a507 (xs : List Step) : List Step := a461 (a471 xs)
def a508 (xs : List Step) : List Step := a404 (a466 xs)
def a509 (xs : List Step) : List Step := a472 (a117 xs)
def a510 (xs : List Step) : List Step := a107 (a253 xs)
def a511 (xs : List Step) : List Step := a418 (a464 xs)
def a512 (xs : List Step) : List Step := a475 (a312 xs)
def a513 (xs : List Step) : List Step := a390 (a462 xs)
def a514 (xs : List Step) : List Step := a463 (a329 xs)
def a515 (xs : List Step) : List Step := a361 (a469 xs)
def a516 (xs : List Step) : List Step := a478 (a468 xs)
def a517 (xs : List Step) : List Step := a0 (a477 xs)
def a518 (xs : List Step) : List Step := a479 (a378 xs)
def a519 (xs : List Step) : List Step := a480 (a460 xs)
def a520 (xs : List Step) : List Step := a399 (a474 xs)
def a521 (xs : List Step) : List Step := a483 (a327 xs)
def a522 (xs : List Step) : List Step := a420 (a220 xs)
def a523 (xs : List Step) : List Step := a486 (a487 xs)
def a524 (xs : List Step) : List Step := a431 (a384 xs)
def a525 (xs : List Step) : List Step := a225 (a295 xs)
def a526 (xs : List Step) : List Step := a482 (a489 xs)
def a527 (xs : List Step) : List Step := a484 (a235 xs)
def a528 (xs : List Step) : List Step := a421 (a491 xs)
def a529 (xs : List Step) : List Step := a485 (a387 xs)
def a530 (xs : List Step) : List Step := a364 (a411 xs)
def a531 (xs : List Step) : List Step := a222 (a393 xs)
def a532 (xs : List Step) : List Step := a389 (a334 xs)
def a533 (xs : List Step) : List Step := a481 (a442 xs)
def a534 (xs : List Step) : List Step := a495 (a497 xs)
def a535 (xs : List Step) : List Step := a498 (a496 xs)
def a536 (xs : List Step) : List Step := a499 (a357 xs)
def a537 (xs : List Step) : List Step := a330 (a505 xs)
def a538 (xs : List Step) : List Step := a454 (a500 xs)
def a539 (xs : List Step) : List Step := a502 (a473 xs)
def a540 (xs : List Step) : List Step := a476 (a507 xs)
def a541 (xs : List Step) : List Step := a504 (a512 xs)
def a542 (xs : List Step) : List Step := a508 (a506 xs)
def a543 (xs : List Step) : List Step := a457 (a510 xs)
def a544 (xs : List Step) : List Step := a522 (a460 xs)
def a545 (xs : List Step) : List Step := a245 (a513 xs)
def a546 (xs : List Step) : List Step := a295 (a511 xs)
def a547 (xs : List Step) : List Step := a221 (a468 xs)
def a548 (xs : List Step) : List Step := a464 (a516 xs)
def a549 (xs : List Step) : List Step := a411 (a501 xs)
def a550 (xs : List Step) : List Step := a455 (a526 xs)
def a551 (xs : List Step) : List Step := a395 (a452 xs)
def a552 (xs : List Step) : List Step := a490 (a451 xs)
def a553 (xs : List Step) : List Step := a418 (a519 xs)
def a554 (xs : List Step) : List Step := a469 (a514 xs)
def a555 (xs : List Step) : List Step := a520 (a509 xs)
def a556 (xs : List Step) : List Step := a527 (a463 xs)
def a557 (xs : List Step) : List Step := a458 (a324 xs)
def a558 (xs : List Step) : List Step := a448 (a532 xs)
def a559 (xs : List Step) : List Step := a462 (a361 xs)
def a560 (xs : List Step) : List Step := a493 (a503 xs)
def a561 (xs : List Step) : List Step := a524 (a518 xs)
def a562 (xs : List Step) : List Step := a515 (a374 xs)
def a563 (xs : List Step) : List Step := a481 (a494 xs)
def a564 (xs : List Step) : List Step := a496 (a534 xs)
def a565 (xs : List Step) : List Step := a535 (a495 xs)
def a566 (xs : List Step) : List Step := a539 (a503 xs)
def a567 (xs : List Step) : List Step := a499 (a540 xs)
def a568 (xs : List Step) : List Step := a543 (a537 xs)
def a569 (xs : List Step) : List Step := a542 (a544 xs)
def a570 (xs : List Step) : List Step := a504 (a500 xs)
def a571 (xs : List Step) : List Step := a536 (a461 xs)
def a572 (xs : List Step) : List Step := a523 (a541 xs)
def a573 (xs : List Step) : List Step := a498 (a445 xs)
def a574 (xs : List Step) : List Step := a502 (a525 xs)
def a575 (xs : List Step) : List Step := a538 (a550 xs)
def a576 (xs : List Step) : List Step := a528 (a509 xs)
def a577 (xs : List Step) : List Step := a530 (a501 xs)
def a578 (xs : List Step) : List Step := a558 (a545 xs)
def a579 (xs : List Step) : List Step := a511 (a547 xs)
def a580 (xs : List Step) : List Step := a515 (a514 xs)
def a581 (xs : List Step) : List Step := a446 (a497 xs)
def a582 (xs : List Step) : List Step := a200 (a555 xs)
def a583 (xs : List Step) : List Step := a450 (a518 xs)
def a584 (xs : List Step) : List Step := a546 (a460 xs)
def a585 (xs : List Step) : List Step := a462 (a562 xs)
def a586 (xs : List Step) : List Step := a534 (a536 xs)
def a587 (xs : List Step) : List Step := a535 (a379 xs)
def a588 (xs : List Step) : List Step := a449 (a564 xs)
def a589 (xs : List Step) : List Step := a541 (a566 xs)
def a590 (xs : List Step) : List Step := a575 (a295 xs)
def a591 (xs : List Step) : List Step := a565 (a552 xs)
def a592 (xs : List Step) : List Step := a567 (a556 xs)
def a593 (xs : List Step) : List Step := a510 (a537 xs)
def a594 (xs : List Step) : List Step := a502 (a560 xs)
def a595 (xs : List Step) : List Step := a538 (a574 xs)
def a596 (xs : List Step) : List Step := a84 (a500 xs)
def a597 (xs : List Step) : List Step := a521 (a568 xs)
def a598 (xs : List Step) : List Step := a585 (a548 xs)
def a599 (xs : List Step) : List Step := a564 (a448 xs)
def a600 (xs : List Step) : List Step := a551 (a587 xs)
def a601 (xs : List Step) : List Step := a570 (a566 xs)
def a602 (xs : List Step) : List Step := a501 (a535 xs)
def a603 (xs : List Step) : List Step := a452 (a565 xs)
def a604 (xs : List Step) : List Step := a387 (a591 xs)
def a605 (xs : List Step) : List Step := a444 (a586 xs)
def a606 (xs : List Step) : List Step := a492 (a590 xs)
def a607 (xs : List Step) : List Step := a534 (a571 xs)
def a608 (xs : List Step) : List Step := a536 (a507 xs)
def a609 (xs : List Step) : List Step := a497 (a567 xs)
def a610 (xs : List Step) : List Step := a376 (a586 xs)
def a611 (xs : List Step) : List Step := a602 (a606 xs)
end R31
open R31 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row31 : Row := ⟨31, 16, 1541, 690159, [⟨(16,1143312417166712905619354111601418),1000000,a517 (a401 (a337 (a270 (a485 (a38 (a319 (a431 (a311 (a246 (a441 (a301 (a231 (a523 (a465 (a397 (a83 (a84 (a512 (a594 [])))))))))))))))))))⟩,
  ⟨(17,1114673291570264580485708647094789),998152,a517 (a401 (a337 (a270 (a485 (a38 (a319 (a431 (a311 (a246 (a441 (a301 (a231 (a572 (a594 []))))))))))))))⟩,
  ⟨(18,1085846432947124946160886589099433),996292,a517 (a401 (a337 (a270 (a529 (a431 (a311 (a246 (a441 (a301 (a231 (a572 (a594 []))))))))))))⟩,
  ⟨(19,1058620394002677994647712644115034),994535,a517 (a456 (a529 (a431 (a311 (a246 (a441 (a301 (a231 (a572 (a594 []))))))))))⟩,
  ⟨(20,1032818377437345250142598454606345),992870,a517 (a456 (a529 (a431 (a311 (a246 (a441 (a378 (a572 (a594 [])))))))))⟩,
  ⟨(21,1008289600394642446134649957345741),991287,a517 (a456 (a529 (a524 (a441 (a378 (a572 (a594 [])))))))⟩,
  ⟨(22,984940658847545970624289875232360),989780,a517 (a456 (a529 (a524 (a441 (a378 (a572 (a566 [])))))))⟩,
  ⟨(23,962630581839601516876032408107256),988340,a517 (a456 (a529 (a561 (a572 (a566 [])))))⟩,
  ⟨(24,941298210614293816467855403738433),986963,a517 (a501 (a561 (a572 (a566 []))))⟩,
  ⟨(25,920867102815272453145162473955006),985644,a517 (a501 (a561 (a432 (a224 (a294 (a434 (a589 [])))))))⟩,
  ⟨(26,901243952440568016556048751197812),984377,a517 (a501 (a561 (a432 (a375 (a434 (a589 []))))))⟩,
  ⟨(27,882296924833962990600382518943013),983158,a517 (a501 (a561 (a432 (a375 (a434 (a589 []))))))⟩,
  ⟨(28,864115934061549547882635757157892),981984,a517 (a501 (a561 (a432 (a375 (a488 (a589 []))))))⟩,
  ⟨(29,846587181595700089468651967700646),980888,a477 (a501 (a583 (a432 (a375 (a488 (a589 []))))))⟩,
  ⟨(30,829999047144136503547913563643947),979796,a477 (a501 (a583 (a60 (a306 (a375 (a488 (a589 [])))))))⟩,
  ⟨(31,813911036595727601137316272551402),978741,a477 (a501 (a583 (a60 (a306 (a375 (a488 (a589 [])))))))⟩,
  ⟨(32,798691841020414262427705056330930),977754,a2 (a288 (a577 (a583 (a445 (a488 (a589 []))))))⟩,
  ⟨(33,783997294980866278012520882617231),976766,a2 (a288 (a577 (a583 (a445 (a488 (a601 []))))))⟩,
  ⟨(34,769964143567223887238080216239433),975840,a288 (a577 (a583 (a445 (a488 (a601 [])))))⟩,
  ⟨(35,756432982740276450756283845409652),974941,a4 (a577 (a573 (a488 (a601 []))))⟩,
  ⟨(36,743537987075903736413631604065386),974039,a4 (a577 (a573 (a303 (a219 (a601 [])))))⟩,
  ⟨(37,730972218468451910467659624080074),973191,a577 (a573 (a303 (a219 (a601 []))))⟩,
  ⟨(38,719003299926972265575403540660765),972338,a577 (a573 (a377 (a601 [])))⟩,
  ⟨(39,707346823245973950714154062662008),971536,a6 (a285 (a549 (a573 (a377 (a601 [])))))⟩,
  ⟨(40,696216869024342137171136503622103),970728,a6 (a285 (a549 (a573 (a377 (a570 (a574 (a503 [])))))))⟩,
  ⟨(41,685364282098422350016079824746753),969967,a285 (a549 (a573 (a377 (a570 (a574 (a503 []))))))⟩,
  ⟨(42,674971279426887217479503417058780),969199,a285 (a549 (a573 (a377 (a300 (a217 (a412 (a595 (a503 []))))))))⟩,
  ⟨(43,664886520506166941451133315419014),968475,a8 (a549 (a535 (a412 (a595 (a503 [])))))⟩,
  ⟨(44,655096076038421339888263557456819),967743,a8 (a549 (a535 (a412 (a595 (a503 [])))))⟩,
  ⟨(45,645651730532617756264829920763135),967053,a549 (a535 (a412 (a595 (a557 (a232 (a117 []))))))⟩,
  ⟨(46,636457486028152153345060319348196),966354,a549 (a535 (a412 (a595 (a557 (a232 (a117 []))))))⟩,
  ⟨(48,618936885945297170264092324352220),965026,a10 (a282 (a348 (a602 (a492 (a595 (a557 (a232 (a117 []))))))))⟩,
  ⟨(49,610593420776435130732070409149336),964395,a282 (a348 (a611 (a557 (a232 (a117 [])))))⟩,
  ⟨(50,602441087342403587539685598610008),963755,a282 (a348 (a611 (a557 (a232 (a117 [])))))⟩,
  ⟨(52,586845790885274331970778929630986),962534,a12 (a348 (a611 (a557 (a328 []))))⟩,
  ⟨(53,579361014454187306563081451061881),961953,a348 (a611 (a557 (a328 [])))⟩,
  ⟨(55,565005120377110196661670330827023),960802,a14 (a280 (a611 (a510 (a402 (a324 (a328 []))))))⟩,
  ⟨(56,558128898748097372848064298841068),960233,a14 (a280 (a611 (a593 [])))⟩,
  ⟨(58,544857206555703391759371442760272),959145,a280 (a501 (a587 (a590 (a593 []))))⟩,
  ⟨(59,538453609667136918508333230702841),958625,a16 (a501 (a587 (a590 (a593 []))))⟩,
  ⟨(61,526142093669111304549659012274535),957593,a501 (a587 (a538 (a455 (a482 (a400 (a593 []))))))⟩,
  ⟨(62,520174406266983394030214819892327),957081,a501 (a587 (a538 (a455 (a482 (a400 (a593 []))))))⟩,
  ⟨(64,508725581601124858931218325835368),956101,a18 (a277 (a341 (a600 (a538 (a531 (a482 (a400 (a593 []))))))))⟩,
  ⟨(66,497736759403256475483913652652034),955151,a277 (a341 (a600 (a538 (a531 (a482 (a400 (a593 [])))))))⟩,
  ⟨(68,487270071415028018306478201162194),954230,a20 (a341 (a600 (a538 (a531 (a568 [])))))⟩,
  ⟨(69,482204422118716806310184470420735),953789,a341 (a600 (a538 (a531 (a568 []))))⟩,
  ⟨(71,472404452338369637798115230393637),952909,a22 (a275 (a600 (a214 (a305 (a596 (a531 (a568 [])))))))⟩,
  ⟨(73,463008484967055167323426795242889),952054,a275 (a600 (a307 (a305 (a596 (a531 (a568 []))))))⟩,
  ⟨(75,453960775882505338919766314260213),951224,a24 (a600 (a307 (a305 (a596 (a531 (a568 []))))))⟩,
  ⟨(77,445303917324366931355540356380834),950416,a600 (a307 (a305 (a596 (a597 []))))⟩,
  ⟨(79,436978227217421273857950410391225),949629,a26 (a271 (a336 (a603 (a596 (a597 [])))))⟩,
  ⟨(81,428924367467341698645668701198535),948862,a271 (a336 (a603 (a596 (a597 []))))⟩,
  ⟨(84,417442996542317389991677859086485),947742,a28 (a336 (a603 (a244 (a500 (a597 [])))))⟩,
  ⟨(86,410143345134009727602007982145841),947022,a336 (a603 (a244 (a85 (a239 (a321 (a451 (a597 [])))))))⟩,
  ⟨(88,403063589979706414400010521580456),946319,a270 (a603 (a244 (a85 (a239 (a321 (a451 (a597 [])))))))⟩,
  ⟨(91,393024194337914375196983760595997),945302,a30 (a603 (a244 (a85 (a239 (a321 (a451 (a521 (a506 (a537 [])))))))))⟩,
  ⟨(93,386538583035939384973425784756174),944639,a603 (a244 (a85 (a239 (a321 (a451 (a521 (a506 (a537 []))))))))⟩,
  ⟨(95,380296783310471476948322321699599),943990,a529 (a591 (a521 (a506 (a537 []))))⟩,
  ⟨(98,371343464094694990925384801779214),943048,a268 (a323 (a604 (a521 (a506 (a420 (a505 []))))))⟩,
  ⟨(101,362752342377065151730876367020571),942125,a33 (a323 (a604 (a521 (a506 (a420 (a505 []))))))⟩,
  ⟨(103,357288197789582419825093355352753),941540,a323 (a604 (a404 (a417 (a99 (a506 (a420 (a505 [])))))))⟩,
  ⟨(106,349363418589447181660795026407465),940651,a323 (a604 (a404 (a417 (a99 (a506 (a420 (a505 [])))))))⟩,
  ⟨(109,341792916702855801910149030228839),939819,a263 (a604 (a404 (a417 (a99 (a506 (a544 []))))))⟩,
  ⟨(112,334586194078437738522576615879332),938980,a263 (a604 (a569 []))⟩,
  ⟨(115,327621951769316539703790613714646),938194,a604 (a569 [])⟩,
  ⟨(118,321014749964748438972860933415705),937400,a387 (a565 (a382 (a87 (a251 (a451 (a569 []))))))⟩,
  ⟨(121,314609837149497892190307108563551),936655,a319 (a565 (a382 (a87 (a251 (a451 (a569 []))))))⟩,
  ⟨(125,306528283994161294325702114308830),935672,a262 (a565 (a382 (a315 (a451 (a569 [])))))⟩,
  ⟨(128,300742967029080635258205301935248),934941,a262 (a565 (a382 (a315 (a310 (a392 (a569 []))))))⟩,
  ⟨(131,295159196368649733674778130109120),934247,a41 (a565 (a382 (a315 (a310 (a392 (a569 []))))))⟩,
  ⟨(135,288018849643496622710944662767809),933349,a524 (a449 (a496 (a495 (a382 (a315 (a310 (a255 (a312 (a569 [])))))))))⟩,
  ⟨(139,281252666473285218940460285982084),932470,a261 (a384 (a588 (a312 (a569 []))))⟩,
  ⟨(142,276361983952979277268550964293657),931814,a261 (a384 (a588 (a312 (a569 []))))⟩,
  ⟨(146,270127715580987885011929924738591),930979,a44 (a384 (a588 (a312 (a542 (a519 [])))))⟩,
  ⟨(150,264150849235987064221613767046665),930168,a384 (a588 (a312 (a542 (a519 []))))⟩,
  ⟨(154,258450840192770913606187472958965),929378,a46 (a252 (a314 (a588 (a317 (a92 (a248 (a542 (a519 []))))))))⟩,
  ⟨(158,252994994384157335937573306145236),928609,a252 (a314 (a588 (a385 (a248 (a542 (a519 []))))))⟩,
  ⟨(163,246491022332059192925001607451510),927679,a48 (a314 (a588 (a385 (a248 (a542 (a519 []))))))⟩,
  ⟨(167,241530729986460279183119247432129),926954,a314 (a588 (a385 (a248 (a508 (a457 (a553 []))))))⟩,
  ⟨(172,235590549819151047926690012414839),926068,a246 (a588 (a385 (a320 (a94 (a508 (a457 (a553 [])))))))⟩,
  ⟨(176,231048972830777958962604109784173),925388,a50 (a588 (a385 (a320 (a94 (a508 (a457 (a553 [])))))))⟩,
  ⟨(181,225610497596865586929817517042240),924548,a588 (a448 (a508 (a457 (a553 []))))⟩,
  ⟨(186,220397810205093372520555701579091),923732,a518 (a599 (a508 (a457 (a553 []))))⟩,
  ⟨(191,215461337129411391981554817209863),922945,a309 (a378 (a599 (a508 (a513 (a295 (a553 []))))))⟩,
  ⟨(196,210737053405691929506769307157657),922179,a53 (a124 (a378 (a599 (a325 (a466 (a513 (a295 (a553 []))))))))⟩,
  ⟨(201,206177782572268001641723647288491),921426,a124 (a378 (a599 (a325 (a466 (a513 (a295 (a553 [])))))))⟩,
  ⟨(207,200996732193926365248185415058493),920552,a378 (a599 (a325 (a466 (a513 (a295 (a418 (a414 (a258 (a326 (a460 []))))))))))⟩,
  ⟨(212,196849872879835795321287839629813),919846,a55 (a234 (a302 (a599 (a325 (a466 (a513 (a295 (a418 (a414 (a258 (a326 (a460 []))))))))))))⟩,
  ⟨(218,192113586539322398638128414066252),919018,a234 (a302 (a599 (a325 (a466 (a513 (a584 []))))))⟩,
  ⟨(224,187597342321107609309137819412618),918213,a57 (a302 (a599 (a389 (a240 (a545 (a584 []))))))⟩,
  ⟨(230,183266300449501848932516292617666),917430,a302 (a599 (a389 (a240 (a545 (a584 [])))))⟩,
  ⟨(236,179142614004723689019158207451192),916667,a231 (a599 (a389 (a240 (a545 (a177 (a584 []))))))⟩,
  ⟨(243,174566331507283293978336078601837),915805,a59 (a564 (a578 (a177 (a584 []))))⟩,
  ⟨(249,170809708631335656058572889984519),915070,a59 (a564 (a578 (a177 (a584 []))))⟩,
  ⟨(256,166630521646752514115176852732932),914250,a564 (a578 (a177 (a546 (a406 (a232 (a413 []))))))⟩,
  ⟨(263,162654023275556462032580002559490),913471,a306 (a375 (a444 (a534 (a578 (a177 (a546 (a547 [])))))))⟩,
  ⟨(270,158845062088241540850091755409159),912681,a306 (a375 (a444 (a534 (a578 (a177 (a546 (a547 [])))))))⟩,
  ⟨(277,155231042573075868014160266939218),911930,a62 (a130 (a375 (a444 (a534 (a578 (a361 (a229 (a579 []))))))))⟩,
  ⟨(285,151250173422270944936325163625714),911088,a130 (a375 (a444 (a534 (a578 (a361 (a229 (a579 [])))))))⟩,
  ⟨(293,147499363067191729386018779325198),910275,a375 (a444 (a534 (a499 (a513 (a361 (a229 (a579 [])))))))⟩,
  ⟨(300,144367634507708951026506225541902),909584,a64 (a127 (a294 (a605 (a316 (a559 (a229 (a579 [])))))))⟩,
  ⟨(309,140499253224923186847295220400487),908715,a127 (a294 (a605 (a316 (a559 (a229 (a579 []))))))⟩,
  ⟨(317,137244866757492732081348445213334),907966,a294 (a605 (a316 (a559 (a419 (a579 [])))))⟩,
  ⟨(325,134130578819291779502987476037400),907240,a66 (a230 (a605 (a316 (a559 (a419 (a579 []))))))⟩,
  ⟨(334,130788205389852111683389723258193),906439,a230 (a605 (a316 (a559 (a419 (a511 (a516 []))))))⟩,
  ⟨(343,127614534677682718589751257194761),905664,a67 (a605 (a279 (a250 (a559 (a419 (a511 (a516 [])))))))⟩,
  ⟨(353,124233038516323741103742855455973),904821,a605 (a279 (a250 (a559 (a419 (a511 (a516 []))))))⟩,
  ⟨(362,121359685842166792742211861146347),904089,a438 (a298 (a610 (a279 (a250 (a598 [])))))⟩,
  ⟨(372,118307635119458057308167206439906),903294,a227 (a298 (a610 (a347 (a250 (a598 [])))))⟩,
  ⟨(382,115391998628796138965447657460043),902522,a69 (a298 (a610 (a347 (a250 (a598 [])))))⟩,
  ⟨(392,112622664861739869811243996213772),901770,a298 (a610 (a403 (a102 (a598 []))))⟩,
  ⟨(403,109718187280148796459774821623411),900963,a219 (a610 (a403 (a351 (a598 []))))⟩,
  ⟨(414,106953912796137119292954271865795),900183,a71 (a610 (a403 (a351 (a598 []))))⟩,
  ⟨(425,104323868885036638721804114213069),899420,a610 (a403 (a351 (a462 (a515 (a407 (a352 (a548 [])))))))⟩,
  ⟨(436,101819728327271172539079226374195),898680,a218 (a297 (a607 (a103 (a405 (a515 (a407 (a352 (a548 []))))))))⟩,
  ⟨(448,99209585535655390309228837569862),897894,a73 (a297 (a607 (a103 (a405 (a515 (a407 (a352 (a548 []))))))))⟩,
  ⟨(460,96731391547089358619314881107004),897128,a297 (a607 (a103 (a405 (a580 (a399 (a516 []))))))⟩,
  ⟨(473,94182555335457211934307447193349),896321,a217 (a607 (a359 (a225 (a580 (a399 (a516 []))))))⟩,
  ⟨(485,91930244650942017117635966885215),895599,a75 (a607 (a359 (a225 (a580 (a399 (a516 []))))))⟩,
  ⟨(499,89443774099154900776600859157786),894775,a607 (a359 (a225 (a580 (a399 (a421 (a468 []))))))⟩,
  ⟨(512,87246930650685952962323628115601),894034,a216 (a304 (a581 (a571 (a359 (a225 (a580 (a520 (a423 (a413 [])))))))))⟩,
  ⟨(526,84988405017056635636603870926242),893257,a77 (a304 (a581 (a571 (a359 (a225 (a580 (a520 (a423 (a413 [])))))))))⟩,
  ⟨(540,82845517704591845192809302229350),892484,a77 (a304 (a581 (a571 (a425 (a136 (a580 (a520 (a423 (a413 [])))))))))⟩,
  ⟨(555,80663846136865251989049837208234),891695,a304 (a581 (a608 (a554 (a520 (a423 (a413 []))))))⟩,
  ⟨(570,78581090486245051036978920432136),890945,a79 (a581 (a608 (a554 (a520 (a423 (a413 []))))))⟩,
  ⟨(585,76609879423099163292633564971171),890182,a79 (a581 (a608 (a554 (a555 []))))⟩,
  ⟨(601,74609952277418233905227967065302),889408,a581 (a608 (a554 (a582 [])))⟩,
  ⟨(617,72694623025358835232743842375481),888653,a214 (a380 (a497 (a608 (a554 (a582 [])))))⟩,
  ⟨(634,70776926515155005313472884467736),887876,a81 (a380 (a497 (a608 (a201 (a554 (a582 []))))))⟩,
  ⟨(651,68948814206368768940142496484064),887118,a380 (a609 (a201 (a554 (a582 []))))⟩,
  ⟨(668,67200133330066796117298898835209),886380,a305 (a609 (a201 (a554 (a582 []))))⟩,
  ⟨(686,65448471283874689847143581237421),885620,a149 (a212 (a609 (a430 (a370 (a331 (a514 (a582 [])))))))⟩,
  ⟨(705,63684657490870487783610191087515),884840,a212 (a609 (a430 (a370 (a331 (a514 (a582 []))))))⟩,
  ⟨(724,62017309540152731504552597175275),884082,a118 (a609 (a430 (a370 (a331 (a463 (a563 (a326 (a474 (a509 [])))))))))⟩,
  ⟨(744,60347714742000113175799455255545),883304,a609 (a430 (a370 (a331 (a463 (a563 (a439 (a474 (a509 []))))))))⟩,
  ⟨(764,58755978861256593119431138095281),882549,a84 (a308 (a447 (a567 (a430 (a370 (a331 (a463 (a563 (a439 (a474 (a509 [])))))))))))⟩,
  ⟨(784,57248553048920986970150874620185),881814,a308 (a447 (a592 (a563 (a439 (a474 (a509 []))))))⟩,
  ⟨(806,55665348004899823550528274526604),881026,a85 (a239 (a447 (a592 (a563 (a439 (a474 (a509 [])))))))⟩,
  ⟨(827,54238731348603106516932174118585),880297,a239 (a447 (a592 (a563 (a439 (a576 [])))))⟩,
  ⟨(850,52751940055051315446039445949451),879518,a86 (a447 (a592 (a533 (a439 (a576 [])))))⟩,
  ⟨(873,51333247661459167520532166113457),878760,a447 (a592 (a533 (a439 (a576 []))))⟩,
  ⟨(896,49992163471156045550035126848315),878023,a87 (a251 (a383 (a592 (a209 (a533 (a439 (a576 [])))))))⟩,
  ⟨(920,48655885754932644167296865065479),877275,a251 (a383 (a592 (a209 (a533 (a439 (a576 []))))))⟩,
  ⟨(945,47341090770404220036953244762061),876517,a88 (a383 (a592 (a209 (a533 (a144 (a210 (a112 (a291 (a576 [])))))))))⟩,
  ⟨(971,46042245996377778885729472951865),875750,a383 (a567 (a484 (a107 (a211 (a155 (a463 (a209 (a533 (a144 (a210 (a112 (a291 (a576 [])))))))))))))⟩,
  ⟨(997,44802850967980132714762783174226),875003,a213 (a313 (a567 (a484 (a107 (a211 (a155 (a463 (a209 (a533 (a144 (a210 (a112 (a291 (a576 []))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step30 : link row30 state30 state31 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step31 : link row31 state31 state32 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step30
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step31
