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
namespace R28
def a0 (xs : List Step) : List Step := ⟨1,955171,(16,1003863372774110711755813402261887)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,953028,(17,984795221320927994034205457631035)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,951013,(18,963155927096820589322591301505291)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,949111,(19,942662464025924646747585892274319)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,947309,(20,923308207866609147942944171836915)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,945599,(21,904942212806919782239472633023403)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,943971,(22,887438525642240018045399941546243)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,942418,(23,870686654885619749780703511026142)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,940934,(24,854717485046971832567066876476448)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,939512,(25,839429916557418753801129674099191)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,938149,(26,824690999720636766244411022399224)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,936838,(27,810597154899904426288459862558626)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,935577,(28,797014785077889514552918573985676)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,934362,(29,783868035183352494787820764290336)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,933190,(30,771250289962080230636064412068487)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,932057,(31,758979231885777943156358065475691)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,930962,(32,747177138824658084710929429351438)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,929901,(33,735750080490698986958914949777319)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,928874,(34,724616284516000247901794918902112)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,927877,(35,713870538182450217305334269871907)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,926909,(36,703373608984649465364862575798551)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,925969,(37,693228287956538488832612518578396)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,925055,(38,683299989809539511103433982363835)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,924165,(39,673700410486302793967942100048750)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,923299,(40,664295252906041448513153269064280)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,922455,(41,655183368593113692794909242492050)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,921632,(42,646233115853493766709154937794617)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,920829,(43,637564401597180382991055518723533)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,920046,(44,629034935835153769821658150841608)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,918532,(46,612619342488653448929017741941249)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,917086,(48,596918229884287841948929827259391)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,915700,(50,581875482669835751373966267932746)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,914371,(52,567435378748210869514919534421841)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,913726,(53,560395726339284904779110240129959)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,912473,(55,546772314217390142700994888041572)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,911865,(56,540130703544025419913090804250846)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,910680,(58,527234390574541776316133594724884)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,910104,(59,520978326157184574678008216406492)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,908981,(61,508974468034430470598608486248359)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,907366,(64,491963821105755625215247030049336)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,906332,(66,481331855412220981084275102086244)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,905331,(68,471115185421592853169986868418671)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,903884,(71,456613336039869098506201220237847)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,902955,(73,447517284233869490825670170938726)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,902052,(75,438661081021145101362912491006491)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,901173,(77,430293307456467418800248947405885)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,899484,(81,414392384884671631864889334526121)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,898273,(84,403235495636201736203679820112917)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,896727,(88,389293859746282288346136113836789)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,895614,(91,379453661385721169873221081753539)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,894188,(95,367127962206156164443561698398978)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,893159,(98,358402736242412435333045277188731)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,892162,(101,350122273884336417983458045000895)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,890567,(106,337121229436255955566511573876155)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,889647,(109,329813602584068038739457727410271)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,887883,(115,316089000031720589144692802802577)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,886212,(121,303524954037761337547480095394709)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,885146,(125,295700890250353030715903099313311)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,883610,(131,284687158355921473669856921375816)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,881672,(139,271258061745989572174632729797845)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,880069,(146,260556768933810854318873105166100)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,879189,(150,254790479589749688033829257627275)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,877498,(158,244047257742217096718114429363017)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,876486,(163,237755486370242944892177717818297)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,874743,(172,227276504362974649916033317562058)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,873093,(181,217696190056817405662240145900288)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,871355,(191,207948025763495470982740749709663)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,869710,(201,199096406547096683058582710669535)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,868763,(207,194078537322577910582897264480880)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,867099,(218,185597445298427545283412202645869)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,866227,(224,181271793242070171297491962976691)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,864555,(236,173195322006507633633296310644932)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,863619,(243,168766808797838440414228278979395)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,861954,(256,161197862639040711134785317194083)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,859441,(277,150248697333241444632376035461946)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,856905,(300,139835384000740074360664644825457)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,854369,(325,130016077469689266226377361053121)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,852665,(343,123736506964487867003579897253163)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,850105,(372,114786407962731683073401634720592)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,848458,(392,109311248002432609263586122990632)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,846744,(414,103855795434909157759876846394452)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,844272,(448,96382966915521245492549529201459)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,842576,(473,91513312349124669283876080346309)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,840908,(499,86936242315419835575157630435929)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,839268,(526,82623577520235690407318763524060)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,837602,(555,78430668375857275479807973175325)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,834323,(617,70695783962343815907026378185251)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,831054,(686,63640050666242045836758488602235)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,828559,(744,58677208480977990634767576710072)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,826954,(784,55654778741825320256203477272997)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,824482,(850,51270569033510844548578875633608)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,822069,(920,47285253214455887530093123784720)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,819625,(997,43528811164747495088528179148288)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,816372,(555,78430668375857275479807973175325)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,813177,(617,70695783962343815907026378185251)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,809990,(686,63640050666242045836758488602235)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨2,807559,(744,58677208480977990634767576710072)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨2,803585,(850,51270569033510844548578875633608)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨2,801233,(920,47285253214455887530093123784720)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨3,795522,(744,58677208480977990634767576710072)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨3,789291,(920,47285253214455887530093123784720)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨4,783218,(850,51270569033510844548578875633608)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨5,778302,(806,54118775776457843572014411714237)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨6,769286,(920,47285253214455887530093123784720)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨8,761133,(920,47285253214455887530093123784720)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨11,749972,(997,43528811164747495088528179148288)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨19,735523,(997,43528811164747495088528179148288)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,900317,(79,422118137785081170334692124683873)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,882626,(135,277821129714850817395976965824758)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,919280,(45,620762139136134855634735762479193)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,835970,(585,74490248446546400133735950952402)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,908434,(62,503205581658207402149265596218992)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,861093,(263,157371094443371063869437583046082)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨5,774498,(920,47285253214455887530093123784720)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,888753,(112,322789784086181879278202023769292)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,858535,(285,146446533938323342480128297004374)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,855968,(309,136124303523909428945464199857323)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,832667,(651,67043768923069161444057060064596)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,897491,(86,396117631442116094478809738789412)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨3,797917,(686,63640050666242045836758488602235)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,916385,(49,589298573803544067517601511951538)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨3,791608,(850,51270569033510844548578875633608)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,851758,(353,120508890236906307428407968559965)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,887037,(118,309656878690862441792661221366943)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨15,741406,(997,43528811164747495088528179148288)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,891515,(103,344769121092254160185340409306770)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨10,756336,(873,49893813335348072815210569662826)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,904842,(69,466197783310276214598916960554388)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,878332,(154,249302857211974760812634682297221)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,875700,(167,232979742462553247049804709622518)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,894893,(93,373199220600841017883004372060032)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,872212,(186,212736465084138976178590733289437)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,884368,(128,290079280224292626017807135432062)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,880975,(142,266569067697135824479600611887443)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,845122,(436,98897308049566691558985505326279)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨4,785566,(784,55654778741825320256203477272997)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,873999,(176,222891696965320432255535454306986)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,870522,(196,203414802545386826293254094729330)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨1,867995,(212,190155144412967960221383610684671)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨2,805994,(784,55654778741825320256203477272997)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨1,865380,(230,177125698403731746964859810214600)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,817997,(526,82623577520235690407318763524060)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,862839,(249,165191217004025268317481953687262)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨6,766999,(997,43528811164747495088528179148288)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,814782,(585,74490248446546400133735950952402)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,860256,(270,153721745098582861363928026568242)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨2,811563,(651,67043768923069161444057060064596)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨1,830213,(705,61928468342175697571686899664658)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,857655,(293,142844140791555249735155241953308)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,853505,(334,126797517460345284109508354481367)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,826106,(806,54118775776457843572014411714237)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,855158,(317,132996437969951475973930706396552)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,850964,(362,117726118564932970569020467972313)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,847589,(403,106521189351895184720897450914335)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨4,780926,(920,47285253214455887530093123784720)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨3,793981,(784,55654778741825320256203477272997)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,849271,(382,111990071908305318206230648033796)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,823667,(873,49893813335348072815210569662826)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,843446,(460,93980659974141770140948893657498)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,821253,(945,46000764309924282731250295625549)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,845922,(425,101309453557101213527724356515355)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨13,745346,(997,43528811164747495088528179148288)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,841795,(485,89346870248603875010838798397399)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨3,799466,(651,67043768923069161444057060064596)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,772328,(827,52720342226400790115150356712443)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,840107,(512,84807538981011789675682684323351)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,838452,(540,80544408718147485948203237551766)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨8,763367,(850,51270569033510844548578875633608)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,836775,(570,76413959810693380921815261993718)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨4,787091,(744,58677208480977990634767576710072)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,835135,(601,72546706587018370715552479925888)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,833483,(634,68818761626398253921392367528252)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨10,752624,(997,43528811164747495088528179148288)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,831872,(668,65351698875976925161502589600638)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨2,809171,(705,61928468342175697571686899664658)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨1,829396,(724,60301865726253035987976802696642)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨5,776772,(850,51270569033510844548578875633608)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,827746,(764,57125219860303891416043341802715)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,805169,(806,54118775776457843572014411714237)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,825320,(827,52720342226400790115150356712443)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨2,802791,(873,49893813335348072815210569662826)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,822874,(896,48587056594758961774394538751143)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨8,758870,(997,43528811164747495088528179148288)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,820428,(971,44732646316715699734627492987040)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨3,797110,(705,61928468342175697571686899664658)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨17,737978,(997,43528811164747495088528179148288)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,817201,(540,80544408718147485948203237551766)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,815567,(570,76413959810693380921815261993718)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨3,793167,(806,54118775776457843572014411714237)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨2,818814,(512,84807538981011789675682684323351)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,813968,(601,72546706587018370715552479925888)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,812359,(634,68818761626398253921392367528252)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨3,790825,(873,49893813335348072815210569662826)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨8,764871,(806,54118775776457843572014411714237)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨6,770781,(873,49893813335348072815210569662826)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨2,810788,(668,65351698875976925161502589600638)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,808374,(724,60301865726253035987976802696642)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨12,747559,(997,43528811164747495088528179148288)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,806766,(764,57125219860303891416043341802715)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨5,779846,(764,57125219860303891416043341802715)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨4,784761,(806,54118775776457843572014411714237)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,804402,(827,52720342226400790115150356712443)⟩ :: xs
def a202 (xs : List Step) : List Step := a71 (a72 xs)
def a203 (xs : List Step) : List Step := a69 (a70 xs)
def a204 (xs : List Step) : List Step := a73 (a112 xs)
def a205 (xs : List Step) : List Step := a67 (a68 xs)
def a206 (xs : List Step) : List Step := a74 (a115 xs)
def a207 (xs : List Step) : List Step := a75 (a116 xs)
def a208 (xs : List Step) : List Step := a62 (a63 xs)
def a209 (xs : List Step) : List Step := a60 (a61 xs)
def a210 (xs : List Step) : List Step := a77 (a122 xs)
def a211 (xs : List Step) : List Step := a108 (a59 xs)
def a212 (xs : List Step) : List Step := a56 (a57 xs)
def a213 (xs : List Step) : List Step := a97 (a98 xs)
def a214 (xs : List Step) : List Step := a53 (a54 xs)
def a215 (xs : List Step) : List Step := a88 (a89 xs)
def a216 (xs : List Step) : List Step := a51 (a52 xs)
def a217 (xs : List Step) : List Step := a121 (a100 xs)
def a218 (xs : List Step) : List Step := a95 (a96 xs)
def a219 (xs : List Step) : List Step := a48 (a49 xs)
def a220 (xs : List Step) : List Step := a114 (a55 xs)
def a221 (xs : List Step) : List Step := a119 (a99 xs)
def a222 (xs : List Step) : List Step := a46 (a47 xs)
def a223 (xs : List Step) : List Step := a102 (a113 xs)
def a224 (xs : List Step) : List Step := a44 (a45 xs)
def a225 (xs : List Step) : List Step := a134 (a81 xs)
def a226 (xs : List Step) : List Step := a42 (a43 xs)
def a227 (xs : List Step) : List Step := a110 (a86 xs)
def a228 (xs : List Step) : List Step := a84 (a85 xs)
def a229 (xs : List Step) : List Step := a40 (a41 xs)
def a230 (xs : List Step) : List Step := a135 (a101 xs)
def a231 (xs : List Step) : List Step := a124 (a106 xs)
def a232 (xs : List Step) : List Step := a129 (a64 xs)
def a233 (xs : List Step) : List Step := a131 (a66 xs)
def a234 (xs : List Step) : List Step := a117 (a87 xs)
def a235 (xs : List Step) : List Step := a36 (a37 xs)
def a236 (xs : List Step) : List Step := a82 (a83 xs)
def a237 (xs : List Step) : List Step := a34 (a35 xs)
def a238 (xs : List Step) : List Step := a104 (a126 xs)
def a239 (xs : List Step) : List Step := a91 (a92 xs)
def a240 (xs : List Step) : List Step := a103 (a143 xs)
def a241 (xs : List Step) : List Step := a32 (a33 xs)
def a242 (xs : List Step) : List Step := a38 (a111 xs)
def a243 (xs : List Step) : List Step := a136 (a65 xs)
def a244 (xs : List Step) : List Step := a78 (a79 xs)
def a245 (xs : List Step) : List Step := a29 (a30 xs)
def a246 (xs : List Step) : List Step := a27 (a28 xs)
def a247 (xs : List Step) : List Step := a132 (a58 xs)
def a248 (xs : List Step) : List Step := a76 (a149 xs)
def a249 (xs : List Step) : List Step := a25 (a26 xs)
def a250 (xs : List Step) : List Step := a23 (a24 xs)
def a251 (xs : List Step) : List Step := a21 (a22 xs)
def a252 (xs : List Step) : List Step := a153 (a80 xs)
def a253 (xs : List Step) : List Step := a19 (a20 xs)
def a254 (xs : List Step) : List Step := a17 (a18 xs)
def a255 (xs : List Step) : List Step := a130 (a50 xs)
def a256 (xs : List Step) : List Step := a144 (a94 xs)
def a257 (xs : List Step) : List Step := a141 (a93 xs)
def a258 (xs : List Step) : List Step := a15 (a16 xs)
def a259 (xs : List Step) : List Step := a90 (a157 xs)
def a260 (xs : List Step) : List Step := a13 (a14 xs)
def a261 (xs : List Step) : List Step := a120 (a31 xs)
def a262 (xs : List Step) : List Step := a11 (a12 xs)
def a263 (xs : List Step) : List Step := a9 (a10 xs)
def a264 (xs : List Step) : List Step := a7 (a8 xs)
def a265 (xs : List Step) : List Step := a105 (a161 xs)
def a266 (xs : List Step) : List Step := a5 (a6 xs)
def a267 (xs : List Step) : List Step := a3 (a4 xs)
def a268 (xs : List Step) : List Step := a1 (a2 xs)
def a269 (xs : List Step) : List Step := a147 (a175 xs)
def a270 (xs : List Step) : List Step := a139 (a178 xs)
def a271 (xs : List Step) : List Step := a150 (a179 xs)
def a272 (xs : List Step) : List Step := a159 (a183 xs)
def a273 (xs : List Step) : List Step := a155 (a188 xs)
def a274 (xs : List Step) : List Step := a191 (a146 xs)
def a275 (xs : List Step) : List Step := a193 (a167 xs)
def a276 (xs : List Step) : List Step := a164 (a194 xs)
def a277 (xs : List Step) : List Step := a174 (a196 xs)
def a278 (xs : List Step) : List Step := a214 (a220 xs)
def a279 (xs : List Step) : List Step := a107 (a222 xs)
def a280 (xs : List Step) : List Step := a226 (a224 xs)
def a281 (xs : List Step) : List Step := a39 (a229 xs)
def a282 (xs : List Step) : List Step := a128 (a208 xs)
def a283 (xs : List Step) : List Step := a228 (a227 xs)
def a284 (xs : List Step) : List Step := a123 (a212 xs)
def a285 (xs : List Step) : List Step := a237 (a235 xs)
def a286 (xs : List Step) : List Step := a118 (a219 xs)
def a287 (xs : List Step) : List Step := a138 (a203 xs)
def a288 (xs : List Step) : List Step := a140 (a202 xs)
def a289 (xs : List Step) : List Step := a142 (a204 xs)
def a290 (xs : List Step) : List Step := a137 (a205 xs)
def a291 (xs : List Step) : List Step := a90 (a239 xs)
def a292 (xs : List Step) : List Step := a243 (a233 xs)
def a293 (xs : List Step) : List Step := a145 (a206 xs)
def a294 (xs : List Step) : List Step := a216 (a125 xs)
def a295 (xs : List Step) : List Step := a133 (a209 xs)
def a296 (xs : List Step) : List Step := a148 (a207 xs)
def a297 (xs : List Step) : List Step := a244 (a80 xs)
def a298 (xs : List Step) : List Step := a247 (a211 xs)
def a299 (xs : List Step) : List Step := a248 (a210 xs)
def a300 (xs : List Step) : List Step := a249 (a246 xs)
def a301 (xs : List Step) : List Step := a109 (a245 xs)
def a302 (xs : List Step) : List Step := a213 (a221 xs)
def a303 (xs : List Step) : List Step := a251 (a250 xs)
def a304 (xs : List Step) : List Step := a254 (a253 xs)
def a305 (xs : List Step) : List Step := a230 (a154 xs)
def a306 (xs : List Step) : List Step := a152 (a78 xs)
def a307 (xs : List Step) : List Step := a156 (a79 xs)
def a308 (xs : List Step) : List Step := a256 (a146 xs)
def a309 (xs : List Step) : List Step := a94 (a218 xs)
def a310 (xs : List Step) : List Step := a225 (a158 xs)
def a311 (xs : List Step) : List Step := a260 (a258 xs)
def a312 (xs : List Step) : List Step := a261 (a241 xs)
def a313 (xs : List Step) : List Step := a252 (a160 xs)
def a314 (xs : List Step) : List Step := a105 (a231 xs)
def a315 (xs : List Step) : List Step := a82 (a162 xs)
def a316 (xs : List Step) : List Step := a263 (a262 xs)
def a317 (xs : List Step) : List Step := a223 (a103 xs)
def a318 (xs : List Step) : List Step := a83 (a165 xs)
def a319 (xs : List Step) : List Step := a234 (a215 xs)
def a320 (xs : List Step) : List Step := a84 (a166 xs)
def a321 (xs : List Step) : List Step := a266 (a264 xs)
def a322 (xs : List Step) : List Step := a155 (a217 xs)
def a323 (xs : List Step) : List Step := a85 (a168 xs)
def a324 (xs : List Step) : List Step := a81 (a236 xs)
def a325 (xs : List Step) : List Step := a110 (a170 xs)
def a326 (xs : List Step) : List Step := a164 (a240 xs)
def a327 (xs : List Step) : List Step := a86 (a171 xs)
def a328 (xs : List Step) : List Step := a65 (a66 xs)
def a329 (xs : List Step) : List Step := a268 (a267 xs)
def a330 (xs : List Step) : List Step := a117 (a173 xs)
def a331 (xs : List Step) : List Step := a92 (a257 xs)
def a332 (xs : List Step) : List Step := a87 (a269 xs)
def a333 (xs : List Step) : List Step := a102 (a176 xs)
def a334 (xs : List Step) : List Step := a91 (a159 xs)
def a335 (xs : List Step) : List Step := a172 (a265 xs)
def a336 (xs : List Step) : List Step := a88 (a177 xs)
def a337 (xs : List Step) : List Step := a150 (a259 xs)
def a338 (xs : List Step) : List Step := a95 (a174 xs)
def a339 (xs : List Step) : List Step := a89 (a271 xs)
def a340 (xs : List Step) : List Step := a97 (a180 xs)
def a341 (xs : List Step) : List Step := a98 (a163 xs)
def a342 (xs : List Step) : List Step := a96 (a270 xs)
def a343 (xs : List Step) : List Step := a104 (a182 xs)
def a344 (xs : List Step) : List Step := a76 (a77 xs)
def a345 (xs : List Step) : List Step := a119 (a184 xs)
def a346 (xs : List Step) : List Step := a100 (a101 xs)
def a347 (xs : List Step) : List Step := a124 (a185 xs)
def a348 (xs : List Step) : List Step := a167 (a238 xs)
def a349 (xs : List Step) : List Step := a141 (a186 xs)
def a350 (xs : List Step) : List Step := a93 (a187 xs)
def a351 (xs : List Step) : List Step := a99 (a273 xs)
def a352 (xs : List Step) : List Step := a144 (a190 xs)
def a353 (xs : List Step) : List Step := a121 (a192 xs)
def a354 (xs : List Step) : List Step := a74 (a75 xs)
def a355 (xs : List Step) : List Step := a113 (a276 xs)
def a356 (xs : List Step) : List Step := a274 (a195 xs)
def a357 (xs : List Step) : List Step := a197 (a161 xs)
def a358 (xs : List Step) : List Step := a280 (a279 xs)
def a359 (xs : List Step) : List Step := a282 (a232 xs)
def a360 (xs : List Step) : List Step := a278 (a284 xs)
def a361 (xs : List Step) : List Step := a242 (a281 xs)
def a362 (xs : List Step) : List Step := a290 (a287 xs)
def a363 (xs : List Step) : List Step := a288 (a289 xs)
def a364 (xs : List Step) : List Step := a293 (a296 xs)
def a365 (xs : List Step) : List Step := a298 (a295 xs)
def a366 (xs : List Step) : List Step := a151 (a299 xs)
def a367 (xs : List Step) : List Step := a303 (a300 xs)
def a368 (xs : List Step) : List Step := a255 (a294 xs)
def a369 (xs : List Step) : List Step := a306 (a307 xs)
def a370 (xs : List Step) : List Step := a311 (a304 xs)
def a371 (xs : List Step) : List Step := a312 (a285 xs)
def a372 (xs : List Step) : List Step := a313 (a310 xs)
def a373 (xs : List Step) : List Step := a291 (a93 xs)
def a374 (xs : List Step) : List Step := a302 (a217 xs)
def a375 (xs : List Step) : List Step := a238 (a314 xs)
def a376 (xs : List Step) : List Step := a203 (a202 xs)
def a377 (xs : List Step) : List Step := a315 (a318 xs)
def a378 (xs : List Step) : List Step := a283 (a319 xs)
def a379 (xs : List Step) : List Step := a206 (a207 xs)
def a380 (xs : List Step) : List Step := a321 (a316 xs)
def a381 (xs : List Step) : List Step := a320 (a323 xs)
def a382 (xs : List Step) : List Step := a297 (a324 xs)
def a383 (xs : List Step) : List Step := a76 (a210 xs)
def a384 (xs : List Step) : List Step := a218 (a139 xs)
def a385 (xs : List Step) : List Step := a169 (a305 xs)
def a386 (xs : List Step) : List Step := a325 (a327 xs)
def a387 (xs : List Step) : List Step := a328 (a205 xs)
def a388 (xs : List Step) : List Step := a147 (a215 xs)
def a389 (xs : List Step) : List Step := a58 (a211 xs)
def a390 (xs : List Step) : List Step := a331 (a308 xs)
def a391 (xs : List Step) : List Step := a0 (a329 xs)
def a392 (xs : List Step) : List Step := a330 (a332 xs)
def a393 (xs : List Step) : List Step := a209 (a208 xs)
def a394 (xs : List Step) : List Step := a225 (a236 xs)
def a395 (xs : List Step) : List Step := a50 (a216 xs)
def a396 (xs : List Step) : List Step := a223 (a240 xs)
def a397 (xs : List Step) : List Step := a221 (a322 xs)
def a398 (xs : List Step) : List Step := a336 (a339 xs)
def a399 (xs : List Step) : List Step := a104 (a105 xs)
def a400 (xs : List Step) : List Step := a337 (a334 xs)
def a401 (xs : List Step) : List Step := a340 (a341 xs)
def a402 (xs : List Step) : List Step := a259 (a181 xs)
def a403 (xs : List Step) : List Step := a343 (a126 xs)
def a404 (xs : List Step) : List Step := a101 (a317 xs)
def a405 (xs : List Step) : List Step := a91 (a272 xs)
def a406 (xs : List Step) : List Step := a213 (a163 xs)
def a407 (xs : List Step) : List Step := a333 (a113 xs)
def a408 (xs : List Step) : List Step := a338 (a342 xs)
def a409 (xs : List Step) : List Step := a347 (a106 xs)
def a410 (xs : List Step) : List Step := a31 (a241 xs)
def a411 (xs : List Step) : List Step := a326 (a348 xs)
def a412 (xs : List Step) : List Step := a349 (a350 xs)
def a413 (xs : List Step) : List Step := a99 (a346 xs)
def a414 (xs : List Step) : List Step := a335 (a231 xs)
def a415 (xs : List Step) : List Step := a345 (a351 xs)
def a416 (xs : List Step) : List Step := a92 (a189 xs)
def a417 (xs : List Step) : List Step := a352 (a94 xs)
def a418 (xs : List Step) : List Step := a353 (a100 xs)
def a419 (xs : List Step) : List Step := a354 (a344 xs)
def a420 (xs : List Step) : List Step := a214 (a55 xs)
def a421 (xs : List Step) : List Step := a102 (a103 xs)
def a422 (xs : List Step) : List Step := a65 (a233 xs)
def a423 (xs : List Step) : List Step := a356 (a95 xs)
def a424 (xs : List Step) : List Step := a227 (a234 xs)
def a425 (xs : List Step) : List Step := a358 (a286 xs)
def a426 (xs : List Step) : List Step := a292 (a362 xs)
def a427 (xs : List Step) : List Step := a365 (a359 xs)
def a428 (xs : List Step) : List Step := a363 (a364 xs)
def a429 (xs : List Step) : List Step := a367 (a301 xs)
def a430 (xs : List Step) : List Step := a368 (a360 xs)
def a431 (xs : List Step) : List Step := a366 (a369 xs)
def a432 (xs : List Step) : List Step := a371 (a361 xs)
def a433 (xs : List Step) : List Step := a373 (a309 xs)
def a434 (xs : List Step) : List Step := a372 (a377 xs)
def a435 (xs : List Step) : List Step := a380 (a370 xs)
def a436 (xs : List Step) : List Step := a376 (a204 xs)
def a437 (xs : List Step) : List Step := a381 (a386 xs)
def a438 (xs : List Step) : List Step := a379 (a383 xs)
def a439 (xs : List Step) : List Step := a64 (a387 xs)
def a440 (xs : List Step) : List Step := a389 (a393 xs)
def a441 (xs : List Step) : List Step := a234 (a388 xs)
def a442 (xs : List Step) : List Step := a382 (a378 xs)
def a443 (xs : List Step) : List Step := a392 (a398 xs)
def a444 (xs : List Step) : List Step := a399 (a106 xs)
def a445 (xs : List Step) : List Step := a400 (a390 xs)
def a446 (xs : List Step) : List Step := a297 (a394 xs)
def a447 (xs : List Step) : List Step := a374 (a230 xs)
def a448 (xs : List Step) : List Step := a396 (a375 xs)
def a449 (xs : List Step) : List Step := a402 (a405 xs)
def a450 (xs : List Step) : List Step := a406 (a397 xs)
def a451 (xs : List Step) : List Step := a385 (a407 xs)
def a452 (xs : List Step) : List Step := a291 (a257 xs)
def a453 (xs : List Step) : List Step := a410 (a285 xs)
def a454 (xs : List Step) : List Step := a408 (a401 xs)
def a455 (xs : List Step) : List Step := a213 (a413 xs)
def a456 (xs : List Step) : List Step := a308 (a384 xs)
def a457 (xs : List Step) : List Step := a219 (a395 xs)
def a458 (xs : List Step) : List Step := a416 (a412 xs)
def a459 (xs : List Step) : List Step := a87 (a215 xs)
def a460 (xs : List Step) : List Step := a278 (a212 xs)
def a461 (xs : List Step) : List Step := a265 (a231 xs)
def a462 (xs : List Step) : List Step := a403 (a335 xs)
def a463 (xs : List Step) : List Step := a411 (a414 xs)
def a464 (xs : List Step) : List Step := a326 (a167 xs)
def a465 (xs : List Step) : List Step := a415 (a418 xs)
def a466 (xs : List Step) : List Step := a302 (a322 xs)
def a467 (xs : List Step) : List Step := a333 (a355 xs)
def a468 (xs : List Step) : List Step := a240 (a275 xs)
def a469 (xs : List Step) : List Step := a50 (a294 xs)
def a470 (xs : List Step) : List Step := a73 (a419 xs)
def a471 (xs : List Step) : List Step := a422 (a205 xs)
def a472 (xs : List Step) : List Step := a305 (a223 xs)
def a473 (xs : List Step) : List Step := a417 (a423 xs)
def a474 (xs : List Step) : List Step := a38 (a281 xs)
def a475 (xs : List Step) : List Step := a172 (a105 xs)
def a476 (xs : List Step) : List Step := a357 (a409 xs)
def a477 (xs : List Step) : List Step := a236 (a283 xs)
def a478 (xs : List Step) : List Step := a338 (a96 xs)
def a479 (xs : List Step) : List Step := a427 (a426 xs)
def a480 (xs : List Step) : List Step := a428 (a431 xs)
def a481 (xs : List Step) : List Step := a127 (a425 xs)
def a482 (xs : List Step) : List Step := a429 (a432 xs)
def a483 (xs : List Step) : List Step := a434 (a437 xs)
def a484 (xs : List Step) : List Step := a391 (a435 xs)
def a485 (xs : List Step) : List Step := a440 (a439 xs)
def a486 (xs : List Step) : List Step := a442 (a433 xs)
def a487 (xs : List Step) : List Step := a436 (a438 xs)
def a488 (xs : List Step) : List Step := a374 (a404 xs)
def a489 (xs : List Step) : List Step := a443 (a449 xs)
def a490 (xs : List Step) : List Step := a283 (a441 xs)
def a491 (xs : List Step) : List Step := a445 (a384 xs)
def a492 (xs : List Step) : List Step := a446 (a378 xs)
def a493 (xs : List Step) : List Step := a358 (a457 xs)
def a494 (xs : List Step) : List Step := a447 (a448 xs)
def a495 (xs : List Step) : List Step := a452 (a456 xs)
def a496 (xs : List Step) : List Step := a462 (a409 xs)
def a497 (xs : List Step) : List Step := a453 (a361 xs)
def a498 (xs : List Step) : List Step := a451 (a464 xs)
def a499 (xs : List Step) : List Step := a317 (a444 xs)
def a500 (xs : List Step) : List Step := a466 (a305 xs)
def a501 (xs : List Step) : List Step := a420 (a212 xs)
def a502 (xs : List Step) : List Step := a379 (a344 xs)
def a503 (xs : List Step) : List Step := a467 (a468 xs)
def a504 (xs : List Step) : List Step := a469 (a360 xs)
def a505 (xs : List Step) : List Step := a450 (a385 xs)
def a506 (xs : List Step) : List Step := a455 (a421 xs)
def a507 (xs : List Step) : List Step := a395 (a460 xs)
def a508 (xs : List Step) : List Step := a238 (a461 xs)
def a509 (xs : List Step) : List Step := a376 (a470 xs)
def a510 (xs : List Step) : List Step := a209 (a359 xs)
def a511 (xs : List Step) : List Step := a286 (a430 xs)
def a512 (xs : List Step) : List Step := a390 (a454 xs)
def a513 (xs : List Step) : List Step := a458 (a417 xs)
def a514 (xs : List Step) : List Step := a473 (a277 xs)
def a515 (xs : List Step) : List Step := a401 (a465 xs)
def a516 (xs : List Step) : List Step := a252 (a394 xs)
def a517 (xs : List Step) : List Step := a403 (a475 xs)
def a518 (xs : List Step) : List Step := a316 (a370 xs)
def a519 (xs : List Step) : List Step := a424 (a388 xs)
def a520 (xs : List Step) : List Step := a223 (a463 xs)
def a521 (xs : List Step) : List Step := a478 (a139 xs)
def a522 (xs : List Step) : List Step := a481 (a430 xs)
def a523 (xs : List Step) : List Step := a479 (a480 xs)
def a524 (xs : List Step) : List Step := a483 (a489 xs)
def a525 (xs : List Step) : List Step := a486 (a488 xs)
def a526 (xs : List Step) : List Step := a484 (a429 xs)
def a527 (xs : List Step) : List Step := a485 (a436 xs)
def a528 (xs : List Step) : List Step := a459 (a433 xs)
def a529 (xs : List Step) : List Step := a482 (a425 xs)
def a530 (xs : List Step) : List Step := a447 (a317 xs)
def a531 (xs : List Step) : List Step := a382 (a283 xs)
def a532 (xs : List Step) : List Step := a497 (a493 xs)
def a533 (xs : List Step) : List Step := a495 (a494 xs)
def a534 (xs : List Step) : List Step := a498 (a496 xs)
def a535 (xs : List Step) : List Step := a455 (a499 xs)
def a536 (xs : List Step) : List Step := a438 (a492 xs)
def a537 (xs : List Step) : List Step := a490 (a150 xs)
def a538 (xs : List Step) : List Step := a506 (a444 xs)
def a539 (xs : List Step) : List Step := a500 (a448 xs)
def a540 (xs : List Step) : List Step := a441 (a491 xs)
def a541 (xs : List Step) : List Step := a451 (a463 xs)
def a542 (xs : List Step) : List Step := a471 (a487 xs)
def a543 (xs : List Step) : List Step := a301 (a432 xs)
def a544 (xs : List Step) : List Step := a450 (a472 xs)
def a545 (xs : List Step) : List Step := a458 (a514 xs)
def a546 (xs : List Step) : List Step := a453 (a474 xs)
def a547 (xs : List Step) : List Step := a428 (a366 xs)
def a548 (xs : List Step) : List Step := a411 (a461 xs)
def a549 (xs : List Step) : List Step := a359 (a426 xs)
def a550 (xs : List Step) : List Step := a385 (a503 xs)
def a551 (xs : List Step) : List Step := a517 (a476 xs)
def a552 (xs : List Step) : List Step := a505 (a520 xs)
def a553 (xs : List Step) : List Step := a445 (a521 xs)
def a554 (xs : List Step) : List Step := a512 (a397 xs)
def a555 (xs : List Step) : List Step := a308 (a454 xs)
def a556 (xs : List Step) : List Step := a482 (a522 xs)
def a557 (xs : List Step) : List Step := a480 (a524 xs)
def a558 (xs : List Step) : List Step := a487 (a525 xs)
def a559 (xs : List Step) : List Step := a523 (a483 xs)
def a560 (xs : List Step) : List Step := a484 (a529 xs)
def a561 (xs : List Step) : List Step := a530 (a375 xs)
def a562 (xs : List Step) : List Step := a531 (a528 xs)
def a563 (xs : List Step) : List Step := a526 (a532 xs)
def a564 (xs : List Step) : List Step := a527 (a502 xs)
def a565 (xs : List Step) : List Step := a479 (a363 xs)
def a566 (xs : List Step) : List Step := a491 (a544 xs)
def a567 (xs : List Step) : List Step := a492 (a433 xs)
def a568 (xs : List Step) : List Step := a204 (a536 xs)
def a569 (xs : List Step) : List Step := a516 (a537 xs)
def a570 (xs : List Step) : List Step := a450 (a541 xs)
def a571 (xs : List Step) : List Step := a454 (a465 xs)
def a572 (xs : List Step) : List Step := a522 (a523 xs)
def a573 (xs : List Step) : List Step := a485 (a558 xs)
def a574 (xs : List Step) : List Step := a435 (a556 xs)
def a575 (xs : List Step) : List Step := a557 (a513 xs)
def a576 (xs : List Step) : List Step := a562 (a535 xs)
def a577 (xs : List Step) : List Step := a563 (a460 xs)
def a578 (xs : List Step) : List Step := a564 (a486 xs)
def a579 (xs : List Step) : List Step := a479 (a547 xs)
def a580 (xs : List Step) : List Step := a560 (a507 xs)
def a581 (xs : List Step) : List Step := a139 (a561 xs)
def a582 (xs : List Step) : List Step := a559 (a392 xs)
def a583 (xs : List Step) : List Step := a556 (a565 xs)
def a584 (xs : List Step) : List Step := a543 (a522 xs)
def a585 (xs : List Step) : List Step := a361 (a572 xs)
def a586 (xs : List Step) : List Step := a523 (a434 xs)
def a587 (xs : List Step) : List Step := a558 (a375 xs)
def a588 (xs : List Step) : List Step := a549 (a557 xs)
def a589 (xs : List Step) : List Step := a556 (a479 xs)
def a590 (xs : List Step) : List Step := a511 (a586 xs)
def a591 (xs : List Step) : List Step := a304 (a583 xs)
def a592 (xs : List Step) : List Step := a584 (a579 xs)
end R28
open R28 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row28 : Row := ⟨28, 8, 4299, 733313, [⟨(16,9880990276302807910947753914824982015),1000000,a484 (a367 (a245 (a546 (a280 (a222 (a457 (a501 (a58 (a59 (a393 (a439 (a509 (a382 (a228 (a86 (a528 (a538 [])))))))))))))))))⟩,
  ⟨(17,9708225389848383457454578428295711263),998279,a484 (a367 (a245 (a546 (a280 (a222 (a457 (a501 (a58 (a59 (a393 (a439 (a509 (a382 (a228 (a86 (a528 (a538 [])))))))))))))))))⟩,
  ⟨(18,9504098586250739928749407613071789886),996239,a484 (a367 (a245 (a546 (a493 (a501 (a58 (a59 (a393 (a439 (a509 (a382 (a228 (a86 (a528 (a538 [])))))))))))))))⟩,
  ⟨(19,9311400306542582152195018224621198689),994313,a484 (a367 (a245 (a546 (a493 (a501 (a485 (a509 (a382 (a228 (a86 (a528 (a538 []))))))))))))⟩,
  ⟨(20,9128919365571781434124415860421837010),992489,a526 (a546 (a493 (a501 (a485 (a509 (a382 (a228 (a86 (a528 (a538 []))))))))))⟩,
  ⟨(21,8955669486011127320594107981425677225),990757,a526 (a546 (a493 (a501 (a485 (a509 (a562 (a538 [])))))))⟩,
  ⟨(22,8790132415840676464225574351392692059),989108,a526 (a546 (a493 (a501 (a485 (a509 (a562 (a538 [])))))))⟩,
  ⟨(23,8632839631605527961464675718786377417),987535,a563 (a501 (a485 (a509 (a562 (a538 [])))))⟩,
  ⟨(24,8482471818731483870632912382333183722),986031,a563 (a501 (a527 (a419 (a562 (a538 [])))))⟩,
  ⟨(25,8338515070062771228793956833217062370),984591,a563 (a501 (a527 (a419 (a576 []))))⟩,
  ⟨(26,8199680765608111717358127839684243398),983208,a563 (a501 (a527 (a419 (a576 []))))⟩,
  ⟨(27,8066966759798178654174891544218289126),981880,a577 (a527 (a419 (a576 [])))⟩,
  ⟨(28,7939171604604714938232946416956403658),980601,a577 (a527 (a206 (a75 (a344 (a576 [])))))⟩,
  ⟨(29,7815495637078944498544630205797739180),979369,a577 (a527 (a206 (a75 (a344 (a576 [])))))⟩,
  ⟨(30,7696708622837383164163642429064754543),978180,a577 (a564 (a576 []))⟩,
  ⟨(31,7581364721305637843382899469144863727),977031,a577 (a564 (a576 []))⟩,
  ⟨(32,7470399156333764713651397243587735063),975920,a577 (a578 (a535 []))⟩,
  ⟨(33,7362383457423270401066471721504356022),974844,a577 (a578 (a535 []))⟩,
  ⟨(34,7258214126589544857469915461119736326),973801,a526 (a497 (a425 (a507 (a578 (a535 [])))))⟩,
  ⟨(35,7157152472457438215827651373365365872),972789,a526 (a497 (a425 (a507 (a578 (a302 (a346 (a499 [])))))))⟩,
  ⟨(36,7058573089251020543933230497263248569),971807,a526 (a497 (a425 (a507 (a578 (a302 (a346 (a499 [])))))))⟩,
  ⟨(37,6963224495839565923922219147952955679),970852,a580 (a578 (a302 (a346 (a499 []))))⟩,
  ⟨(38,6870065974846128449871279664223052566),969924,a580 (a578 (a302 (a346 (a499 []))))⟩,
  ⟨(39,6779937063155152289325408155090022424),969021,a580 (a564 (a525 (a444 [])))⟩,
  ⟨(40,6691597086351030546690896575690976368),968141,a580 (a564 (a525 (a444 [])))⟩,
  ⟨(41,6605984638109279486051246860256137595),967283,a580 (a573 (a444 []))⟩,
  ⟨(42,6522061660145363830548460859827043841),966447,a580 (a573 (a444 []))⟩,
  ⟨(43,6440665169752648749888328809459724859),965631,a560 (a395 (a360 (a573 (a444 []))))⟩,
  ⟨(44,6360757645279829537232566062639678653),964835,a560 (a395 (a360 (a573 (a444 []))))⟩,
  ⟨(45,6282657074878003723857963779943703845),964057,a560 (a395 (a360 (a573 (a444 []))))⟩,
  ⟨(46,6206757973442593186268954528659997398),963296,a560 (a395 (a360 (a573 (a104 (a314 [])))))⟩,
  ⟨(48,6059584489897664584408512602839634611),961825,a560 (a504 (a573 (a104 (a314 []))))⟩,
  ⟨(49,5988109417756147901731498688598588256),961113,a560 (a504 (a573 (a104 (a314 []))))⟩,
  ⟨(50,5918611284393254302857009537900451864),960416,a560 (a504 (a573 (a375 [])))⟩,
  ⟨(52,5782788570056917123556447984574418553),959063,a560 (a504 (a573 (a375 [])))⟩,
  ⟨(53,5717403812274458368842200425087517621),958407,a484 (a482 (a481 (a504 (a573 (a375 [])))))⟩,
  ⟨(55,5589861637120317484906234601975588311),957132,a484 (a482 (a481 (a504 (a389 (a209 (a282 (a439 (a587 []))))))))⟩,
  ⟨(56,5527622108008322620777374171035351317),956512,a484 (a482 (a481 (a504 (a389 (a209 (a282 (a439 (a587 []))))))))⟩,
  ⟨(58,5408347527298350024021144802421439720),955320,a329 (a435 (a482 (a481 (a504 (a389 (a510 (a387 (a587 []))))))))⟩,
  ⟨(59,5350540047806811550771336942058497966),954733,a329 (a435 (a482 (a481 (a504 (a389 (a510 (a387 (a587 []))))))))⟩,
  ⟨(61,5238607028747308879992332081665340281),953602,a2 (a267 (a574 (a389 (a510 (a387 (a587 []))))))⟩,
  ⟨(62,5184959243608015973167063746171495572),953045,a2 (a267 (a574 (a389 (a510 (a387 (a587 []))))))⟩,
  ⟨(64,5080686055836740267915452455251248530),951958,a2 (a267 (a574 (a389 (a510 (a542 (a525 (a375 [])))))))⟩,
  ⟨(66,4981370385912007807040491322993318660),950918,a267 (a574 (a298 (a510 (a542 (a525 (a375 []))))))⟩,
  ⟨(68,4885218814581363493072237561981338122),949898,a267 (a574 (a298 (a510 (a542 (a525 (a375 []))))))⟩,
  ⟨(69,4839374683961814844635562411341906174),949411,a4 (a574 (a427 (a542 (a525 (a375 [])))))⟩,
  ⟨(71,4749352133694820452711125354587806961),948436,a4 (a574 (a427 (a542 (a525 (a375 [])))))⟩,
  ⟨(73,4663201128823120215479478028477214985),947500,a574 (a427 (a542 (a567 (a488 (a375 [])))))⟩,
  ⟨(75,4579946445244883595513446546239061909),946580,a574 (a427 (a542 (a567 (a488 (a375 [])))))⟩,
  ⟨(77,4500290134373476998135749827503527597),945695,a6 (a264 (a518 (a556 (a427 (a542 (a567 (a561 [])))))))⟩,
  ⟨(79,4423380784504030517742536663540308162),944824,a6 (a264 (a518 (a556 (a427 (a292 (a205 (a487 (a567 (a561 [])))))))))⟩,
  ⟨(81,4349096074088781778801836964013147058),943985,a264 (a518 (a556 (a427 (a292 (a205 (a487 (a567 (a561 []))))))))⟩,
  ⟨(84,4242521738606659234527236306499974627),942761,a8 (a518 (a556 (a427 (a292 (a290 (a487 (a567 (a561 []))))))))⟩,
  ⟨(86,4174400755048415579471641076444801722),941964,a8 (a518 (a556 (a427 (a292 (a290 (a487 (a567 (a561 []))))))))⟩,
  ⟨(88,4108801809976734829396733508136352295),941195,a518 (a589 (a202 (a568 (a433 (a561 [])))))⟩,
  ⟨(91,4014057999833849960074306789748648279),940070,a10 (a262 (a370 (a589 (a202 (a568 (a433 (a581 [])))))))⟩,
  ⟨(93,3953443211354383157755342579602305315),939335,a10 (a262 (a370 (a589 (a202 (a568 (a433 (a581 [])))))))⟩,
  ⟨(95,3894797165994545048273586592991451897),938626,a262 (a370 (a589 (a288 (a568 (a433 (a581 []))))))⟩,
  ⟨(98,3810082444200674527321073572971929858),937577,a262 (a370 (a589 (a288 (a568 (a452 (a309 (a581 [])))))))⟩,
  ⟨(101,3728897588005295214471992687450634922),936569,a12 (a370 (a589 (a288 (a568 (a452 (a309 (a581 [])))))))⟩,
  ⟨(103,3676949620906334358165218648014348215),935917,a370 (a583 (a536 (a452 (a309 (a581 [])))))⟩,
  ⟨(106,3601555941851437586429807747866340799),934959,a14 (a258 (a591 (a536 (a452 (a309 (a139 (a494 [])))))))⟩,
  ⟨(109,3529212664652994460796144906014316719),934021,a14 (a258 (a591 (a536 (a452 (a309 (a139 (a494 [])))))))⟩,
  ⟨(112,3460025597003368312920761766608841535),933117,a258 (a591 (a536 (a452 (a256 (a384 (a494 []))))))⟩,
  ⟨(115,3393525664296630648704564701104886120),932238,a16 (a591 (a293 (a207 (a383 (a492 (a452 (a256 (a384 (a494 [])))))))))⟩,
  ⟨(118,3329220268442371102537396718964676154),931382,a591 (a293 (a207 (a383 (a492 (a452 (a256 (a384 (a494 []))))))))⟩,
  ⟨(121,3267691941744478335862356857900393971),930542,a591 (a293 (a207 (a383 (a492 (a533 [])))))⟩,
  ⟨(125,3189050168879157351010709302782942749),929461,a18 (a253 (a583 (a293 (a207 (a383 (a446 (a490 (a533 []))))))))⟩,
  ⟨(128,3132434148872023723152135154146561982),928675,a253 (a583 (a293 (a207 (a383 (a446 (a490 (a533 [])))))))⟩,
  ⟨(131,3078034594418787022790296918011786148),927908,a20 (a589 (a428 (a383 (a446 (a490 (a533 []))))))⟩,
  ⟨(135,3008288684135815722903456560812609132),926911,a589 (a428 (a299 (a446 (a490 (a533 [])))))⟩,
  ⟨(139,2941462131616053236200922981300670530),925945,a22 (a250 (a300 (a584 (a479 (a428 (a299 (a446 (a490 (a533 [])))))))))⟩,
  ⟨(142,2893465067029068331909419922068884779),925240,a250 (a300 (a584 (a479 (a428 (a299 (a446 (a537 (a533 []))))))))⟩,
  ⟨(146,2831822505309390248184338358595470842),924322,a24 (a300 (a592 (a446 (a537 (a533 [])))))⟩,
  ⟨(150,2772488461517751133969142545200379855),923429,a300 (a592 (a446 (a537 (a533 []))))⟩,
  ⟨(154,2715861182381503177795335903048798188),922561,a26 (a246 (a592 (a152 (a446 (a537 (a533 []))))))⟩,
  ⟨(158,2661514112073577805731304171370921543),921716,a246 (a592 (a152 (a244 (a569 (a533 [])))))⟩,
  ⟨(163,2596546407276279929636526155517676388),920690,a28 (a592 (a152 (a244 (a569 (a495 (a374 (a305 (a448 []))))))))⟩,
  ⟨(167,2546573038152459458366406041959022488),919892,a592 (a152 (a244 (a569 (a495 (a374 (a305 (a448 [])))))))⟩,
  ⟨(172,2487137719104823608956563192781229266),918932,a30 (a432 (a522 (a579 (a152 (a244 (a569 (a495 (a539 []))))))))⟩,
  ⟨(176,2441995347547367516894261079298115427),918172,a30 (a432 (a572 (a569 (a495 (a539 [])))))⟩,
  ⟨(181,2387041005368770104160084857513757437),917252,a432 (a572 (a569 (a495 (a539 []))))⟩,
  ⟨(186,2334734875506024793799363717679918084),916359,a497 (a572 (a516 (a490 (a337 (a239 (a257 (a456 (a539 []))))))))⟩,
  ⟨(191,2285071862552329346298617456295714968),915494,a241 (a285 (a585 (a252 (a310 (a477 (a441 (a337 (a239 (a257 (a456 (a539 [])))))))))))⟩,
  ⟨(196,2236953706602668681575136399200942855),914648,a33 (a285 (a585 (a252 (a310 (a477 (a441 (a337 (a239 (a257 (a456 (a539 [])))))))))))⟩,
  ⟨(201,2191222458233225328684933359310995869),913828,a285 (a585 (a252 (a310 (a477 (a540 (a539 []))))))⟩,
  ⟨(207,2138637470662039084016050305584294421),912866,a35 (a235 (a585 (a372 (a477 (a540 (a539 []))))))⟩,
  ⟨(212,2096635876473681573620480778742758113),912091,a235 (a585 (a372 (a477 (a540 (a539 [])))))⟩,
  ⟨(218,2048590072245217287846145086224737417),911176,a235 (a585 (a372 (a477 (a540 (a500 (a396 (a508 [])))))))⟩,
  ⟨(224,2002705643677533386259017877026410827),910298,a585 (a372 (a315 (a83 (a490 (a491 (a500 (a396 (a508 []))))))))⟩,
  ⟨(230,1958679352192555150552238242965927773),909433,a585 (a372 (a315 (a83 (a490 (a491 (a500 (a396 (a508 []))))))))⟩,
  ⟨(236,1916798480575779024478718311404892483),908602,a281 (a572 (a372 (a315 (a83 (a490 (a491 (a450 (a305 (a396 (a508 []))))))))))⟩,
  ⟨(243,1870163799472541249062066599785839044),907654,a229 (a572 (a372 (a315 (a83 (a490 (a566 (a326 (a508 []))))))))⟩,
  ⟨(249,1831849783781728458967758301659774022),906858,a229 (a572 (a372 (a315 (a83 (a490 (a566 (a326 (a508 []))))))))⟩,
  ⟨(256,1789347116243157741278010428351728719),905961,a41 (a572 (a434 (a490 (a566 (a326 (a508 []))))))⟩,
  ⟨(263,1748626267950760934242025188092744921),905092,a425 (a430 (a586 (a320 (a85 (a519 (a566 (a326 (a508 []))))))))⟩,
  ⟨(270,1709683791836761066812671607740843206),904244,a43 (a224 (a279 (a590 (a320 (a85 (a519 (a566 (a326 (a508 [])))))))))⟩,
  ⟨(277,1672619699211419974827375960550305491),903412,a43 (a224 (a279 (a590 (a320 (a85 (a519 (a566 (a548 []))))))))⟩,
  ⟨(285,1632207977477997315579982745534313995),902494,a224 (a279 (a590 (a381 (a519 (a566 (a548 []))))))⟩,
  ⟨(293,1593510251856287555386736381898246034),901601,a45 (a279 (a590 (a381 (a519 (a566 (a548 []))))))⟩,
  ⟨(300,1561374115619996514087302457953602599),900842,a279 (a590 (a381 (a519 (a491 (a505 (a223 (a548 [])))))))⟩,
  ⟨(309,1521802469513478140425138017398231546),899899,a47 (a590 (a381 (a325 (a86 (a540 (a505 (a223 (a548 []))))))))⟩,
  ⟨(317,1488454894024364256841093696274893310),899072,a47 (a590 (a381 (a325 (a86 (a540 (a505 (a223 (a548 []))))))))⟩,
  ⟨(325,1456428650662041439196873384311866423),898272,a511 (a559 (a540 (a505 (a223 (a548 [])))))⟩,
  ⟨(334,1421980897184108208083489732974260180),897395,a219 (a430 (a559 (a540 (a552 []))))⟩,
  ⟨(343,1389146512876571093153517192658069817),896544,a49 (a430 (a559 (a540 (a552 []))))⟩,
  ⟨(353,1354402020671522219553274466544613279),895623,a430 (a559 (a330 (a87 (a388 (a491 (a552 []))))))⟩,
  ⟨(362,1324572056595555104890684345007972562),894817,a504 (a559 (a330 (a87 (a388 (a553 (a552 []))))))⟩,
  ⟨(372,1292979521818761373895870878854482345),893948,a294 (a360 (a559 (a330 (a87 (a388 (a553 (a552 [])))))))⟩,
  ⟨(382,1262934890307997650378267574063927471),893102,a52 (a125 (a360 (a582 (a215 (a553 (a552 []))))))⟩,
  ⟨(392,1234172452561365190695879373654845600),892277,a125 (a360 (a582 (a215 (a553 (a570 [])))))⟩,
  ⟨(403,1203978252562555285152997719886469220),891396,a360 (a582 (a215 (a553 (a570 []))))⟩,
  ⟨(414,1175311963588865717478490461941996202),890539,a54 (a220 (a284 (a582 (a336 (a89 (a553 (a570 [])))))))⟩,
  ⟨(425,1147963950820306383564925131698534175),889705,a220 (a284 (a582 (a336 (a89 (a445 (a408 (a570 [])))))))⟩,
  ⟨(436,1121769152493642374953572200760223391),888894,a55 (a284 (a582 (a336 (a89 (a445 (a408 (a570 [])))))))⟩,
  ⟨(448,1094615203762064628512174944609763812),888032,a284 (a559 (a443 (a259 (a334 (a390 (a408 (a570 [])))))))⟩,
  ⟨(460,1068744563982560297476893434573508955),887194,a212 (a559 (a443 (a259 (a334 (a554 (a541 []))))))⟩,
  ⟨(473,1042089654054990161434879130757444945),886312,a57 (a559 (a443 (a402 (a334 (a554 (a541 []))))))⟩,
  ⟨(485,1018496270167901568048043215150915827),885519,a559 (a443 (a402 (a334 (a554 (a541 [])))))⟩,
  ⟨(499,992418730614931501367853536333052551),884619,a389 (a295 (a549 (a480 (a483 (a443 (a402 (a334 (a554 (a498 (a403 (a414 [])))))))))))⟩,
  ⟨(512,969373827218737671006717442074131075),883808,a211 (a295 (a588 (a554 (a498 (a403 (a414 []))))))⟩,
  ⟨(526,945590344025801682342093264292643661),882957,a59 (a295 (a588 (a554 (a498 (a403 (a414 []))))))⟩,
  ⟨(540,923054880566452370339332024414981751),882123,a59 (a295 (a588 (a512 (a345 (a99 (a322 (a498 (a403 (a414 [])))))))))⟩,
  ⟨(555,900008011569267588594790622783673122),881265,a510 (a426 (a557 (a512 (a345 (a99 (a322 (a534 [])))))))⟩,
  ⟨(570,878092634464476320846177809134737323),880426,a61 (a588 (a92 (a349 (a93 (a555 (a345 (a99 (a322 (a534 [])))))))))⟩,
  ⟨(585,857148857042198896489797044157775318),879604,a61 (a588 (a92 (a349 (a93 (a555 (a345 (a99 (a322 (a534 [])))))))))⟩,
  ⟨(601,835946422495491138096800648590912519),878757,a588 (a92 (a412 (a555 (a345 (a99 (a322 (a534 [])))))))⟩,
  ⟨(617,815727567934304466051997687527035988),877932,a208 (a232 (a426 (a557 (a92 (a412 (a555 (a415 (a217 (a534 [])))))))))⟩,
  ⟨(634,795370549550126082591271785930798688),877081,a63 (a232 (a426 (a557 (a458 (a555 (a415 (a217 (a534 []))))))))⟩,
  ⟨(651,775827916960777018372733912338841316),876252,a232 (a426 (a557 (a458 (a555 (a415 (a217 (a534 [])))))))⟩,
  ⟨(668,757359004315454167652361995619985660),875447,a64 (a426 (a575 (a146 (a454 (a415 (a217 (a534 [])))))))⟩,
  ⟨(686,738629319881239936231122687170169495),874615,a426 (a575 (a274 (a454 (a415 (a217 (a534 []))))))⟩,
  ⟨(705,719868301986786993314731332547189241),873762,a422 (a362 (a575 (a274 (a571 (a534 [])))))⟩,
  ⟨(724,701958328066283770270836581843906337),872933,a233 (a362 (a575 (a274 (a571 (a534 [])))))⟩,
  ⟨(744,684081467385313357334060263578576115),872084,a66 (a362 (a575 (a274 (a571 (a451 (a326 (a275 (a496 []))))))))⟩,
  ⟨(764,667068914256898672427092955544697870),871258,a362 (a575 (a274 (a571 (a550 (a496 [])))))⟩,
  ⟨(784,650860281180491178854769901044075446),870454,a205 (a287 (a575 (a356 (a571 (a550 (a496 []))))))⟩,
  ⟨(806,633854558389309189437879902468050931),869594,a68 (a287 (a575 (a356 (a571 (a550 (a496 []))))))⟩,
  ⟨(827,618464517965343516653761034437464590),868796,a287 (a557 (a545 (a342 (a515 (a550 (a496 []))))))⟩,
  ⟨(850,602422197342842865224055572260513246),867945,a203 (a557 (a545 (a342 (a515 (a550 (a551 []))))))⟩,
  ⟨(873,587115379857476197769438764091189782),867118,a70 (a557 (a545 (a342 (a515 (a550 (a551 []))))))⟩,
  ⟨(896,572593868695654571615443217786579379),866313,a557 (a545 (a96 (a198 (a270 (a515 (a550 (a551 [])))))))⟩,
  ⟨(920,558163445755069507947101113923691226),865495,a202 (a289 (a364 (a431 (a524 (a545 (a96 (a198 (a270 (a515 (a385 (a199 (a503 (a551 [])))))))))))))⟩,
  ⟨(945,543882100223544530855542231229141977),864667,a72 (a289 (a364 (a431 (a524 (a545 (a96 (a198 (a270 (a515 (a169 (a135 (a200 (a101 (a154 (a199 (a503 (a551 [])))))))))))))))))⟩,
  ⟨(971,529705940538618072256695720190738035),863829,a289 (a364 (a431 (a524 (a545 (a96 (a198 (a270 (a515 (a169 (a135 (a200 (a101 (a154 (a199 (a503 (a551 []))))))))))))))))⟩,
  ⟨(997,516291136393893902143728464435464224),863015,a204 (a364 (a431 (a524 (a545 (a96 (a198 (a270 (a201 (a515 (a169 (a135 (a200 (a101 (a154 (a199 (a503 (a551 [])))))))))))))))))⟩]⟩

namespace R29
def a0 (xs : List Step) : List Step := ⟨1,955538,(16,1143312417166712905619354111601418)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,953472,(17,1114673291570264580485708647094789)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,951527,(18,1085846432947124946160886589099433)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,949692,(19,1058620394002677994647712644115034)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,947954,(20,1032818377437345250142598454606345)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,946303,(21,1008289600394642446134649957345741)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,944732,(22,984940658847545970624289875232360)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,943234,(23,962630581839601516876032408107256)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,941801,(24,941298210614293816467855403738433)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,940429,(25,920867102815272453145162473955006)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,939113,(26,901243952440568016556048751197812)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,937848,(27,882296924833962990600382518943013)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,936630,(28,864115934061549547882635757157892)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,935457,(29,846587181595700089468651967700646)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,934325,(30,829999047144136503547913563643947)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,933232,(31,813911036595727601137316272551402)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,932174,(32,798691841020414262427705056330930)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,931150,(33,783997294980866278012520882617231)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,930158,(34,769964143567223887238080216239433)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,929196,(35,756432982740276450756283845409652)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,928261,(36,743537987075903736413631604065386)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,927353,(37,730972218468451910467659624080074)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,926470,(38,719003299926972265575403540660765)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,925611,(39,707346823245973950714154062662008)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,924775,(40,696216869024342137171136503622103)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,923960,(41,685364282098422350016079824746753)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,923165,(42,674971279426887217479503417058780)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,922389,(43,664886520506166941451133315419014)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,921632,(44,655096076038421339888263557456819)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,920170,(46,636457486028152153345060319348196)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,918773,(48,618936885945297170264092324352220)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,917434,(50,602441087342403587539685598610008)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,916150,(52,586845790885274331970778929630986)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,915527,(53,579361014454187306563081451061881)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,914317,(55,565005120377110196661670330827023)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,913728,(56,558128898748097372848064298841068)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,912584,(58,544857206555703391759371442760272)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,910942,(61,526142093669111304549659012274535)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,909381,(64,508725581601124858931218325835368)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,908382,(66,497736759403256475483913652652034)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,907414,(68,487270071415028018306478201162194)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,906016,(71,472404452338369637798115230393637)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,905118,(73,463008484967055167323426795242889)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,904245,(75,453960775882505338919766314260213)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,903395,(77,445303917324366931355540356380834)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,901763,(81,428924367467341698645668701198535)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,900592,(84,417442996542317389991677859086485)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,899097,(88,403063589979706414400010521580456)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,898021,(91,393024194337914375196983760595997)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,896643,(95,380296783310471476948322321699599)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,895648,(98,371343464094694990925384801779214)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,894684,(101,362752342377065151730876367020571)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,893141,(106,349363418589447181660795026407465)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,892251,(109,341792916702855801910149030228839)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,890545,(115,327621951769316539703790613714646)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,888929,(121,314609837149497892190307108563551)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,887897,(125,306528283994161294325702114308830)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,886412,(131,295159196368649733674778130109120)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,884537,(139,281252666473285218940460285982084)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,882987,(146,270127715580987885011929924738591)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,882135,(150,264150849235987064221613767046665)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,880499,(158,252994994384157335937573306145236)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,879520,(163,246491022332059192925001607451510)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,877833,(172,235590549819151047926690012414839)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,876236,(181,225610497596865586929817517042240)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,874555,(191,215461337129411391981554817209863)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,872962,(201,206177782572268001641723647288491)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,872046,(207,200996732193926365248185415058493)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,870435,(218,192113586539322398638128414066252)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,869591,(224,187597342321107609309137819412618)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,867972,(236,179142614004723689019158207451192)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,867066,(243,174566331507283293978336078601837)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,865454,(256,166630521646752514115176852732932)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,863020,(277,155231042573075868014160266939218)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,860565,(300,144367634507708951026506225541902)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,858109,(325,134130578819291779502987476037400)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,856458,(343,127614534677682718589751257194761)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,853979,(372,118307635119458057308167206439906)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,852384,(392,112622664861739869811243996213772)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,850723,(414,106953912796137119292954271865795)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,848328,(448,99209585535655390309228837569862)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,846685,(473,94182555335457211934307447193349)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,845068,(499,89443774099154900776600859157786)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,841864,(555,80663846136865251989049837208234)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,838686,(617,72694623025358835232743842375481)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,835517,(686,65448471283874689847143581237421)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,833098,(744,60347714742000113175799455255545)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,831542,(784,57248553048920986970150874620185)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,827585,(896,49992163471156045550035126848315)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,824435,(997,44802850967980132714762783174226)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨2,821279,(555,80663846136865251989049837208234)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨2,818179,(617,72694623025358835232743842375481)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨2,815087,(686,65448471283874689847143581237421)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,812728,(744,60347714742000113175799455255545)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,808871,(850,52751940055051315446039445949451)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,805816,(945,47341090770404220036953244762061)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨3,799547,(784,57248553048920986970150874620185)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨3,792713,(997,44802850967980132714762783174226)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨4,784610,(997,44802850967980132714762783174226)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨5,778382,(997,44802850967980132714762783174226)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨7,769085,(997,44802850967980132714762783174226)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨9,762213,(997,44802850967980132714762783174226)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨13,752268,(997,44802850967980132714762783174226)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨21,739493,(997,44802850967980132714762783174226)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨1,843479,(526,84988405017056635636603870926242)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨1,912027,(59,538453609667136918508333230702841)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨1,920893,(45,645651730532617756264829920763135)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨1,902568,(79,436978227217421273857950410391225)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,829145,(850,52751940055051315446039445949451)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨3,802586,(705,63684657490870487783610191087515)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨3,795743,(896,49992163471156045550035126848315)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,885460,(135,288018849643496622710944662767809)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨4,787609,(896,49992163471156045550035126848315)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨1,864620,(263,162654023275556462032580002559490)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,840283,(585,76609879423099163292633564971171)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,910413,(62,520174406266983394030214819892327)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,862143,(285,151250173422270944936325163625714)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,891387,(112,334586194078437738522576615879332)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,859657,(309,140499253224923186847295220400487)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨1,837081,(651,68948814206368768940142496484064)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,918096,(49,610593420776435130732070409149336)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,899836,(86,410143345134009727602007982145841)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,889727,(118,321014749964748438972860933415705)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨6,773330,(997,44802850967980132714762783174226)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,855580,(353,124233038516323741103742855455973)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,894057,(103,357288197789582419825093355352753)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,906941,(69,482204422118716806310184470420735)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,881306,(154,258450840192770913606187472958965)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,878759,(167,241530729986460279183119247432129)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,897324,(93,386538583035939384973425784756174)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,875384,(186,220397810205093372520555701579091)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,883863,(142,276361983952979277268550964293657)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,887146,(128,300742967029080635258205301935248)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,849151,(436,101819728327271172539079226374195)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,826013,(945,47341090770404220036953244762061)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨1,877113,(176,231048972830777958962604109784173)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,873748,(196,210737053405691929506769307157657)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨1,871303,(212,196849872879835795321287839629813)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨2,811209,(784,57248553048920986970150874620185)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,868770,(230,183266300449501848932516292617666)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨17,745095,(997,44802850967980132714762783174226)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨11,756769,(997,44802850967980132714762783174226)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨5,781357,(896,49992163471156045550035126848315)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,866311,(249,170809708631335656058572889984519)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨2,822855,(526,84988405017056635636603870926242)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,819737,(585,76609879423099163292633564971171)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,863810,(270,158845062088241540850091755409159)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨4,790592,(806,55665348004899823550528274526604)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨2,816613,(651,68948814206368768940142496484064)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨1,834702,(705,63684657490870487783610191087515)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,861291,(293,147499363067191729386018779325198)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,857272,(334,130788205389852111683389723258193)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,858873,(317,137244866757492732081348445213334)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,830720,(806,55665348004899823550528274526604)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,854811,(362,121359685842166792742211861146347)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨1,851542,(403,109718187280148796459774821623411)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,853171,(382,115391998628796138965447657460043)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨8,765426,(997,44802850967980132714762783174226)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨3,797242,(850,52751940055051315446039445949451)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,847528,(460,96731391547089358619314881107004)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨2,807350,(896,49992163471156045550035126848315)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,849927,(425,104323868885036638721804114213069)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,845927,(485,91930244650942017117635966885215)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨2,804276,(997,44802850967980132714762783174226)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨1,844292,(512,87246930650685952962323628115601)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,842688,(540,82845517704591845192809302229350)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨6,776286,(896,49992163471156045550035126848315)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,801044,(744,60347714742000113175799455255545)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,841063,(570,78581090486245051036978920432136)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,839473,(601,74609952277418233905227967065302)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨1,837872,(634,70776926515155005313472884467736)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,836311,(668,67200133330066796117298898835209)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨2,814292,(705,63684657490870487783610191087515)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,833909,(724,62017309540152731504552597175275)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨3,794231,(945,47341090770404220036953244762061)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨15,748433,(997,44802850967980132714762783174226)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨1,832309,(764,58755978861256593119431138095281)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨2,810408,(806,55665348004899823550528274526604)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨1,829957,(827,54238731348603106516932174118585)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨10,759350,(997,44802850967980132714762783174226)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨1,828354,(873,51333247661459167520532166113457)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨4,789093,(850,52751940055051315446039445949451)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,826805,(920,48655885754932644167296865065479)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,825213,(971,46042245996377778885729472951865)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨4,786113,(945,47341090770404220036953244762061)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨7,770557,(945,47341090770404220036953244762061)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨5,782829,(850,52751940055051315446039445949451)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,822083,(540,82845517704591845192809302229350)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,820498,(570,78581090486245051036978920432136)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨3,798757,(806,55665348004899823550528274526604)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,818947,(601,74609952277418233905227967065302)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨5,779873,(945,47341090770404220036953244762061)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨2,817385,(634,70776926515155005313472884467736)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨2,823648,(512,87246930650685952962323628115601)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨2,815862,(668,67200133330066796117298898835209)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨8,766891,(945,47341090770404220036953244762061)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,813519,(724,62017309540152731504552597175275)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨12,754421,(997,44802850967980132714762783174226)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨6,774811,(945,47341090770404220036953244762061)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨19,742141,(997,44802850967980132714762783174226)⟩ :: xs
def a200 (xs : List Step) : List Step := a70 (a71 xs)
def a201 (xs : List Step) : List Step := a68 (a69 xs)
def a202 (xs : List Step) : List Step := a66 (a67 xs)
def a203 (xs : List Step) : List Step := a72 (a113 xs)
def a204 (xs : List Step) : List Step := a61 (a62 xs)
def a205 (xs : List Step) : List Step := a73 (a116 xs)
def a206 (xs : List Step) : List Step := a59 (a60 xs)
def a207 (xs : List Step) : List Step := a74 (a118 xs)
def a208 (xs : List Step) : List Step := a55 (a56 xs)
def a209 (xs : List Step) : List Step := a52 (a53 xs)
def a210 (xs : List Step) : List Step := a86 (a87 xs)
def a211 (xs : List Step) : List Step := a108 (a88 xs)
def a212 (xs : List Step) : List Step := a111 (a58 xs)
def a213 (xs : List Step) : List Step := a112 (a98 xs)
def a214 (xs : List Step) : List Step := a76 (a124 xs)
def a215 (xs : List Step) : List Step := a50 (a51 xs)
def a216 (xs : List Step) : List Step := a47 (a48 xs)
def a217 (xs : List Step) : List Step := a92 (a93 xs)
def a218 (xs : List Step) : List Step := a45 (a46 xs)
def a219 (xs : List Step) : List Step := a110 (a97 xs)
def a220 (xs : List Step) : List Step := a43 (a44 xs)
def a221 (xs : List Step) : List Step := a133 (a80 xs)
def a222 (xs : List Step) : List Step := a41 (a42 xs)
def a223 (xs : List Step) : List Step := a104 (a83 xs)
def a224 (xs : List Step) : List Step := a117 (a54 xs)
def a225 (xs : List Step) : List Step := a39 (a40 xs)
def a226 (xs : List Step) : List Step := a123 (a100 xs)
def a227 (xs : List Step) : List Step := a109 (a96 xs)
def a228 (xs : List Step) : List Step := a130 (a65 xs)
def a229 (xs : List Step) : List Step := a81 (a82 xs)
def a230 (xs : List Step) : List Step := a128 (a63 xs)
def a231 (xs : List Step) : List Step := a34 (a35 xs)
def a232 (xs : List Step) : List Step := a94 (a95 xs)
def a233 (xs : List Step) : List Step := a105 (a37 xs)
def a234 (xs : List Step) : List Step := a114 (a84 xs)
def a235 (xs : List Step) : List Step := a140 (a103 xs)
def a236 (xs : List Step) : List Step := a32 (a33 xs)
def a237 (xs : List Step) : List Step := a77 (a78 xs)
def a238 (xs : List Step) : List Step := a135 (a64 xs)
def a239 (xs : List Step) : List Step := a141 (a102 xs)
def a240 (xs : List Step) : List Step := a119 (a85 xs)
def a241 (xs : List Step) : List Step := a29 (a30 xs)
def a242 (xs : List Step) : List Step := a27 (a28 xs)
def a243 (xs : List Step) : List Step := a25 (a26 xs)
def a244 (xs : List Step) : List Step := a115 (a38 xs)
def a245 (xs : List Step) : List Step := a23 (a24 xs)
def a246 (xs : List Step) : List Step := a132 (a57 xs)
def a247 (xs : List Step) : List Step := a134 (a89 xs)
def a248 (xs : List Step) : List Step := a21 (a22 xs)
def a249 (xs : List Step) : List Step := a142 (a99 xs)
def a250 (xs : List Step) : List Step := a75 (a151 xs)
def a251 (xs : List Step) : List Step := a19 (a20 xs)
def a252 (xs : List Step) : List Step := a17 (a18 xs)
def a253 (xs : List Step) : List Step := a90 (a91 xs)
def a254 (xs : List Step) : List Step := a129 (a49 xs)
def a255 (xs : List Step) : List Step := a15 (a16 xs)
def a256 (xs : List Step) : List Step := a155 (a79 xs)
def a257 (xs : List Step) : List Step := a13 (a14 xs)
def a258 (xs : List Step) : List Step := a157 (a101 xs)
def a259 (xs : List Step) : List Step := a11 (a12 xs)
def a260 (xs : List Step) : List Step := a9 (a10 xs)
def a261 (xs : List Step) : List Step := a120 (a31 xs)
def a262 (xs : List Step) : List Step := a7 (a8 xs)
def a263 (xs : List Step) : List Step := a5 (a6 xs)
def a264 (xs : List Step) : List Step := a3 (a4 xs)
def a265 (xs : List Step) : List Step := a1 (a2 xs)
def a266 (xs : List Step) : List Step := a149 (a173 xs)
def a267 (xs : List Step) : List Step := a138 (a177 xs)
def a268 (xs : List Step) : List Step := a153 (a178 xs)
def a269 (xs : List Step) : List Step := a147 (a181 xs)
def a270 (xs : List Step) : List Step := a144 (a187 xs)
def a271 (xs : List Step) : List Step := a188 (a145 xs)
def a272 (xs : List Step) : List Step := a189 (a158 xs)
def a273 (xs : List Step) : List Step := a192 (a148 xs)
def a274 (xs : List Step) : List Step := a222 (a220 xs)
def a275 (xs : List Step) : List Step := a107 (a218 xs)
def a276 (xs : List Step) : List Step := a209 (a224 xs)
def a277 (xs : List Step) : List Step := a229 (a223 xs)
def a278 (xs : List Step) : List Step := a127 (a204 xs)
def a279 (xs : List Step) : List Step := a231 (a36 xs)
def a280 (xs : List Step) : List Step := a122 (a208 xs)
def a281 (xs : List Step) : List Step := a137 (a201 xs)
def a282 (xs : List Step) : List Step := a139 (a200 xs)
def a283 (xs : List Step) : List Step := a136 (a202 xs)
def a284 (xs : List Step) : List Step := a143 (a203 xs)
def a285 (xs : List Step) : List Step := a238 (a228 xs)
def a286 (xs : List Step) : List Step := a237 (a79 xs)
def a287 (xs : List Step) : List Step := a232 (a227 xs)
def a288 (xs : List Step) : List Step := a131 (a206 xs)
def a289 (xs : List Step) : List Step := a146 (a205 xs)
def a290 (xs : List Step) : List Step := a234 (a240 xs)
def a291 (xs : List Step) : List Step := a106 (a241 xs)
def a292 (xs : List Step) : List Step := a121 (a216 xs)
def a293 (xs : List Step) : List Step := a243 (a242 xs)
def a294 (xs : List Step) : List Step := a244 (a225 xs)
def a295 (xs : List Step) : List Step := a215 (a125 xs)
def a296 (xs : List Step) : List Step := a246 (a212 xs)
def a297 (xs : List Step) : List Step := a150 (a207 xs)
def a298 (xs : List Step) : List Step := a248 (a245 xs)
def a299 (xs : List Step) : List Step := a210 (a211 xs)
def a300 (xs : List Step) : List Step := a250 (a214 xs)
def a301 (xs : List Step) : List Step := a252 (a251 xs)
def a302 (xs : List Step) : List Step := a253 (a217 xs)
def a303 (xs : List Step) : List Step := a91 (a148 xs)
def a304 (xs : List Step) : List Step := a154 (a77 xs)
def a305 (xs : List Step) : List Step := a156 (a78 xs)
def a306 (xs : List Step) : List Step := a90 (a145 xs)
def a307 (xs : List Step) : List Step := a257 (a255 xs)
def a308 (xs : List Step) : List Step := a213 (a249 xs)
def a309 (xs : List Step) : List Step := a101 (a102 xs)
def a310 (xs : List Step) : List Step := a221 (a159 xs)
def a311 (xs : List Step) : List Step := a247 (a144 xs)
def a312 (xs : List Step) : List Step := a94 (a160 xs)
def a313 (xs : List Step) : List Step := a260 (a259 xs)
def a314 (xs : List Step) : List Step := a261 (a236 xs)
def a315 (xs : List Step) : List Step := a256 (a161 xs)
def a316 (xs : List Step) : List Step := a81 (a162 xs)
def a317 (xs : List Step) : List Step := a95 (a163 xs)
def a318 (xs : List Step) : List Step := a82 (a164 xs)
def a319 (xs : List Step) : List Step := a239 (a235 xs)
def a320 (xs : List Step) : List Step := a263 (a262 xs)
def a321 (xs : List Step) : List Step := a104 (a165 xs)
def a322 (xs : List Step) : List Step := a109 (a167 xs)
def a323 (xs : List Step) : List Step := a83 (a168 xs)
def a324 (xs : List Step) : List Step := a114 (a169 xs)
def a325 (xs : List Step) : List Step := a64 (a65 xs)
def a326 (xs : List Step) : List Step := a84 (a170 xs)
def a327 (xs : List Step) : List Step := a265 (a264 xs)
def a328 (xs : List Step) : List Step := a226 (a258 xs)
def a329 (xs : List Step) : List Step := a119 (a171 xs)
def a330 (xs : List Step) : List Step := a219 (a147 xs)
def a331 (xs : List Step) : List Step := a92 (a172 xs)
def a332 (xs : List Step) : List Step := a85 (a266 xs)
def a333 (xs : List Step) : List Step := a110 (a174 xs)
def a334 (xs : List Step) : List Step := a75 (a76 xs)
def a335 (xs : List Step) : List Step := a86 (a176 xs)
def a336 (xs : List Step) : List Step := a93 (a267 xs)
def a337 (xs : List Step) : List Step := a96 (a158 xs)
def a338 (xs : List Step) : List Step := a99 (a100 xs)
def a339 (xs : List Step) : List Step := a87 (a268 xs)
def a340 (xs : List Step) : List Step := a108 (a180 xs)
def a341 (xs : List Step) : List Step := a97 (a269 xs)
def a342 (xs : List Step) : List Step := a88 (a182 xs)
def a343 (xs : List Step) : List Step := a134 (a183 xs)
def a344 (xs : List Step) : List Step := a112 (a184 xs)
def a345 (xs : List Step) : List Step := a123 (a185 xs)
def a346 (xs : List Step) : List Step := a98 (a186 xs)
def a347 (xs : List Step) : List Step := a73 (a74 xs)
def a348 (xs : List Step) : List Step := a233 (a38 xs)
def a349 (xs : List Step) : List Step := a271 (a190 xs)
def a350 (xs : List Step) : List Step := a142 (a191 xs)
def a351 (xs : List Step) : List Step := a57 (a58 xs)
def a352 (xs : List Step) : List Step := a89 (a193 xs)
def a353 (xs : List Step) : List Step := a273 (a194 xs)
def a354 (xs : List Step) : List Step := a274 (a275 xs)
def a355 (xs : List Step) : List Step := a278 (a230 xs)
def a356 (xs : List Step) : List Step := a276 (a280 xs)
def a357 (xs : List Step) : List Step := a283 (a281 xs)
def a358 (xs : List Step) : List Step := a282 (a284 xs)
def a359 (xs : List Step) : List Step := a233 (a294 xs)
def a360 (xs : List Step) : List Step := a296 (a288 xs)
def a361 (xs : List Step) : List Step := a293 (a291 xs)
def a362 (xs : List Step) : List Step := a289 (a297 xs)
def a363 (xs : List Step) : List Step := a152 (a300 xs)
def a364 (xs : List Step) : List Step := a301 (a298 xs)
def a365 (xs : List Step) : List Step := a277 (a290 xs)
def a366 (xs : List Step) : List Step := a254 (a295 xs)
def a367 (xs : List Step) : List Step := a304 (a305 xs)
def a368 (xs : List Step) : List Step := a287 (a219 xs)
def a369 (xs : List Step) : List Step := a306 (a303 xs)
def a370 (xs : List Step) : List Step := a309 (a103 xs)
def a371 (xs : List Step) : List Step := a313 (a307 xs)
def a372 (xs : List Step) : List Step := a314 (a279 xs)
def a373 (xs : List Step) : List Step := a315 (a310 xs)
def a374 (xs : List Step) : List Step := a201 (a200 xs)
def a375 (xs : List Step) : List Step := a312 (a317 xs)
def a376 (xs : List Step) : List Step := a316 (a318 xs)
def a377 (xs : List Step) : List Step := a89 (a302 xs)
def a378 (xs : List Step) : List Step := a286 (a80 xs)
def a379 (xs : List Step) : List Step := a321 (a323 xs)
def a380 (xs : List Step) : List Step := a203 (a205 xs)
def a381 (xs : List Step) : List Step := a325 (a202 xs)
def a382 (xs : List Step) : List Step := a324 (a326 xs)
def a383 (xs : List Step) : List Step := a327 (a320 xs)
def a384 (xs : List Step) : List Step := a75 (a214 xs)
def a385 (xs : List Step) : List Step := a217 (a138 xs)
def a386 (xs : List Step) : List Step := a330 (a308 xs)
def a387 (xs : List Step) : List Step := a211 (a311 xs)
def a388 (xs : List Step) : List Step := a206 (a204 xs)
def a389 (xs : List Step) : List Step := a329 (a332 xs)
def a390 (xs : List Step) : List Step := a57 (a212 xs)
def a391 (xs : List Step) : List Step := a49 (a215 xs)
def a392 (xs : List Step) : List Step := a210 (a153 xs)
def a393 (xs : List Step) : List Step := a175 (a235 xs)
def a394 (xs : List Step) : List Step := a322 (a337 xs)
def a395 (xs : List Step) : List Step := a335 (a339 xs)
def a396 (xs : List Step) : List Step := a213 (a99 xs)
def a397 (xs : List Step) : List Step := a166 (a328 xs)
def a398 (xs : List Step) : List Step := a331 (a336 xs)
def a399 (xs : List Step) : List Step := a31 (a236 xs)
def a400 (xs : List Step) : List Step := a333 (a341 xs)
def a401 (xs : List Step) : List Step := a179 (a239 xs)
def a402 (xs : List Step) : List Step := a340 (a342 xs)
def a403 (xs : List Step) : List Step := a226 (a101 xs)
def a404 (xs : List Step) : List Step := a345 (a100 xs)
def a405 (xs : List Step) : List Step := a209 (a54 xs)
def a406 (xs : List Step) : List Step := a344 (a346 xs)
def a407 (xs : List Step) : List Step := a347 (a334 xs)
def a408 (xs : List Step) : List Step := a85 (a299 xs)
def a409 (xs : List Step) : List Step := a270 (a90 xs)
def a410 (xs : List Step) : List Step := a96 (a272 xs)
def a411 (xs : List Step) : List Step := a348 (a225 xs)
def a412 (xs : List Step) : List Step := a98 (a338 xs)
def a413 (xs : List Step) : List Step := a227 (a158 xs)
def a414 (xs : List Step) : List Step := a349 (a91 xs)
def a415 (xs : List Step) : List Step := a208 (a351 xs)
def a416 (xs : List Step) : List Step := a97 (a147 xs)
def a417 (xs : List Step) : List Step := a343 (a352 xs)
def a418 (xs : List Step) : List Step := a64 (a228 xs)
def a419 (xs : List Step) : List Step := a195 (a258 xs)
def a420 (xs : List Step) : List Step := a256 (a221 xs)
def a421 (xs : List Step) : List Step := a285 (a357 xs)
def a422 (xs : List Step) : List Step := a360 (a355 xs)
def a423 (xs : List Step) : List Step := a358 (a362 xs)
def a424 (xs : List Step) : List Step := a354 (a292 xs)
def a425 (xs : List Step) : List Step := a366 (a356 xs)
def a426 (xs : List Step) : List Step := a364 (a361 xs)
def a427 (xs : List Step) : List Step := a363 (a367 xs)
def a428 (xs : List Step) : List Step := a372 (a359 xs)
def a429 (xs : List Step) : List Step := a373 (a376 xs)
def a430 (xs : List Step) : List Step := a365 (a299 xs)
def a431 (xs : List Step) : List Step := a381 (a374 xs)
def a432 (xs : List Step) : List Step := a379 (a382 xs)
def a433 (xs : List Step) : List Step := a383 (a371 xs)
def a434 (xs : List Step) : List Step := a377 (a368 xs)
def a435 (xs : List Step) : List Step := a380 (a207 xs)
def a436 (xs : List Step) : List Step := a387 (a369 xs)
def a437 (xs : List Step) : List Step := a388 (a63 xs)
def a438 (xs : List Step) : List Step := a286 (a221 xs)
def a439 (xs : List Step) : List Step := a375 (a394 xs)
def a440 (xs : List Step) : List Step := a389 (a395 xs)
def a441 (xs : List Step) : List Step := a149 (a392 xs)
def a442 (xs : List Step) : List Step := a396 (a226 xs)
def a443 (xs : List Step) : List Step := a216 (a391 xs)
def a444 (xs : List Step) : List Step := a399 (a279 xs)
def a445 (xs : List Step) : List Step := a401 (a393 xs)
def a446 (xs : List Step) : List Step := a403 (a319 xs)
def a447 (xs : List Step) : List Step := a378 (a277 xs)
def a448 (xs : List Step) : List Step := a208 (a390 xs)
def a449 (xs : List Step) : List Step := a213 (a338 xs)
def a450 (xs : List Step) : List Step := a400 (a406 xs)
def a451 (xs : List Step) : List Step := a385 (a287 xs)
def a452 (xs : List Step) : List Step := a166 (a404 xs)
def a453 (xs : List Step) : List Step := a247 (a302 xs)
def a454 (xs : List Step) : List Step := a322 (a410 xs)
def a455 (xs : List Step) : List Step := a308 (a397 xs)
def a456 (xs : List Step) : List Step := a402 (a343 xs)
def a457 (xs : List Step) : List Step := a72 (a407 xs)
def a458 (xs : List Step) : List Step := a386 (a328 xs)
def a459 (xs : List Step) : List Step := a350 (a99 xs)
def a460 (xs : List Step) : List Step := a412 (a370 xs)
def a461 (xs : List Step) : List Step := a409 (a414 xs)
def a462 (xs : List Step) : List Step := a405 (a415 xs)
def a463 (xs : List Step) : List Step := a333 (a416 xs)
def a464 (xs : List Step) : List Step := a84 (a408 xs)
def a465 (xs : List Step) : List Step := a49 (a295 xs)
def a466 (xs : List Step) : List Step := a418 (a202 xs)
def a467 (xs : List Step) : List Step := a232 (a96 xs)
def a468 (xs : List Step) : List Step := a331 (a93 xs)
def a469 (xs : List Step) : List Step := a85 (a210 xs)
def a470 (xs : List Step) : List Step := a89 (a144 xs)
def a471 (xs : List Step) : List Step := a303 (a398 xs)
def a472 (xs : List Step) : List Step := a422 (a421 xs)
def a473 (xs : List Step) : List Step := a423 (a427 xs)
def a474 (xs : List Step) : List Step := a126 (a424 xs)
def a475 (xs : List Step) : List Step := a429 (a432 xs)
def a476 (xs : List Step) : List Step := a426 (a428 xs)
def a477 (xs : List Step) : List Step := a0 (a433 xs)
def a478 (xs : List Step) : List Step := a437 (a431 xs)
def a479 (xs : List Step) : List Step := a441 (a436 xs)
def a480 (xs : List Step) : List Step := a435 (a384 xs)
def a481 (xs : List Step) : List Step := a442 (a370 xs)
def a482 (xs : List Step) : List Step := a430 (a434 xs)
def a483 (xs : List Step) : List Step := a354 (a443 xs)
def a484 (xs : List Step) : List Step := a398 (a439 xs)
def a485 (xs : List Step) : List Step := a451 (a386 xs)
def a486 (xs : List Step) : List Step := a375 (a454 xs)
def a487 (xs : List Step) : List Step := a444 (a411 xs)
def a488 (xs : List Step) : List Step := a440 (a456 xs)
def a489 (xs : List Step) : List Step := a452 (a258 xs)
def a490 (xs : List Step) : List Step := a458 (a319 xs)
def a491 (xs : List Step) : List Step := a450 (a459 xs)
def a492 (xs : List Step) : List Step := a457 (a447 xs)
def a493 (xs : List Step) : List Step := a356 (a390 xs)
def a494 (xs : List Step) : List Step := a311 (a369 xs)
def a495 (xs : List Step) : List Step := a138 (a368 xs)
def a496 (xs : List Step) : List Step := a405 (a448 xs)
def a497 (xs : List Step) : List Step := a334 (a378 xs)
def a498 (xs : List Step) : List Step := a463 (a455 xs)
def a499 (xs : List Step) : List Step := a402 (a417 xs)
def a500 (xs : List Step) : List Step := a234 (a408 xs)
def a501 (xs : List Step) : List Step := a438 (a365 xs)
def a502 (xs : List Step) : List Step := a97 (a460 xs)
def a503 (xs : List Step) : List Step := a320 (a371 xs)
def a504 (xs : List Step) : List Step := a466 (a374 xs)
def a505 (xs : List Step) : List Step := a308 (a446 xs)
def a506 (xs : List Step) : List Step := a292 (a425 xs)
def a507 (xs : List Step) : List Step := a461 (a353 xs)
def a508 (xs : List Step) : List Step := a377 (a467 xs)
def a509 (xs : List Step) : List Step := a84 (a469 xs)
def a510 (xs : List Step) : List Step := a288 (a355 xs)
def a511 (xs : List Step) : List Step := a358 (a289 xs)
def a512 (xs : List Step) : List Step := a149 (a299 xs)
def a513 (xs : List Step) : List Step := a89 (a409 xs)
def a514 (xs : List Step) : List Step := a474 (a425 xs)
def a515 (xs : List Step) : List Step := a473 (a475 xs)
def a516 (xs : List Step) : List Step := a477 (a426 xs)
def a517 (xs : List Step) : List Step := a438 (a430 xs)
def a518 (xs : List Step) : List Step := a449 (a370 xs)
def a519 (xs : List Step) : List Step := a482 (a481 xs)
def a520 (xs : List Step) : List Step := a479 (a385 xs)
def a521 (xs : List Step) : List Step := a485 (a446 xs)
def a522 (xs : List Step) : List Step := a480 (a378 xs)
def a523 (xs : List Step) : List Step := a489 (a445 xs)
def a524 (xs : List Step) : List Step := a486 (a491 xs)
def a525 (xs : List Step) : List Step := a478 (a492 xs)
def a526 (xs : List Step) : List Step := a386 (a397 xs)
def a527 (xs : List Step) : List Step := a487 (a483 xs)
def a528 (xs : List Step) : List Step := a444 (a359 xs)
def a529 (xs : List Step) : List Step := a276 (a448 xs)
def a530 (xs : List Step) : List Step := a435 (a497 xs)
def a531 (xs : List Step) : List Step := a207 (a384 xs)
def a532 (xs : List Step) : List Step := a440 (a499 xs)
def a533 (xs : List Step) : List Step := a447 (a500 xs)
def a534 (xs : List Step) : List Step := a453 (a495 xs)
def a535 (xs : List Step) : List Step := a361 (a428 xs)
def a536 (xs : List Step) : List Step := a472 (a423 xs)
def a537 (xs : List Step) : List Step := a413 (a490 xs)
def a538 (xs : List Step) : List Step := a476 (a424 xs)
def a539 (xs : List Step) : List Step := a508 (a502 xs)
def a540 (xs : List Step) : List Step := a464 (a434 xs)
def a541 (xs : List Step) : List Step := a465 (a493 xs)
def a542 (xs : List Step) : List Step := a468 (a138 xs)
def a543 (xs : List Step) : List Step := a484 (a400 xs)
def a544 (xs : List Step) : List Step := a450 (a249 xs)
def a545 (xs : List Step) : List Step := a509 (a88 xs)
def a546 (xs : List Step) : List Step := a501 (a512 xs)
def a547 (xs : List Step) : List Step := a420 (a365 xs)
def a548 (xs : List Step) : List Step := a488 (a470 xs)
def a549 (xs : List Step) : List Step := a514 (a472 xs)
def a550 (xs : List Step) : List Step := a522 (a519 xs)
def a551 (xs : List Step) : List Step := a480 (a517 xs)
def a552 (xs : List Step) : List Step := a421 (a515 xs)
def a553 (xs : List Step) : List Step := a526 (a319 xs)
def a554 (xs : List Step) : List Step := a516 (a527 xs)
def a555 (xs : List Step) : List Step := a290 (a520 xs)
def a556 (xs : List Step) : List Step := a528 (a483 xs)
def a557 (xs : List Step) : List Step := a529 (a478 xs)
def a558 (xs : List Step) : List Step := a462 (a525 xs)
def a559 (xs : List Step) : List Step := a533 (a434 xs)
def a560 (xs : List Step) : List Step := a473 (a429 xs)
def a561 (xs : List Step) : List Step := a477 (a538 xs)
def a562 (xs : List Step) : List Step := a503 (a476 xs)
def a563 (xs : List Step) : List Step := a494 (a521 xs)
def a564 (xs : List Step) : List Step := a532 (a507 xs)
def a565 (xs : List Step) : List Step := a530 (a482 xs)
def a566 (xs : List Step) : List Step := a542 (a439 xs)
def a567 (xs : List Step) : List Step := a544 (a523 xs)
def a568 (xs : List Step) : List Step := a545 (a539 xs)
def a569 (xs : List Step) : List Step := a474 (a541 xs)
def a570 (xs : List Step) : List Step := a453 (a368 xs)
def a571 (xs : List Step) : List Step := a511 (a531 xs)
def a572 (xs : List Step) : List Step := a547 (a479 xs)
def a573 (xs : List Step) : List Step := a484 (a498 xs)
def a574 (xs : List Step) : List Step := a548 (a369 xs)
def a575 (xs : List Step) : List Step := a488 (a513 xs)
def a576 (xs : List Step) : List Step := a398 (a524 xs)
def a577 (xs : List Step) : List Step := a472 (a515 xs)
def a578 (xs : List Step) : List Step := a476 (a549 xs)
def a579 (xs : List Step) : List Step := a516 (a556 xs)
def a580 (xs : List Step) : List Step := a559 (a518 xs)
def a581 (xs : List Step) : List Step := a514 (a536 xs)
def a582 (xs : List Step) : List Step := a551 (a534 xs)
def a583 (xs : List Step) : List Step := a496 (a478 xs)
def a584 (xs : List Step) : List Step := a561 (a391 xs)
def a585 (xs : List Step) : List Step := a439 (a553 xs)
def a586 (xs : List Step) : List Step := a557 (a565 xs)
def a587 (xs : List Step) : List Step := a570 (a481 xs)
def a588 (xs : List Step) : List Step := a517 (a311 xs)
def a589 (xs : List Step) : List Step := a546 (a563 xs)
def a590 (xs : List Step) : List Step := a555 (a375 xs)
def a591 (xs : List Step) : List Step := a552 (a574 xs)
def a592 (xs : List Step) : List Step := a549 (a473 xs)
def a593 (xs : List Step) : List Step := a562 (a514 xs)
def a594 (xs : List Step) : List Step := a472 (a560 xs)
def a595 (xs : List Step) : List Step := a577 (a389 xs)
def a596 (xs : List Step) : List Step := a334 (a580 xs)
def a597 (xs : List Step) : List Step := a586 (a518 xs)
def a598 (xs : List Step) : List Step := a476 (a569 xs)
def a599 (xs : List Step) : List Step := a551 (a587 xs)
def a600 (xs : List Step) : List Step := a578 (a282 xs)
def a601 (xs : List Step) : List Step := a428 (a581 xs)
def a602 (xs : List Step) : List Step := a600 (a582 xs)
def a603 (xs : List Step) : List Step := a535 (a549 xs)
def a604 (xs : List Step) : List Step := a359 (a592 xs)
def a605 (xs : List Step) : List Step := a506 (a594 xs)
def a606 (xs : List Step) : List Step := a603 (a571 xs)
end R29
open R29 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row29 : Row := ⟨29, 8, 3147, 633976, [⟨(16,10609350926943554093535981124999805553),1000000,a477 (a364 (a293 (a241 (a444 (a37 (a38 (a225 (a274 (a218 (a443 (a462 (a478 (a457 (a378 (a229 (a83 (a568 [])))))))))))))))))⟩,
  ⟨(17,10417161294573592037219592422330437807),998313,a477 (a364 (a293 (a241 (a444 (a37 (a38 (a225 (a274 (a218 (a443 (a558 (a568 []))))))))))))⟩,
  ⟨(18,10192500168591122950219515880900254964),996342,a477 (a364 (a293 (a241 (a487 (a274 (a218 (a443 (a558 (a568 [])))))))))⟩,
  ⟨(19,9980409182425277686539525054275795066),994481,a516 (a487 (a274 (a218 (a443 (a558 (a568 []))))))⟩,
  ⟨(20,9778843203278786201278832924400465072),992718,a516 (a487 (a274 (a218 (a443 (a558 (a568 []))))))⟩,
  ⟨(21,9588118758846410041748208743468623162),991044,a554 (a558 (a568 []))⟩,
  ⟨(22,9406536277997195700786555933367899432),989450,a554 (a558 (a464 (a539 [])))⟩,
  ⟨(23,9233297327332279944771805882731557158),987929,a554 (a558 (a464 (a377 (a287 (a502 [])))))⟩,
  ⟨(24,9067717706701642594042264328082585720),986475,a554 (a558 (a540 (a460 [])))⟩,
  ⟨(25,8908454286990319486289488300336508192),985082,a554 (a558 (a540 (a460 [])))⟩,
  ⟨(26,8756237557452934096447130768285399626),983745,a554 (a496 (a525 (a540 (a460 []))))⟩,
  ⟨(27,8609963455981873455585413996678738287),982460,a554 (a496 (a525 (a540 (a518 []))))⟩,
  ⟨(28,8468535709978351069160299893073642880),981223,a554 (a496 (a525 (a540 (a518 []))))⟩,
  ⟨(29,8332871946442665772351609088921484539),980031,a554 (a583 (a203 (a407 (a447 (a540 (a518 []))))))⟩,
  ⟨(30,8201391018468493788205383366087321469),978881,a554 (a583 (a203 (a407 (a447 (a540 (a518 []))))))⟩,
  ⟨(31,8074873679716038058966779754019622377),977769,a554 (a583 (a203 (a407 (a580 []))))⟩,
  ⟨(32,7952573237695440338119436101558083073),976694,a579 (a583 (a203 (a407 (a580 []))))⟩,
  ⟨(33,7833554415068385524644461338540375459),975653,a579 (a583 (a203 (a407 (a580 []))))⟩,
  ⟨(34,7718797790839071279333359629549742695),974644,a579 (a583 (a380 (a74 (a596 []))))⟩,
  ⟨(35,7606867505198450085873224862023963873),973665,a579 (a583 (a380 (a74 (a596 []))))⟩,
  ⟨(36,7498740204861403760126767396597697892),972714,a579 (a557 (a380 (a74 (a596 []))))⟩,
  ⟨(37,7393098137515199487647539076685726868),971790,a579 (a557 (a380 (a74 (a596 []))))⟩,
  ⟨(38,7290892626847943329219222285240927690),970891,a579 (a557 (a435 (a596 [])))⟩,
  ⟨(39,7190967121587572621268090735886963757),970017,a579 (a557 (a435 (a596 [])))⟩,
  ⟨(40,7094118708684028981403748091475609144),969165,a579 (a597 [])⟩,
  ⟨(41,6999223778059191810237341700212691450),968335,a579 (a597 [])⟩,
  ⟨(42,6907167385242172000356298468846489098),967525,a477 (a476 (a483 (a597 [])))⟩,
  ⟨(43,6816845704286001680812369494029977076),966735,a477 (a476 (a483 (a597 [])))⟩,
  ⟨(44,6729231546412113446267188300044250854),965964,a584 (a597 [])⟩,
  ⟨(45,6643025790157743293183489000029503937),965210,a584 (a597 [])⟩,
  ⟨(46,6559401918122560718056717440288545769),964474,a584 (a493 (a478 (a565 (a518 []))))⟩,
  ⟨(48,6396887533291897504670734740126641119),963048,a584 (a493 (a478 (a530 (a519 []))))⟩,
  ⟨(49,6318113307749110985473561241837303419),962359,a584 (a493 (a478 (a530 (a519 []))))⟩,
  ⟨(50,6240825388348641193053692903893047562),961683,a584 (a493 (a478 (a530 (a519 []))))⟩,
  ⟨(52,6091571712118046609454809057256872486),960373,a584 (a493 (a478 (a550 [])))⟩,
  ⟨(53,6019353926042092148090319640983891859),959737,a561 (a541 (a478 (a550 [])))⟩,
  ⟨(55,5878504049850896854026388347843238330),958501,a477 (a598 (a478 (a550 [])))⟩,
  ⟨(56,5809905304820894079689227101147153250),957901,a477 (a598 (a478 (a550 [])))⟩,
  ⟨(58,5676704372871639406611052719929805620),956732,a477 (a598 (a206 (a278 (a63 (a431 (a550 []))))))⟩,
  ⟨(59,5612321385559988461998368263520999521),956181,a433 (a598 (a206 (a278 (a63 (a431 (a550 []))))))⟩,
  ⟨(61,5489156165235578352521117439343003190),955072,a433 (a598 (a206 (a355 (a431 (a550 [])))))⟩,
  ⟨(62,5428963807490784065174889172399884584),954532,a433 (a598 (a206 (a355 (a431 (a550 [])))))⟩,
  ⟨(64,5314198944201073889994828192387941685),953495,a2 (a264 (a593 (a390 (a206 (a355 (a431 (a550 [])))))))⟩,
  ⟨(66,5203863195546515250228340635648057744),952475,a2 (a264 (a593 (a390 (a206 (a355 (a504 (a550 [])))))))⟩,
  ⟨(68,5099131163727404562333641221941178222),951502,a264 (a593 (a390 (a510 (a504 (a550 [])))))⟩,
  ⟨(69,5047999798697075215192156701230422080),951019,a264 (a593 (a390 (a510 (a504 (a550 [])))))⟩,
  ⟨(71,4949353049417271958684516157570377676),950089,a4 (a593 (a422 (a504 (a550 []))))⟩,
  ⟨(73,4854540322368523664721425619437515205),949171,a4 (a593 (a422 (a504 (a550 []))))⟩,
  ⟨(75,4763827374560845737202583254287360763),948293,a593 (a422 (a504 (a480 (a438 (a519 [])))))⟩,
  ⟨(77,4676706848543531839405143978551358106),947425,a593 (a422 (a504 (a599 [])))⟩,
  ⟨(79,4592609499977631645989051707742229691),946594,a6 (a262 (a371 (a476 (a514 (a422 (a504 (a599 [])))))))⟩,
  ⟨(81,4511940453971320303393033285688025639),945771,a6 (a262 (a371 (a476 (a514 (a422 (a285 (a202 (a374 (a599 [])))))))))⟩,
  ⟨(84,4396465638087772106189574681199946295),944588,a262 (a371 (a476 (a514 (a422 (a285 (a283 (a374 (a599 []))))))))⟩,
  ⟨(86,4322377502876494456693220427930591535),943828,a8 (a371 (a476 (a514 (a422 (a285 (a283 (a374 (a599 []))))))))⟩,
  ⟨(88,4251661394050215418923456090267712426),943073,a8 (a371 (a578 (a200 (a599 []))))⟩,
  ⟨(91,4149630433272158603726441067477271220),941986,a371 (a578 (a200 (a582 (a481 []))))⟩,
  ⟨(93,4083972608841429677817190983084279292),941273,a371 (a578 (a200 (a582 (a481 []))))⟩,
  ⟨(95,4021231534371172004922829866219915982),940588,a10 (a259 (a307 (a602 (a481 []))))⟩,
  ⟨(98,3930306986774943813574401742588100958),939582,a259 (a307 (a602 (a442 (a309 (a235 [])))))⟩,
  ⟨(101,3843400739678798459000264064472214177),938597,a259 (a307 (a602 (a442 (a309 (a235 [])))))⟩,
  ⟨(103,3788209758717750830047232174203315900),937967,a12 (a307 (a602 (a396 (a446 []))))⟩,
  ⟨(106,3708071817859978812972366893468463053),937041,a307 (a602 (a505 []))⟩,
  ⟨(109,3631090897750547568402568924218992383),936142,a14 (a255 (a602 (a505 [])))⟩,
  ⟨(112,3557951510695627515055304974648997892),935257,a14 (a255 (a578 (a358 (a205 (a531 (a517 (a534 (a505 []))))))))⟩,
  ⟨(115,3487832564222500719975957913528538728),934407,a255 (a578 (a358 (a205 (a531 (a588 (a302 (a495 (a505 []))))))))⟩,
  ⟨(118,3420234298313262481254083066145674381),933580,a16 (a578 (a358 (a205 (a531 (a588 (a302 (a495 (a505 []))))))))⟩,
  ⟨(121,3355434998817481622246476914254804198),932773,a578 (a358 (a205 (a531 (a588 (a306 (a91 (a385 (a368 (a505 [])))))))))⟩,
  ⟨(125,3273134865285380240092883090629626033),931727,a18 (a251 (a298 (a606 (a588 (a306 (a91 (a385 (a368 (a505 [])))))))))⟩,
  ⟨(128,3213924622645060723164274722000813636),930958,a18 (a251 (a298 (a606 (a588 (a306 (a91 (a385 (a368 (a505 [])))))))))⟩,
  ⟨(131,3157283717347947813873002452979761513),930217,a251 (a298 (a606 (a588 (a306 (a91 (a521 []))))))⟩,
  ⟨(135,3084694676981001546535949868727527395),929252,a20 (a298 (a606 (a517 (a563 []))))⟩,
  ⟨(139,3015230056447713325211800694464887732),928316,a298 (a606 (a517 (a563 [])))⟩,
  ⟨(142,2965503549313690677503110558362076683),927634,a22 (a245 (a606 (a589 [])))⟩,
  ⟨(146,2901786360617209951876250263676573355),926746,a245 (a535 (a581 (a384 (a589 []))))⟩,
  ⟨(150,2840546807683047668940804814166263091),925882,a24 (a535 (a581 (a384 (a589 []))))⟩,
  ⟨(154,2782144353925685831840410691629789069),925041,a535 (a581 (a300 (a589 [])))⟩,
  ⟨(158,2725973345238584045570898121345248908),924223,a26 (a242 (a291 (a601 (a300 (a589 [])))))⟩,
  ⟨(163,2659221045917463312922006153118465592),923229,a242 (a291 (a601 (a363 (a589 []))))⟩,
  ⟨(167,2608220265670710438535571106564996346),922457,a28 (a291 (a601 (a363 (a501 (a479 (a521 []))))))⟩,
  ⟨(172,2547134600350881350983562965686273641),921517,a291 (a601 (a363 (a154 (a501 (a479 (a521 []))))))⟩,
  ⟨(176,2500185635641463480143185325512693839),920799,a30 (a601 (a363 (a154 (a501 (a479 (a521 []))))))⟩,
  ⟨(181,2444899748883724107187942534307890973),919902,a30 (a601 (a363 (a154 (a237 (a572 (a521 []))))))⟩,
  ⟨(186,2391436705800078587594827701020000980),919036,a428 (a592 (a572 (a521 [])))⟩,
  ⟨(191,2340014128269911306797114744187410375),918193,a528 (a592 (a572 (a521 [])))⟩,
  ⟨(196,2291585461851399290962157977810185130),917380,a236 (a279 (a604 (a572 (a451 (a490 [])))))⟩,
  ⟨(201,2244704851361189553329641726832955120),916581,a33 (a279 (a604 (a572 (a451 (a158 (a490 []))))))⟩,
  ⟨(207,2191043854028265964956065127450890964),915654,a279 (a604 (a572 (a451 (a158 (a490 [])))))⟩,
  ⟨(212,2148307371776536161744578777021129616),914894,a279 (a604 (a256 (a310 (a365 (a479 (a451 (a158 (a490 []))))))))⟩,
  ⟨(218,2099373313171587211615367892980304372),914022,a36 (a604 (a256 (a310 (a365 (a520 (a312 (a95 (a537 []))))))))⟩,
  ⟨(224,2052301052160129020938504810621144059),913163,a604 (a256 (a310 (a365 (a520 (a312 (a95 (a537 [])))))))⟩,
  ⟨(230,2007627606938026478474524945600824127),912333,a37 (a294 (a592 (a373 (a365 (a520 (a312 (a95 (a537 []))))))))⟩,
  ⟨(236,1964842629796669721435602201435615580),911521,a294 (a592 (a373 (a316 (a82 (a223 (a555 (a312 (a95 (a537 [])))))))))⟩,
  ⟨(243,1917054992247038195074233986954152075),910603,a38 (a225 (a592 (a373 (a316 (a82 (a223 (a555 (a312 (a95 (a537 []))))))))))⟩,
  ⟨(249,1878040335556680081898322258956826378),909839,a225 (a592 (a373 (a316 (a82 (a223 (a590 (a537 [])))))))⟩,
  ⟨(256,1834561854789126869285125369545173208),908971,a40 (a549 (a560 (a223 (a590 (a537 [])))))⟩,
  ⟨(263,1792948990690283476521752131165921840),908117,a40 (a549 (a560 (a223 (a590 (a537 [])))))⟩,
  ⟨(270,1753253712711253024483203315894359749),907300,a424 (a425 (a594 (a321 (a83 (a590 (a537 []))))))⟩,
  ⟨(277,1715323414774783002094682127434556253),906500,a42 (a220 (a275 (a605 (a321 (a83 (a590 (a413 (a553 []))))))))⟩,
  ⟨(285,1673814263661702965914004897025092521),905610,a220 (a275 (a605 (a321 (a83 (a590 (a413 (a553 [])))))))⟩,
  ⟨(293,1634455182367872351569314695414618325),904746,a44 (a275 (a605 (a321 (a83 (a555 (a585 []))))))⟩,
  ⟨(300,1601482464925097437484784555872307572),904002,a44 (a275 (a605 (a379 (a555 (a585 [])))))⟩,
  ⟨(309,1560878725564091535974999976143359237),903088,a218 (a605 (a379 (a555 (a585 []))))⟩,
  ⟨(317,1526633517973884262084016568734892775),902296,a46 (a605 (a379 (a324 (a84 (a240 (a520 (a585 [])))))))⟩,
  ⟨(325,1494096539686556010088457285950291900),901513,a46 (a506 (a577 (a240 (a520 (a585 [])))))⟩,
  ⟨(334,1458678035393310502928471127101005033),900663,a506 (a577 (a240 (a520 (a585 []))))⟩,
  ⟨(343,1425006542922029579631310214557222292),899836,a216 (a425 (a577 (a329 (a85 (a520 (a585 []))))))⟩,
  ⟨(353,1389616931579913604449661747136481723),898947,a48 (a425 (a577 (a329 (a85 (a479 (a566 (a553 [])))))))⟩,
  ⟨(362,1358892091128557594263568060881342523),898165,a425 (a577 (a329 (a85 (a479 (a566 (a553 []))))))⟩,
  ⟨(372,1326463647083746126843865744162073916),897320,a465 (a356 (a595 (a392 (a436 (a566 (a553 []))))))⟩,
  ⟨(382,1295714656605320335577672355295970570),896501,a295 (a356 (a595 (a392 (a436 (a566 (a498 (a319 [])))))))⟩,
  ⟨(392,1266206969243896359855775481697597031),895704,a51 (a125 (a356 (a595 (a392 (a436 (a566 (a498 (a319 []))))))))⟩,
  ⟨(403,1235240436999803086439565350276239071),894847,a125 (a356 (a595 (a392 (a436 (a566 (a498 (a239 (a393 []))))))))⟩,
  ⟨(414,1205862061657038674835443561253344783),894017,a356 (a595 (a335 (a87 (a153 (a436 (a566 (a498 (a239 (a393 [])))))))))⟩,
  ⟨(425,1177853160552428405055257295381264113),893210,a53 (a224 (a280 (a595 (a335 (a87 (a153 (a436 (a573 (a239 (a393 []))))))))))⟩,
  ⟨(436,1150944603850404073675977421498758931),892423,a224 (a280 (a595 (a335 (a87 (a153 (a436 (a573 (a239 (a393 [])))))))))⟩,
  ⟨(448,1123090766458768377757506946009104277),891588,a54 (a280 (a577 (a440 (a436 (a573 (a239 (a393 [])))))))⟩,
  ⟨(460,1096518250716050967995514283468477902),890775,a280 (a577 (a440 (a436 (a573 (a445 [])))))⟩,
  ⟨(473,1069018175992177600031008252206117357),889919,a208 (a577 (a440 (a436 (a573 (a445 [])))))⟩,
  ⟨(485,1044972516343391913609413606182306434),889153,a56 (a577 (a440 (a340 (a88 (a494 (a573 (a445 [])))))))⟩,
  ⟨(499,1018156285810657563822352397377917908),888279,a577 (a440 (a340 (a88 (a494 (a543 (a455 (a445 [])))))))⟩,
  ⟨(512,994353815692516429671189262675787682),887491,a390 (a510 (a552 (a440 (a340 (a88 (a494 (a543 (a455 (a445 [])))))))))⟩,
  ⟨(526,970066619960597797838373375852516295),886667,a212 (a510 (a552 (a440 (a402 (a494 (a543 (a455 (a445 []))))))))⟩,
  ⟨(540,946900131518895572204443812862962939),885865,a58 (a510 (a591 (a543 (a455 (a445 [])))))⟩,
  ⟨(555,923264148678524613947411741521106831),885027,a510 (a591 (a543 (a344 (a98 (a249 (a397 (a445 [])))))))⟩,
  ⟨(570,900649134766819650098605054189331958),884213,a206 (a355 (a591 (a543 (a344 (a98 (a249 (a397 (a445 []))))))))⟩,
  ⟨(585,879211789536227681549365673885364291),883422,a60 (a355 (a591 (a543 (a344 (a98 (a249 (a523 [])))))))⟩,
  ⟨(601,857413635587083356037501180686453986),882600,a355 (a591 (a484 (a567 [])))⟩,
  ⟨(617,836580032370782703256679427457861279),881801,a204 (a230 (a591 (a484 (a567 []))))⟩,
  ⟨(634,815585254456641324454188015898340898),880976,a62 (a230 (a552 (a488 (a89 (a270 (a369 (a484 (a567 []))))))))⟩,
  ⟨(651,795647159235293964905094571504029009),880164,a62 (a230 (a552 (a575 (a271 (a471 (a439 (a567 [])))))))⟩,
  ⟨(668,776518823179438541570448683253277310),879382,a230 (a552 (a575 (a271 (a471 (a439 (a567 []))))))⟩,
  ⟨(686,757354808895583163523234289418464352),878577,a63 (a552 (a575 (a271 (a471 (a486 (a567 []))))))⟩,
  ⟨(705,738010768470243562632803221812441552),877748,a552 (a575 (a349 (a471 (a486 (a567 [])))))⟩,
  ⟨(724,719688083539814190868445543923935614),876944,a418 (a357 (a515 (a575 (a349 (a471 (a524 (a523 [])))))))⟩,
  ⟨(744,701241065657426598619161048012188498),876120,a228 (a357 (a515 (a575 (a349 (a471 (a524 (a523 [])))))))⟩,
  ⟨(764,683770295605719305253629755517725994),875319,a65 (a357 (a515 (a488 (a89 (a461 (a273 (a576 (a523 []))))))))⟩,
  ⟨(784,667138935074833056429043401561099109),874540,a357 (a515 (a532 (a461 (a273 (a576 (a523 []))))))⟩,
  ⟨(806,649634434347270990460609437806308547),873705,a202 (a281 (a515 (a532 (a461 (a273 (a576 (a523 [])))))))⟩,
  ⟨(827,633840427434500384404264420865219401),872931,a67 (a281 (a515 (a564 (a576 (a523 [])))))⟩,
  ⟨(850,617344087033085938113457648782062110),872105,a281 (a515 (a564 (a576 (a452 (a419 (a445 []))))))⟩,
  ⟨(873,601631978043828753923592801691726337),871303,a201 (a515 (a564 (a576 (a452 (a419 (a445 []))))))⟩,
  ⟨(896,586724900203380918528555126146983024),870522,a69 (a515 (a564 (a331 (a196 (a336 (a524 (a452 (a419 (a445 [])))))))))⟩,
  ⟨(920,571920345805587125662882485817556932),869729,a515 (a564 (a331 (a196 (a336 (a524 (a452 (a419 (a179 (a141 (a197 (a102 (a393 []))))))))))))⟩,
  ⟨(945,557187335847792361794959897181541724),868925,a200 (a284 (a362 (a427 (a475 (a564 (a331 (a196 (a336 (a524 (a452 (a419 (a179 (a141 (a197 (a102 (a393 []))))))))))))))))⟩,
  ⟨(971,542711537053593428949046364078843644),868113,a71 (a284 (a362 (a427 (a475 (a564 (a331 (a196 (a336 (a524 (a166 (a198 (a404 (a419 (a179 (a141 (a197 (a102 (a393 []))))))))))))))))))⟩,
  ⟨(997,528926059940431206465790424360483324),867322,a284 (a362 (a427 (a475 (a564 (a331 (a196 (a336 (a524 (a166 (a198 (a404 (a419 (a179 (a141 (a197 (a102 (a175 (a140 (a199 (a103 []))))))))))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step28 : link row28 state28 state29 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step29 : link row29 state29 state30 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step28
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step29
