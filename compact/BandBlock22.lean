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
namespace R22
def a0 (xs : List Step) : List Step := ⟨1,953624,(16,850084098690741286696363098560520375425306315)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,950875,(17,834041320130852782058551466855092684396376096)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,948290,(18,814428232315195241500670784978787238748838969)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,945852,(19,795924845186659103891332465697909399779056651)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,943545,(20,778412545248338035134683423594208982888108279)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,941355,(21,761785274863212249132298887014862507391401519)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,939272,(22,745961338016352538975198096543196728311187937)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,937286,(23,730882211783785393489466871812417490579909567)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,935388,(24,716465100351201937343391990605883004701904604)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,933572,(25,702660798515068709143748401868070272570360829)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,931830,(26,689376019573374769319768093527592205244390735)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,930157,(27,676654733127997146339688936564894107080709861)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,928547,(28,664421525260618683667706003252099806833151940)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,926997,(29,652586145517675641268411825809117787999728459)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,925502,(30,641222252528753396858402242367322589583575694)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,924058,(31,630238925859979311070965796440022833035187251)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,922662,(32,619579630038308425439131222353866179264287306)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,921311,(33,609308086760121566167632561864535481571407600)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,920002,(34,599349092818484975309698333101917141499625011)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,918733,(35,589650541608557541685084280067815011300927393)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,917501,(36,580279345274770180496727489140057386058696722)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,916305,(37,571135706900935947600421840506710885854288378)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,915142,(38,562285074886949511854780403245307125171400672)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,914011,(39,553681658114407750617230335373633711355441846)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,912909,(40,545250295918245387312484728209913840695942123)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,911837,(41,537084344467079271051180582367819682523418398)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,910791,(42,529083660889974317266913139813641494844561097)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,909771,(43,521323095876695052686420689765461554904836139)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,908775,(44,513703397231833191939499315904339471401162519)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,907803,(45,506298472811409427086235675301365362135391775)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,906854,(46,499026629974247781721238972855642330269929342)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,905018,(48,485011819009656302034411587789969357500834643)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,903260,(50,471582065955626131108694106682644932351135054)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,901575,(52,458981437138229129939209001904710731553816276)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,900757,(53,452892741112408837196530176030100800586712176)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,899170,(55,441297311686253463648114453303303372766172582)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,898399,(56,435679549086179052924574915813867649644292427)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,896899,(58,424971949049604474005854664642535029077115691)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,896169,(59,419830654825041583133568375854637186380348729)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,894748,(61,409883659254689790609284068934898826552451227)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,892704,(64,395915939089183776496595932020744889708129301)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,891397,(66,387116234848715450756586310458669110890066441)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,890131,(68,378764144182971731978441368093271313670326770)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,888303,(71,366889563457087450960511244222639155565368611)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,887129,(73,359390858055663304972168484960936980097346160)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,885988,(75,352252734280109385541822202684491798375315075)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,884878,(77,345338038479005357920163064199963763687131663)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,882747,(81,332448145654975809240932487702438522994025762)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,881219,(84,323398706625231566016170655716517317396657147)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,879269,(88,312118874944707305937014471807798516743279269)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,877867,(91,304188676213289335204456221532489162202702905)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,876070,(95,294253789589049763906647121323172846283850634)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,874774,(98,287246364863544989813077797442692333260192428)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,873519,(101,280551038064021202315449004560682714323404749)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,871512,(106,270143060049035725635584480849985770186594202)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,870354,(109,264250384472552089691693595682771480909239619)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,868136,(115,253277007708766629075316935117828325613590557)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,866036,(121,243185803371801364827707091328223534178959372)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,864696,(125,236927369955439600028344009092495368807506614)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,862768,(131,228113847867769142714901872982262582078324581)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,860336,(139,217376509404978399400996355236156527952238431)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,858325,(146,208815972702878072476200668228242676321462980)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,857221,(150,204203686222855192682463726228944005073895632)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,855103,(158,195674677731648857821452897874893999270787008)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,853835,(163,190658177249085800603046396812359492515407988)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,851653,(172,182333289019463845338421105800054790918301753)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,849587,(181,174709488328486077738336412791219878025297142)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,847414,(191,166975018783042700684741151101743902665375597)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,845357,(201,159899754966520003146444250716199187324243061)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,844174,(207,155930327679953495924317255157742359224393422)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,842095,(218,149185554085703766293087128911617924985241432)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,841007,(224,145752839467954481411608217022462432419685024)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,838920,(236,139323971066980532645560048372631395918517116)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,837753,(243,135843658324097800063727479650414329485979098)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,835676,(256,129820779365744246338085583371303631394880193)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,832545,(277,121177546069190200238800267240813114782463634)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,829389,(300,112961321083869270828863626003564829416660094)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,826233,(325,105213921177680327573069945708131133350402301)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,824115,(343,100264932645944857445179519719065120719645135)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,820936,(372,93215698448065391652483299436433889279539967)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,818892,(392,88912596794772905603528290699080804343712043)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,816765,(414,84617531122246392997526323823607046622463587)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,814754,(436,80730402078334758532499054174214394046776677)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,812678,(460,76865910500074691286408261102400246452322288)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,809534,(499,71322303690805464668133024318448627209297358)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,805445,(555,64634057098797933081808878907654124840916975)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,801393,(617,58546069961505149311231303461594177524409470)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,797358,(686,52978200247788753048876663195868815001832203)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,794282,(744,49055060089029040473999197552447804865222465)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,792304,(784,46670294090427074563697366615803123926383715)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,789260,(850,43194950686574873113118573541638024366905601)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,786291,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,783288,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨2,779293,(555,64634057098797933081808878907654124840916975)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨2,775373,(617,58546069961505149311231303461594177524409470)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨2,771469,(686,52978200247788753048876663195868815001832203)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨2,768493,(744,49055060089029040473999197552447804865222465)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨2,763634,(850,43194950686574873113118573541638024366905601)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨2,757856,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨3,751920,(784,46670294090427074563697366615803123926383715)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨3,746214,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨4,740713,(806,45452475629236283552033255181690733462420977)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨4,736061,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨5,725499,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨7,713968,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨9,705474,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨13,693228,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨21,677577,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨1,883798,(79,338769709677530043121848592006746022757443346)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨1,807506,(526,67929102545750855932559029418670578757164179)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨1,861533,(135,222622986046976105990892970556736807893242248)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨1,894055,(62,405130658061777057789763250361491677339896687)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨1,869229,(112,258644434729482361546610714316702573970494667)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨5,730102,(873,42101427391932984362942836776646079241856767)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨1,834604,(263,126803409242777293453320411946417519133248138)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨1,803428,(585,61535771417707334772754749480274606026111834)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨1,904130,(49,478241019988744539848394959491712492282606348)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨1,831417,(285,118185023309752353644589377569503055608319226)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨1,828222,(309,110034995508915344875205733065473658556518300)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨6,719228,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨1,799349,(651,55664244276022508302165982621923278136834042)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,880232,(86,317634929382162769998116671359726728405139738)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,867072,(118,248116805271849090795789216006955540233883541)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,822988,(353,97719528517623475252221198955109109874601081)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,872704,(103,276289988701399280990936202983266356626941057)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,889512,(69,374697013753304249647283538771624225861986560)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,856148,(154,199863455746649442100987259617820624955878463)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,852850,(167,186876113090999497464494204370177343964074234)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨1,876958,(93,299113059642767588886762471779389635842514843)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨2,760762,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,863720,(128,232426177235617749768884458021261141953953808)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,859461,(142,213622687375755667885743960766046525001910398)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,848485,(186,170738382309092175879933270608298427457994585)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,811600,(473,74930788459961429826807499584355744689128528)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,850721,(176,178845088573412274156958340172427621819485275)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨17,684429,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,846372,(196,163333951071223719432927178836956071483206492)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨3,755733,(705,51626346895896005632008674913494290900678646)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨11,698765,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,843215,(212,152783955019684974519698353150852364258072781)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨2,766579,(784,46670294090427074563697366615803123926383715)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨1,839949,(230,142450382044780740022708334258084220588300892)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨2,781287,(526,67929102545750855932559029418670578757164179)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨1,836780,(249,133004046899974120381075073209022554443951877)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨3,749032,(850,43194950686574873113118573541638024366905601)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨2,777342,(585,61535771417707334772754749480274606026111834)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨1,833560,(270,123924329861936144880920751170156785669591856)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨3,743364,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,796321,(705,51626346895896005632008674913494290900678646)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,773395,(651,55664244276022508302165982621923278136834042)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,830322,(293,115333717284402331188408851229958581905939991)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,825159,(334,102675319767377089509754838905760452194884308)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨1,827215,(317,107564774051053268465244300115515755578080168)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,791260,(806,45452475629236283552033255181690733462420977)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨4,733250,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨8,709442,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,822002,(362,95536897725415168822617924152651524057931207)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,817813,(403,86711675246095532338343812017926040092741823)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,819900,(382,91012328308593331448262605613893388305773122)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,788257,(873,42101427391932984362942836776646079241856767)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,785288,(945,39003370048008654327267803368186505218349199)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,813701,(448,78742648254848066310523534700145339935810528)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,815746,(425,82631424031340895309892686184075886140082242)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,810632,(485,73215069873984401697281356451012564945069814)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,721986,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,808544,(512,69651837248703162260866513899512444084786436)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,806496,(540,66296197343310913992381673003932695289556734)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨1,804422,(570,63048328775333352739451575515149892569236755)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨3,753797,(744,49055060089029040473999197552447804865222465)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,802396,(601,60003099793249170659989994521215634709093485)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,738840,(850,43194950686574873113118573541638024366905601)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,800356,(634,57066141188625742466476309394335186830704749)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨15,688521,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,798368,(668,54329476291013218381929583262709279822952988)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,795313,(724,50345978974810208820716689663219513235231716)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,770466,(705,51626346895896005632008674913494290900678646)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨10,701944,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,793279,(764,47832093687075435904940282169518846560844771)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,765570,(806,45452475629236283552033255181690733462420977)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,790292,(827,44348175222765529573780829101133533550130890)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,728281,(920,40029565574927179225349560297264110156500940)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨1,787282,(896,41061515993854364036200099823030202115524329)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨2,762664,(873,42101427391932984362942836776646079241856767)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,784274,(971,37991525018293567878474599907713617195039518)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨7,715791,(945,39003370048008654327267803368186505218349199)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨2,759791,(945,39003370048008654327267803368186505218349199)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,782292,(512,69651837248703162260866513899512444084786436)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,780311,(540,66296197343310913992381673003932695289556734)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,778304,(570,63048328775333352739451575515149892569236755)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨3,750930,(806,45452475629236283552033255181690733462420977)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,776344,(601,60003099793249170659989994521215634709093485)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,774370,(634,57066141188625742466476309394335186830704749)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,695876,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨19,680814,(997,37031832336905102950980707635893022386790352)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨8,711254,(945,39003370048008654327267803368186505218349199)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,748080,(873,42101427391932984362942836776646079241856767)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,772446,(668,54329476291013218381929583262709279822952988)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨2,769491,(724,50345978974810208820716689663219513235231716)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨3,745262,(945,39003370048008654327267803368186505218349199)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨6,723791,(873,42101427391932984362942836776646079241856767)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨5,731987,(827,44348175222765529573780829101133533550130890)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,767523,(764,47832093687075435904940282169518846560844771)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨2,764632,(827,44348175222765529573780829101133533550130890)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨3,756716,(686,52978200247788753048876663195868815001832203)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,741690,(784,46670294090427074563697366615803123926383715)⟩ :: xs
def a205 (xs : List Step) : List Step := a72 (a73 xs)
def a206 (xs : List Step) : List Step := a70 (a71 xs)
def a207 (xs : List Step) : List Step := a74 (a114 xs)
def a208 (xs : List Step) : List Step := a76 (a118 xs)
def a209 (xs : List Step) : List Step := a75 (a117 xs)
def a210 (xs : List Step) : List Step := a68 (a69 xs)
def a211 (xs : List Step) : List Step := a78 (a123 xs)
def a212 (xs : List Step) : List Step := a63 (a64 xs)
def a213 (xs : List Step) : List Step := a61 (a62 xs)
def a214 (xs : List Step) : List Step := a110 (a60 xs)
def a215 (xs : List Step) : List Step := a57 (a58 xs)
def a216 (xs : List Step) : List Step := a83 (a133 xs)
def a217 (xs : List Step) : List Step := a88 (a89 xs)
def a218 (xs : List Step) : List Step := a54 (a55 xs)
def a219 (xs : List Step) : List Step := a113 (a103 xs)
def a220 (xs : List Step) : List Step := a95 (a96 xs)
def a221 (xs : List Step) : List Step := a52 (a53 xs)
def a222 (xs : List Step) : List Step := a112 (a56 xs)
def a223 (xs : List Step) : List Step := a119 (a104 xs)
def a224 (xs : List Step) : List Step := a98 (a137 xs)
def a225 (xs : List Step) : List Step := a49 (a50 xs)
def a226 (xs : List Step) : List Step := a101 (a102 xs)
def a227 (xs : List Step) : List Step := a47 (a48 xs)
def a228 (xs : List Step) : List Step := a127 (a65 xs)
def a229 (xs : List Step) : List Step := a45 (a46 xs)
def a230 (xs : List Step) : List Step := a43 (a44 xs)
def a231 (xs : List Step) : List Step := a132 (a67 xs)
def a232 (xs : List Step) : List Step := a109 (a85 xs)
def a233 (xs : List Step) : List Step := a41 (a42 xs)
def a234 (xs : List Step) : List Step := a135 (a107 xs)
def a235 (xs : List Step) : List Step := a134 (a66 xs)
def a236 (xs : List Step) : List Step := a87 (a148 xs)
def a237 (xs : List Step) : List Step := a115 (a86 xs)
def a238 (xs : List Step) : List Step := a81 (a82 xs)
def a239 (xs : List Step) : List Step := a37 (a38 xs)
def a240 (xs : List Step) : List Step := a97 (a129 xs)
def a241 (xs : List Step) : List Step := a91 (a92 xs)
def a242 (xs : List Step) : List Step := a77 (a151 xs)
def a243 (xs : List Step) : List Step := a138 (a106 xs)
def a244 (xs : List Step) : List Step := a35 (a36 xs)
def a245 (xs : List Step) : List Step := a111 (a40 xs)
def a246 (xs : List Step) : List Step := a130 (a59 xs)
def a247 (xs : List Step) : List Step := a33 (a34 xs)
def a248 (xs : List Step) : List Step := a79 (a80 xs)
def a249 (xs : List Step) : List Step := a100 (a147 xs)
def a250 (xs : List Step) : List Step := a155 (a105 xs)
def a251 (xs : List Step) : List Step := a29 (a30 xs)
def a252 (xs : List Step) : List Step := a27 (a28 xs)
def a253 (xs : List Step) : List Step := a128 (a51 xs)
def a254 (xs : List Step) : List Step := a90 (a159 xs)
def a255 (xs : List Step) : List Step := a25 (a26 xs)
def a256 (xs : List Step) : List Step := a142 (a93 xs)
def a257 (xs : List Step) : List Step := a99 (a144 xs)
def a258 (xs : List Step) : List Step := a145 (a94 xs)
def a259 (xs : List Step) : List Step := a23 (a24 xs)
def a260 (xs : List Step) : List Step := a21 (a22 xs)
def a261 (xs : List Step) : List Step := a116 (a32 xs)
def a262 (xs : List Step) : List Step := a163 (a84 xs)
def a263 (xs : List Step) : List Step := a19 (a20 xs)
def a264 (xs : List Step) : List Step := a17 (a18 xs)
def a265 (xs : List Step) : List Step := a15 (a16 xs)
def a266 (xs : List Step) : List Step := a13 (a14 xs)
def a267 (xs : List Step) : List Step := a11 (a12 xs)
def a268 (xs : List Step) : List Step := a171 (a120 xs)
def a269 (xs : List Step) : List Step := a9 (a10 xs)
def a270 (xs : List Step) : List Step := a7 (a8 xs)
def a271 (xs : List Step) : List Step := a5 (a6 xs)
def a272 (xs : List Step) : List Step := a140 (a178 xs)
def a273 (xs : List Step) : List Step := a153 (a179 xs)
def a274 (xs : List Step) : List Step := a3 (a4 xs)
def a275 (xs : List Step) : List Step := a1 (a2 xs)
def a276 (xs : List Step) : List Step := a160 (a183 xs)
def a277 (xs : List Step) : List Step := a191 (a149 xs)
def a278 (xs : List Step) : List Step := a175 (a197 xs)
def a279 (xs : List Step) : List Step := a199 (a164 xs)
def a280 (xs : List Step) : List Step := a154 (a200 xs)
def a281 (xs : List Step) : List Step := a218 (a222 xs)
def a282 (xs : List Step) : List Step := a108 (a227 xs)
def a283 (xs : List Step) : List Step := a126 (a212 xs)
def a284 (xs : List Step) : List Step := a230 (a229 xs)
def a285 (xs : List Step) : List Step := a122 (a215 xs)
def a286 (xs : List Step) : List Step := a235 (a231 xs)
def a287 (xs : List Step) : List Step := a136 (a210 xs)
def a288 (xs : List Step) : List Step := a139 (a206 xs)
def a289 (xs : List Step) : List Step := a141 (a205 xs)
def a290 (xs : List Step) : List Step := a143 (a207 xs)
def a291 (xs : List Step) : List Step := a146 (a209 xs)
def a292 (xs : List Step) : List Step := a84 (a232 xs)
def a293 (xs : List Step) : List Step := a239 (a39 xs)
def a294 (xs : List Step) : List Step := a131 (a213 xs)
def a295 (xs : List Step) : List Step := a242 (a211 xs)
def a296 (xs : List Step) : List Step := a150 (a208 xs)
def a297 (xs : List Step) : List Step := a90 (a241 xs)
def a298 (xs : List Step) : List Step := a245 (a233 xs)
def a299 (xs : List Step) : List Step := a246 (a214 xs)
def a300 (xs : List Step) : List Step := a121 (a225 xs)
def a301 (xs : List Step) : List Step := a221 (a124 xs)
def a302 (xs : List Step) : List Step := a247 (a244 xs)
def a303 (xs : List Step) : List Step := a237 (a120 xs)
def a304 (xs : List Step) : List Step := a248 (a238 xs)
def a305 (xs : List Step) : List Step := a251 (a31 xs)
def a306 (xs : List Step) : List Step := a219 (a223 xs)
def a307 (xs : List Step) : List Step := a156 (a79 xs)
def a308 (xs : List Step) : List Step := a158 (a80 xs)
def a309 (xs : List Step) : List Step := a240 (a224 xs)
def a310 (xs : List Step) : List Step := a255 (a252 xs)
def a311 (xs : List Step) : List Step := a161 (a216 xs)
def a312 (xs : List Step) : List Step := a157 (a81 xs)
def a313 (xs : List Step) : List Step := a162 (a82 xs)
def a314 (xs : List Step) : List Step := a260 (a259 xs)
def a315 (xs : List Step) : List Step := a256 (a258 xs)
def a316 (xs : List Step) : List Step := a257 (a249 xs)
def a317 (xs : List Step) : List Step := a87 (a217 xs)
def a318 (xs : List Step) : List Step := a100 (a226 xs)
def a319 (xs : List Step) : List Step := a262 (a165 xs)
def a320 (xs : List Step) : List Step := a264 (a263 xs)
def a321 (xs : List Step) : List Step := a94 (a220 xs)
def a322 (xs : List Step) : List Step := a109 (a166 xs)
def a323 (xs : List Step) : List Step := a85 (a167 xs)
def a324 (xs : List Step) : List Step := a266 (a265 xs)
def a325 (xs : List Step) : List Step := a115 (a169 xs)
def a326 (xs : List Step) : List Step := a243 (a234 xs)
def a327 (xs : List Step) : List Step := a101 (a170 xs)
def a328 (xs : List Step) : List Step := a86 (a268 xs)
def a329 (xs : List Step) : List Step := a269 (a267 xs)
def a330 (xs : List Step) : List Step := a105 (a106 xs)
def a331 (xs : List Step) : List Step := a173 (a236 xs)
def a332 (xs : List Step) : List Step := a98 (a99 xs)
def a333 (xs : List Step) : List Step := a102 (a154 xs)
def a334 (xs : List Step) : List Step := a250 (a176 xs)
def a335 (xs : List Step) : List Step := a174 (a88 xs)
def a336 (xs : List Step) : List Step := a177 (a89 xs)
def a337 (xs : List Step) : List Step := a271 (a270 xs)
def a338 (xs : List Step) : List Step := a273 (a254 xs)
def a339 (xs : List Step) : List Step := a66 (a67 xs)
def a340 (xs : List Step) : List Step := a113 (a180 xs)
def a341 (xs : List Step) : List Step := a181 (a91 xs)
def a342 (xs : List Step) : List Step := a160 (a92 xs)
def a343 (xs : List Step) : List Step := a96 (a272 xs)
def a344 (xs : List Step) : List Step := a97 (a182 xs)
def a345 (xs : List Step) : List Step := a275 (a274 xs)
def a346 (xs : List Step) : List Step := a95 (a175 xs)
def a347 (xs : List Step) : List Step := a119 (a184 xs)
def a348 (xs : List Step) : List Step := a129 (a185 xs)
def a349 (xs : List Step) : List Step := a103 (a164 xs)
def a350 (xs : List Step) : List Step := a186 (a142 xs)
def a351 (xs : List Step) : List Step := a187 (a93 xs)
def a352 (xs : List Step) : List Step := a189 (a144 xs)
def a353 (xs : List Step) : List Step := a77 (a78 xs)
def a354 (xs : List Step) : List Step := a188 (a145 xs)
def a355 (xs : List Step) : List Step := a138 (a192 xs)
def a356 (xs : List Step) : List Step := a172 (a135 xs)
def a357 (xs : List Step) : List Step := a193 (a107 xs)
def a358 (xs : List Step) : List Step := a104 (a194 xs)
def a359 (xs : List Step) : List Step := a277 (a196 xs)
def a360 (xs : List Step) : List Step := a75 (a76 xs)
def a361 (xs : List Step) : List Step := a198 (a147 xs)
def a362 (xs : List Step) : List Step := a283 (a228 xs)
def a363 (xs : List Step) : List Step := a284 (a282 xs)
def a364 (xs : List Step) : List Step := a281 (a285 xs)
def a365 (xs : List Step) : List Step := a286 (a287 xs)
def a366 (xs : List Step) : List Step := a288 (a289 xs)
def a367 (xs : List Step) : List Step := a290 (a291 xs)
def a368 (xs : List Step) : List Step := a152 (a295 xs)
def a369 (xs : List Step) : List Step := a302 (a293 xs)
def a370 (xs : List Step) : List Step := a299 (a294 xs)
def a371 (xs : List Step) : List Step := a307 (a308 xs)
def a372 (xs : List Step) : List Step := a253 (a301 xs)
def a373 (xs : List Step) : List Step := a310 (a305 xs)
def a374 (xs : List Step) : List Step := a292 (a303 xs)
def a375 (xs : List Step) : List Step := a312 (a313 xs)
def a376 (xs : List Step) : List Step := a317 (a297 xs)
def a377 (xs : List Step) : List Step := a311 (a319 xs)
def a378 (xs : List Step) : List Step := a320 (a314 xs)
def a379 (xs : List Step) : List Step := a298 (a125 xs)
def a380 (xs : List Step) : List Step := a315 (a149 xs)
def a381 (xs : List Step) : List Step := a140 (a309 xs)
def a382 (xs : List Step) : List Step := a322 (a323 xs)
def a383 (xs : List Step) : List Step := a93 (a321 xs)
def a384 (xs : List Step) : List Step := a325 (a328 xs)
def a385 (xs : List Step) : List Step := a329 (a324 xs)
def a386 (xs : List Step) : List Step := a206 (a205 xs)
def a387 (xs : List Step) : List Step := a332 (a318 xs)
def a388 (xs : List Step) : List Step := a209 (a208 xs)
def a389 (xs : List Step) : List Step := a77 (a211 xs)
def a390 (xs : List Step) : List Step := a327 (a333 xs)
def a391 (xs : List Step) : List Step := a330 (a107 xs)
def a392 (xs : List Step) : List Step := a331 (a335 xs)
def a393 (xs : List Step) : List Step := a304 (a83 xs)
def a394 (xs : List Step) : List Step := a336 (a338 xs)
def a395 (xs : List Step) : List Step := a339 (a210 xs)
def a396 (xs : List Step) : List Step := a236 (a217 xs)
def a397 (xs : List Step) : List Step := a316 (a226 xs)
def a398 (xs : List Step) : List Step := a345 (a337 xs)
def a399 (xs : List Step) : List Step := a59 (a214 xs)
def a400 (xs : List Step) : List Step := a341 (a276 xs)
def a401 (xs : List Step) : List Step := a91 (a342 xs)
def a402 (xs : List Step) : List Step := a224 (a168 xs)
def a403 (xs : List Step) : List Step := a153 (a254 xs)
def a404 (xs : List Step) : List Step := a172 (a234 xs)
def a405 (xs : List Step) : List Step := a344 (a348 xs)
def a406 (xs : List Step) : List Step := a213 (a212 xs)
def a407 (xs : List Step) : List Step := a346 (a343 xs)
def a408 (xs : List Step) : List Step := a250 (a326 xs)
def a409 (xs : List Step) : List Step := a340 (a349 xs)
def a410 (xs : List Step) : List Step := a92 (a350 xs)
def a411 (xs : List Step) : List Step := a51 (a221 xs)
def a412 (xs : List Step) : List Step := a306 (a105 xs)
def a413 (xs : List Step) : List Step := a219 (a164 xs)
def a414 (xs : List Step) : List Step := a99 (a352 xs)
def a415 (xs : List Step) : List Step := a334 (a243 xs)
def a416 (xs : List Step) : List Step := a351 (a354 xs)
def a417 (xs : List Step) : List Step := a190 (a94 xs)
def a418 (xs : List Step) : List Step := a355 (a106 xs)
def a419 (xs : List Step) : List Step := a356 (a357 xs)
def a420 (xs : List Step) : List Step := a347 (a358 xs)
def a421 (xs : List Step) : List Step := a360 (a353 xs)
def a422 (xs : List Step) : List Step := a359 (a95 xs)
def a423 (xs : List Step) : List Step := a195 (a100 xs)
def a424 (xs : List Step) : List Step := a103 (a279 xs)
def a425 (xs : List Step) : List Step := a40 (a233 xs)
def a426 (xs : List Step) : List Step := a157 (a238 xs)
def a427 (xs : List Step) : List Step := a102 (a280 xs)
def a428 (xs : List Step) : List Step := a218 (a56 xs)
def a429 (xs : List Step) : List Step := a278 (a96 xs)
def a430 (xs : List Step) : List Step := a201 (a272 xs)
def a431 (xs : List Step) : List Step := a370 (a362 xs)
def a432 (xs : List Step) : List Step := a296 (a368 xs)
def a433 (xs : List Step) : List Step := a366 (a367 xs)
def a434 (xs : List Step) : List Step := a363 (a300 xs)
def a435 (xs : List Step) : List Step := a372 (a364 xs)
def a436 (xs : List Step) : List Step := a371 (a375 xs)
def a437 (xs : List Step) : List Step := a261 (a369 xs)
def a438 (xs : List Step) : List Step := a378 (a373 xs)
def a439 (xs : List Step) : List Step := a377 (a382 xs)
def a440 (xs : List Step) : List Step := a376 (a383 xs)
def a441 (xs : List Step) : List Step := a220 (a381 xs)
def a442 (xs : List Step) : List Step := a216 (a374 xs)
def a443 (xs : List Step) : List Step := a207 (a388 xs)
def a444 (xs : List Step) : List Step := a384 (a392 xs)
def a445 (xs : List Step) : List Step := a395 (a386 xs)
def a446 (xs : List Step) : List Step := a398 (a385 xs)
def a447 (xs : List Step) : List Step := a97 (a387 xs)
def a448 (xs : List Step) : List Step := a394 (a400 xs)
def a449 (xs : List Step) : List Step := a401 (a380 xs)
def a450 (xs : List Step) : List Step := a406 (a65 xs)
def a451 (xs : List Step) : List Step := a389 (a304 xs)
def a452 (xs : List Step) : List Step := a316 (a390 xs)
def a453 (xs : List Step) : List Step := a405 (a402 xs)
def a454 (xs : List Step) : List Step := a306 (a391 xs)
def a455 (xs : List Step) : List Step := a412 (a326 xs)
def a456 (xs : List Step) : List Step := a397 (a154 xs)
def a457 (xs : List Step) : List Step := a413 (a223 xs)
def a458 (xs : List Step) : List Step := a415 (a404 xs)
def a459 (xs : List Step) : List Step := a410 (a416 xs)
def a460 (xs : List Step) : List Step := a396 (a403 xs)
def a461 (xs : List Step) : List Step := a334 (a418 xs)
def a462 (xs : List Step) : List Step := a225 (a411 xs)
def a463 (xs : List Step) : List Step := a215 (a399 xs)
def a464 (xs : List Step) : List Step := a393 (a292 xs)
def a465 (xs : List Step) : List Step := a409 (a347 xs)
def a466 (xs : List Step) : List Step := a417 (a422 xs)
def a467 (xs : List Step) : List Step := a99 (a318 xs)
def a468 (xs : List Step) : List Step := a414 (a423 xs)
def a469 (xs : List Step) : List Step := a219 (a104 xs)
def a470 (xs : List Step) : List Step := a153 (a297 xs)
def a471 (xs : List Step) : List Step := a340 (a424 xs)
def a472 (xs : List Step) : List Step := a74 (a421 xs)
def a473 (xs : List Step) : List Step := a51 (a301 xs)
def a474 (xs : List Step) : List Step := a277 (a407 xs)
def a475 (xs : List Step) : List Step := a309 (a168 xs)
def a476 (xs : List Step) : List Step := a327 (a427 xs)
def a477 (xs : List Step) : List Step := a250 (a243 xs)
def a478 (xs : List Step) : List Step := a278 (a343 xs)
def a479 (xs : List Step) : List Step := a429 (a430 xs)
def a480 (xs : List Step) : List Step := a431 (a365 xs)
def a481 (xs : List Step) : List Step := a433 (a432 xs)
def a482 (xs : List Step) : List Step := a434 (a435 xs)
def a483 (xs : List Step) : List Step := a436 (a439 xs)
def a484 (xs : List Step) : List Step := a437 (a379 xs)
def a485 (xs : List Step) : List Step := a446 (a438 xs)
def a486 (xs : List Step) : List Step := a440 (a447 xs)
def a487 (xs : List Step) : List Step := a444 (a448 xs)
def a488 (xs : List Step) : List Step := a450 (a445 xs)
def a489 (xs : List Step) : List Step := a451 (a442 xs)
def a490 (xs : List Step) : List Step := a449 (a441 xs)
def a491 (xs : List Step) : List Step := a393 (a374 xs)
def a492 (xs : List Step) : List Step := a461 (a419 xs)
def a493 (xs : List Step) : List Step := a363 (a462 xs)
def a494 (xs : List Step) : List Step := a443 (a389 xs)
def a495 (xs : List Step) : List Step := a281 (a463 xs)
def a496 (xs : List Step) : List Step := a456 (a306 xs)
def a497 (xs : List Step) : List Step := a452 (a457 xs)
def a498 (xs : List Step) : List Step := a240 (a387 xs)
def a499 (xs : List Step) : List Step := a465 (a104 xs)
def a500 (xs : List Step) : List Step := a453 (a414 xs)
def a501 (xs : List Step) : List Step := a249 (a390 xs)
def a502 (xs : List Step) : List Step := a32 (a369 xs)
def a503 (xs : List Step) : List Step := a459 (a466 xs)
def a504 (xs : List Step) : List Step := a397 (a455 xs)
def a505 (xs : List Step) : List Step := a364 (a399 xs)
def a506 (xs : List Step) : List Step := a468 (a361 xs)
def a507 (xs : List Step) : List Step := a469 (a391 xs)
def a508 (xs : List Step) : List Step := a396 (a470 xs)
def a509 (xs : List Step) : List Step := a303 (a460 xs)
def a510 (xs : List Step) : List Step := a380 (a407 xs)
def a511 (xs : List Step) : List Step := a471 (a420 xs)
def a512 (xs : List Step) : List Step := a464 (a86 xs)
def a513 (xs : List Step) : List Step := a337 (a385 xs)
def a514 (xs : List Step) : List Step := a417 (a474 xs)
def a515 (xs : List Step) : List Step := a213 (a362 xs)
def a516 (xs : List Step) : List Step := a210 (a386 xs)
def a517 (xs : List Step) : List Step := a381 (a467 xs)
def a518 (xs : List Step) : List Step := a371 (a426 xs)
def a519 (xs : List Step) : List Step := a477 (a404 xs)
def a520 (xs : List Step) : List Step := a384 (a331 xs)
def a521 (xs : List Step) : List Step := a217 (a403 xs)
def a522 (xs : List Step) : List Step := a409 (a223 xs)
def a523 (xs : List Step) : List Step := a482 (a480 xs)
def a524 (xs : List Step) : List Step := a481 (a483 xs)
def a525 (xs : List Step) : List Step := a0 (a485 xs)
def a526 (xs : List Step) : List Step := a438 (a484 xs)
def a527 (xs : List Step) : List Step := a443 (a489 xs)
def a528 (xs : List Step) : List Step := a380 (a441 xs)
def a529 (xs : List Step) : List Step := a486 (a454 xs)
def a530 (xs : List Step) : List Step := a494 (a491 xs)
def a531 (xs : List Step) : List Step := a495 (a488 xs)
def a532 (xs : List Step) : List Step := a437 (a298 xs)
def a533 (xs : List Step) : List Step := a496 (a408 xs)
def a534 (xs : List Step) : List Step := a440 (a498 xs)
def a535 (xs : List Step) : List Step := a487 (a503 xs)
def a536 (xs : List Step) : List Step := a168 (a497 xs)
def a537 (xs : List Step) : List Step := a460 (a490 xs)
def a538 (xs : List Step) : List Step := a499 (a458 xs)
def a539 (xs : List Step) : List Step := a304 (a442 xs)
def a540 (xs : List Step) : List Step := a456 (a457 xs)
def a541 (xs : List Step) : List Step := a511 (a492 xs)
def a542 (xs : List Step) : List Step := a500 (a501 xs)
def a543 (xs : List Step) : List Step := a459 (a514 xs)
def a544 (xs : List Step) : List Step := a409 (a420 xs)
def a545 (xs : List Step) : List Step := a453 (a506 xs)
def a546 (xs : List Step) : List Step := a103 (a104 xs)
def a547 (xs : List Step) : List Step := a464 (a237 xs)
def a548 (xs : List Step) : List Step := a434 (a473 xs)
def a549 (xs : List Step) : List Step := a433 (a208 xs)
def a550 (xs : List Step) : List Step := a396 (a297 xs)
def a551 (xs : List Step) : List Step := a300 (a435 xs)
def a552 (xs : List Step) : List Step := a472 (a512 xs)
def a553 (xs : List Step) : List Step := a515 (a445 xs)
def a554 (xs : List Step) : List Step := a517 (a455 xs)
def a555 (xs : List Step) : List Step := a444 (a394 xs)
def a556 (xs : List Step) : List Step := a452 (a522 xs)
def a557 (xs : List Step) : List Step := a362 (a365 xs)
def a558 (xs : List Step) : List Step := a367 (a432 xs)
def a559 (xs : List Step) : List Step := a480 (a524 xs)
def a560 (xs : List Step) : List Step := a523 (a481 xs)
def a561 (xs : List Step) : List Step := a525 (a532 xs)
def a562 (xs : List Step) : List Step := a493 (a531 xs)
def a563 (xs : List Step) : List Step := a526 (a482 xs)
def a564 (xs : List Step) : List Step := a483 (a535 xs)
def a565 (xs : List Step) : List Step := a530 (a529 xs)
def a566 (xs : List Step) : List Step := a534 (a454 xs)
def a567 (xs : List Step) : List Step := a486 (a507 xs)
def a568 (xs : List Step) : List Step := a373 (a484 xs)
def a569 (xs : List Step) : List Step := a508 (a528 xs)
def a570 (xs : List Step) : List Step := a509 (a490 xs)
def a571 (xs : List Step) : List Step := a540 (a408 xs)
def a572 (xs : List Step) : List Step := a443 (a353 xs)
def a573 (xs : List Step) : List Step := a527 (a440 xs)
def a574 (xs : List Step) : List Step := a487 (a543 xs)
def a575 (xs : List Step) : List Step := a544 (a492 xs)
def a576 (xs : List Step) : List Step := a546 (a391 xs)
def a577 (xs : List Step) : List Step := a505 (a488 xs)
def a578 (xs : List Step) : List Step := a489 (a376 xs)
def a579 (xs : List Step) : List Step := a452 (a538 xs)
def a580 (xs : List Step) : List Step := a476 (a541 xs)
def a581 (xs : List Step) : List Step := a502 (a298 xs)
def a582 (xs : List Step) : List Step := a315 (a441 xs)
def a583 (xs : List Step) : List Step := a536 (a519 xs)
def a584 (xs : List Step) : List Step := a556 (a458 xs)
def a585 (xs : List Step) : List Step := a526 (a523 xs)
def a586 (xs : List Step) : List Step := a524 (a487 xs)
def a587 (xs : List Step) : List Step := a379 (a560 xs)
def a588 (xs : List Step) : List Step := a561 (a562 xs)
def a589 (xs : List Step) : List Step := a513 (a563 xs)
def a590 (xs : List Step) : List Step := a486 (a576 xs)
def a591 (xs : List Step) : List Step := a569 (a533 xs)
def a592 (xs : List Step) : List Step := a525 (a581 xs)
def a593 (xs : List Step) : List Step := a547 (a567 xs)
def a594 (xs : List Step) : List Step := a577 (a565 xs)
def a595 (xs : List Step) : List Step := a530 (a566 xs)
def a596 (xs : List Step) : List Step := a516 (a527 xs)
def a597 (xs : List Step) : List Step := a550 (a528 xs)
def a598 (xs : List Step) : List Step := a570 (a571 xs)
def a599 (xs : List Step) : List Step := a551 (a559 xs)
def a600 (xs : List Step) : List Step := a453 (a579 xs)
def a601 (xs : List Step) : List Step := a574 (a542 xs)
def a602 (xs : List Step) : List Step := a564 (a478 xs)
def a603 (xs : List Step) : List Step := a568 (a523 xs)
def a604 (xs : List Step) : List Step := a585 (a366 xs)
def a605 (xs : List Step) : List Step := a597 (a504 xs)
def a606 (xs : List Step) : List Step := a484 (a560 xs)
def a607 (xs : List Step) : List Step := a587 (a518 xs)
def a608 (xs : List Step) : List Step := a559 (a520 xs)
def a609 (xs : List Step) : List Step := a586 (a92 xs)
def a610 (xs : List Step) : List Step := a524 (a601 xs)
def a611 (xs : List Step) : List Step := a564 (a479 xs)
def a612 (xs : List Step) : List Step := a603 (a549 xs)
def a613 (xs : List Step) : List Step := a606 (a539 xs)
def a614 (xs : List Step) : List Step := a560 (a436 xs)
end R22
open R22 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row22 : Row := ⟨22, 8, 121449, 586418, [⟨(16,9565571457259420086646295380300686582321741950731),1000000,a525 (a502 (a425 (a284 (a227 (a462 (a428 (a215 (a59 (a60 (a488 (a472 (a393 (a84 (a85 (a86 (a590 []))))))))))))))))⟩,
  ⟨(17,9387481500219193051313189159938274357344249131758),997897,a525 (a502 (a425 (a493 (a428 (a215 (a59 (a60 (a488 (a472 (a393 (a84 (a85 (a86 (a590 []))))))))))))))⟩,
  ⟨(18,9167977953874933110812963247934733716963309729145),995307,a525 (a502 (a425 (a493 (a428 (a215 (a59 (a60 (a488 (a552 (a590 []))))))))))⟩,
  ⟨(19,8960950348430071731236893974948490253819621367790),992864,a525 (a502 (a425 (a493 (a428 (a463 (a488 (a552 (a590 []))))))))⟩,
  ⟨(20,8764410904812772345752694826561297943021290547762),990552,a525 (a502 (a425 (a493 (a428 (a463 (a488 (a552 (a590 []))))))))⟩,
  ⟨(21,8578456025174955347716459621588277472998317291469),988357,a592 (a493 (a428 (a463 (a488 (a552 (a590 []))))))⟩,
  ⟨(22,8401562300908159086957279556768714171549665045272),986269,a592 (a562 (a552 (a590 [])))⟩,
  ⟨(23,8232914333771653123005800676127674881222619552645),984278,a592 (a562 (a552 (a567 [])))⟩,
  ⟨(24,8071831430732882666668748974293904697963130390361),982376,a592 (a562 (a207 (a421 (a512 (a567 [])))))⟩,
  ⟨(25,7917031116361298678361341254046033937598182110399),980555,a592 (a562 (a207 (a421 (a512 (a567 [])))))⟩,
  ⟨(26,7769124447103742156383075899789478870440174463987),978808,a592 (a562 (a207 (a421 (a593 []))))⟩,
  ⟨(27,7627071650461576683171511607580468750765722715238),977130,a588 (a207 (a421 (a593 [])))⟩,
  ⟨(28,7490457310543970651240332468249438594086497426086),975516,a588 (a207 (a209 (a76 (a353 (a593 [])))))⟩,
  ⟨(29,7358269233197560381159048006423277675707862294104),973961,a588 (a207 (a209 (a76 (a353 (a593 [])))))⟩,
  ⟨(30,7231319237768404314673752788023801492085620083937),972461,a588 (a572 (a593 []))⟩,
  ⟨(31,7108227060277984976360119411352238141724035729525),971013,a588 (a572 (a593 []))⟩,
  ⟨(32,6989682835580502848635359898223731543089360612460),969612,a588 (a572 (a547 (a529 [])))⟩,
  ⟨(33,6875045467607278383861775035259466564484025982669),968257,a588 (a572 (a491 (a529 [])))⟩,
  ⟨(34,6763429425449184052918542560418470239190683263509),966944,a588 (a572 (a491 (a529 [])))⟩,
  ⟨(35,6655673145848960467296256688757635257852524867269),965670,a561 (a434 (a411 (a531 (a572 (a491 (a529 []))))))⟩,
  ⟨(36,6550602751250784844260586209775554939449957006735),964434,a561 (a434 (a411 (a531 (a572 (a491 (a529 []))))))⟩,
  ⟨(37,6449117318010060967900026576014109579843164180516),963234,a561 (a434 (a411 (a577 (a572 (a491 (a529 []))))))⟩,
  ⟨(38,6350420085341690655764251463687851549392094321103),962067,a561 (a434 (a411 (a594 [])))⟩,
  ⟨(39,6253850531730422445595544615691376434743779523719),960931,a561 (a434 (a411 (a594 [])))⟩,
  ⟨(40,6160417213510263163177057658654301301054171444594),959826,a561 (a548 (a594 []))⟩,
  ⟨(41,6068863156081270326599859352939333256620865954469),958749,a561 (a548 (a594 []))⟩,
  ⟨(42,5980087606892078311335452432623060793052569442437),957699,a525 (a484 (a548 (a594 [])))⟩,
  ⟨(43,5893038995186146403577744851330463506609018075781),956675,a525 (a484 (a548 (a594 [])))⟩,
  ⟨(44,5808565049607950911729972214799283548040040288034),955676,a525 (a484 (a548 (a505 (a213 (a283 (a65 (a445 (a565 []))))))))⟩,
  ⟨(45,5725596841575734562148407176379776759398530391690),954700,a525 (a484 (a548 (a505 (a213 (a283 (a65 (a445 (a565 []))))))))⟩,
  ⟨(46,5644757169572098531413269647184825535766053103912),953746,a485 (a484 (a548 (a505 (a553 (a565 [])))))⟩,
  ⟨(48,5491485061919865313970571097199902060202683566018),951903,a485 (a484 (a482 (a399 (a553 (a565 [])))))⟩,
  ⟨(49,5417260387281780246874701841532485336734356589599),951011,a2 (a274 (a589 (a399 (a553 (a595 [])))))⟩,
  ⟨(50,5346242245423895221815843349082335089515457831502),950139,a2 (a274 (a589 (a399 (a553 (a595 [])))))⟩,
  ⟨(52,5208499393960212211877813809655591321238446260493),948446,a274 (a589 (a299 (a553 (a595 []))))⟩,
  ⟨(53,5143153964170387499448335414221792959516585709446),947625,a274 (a589 (a299 (a553 (a595 []))))⟩,
  ⟨(55,5016812593607287222136872473385176676658499500016),946031,a4 (a589 (a431 (a66 (a231 (a516 (a595 []))))))⟩,
  ⟨(56,4956148739944495206050937804829362592750813306744),945257,a4 (a589 (a431 (a445 (a595 []))))⟩,
  ⟨(58,4839311673022827926389572005133224626452627228313),943750,a589 (a431 (a66 (a231 (a596 (a566 [])))))⟩,
  ⟨(59,4783472812375354468528174496715035204660837496970),943017,a589 (a431 (a66 (a231 (a596 (a566 [])))))⟩,
  ⟨(61,4674711547588207179567536251942333210044555520836),941589,a6 (a270 (a385 (a563 (a431 (a286 (a596 (a566 [])))))))⟩,
  ⟨(62,4622867234596070678108759984232581037426927959214),940894,a6 (a270 (a385 (a563 (a431 (a286 (a596 (a566 [])))))))⟩,
  ⟨(64,4522004688040434743318281498220465830915862130850),939537,a6 (a270 (a385 (a563 (a431 (a286 (a596 (a534 (a306 (a330 (a234 []))))))))))⟩,
  ⟨(66,4425573376574454449358932060796379781751646140494),938223,a270 (a385 (a563 (a431 (a286 (a596 (a534 (a306 (a330 (a234 [])))))))))⟩,
  ⟨(68,4333451911161753624588595062605135334180107125374),936951,a8 (a385 (a585 (a386 (a527 (a534 (a306 (a330 (a234 []))))))))⟩,
  ⟨(69,4289309471638690629561909045348060548301403729817),936330,a8 (a385 (a585 (a386 (a573 (a309 (a467 (a306 (a330 (a234 [])))))))))⟩,
  ⟨(71,4202571236474470521448089644797330812881663418255),935114,a385 (a585 (a386 (a573 (a309 (a467 (a306 (a330 (a234 []))))))))⟩,
  ⟨(73,4120004313503419746397468219244605615835623080608),933934,a385 (a585 (a386 (a573 (a309 (a467 (a455 []))))))⟩,
  ⟨(75,4040871468595157685160605513723228245900727619306),932788,a10 (a267 (a324 (a585 (a288 (a205 (a573 (a309 (a467 (a455 [])))))))))⟩,
  ⟨(77,3964143338432279675390396302222004141937994942755),931672,a267 (a324 (a585 (a288 (a205 (a573 (a309 (a467 (a455 []))))))))⟩,
  ⟨(79,3891058890251640640691360443101910731347579978347),930587,a267 (a324 (a585 (a288 (a205 (a573 (a554 []))))))⟩,
  ⟨(81,3820308543449242656739856632785087847432957827958),929530,a12 (a324 (a585 (a288 (a205 (a573 (a554 []))))))⟩,
  ⟨(84,3719308799136919695458447231376456551677153939656),927995,a324 (a604 (a573 (a554 [])))⟩,
  ⟨(86,3654899104648112791128920043904837796183772939357),927003,a14 (a265 (a604 (a527 (a376 (a256 (a321 (a554 [])))))))⟩,
  ⟨(88,3592764668378076586973340866619444237253124454608),926034,a14 (a265 (a604 (a527 (a376 (a256 (a321 (a554 [])))))))⟩,
  ⟨(91,3503630920569672744871539414500844029107545532748),924624,a265 (a604 (a290 (a388 (a578 (a256 (a321 (a554 [])))))))⟩,
  ⟨(93,3446769093660611161283991102281864631878999561402),923711,a16 (a604 (a290 (a388 (a578 (a256 (a321 (a381 (a257 (a318 (a455 []))))))))))⟩,
  ⟨(95,3391576270747675335974204763413106153642768185357),922818,a604 (a290 (a388 (a578 (a582 (a257 (a318 (a455 [])))))))⟩,
  ⟨(98,3312271127866819156295413054614164105586615399678),921515,a18 (a263 (a314 (a612 (a578 (a582 (a257 (a318 (a455 []))))))))⟩,
  ⟨(101,3236673366750528329641231849210861038145158910531),920253,a263 (a314 (a612 (a578 (a582 (a504 [])))))⟩,
  ⟨(103,3188042487155203711645794140451585834850935275595),919433,a263 (a314 (a612 (a578 (a582 (a257 (a318 (a455 [])))))))⟩,
  ⟨(106,3118094403175653671143345378287653614152371819530),918234,a20 (a314 (a612 (a578 (a582 (a504 [])))))⟩,
  ⟨(109,3051214385035716502511725312406642075576786568575),917070,a314 (a612 (a489 (a550 (a582 (a504 [])))))⟩,
  ⟨(112,2987212163236203124853773171351715431648898928516),915939,a22 (a259 (a612 (a489 (a605 []))))⟩,
  ⟨(115,2925625030514336315798190836736597564133428495137),914839,a259 (a612 (a489 (a605 [])))⟩,
  ⟨(118,2866848380598604562255634759744580266391165526158),913769,a24 (a603 (a433 (a296 (a489 (a605 [])))))⟩,
  ⟨(121,2810390449107739555581594864265508653833877650851),912726,a603 (a433 (a296 (a295 (a539 (a605 [])))))⟩,
  ⟨(125,2738362004694745392794390922772460052545020612570),911378,a26 (a252 (a305 (a484 (a523 (a433 (a296 (a295 (a539 (a605 [])))))))))⟩,
  ⟨(128,2686952457386983316857229883288758825232664370792),910396,a252 (a305 (a613 (a605 [])))⟩,
  ⟨(131,2637502263366101782567134837052402298483825407050),909438,a28 (a305 (a613 (a569 (a504 []))))⟩,
  ⟨(135,2574081465280217867641644686685122406392433409791),908195,a305 (a613 (a569 (a504 [])))⟩,
  ⟨(139,2513998407734766706182226945479153409700403965450),906991,a31 (a613 (a591 []))⟩,
  ⟨(142,2471317367661916951603198725753636106240330516866),906111,a31 (a613 (a591 []))⟩,
  ⟨(146,2415869334149329276326906650211945775722035141707),904967,a613 (a591 [])⟩,
  ⟨(150,2363150823878872317375838026478168993944017268410),903856,a502 (a587 (a156 (a539 (a591 []))))⟩,
  ⟨(154,2313060976962867935278482443374659144237558475456),902776,a369 (a587 (a156 (a248 (a426 (a442 (a591 []))))))⟩,
  ⟨(158,2264905447078388120780692129674548217553488532833),901724,a34 (a244 (a293 (a607 (a442 (a591 [])))))⟩,
  ⟨(163,2207479405867180992375040330278313710613262034095),900448,a244 (a293 (a607 (a442 (a591 []))))⟩,
  ⟨(167,2163752165085057128286721189766287265591456701427),899456,a36 (a293 (a607 (a442 (a460 (a241 (a528 (a533 [])))))))⟩,
  ⟨(172,2111415660170866996416797919048640550999994166429),898251,a293 (a607 (a442 (a460 (a241 (a528 (a533 []))))))⟩,
  ⟨(176,2071751036582437782958090347207119801600566066967),897313,a293 (a607 (a442 (a537 (a533 []))))⟩,
  ⟨(181,2023795369087153703538581298097585582893824568194),896171,a39 (a607 (a311 (a374 (a537 (a533 [])))))⟩,
  ⟨(186,1978385697964299767079081714849010170108373714003),895062,a587 (a436 (a311 (a374 (a537 (a533 [])))))⟩,
  ⟨(191,1934742239593857093382247766651833087492281603150),893983,a425 (a125 (a614 (a311 (a374 (a537 (a533 []))))))⟩,
  ⟨(196,1893354285756024517954526752340087063245750800286),892933,a425 (a125 (a614 (a311 (a262 (a232 (a570 (a533 [])))))))⟩,
  ⟨(201,1853631827749009862299827943944404223609508060654),891912,a233 (a125 (a614 (a311 (a262 (a232 (a570 (a533 [])))))))⟩,
  ⟨(207,1808231759199690313762116118263415775834059961327),890720,a42 (a125 (a614 (a311 (a262 (a232 (a598 []))))))⟩,
  ⟨(212,1771968698843474759550822951733149664356378924696),889754,a125 (a614 (a377 (a232 (a598 []))))⟩,
  ⟨(218,1730397830080064448863311718015265207937430162606),888626,a614 (a377 (a232 (a598 [])))⟩,
  ⟨(224,1690937347200244562686633966000227116278967124363),887530,a44 (a229 (a282 (a551 (a480 (a481 (a436 (a377 (a322 (a85 (a598 []))))))))))⟩,
  ⟨(230,1653258640313308707402675387310810797373294900227),886464,a229 (a282 (a599 (a598 [])))⟩,
  ⟨(236,1617120792951662492830508269145938076443263287356),885427,a46 (a282 (a599 (a598 [])))⟩,
  ⟨(243,1577111351863504930121826352550327426431083124165),884252,a282 (a599 (a570 (a168 (a571 []))))⟩,
  ⟨(249,1544397402620437488088331701245057961810296260973),883272,a227 (a599 (a325 (a86 (a120 (a537 (a168 (a571 [])))))))⟩,
  ⟨(256,1507931756636808556250130690750081546064289741456),882159,a48 (a599 (a325 (a86 (a120 (a537 (a168 (a571 [])))))))⟩,
  ⟨(263,1473204217788433426747801041762136353800191430499),881078,a599 (a325 (a86 (a120 (a537 (a536 (a408 []))))))⟩,
  ⟨(270,1440081513470654651456715872461141632773383145853),880027,a225 (a435 (a559 (a384 (a537 (a536 (a408 []))))))⟩,
  ⟨(277,1408365167656882822920159605594841928656289058442),879004,a50 (a435 (a559 (a384 (a537 (a536 (a408 []))))))⟩,
  ⟨(285,1373917478440886821480881149168470794470136838912),877867,a435 (a559 (a384 (a537 (a583 []))))⟩,
  ⟨(293,1341124713141556244561344077541586709243862338082),876763,a473 (a364 (a608 (a521 (a490 (a583 [])))))⟩,
  ⟨(300,1313640825235740446766587518903935629705750070021),875823,a301 (a364 (a608 (a521 (a490 (a583 [])))))⟩,
  ⟨(309,1280078564437368898085637812548551172973713419672),874647,a53 (a124 (a364 (a608 (a174 (a521 (a490 (a583 [])))))))⟩,
  ⟨(317,1251657559505177366644867235061879513163769131066),873631,a124 (a364 (a608 (a174 (a521 (a449 (a346 (a96 (a381 (a583 [])))))))))⟩,
  ⟨(325,1224373121242775498406830730986682355216714364446),872642,a364 (a608 (a174 (a521 (a449 (a346 (a96 (a381 (a583 []))))))))⟩,
  ⟨(334,1195210058169928540470660746530112121474660345802),871559,a55 (a222 (a285 (a608 (a174 (a521 (a449 (a346 (a96 (a381 (a536 (a458 [])))))))))))⟩,
  ⟨(343,1167418118692387490041283987882498970359352838359),870506,a222 (a285 (a559 (a444 (a336 (a403 (a449 (a346 (a96 (a381 (a536 (a458 [])))))))))))⟩,
  ⟨(353,1138076532064734857813588989361996439761213653610),869370,a56 (a285 (a559 (a444 (a336 (a403 (a449 (a407 (a475 (a497 (a458 []))))))))))⟩,
  ⟨(362,1112875469797712578220594954317772521362661393189),868375,a56 (a285 (a559 (a444 (a336 (a403 (a449 (a407 (a475 (a497 (a458 []))))))))))⟩,
  ⟨(372,1086193340959684043612524823436672326987473098895),867300,a285 (a559 (a555 (a449 (a407 (a475 (a497 (a458 [])))))))⟩,
  ⟨(382,1060670027735027196605262828224402989540847274877),866255,a215 (a559 (a555 (a449 (a407 (a475 (a497 (a458 [])))))))⟩,
  ⟨(392,1036549208531794639489793594369775295785827482387),865238,a58 (a559 (a555 (a449 (a407 (a475 (a584 []))))))⟩,
  ⟨(403,1011142986707250165127972218541112929347411719470),864151,a559 (a555 (a341 (a342 (a510 (a475 (a584 []))))))⟩,
  ⟨(414,986847266958227230971173864969539524062779919842),863094,a399 (a294 (a557 (a524 (a555 (a341 (a342 (a510 (a475 (a584 [])))))))))⟩,
  ⟨(425,963863105459556550806790994303579792363457449213),862065,a214 (a294 (a557 (a524 (a555 (a341 (a342 (a510 (a344 (a129 (a402 (a584 [])))))))))))⟩,
  ⟨(436,941945814750128721094004323534034674657061384195),861065,a60 (a294 (a557 (a609 (a510 (a344 (a129 (a402 (a584 []))))))))⟩,
  ⟨(448,918986977156320818856858897041670390246543078831),860003,a294 (a557 (a609 (a510 (a344 (a129 (a402 (a584 [])))))))⟩,
  ⟨(460,897254428691691922829836260269600908462288532329),858970,a515 (a365 (a609 (a510 (a344 (a129 (a402 (a579 [])))))))⟩,
  ⟨(473,874857612534511235251863473791692044642063694766),857883,a62 (a557 (a609 (a510 (a600 []))))⟩,
  ⟨(485,855045416503652501421000145273927856017345272871),856906,a557 (a609 (a510 (a600 [])))⟩,
  ⟨(499,833134314905466871559989687952994613522345940438),855798,a212 (a228 (a365 (a609 (a186 (a510 (a600 []))))))⟩,
  ⟨(512,813822093929071690097849905830645031197057698440),854799,a64 (a228 (a365 (a586 (a410 (a351 (a258 (a149 (a407 (a600 [])))))))))⟩,
  ⟨(526,793874443350878896987295040858186672431856024367),853751,a228 (a365 (a586 (a410 (a351 (a258 (a149 (a407 (a600 []))))))))⟩,
  ⟨(540,774962038972258729835405300613422373910008748835),852732,a65 (a365 (a586 (a410 (a351 (a188 (a258 (a149 (a407 (a600 [])))))))))⟩,
  ⟨(555,755686132645830569409680139473835497111425693121),851671,a365 (a586 (a410 (a351 (a188 (a258 (a149 (a407 (a542 (a538 [])))))))))⟩,
  ⟨(570,737337639823446622616655303504900678536453275355),850639,a66 (a231 (a287 (a586 (a459 (a417 (a149 (a407 (a542 (a538 [])))))))))⟩,
  ⟨(585,719849685902797115030745371244535538543086542171),849635,a231 (a287 (a610 (a538 [])))⟩,
  ⟨(601,702104831376768405432813651341772786758357039388),848594,a67 (a287 (a610 (a499 (a461 (a404 [])))))⟩,
  ⟨(617,685197905107713697343836450827568615909276694993),847581,a287 (a610 (a499 (a492 [])))⟩,
  ⟨(634,668042620296551094806643500734065508429173997717),846534,a210 (a610 (a499 (a492 [])))⟩,
  ⟨(651,651785721532713299615680462723745584087389750586),845517,a69 (a610 (a575 []))⟩,
  ⟨(668,636348619092397903519173054463129090524174801808),844527,a69 (a610 (a575 []))⟩,
  ⟨(686,620720631154432127635627493584216995174445760748),843507,a524 (a574 (a500 (a195 (a501 (a575 [])))))⟩,
  ⟨(705,604997311779657538720761578717830734339354436678),842460,a206 (a289 (a558 (a483 (a574 (a500 (a195 (a501 (a575 []))))))))⟩,
  ⟨(724,590099909919492215837346952782469755456878062593),841442,a71 (a289 (a558 (a483 (a487 (a459 (a417 (a359 (a407 (a500 (a195 (a501 (a575 []))))))))))))⟩,
  ⟨(744,575177215114875550089354104217754086013760826795),840400,a289 (a558 (a602 (a500 (a195 (a501 (a575 []))))))⟩,
  ⟨(764,560937915236954519935902597906923003895336166122),839388,a205 (a558 (a602 (a500 (a195 (a501 (a575 []))))))⟩,
  ⟨(784,547444848182097811202534833363392266006905683421),838402,a73 (a558 (a602 (a545 (a390 (a575 [])))))⟩,
  ⟨(806,533301936749547054139069542125526463599521131966),837348,a558 (a602 (a545 (a390 (a541 []))))⟩,
  ⟨(827,520425965468374452859899797466653453085307076218),836370,a207 (a291 (a432 (a602 (a545 (a390 (a541 []))))))⟩,
  ⟨(850,507061454831313773188908488342684245246683789026),835328,a114 (a291 (a432 (a602 (a545 (a580 [])))))⟩,
  ⟨(873,494357007453428707816971619561149473559416384148),834315,a291 (a432 (a611 (a545 (a580 []))))⟩,
  ⟨(896,482202650073027851315919624809612741362612106991),833329,a209 (a432 (a611 (a545 (a580 []))))⟩,
  ⟨(920,470193033694115715512176427149645785102440034576),832328,a117 (a432 (a611 (a202 (a545 (a580 [])))))⟩,
  ⟨(945,458251148023996966814499065128917290419659889923),831315,a432 (a611 (a202 (a545 (a580 []))))⟩,
  ⟨(971,446489195284978179465580558226818617265386641803),830290,a208 (a368 (a611 (a202 (a405 (a98 (a203 (a137 (a168 (a506 (a580 []))))))))))⟩,
  ⟨(997,435307089413366119089901696578697942949953704443),829293,a118 (a368 (a611 (a202 (a405 (a98 (a203 (a137 (a168 (a506 (a204 (a580 [])))))))))))⟩]⟩

namespace R23
def a0 (xs : List Step) : List Step := ⟨1,984284,(16,803491535923782212066389987506614851778573209)⟩ :: xs
def a1 (xs : List Step) : List Step := ⟨1,981575,(17,788631077272204136860318221788125443874562894)⟩ :: xs
def a2 (xs : List Step) : List Step := ⟨1,979028,(18,770451369338576262982604967132627105092569128)⟩ :: xs
def a3 (xs : List Step) : List Step := ⟨1,976625,(19,753293698737644410896976657469990498070800081)⟩ :: xs
def a4 (xs : List Step) : List Step := ⟨1,974351,(20,737047488194323992571694739646465011348820752)⟩ :: xs
def a5 (xs : List Step) : List Step := ⟨1,972192,(21,721632275577216306890201954355054736791234582)⟩ :: xs
def a6 (xs : List Step) : List Step := ⟨1,970139,(22,706959024430098569710458243657610364297251222)⟩ :: xs
def a7 (xs : List Step) : List Step := ⟨1,968180,(23,692915690163140648333612241075114307248329208)⟩ :: xs
def a8 (xs : List Step) : List Step := ⟨1,966309,(24,679536980538352234332298879083426303909498363)⟩ :: xs
def a9 (xs : List Step) : List Step := ⟨1,964518,(25,666732176387766877044153559775588038877441477)⟩ :: xs
def a10 (xs : List Step) : List Step := ⟨1,962800,(26,654454910384330465745584316077507807337539784)⟩ :: xs
def a11 (xs : List Step) : List Step := ⟨1,961150,(27,642649237800920246274259013056290354986224681)⟩ :: xs
def a12 (xs : List Step) : List Step := ⟨1,959562,(28,631253024059226033311841271780631538759166668)⟩ :: xs
def a13 (xs : List Step) : List Step := ⟨1,958033,(29,620318986304481375435913074897301891524648479)⟩ :: xs
def a14 (xs : List Step) : List Step := ⟨1,956558,(30,609768210536651208293192677863001648149852597)⟩ :: xs
def a15 (xs : List Step) : List Step := ⟨1,955133,(31,599531611526567985421687619032936185152916277)⟩ :: xs
def a16 (xs : List Step) : List Step := ⟨1,953756,(32,589675919047205180383154844731936269200536553)⟩ :: xs
def a17 (xs : List Step) : List Step := ⟨1,952422,(33,580095102161205413976855578733171874926841466)⟩ :: xs
def a18 (xs : List Step) : List Step := ⟨1,951131,(34,570862054086390519020103120971017919132326733)⟩ :: xs
def a19 (xs : List Step) : List Step := ⟨1,949879,(35,561900710584493396898011092334800437081617234)⟩ :: xs
def a20 (xs : List Step) : List Step := ⟨1,948663,(36,553159614711039519867889975693189850319389579)⟩ :: xs
def a21 (xs : List Step) : List Step := ⟨1,947482,(37,544708541500605977181599086819940792015292738)⟩ :: xs
def a22 (xs : List Step) : List Step := ⟨1,946334,(38,536447286205749751223579769810989523831046473)⟩ :: xs
def a23 (xs : List Step) : List Step := ⟨1,945218,(39,528459905848659715296415055605399259406891672)⟩ :: xs
def a24 (xs : List Step) : List Step := ⟨1,944131,(40,520671534280787088082303355576117075467639213)⟩ :: xs
def a25 (xs : List Step) : List Step := ⟨1,943072,(41,513050066424061063553753104744044898720701469)⟩ :: xs
def a26 (xs : List Step) : List Step := ⟨1,942039,(42,505661155134852719010519579553848599408361081)⟩ :: xs
def a27 (xs : List Step) : List Step := ⟨1,941032,(43,498407565055051560303914041773481900237875735)⟩ :: xs
def a28 (xs : List Step) : List Step := ⟨1,940049,(44,491369080103435830166919343129252195869610842)⟩ :: xs
def a29 (xs : List Step) : List Step := ⟨1,939089,(45,484459375771629654728653428418958008346678826)⟩ :: xs
def a30 (xs : List Step) : List Step := ⟨1,938152,(46,477748341349366258131162910088967544211934060)⟩ :: xs
def a31 (xs : List Step) : List Step := ⟨1,936339,(48,464718078636263715650229075235298549460660735)⟩ :: xs
def a32 (xs : List Step) : List Step := ⟨1,935461,(49,458400177684727976534222046738617521517239100)⟩ :: xs
def a33 (xs : List Step) : List Step := ⟨1,934603,(50,452245059515233854185796407128879771628273746)⟩ :: xs
def a34 (xs : List Step) : List Step := ⟨1,932938,(52,440283776378535014202764102150835928591080146)⟩ :: xs
def a35 (xs : List Step) : List Step := ⟨1,932131,(53,434577231548542746418024482078783867961520629)⟩ :: xs
def a36 (xs : List Step) : List Step := ⟨1,930563,(55,423559739272821398290334526241688503402859241)⟩ :: xs
def a37 (xs : List Step) : List Step := ⟨1,929801,(56,418255820849131059221952892680489516429280720)⟩ :: xs
def a38 (xs : List Step) : List Step := ⟨1,928319,(58,408126694964518705326396027837037734260025988)⟩ :: xs
def a39 (xs : List Step) : List Step := ⟨1,927598,(59,403224458516676236860693832418116772609351816)⟩ :: xs
def a40 (xs : List Step) : List Step := ⟨1,926193,(61,393885911881346455759435861332390990645509557)⟩ :: xs
def a41 (xs : List Step) : List Step := ⟨1,925509,(62,389315164413459971318308209185440837183109095)⟩ :: xs
def a42 (xs : List Step) : List Step := ⟨1,924174,(64,380622646939065539526208904748665289592131671)⟩ :: xs
def a43 (xs : List Step) : List Step := ⟨1,922883,(66,372277068989194319770428351929086386526456865)⟩ :: xs
def a44 (xs : List Step) : List Step := ⟨1,921631,(68,364345556011642761821043005985368178911603358)⟩ :: xs
def a45 (xs : List Step) : List Step := ⟨1,919824,(71,353114590491553815184333508257287091902644690)⟩ :: xs
def a46 (xs : List Step) : List Step := ⟨1,918664,(73,345966228769543832747991521386595185146998456)⟩ :: xs
def a47 (xs : List Step) : List Step := ⟨1,917536,(75,339188728445679451580494234656839499561706487)⟩ :: xs
def a48 (xs : List Step) : List Step := ⟨1,916439,(77,332663862214640443093896456695179062060557662)⟩ :: xs
def a49 (xs : List Step) : List Step := ⟨1,915371,(79,326380155951040740361407533372237982832828514)⟩ :: xs
def a50 (xs : List Step) : List Step := ⟨1,914332,(81,320379454371649002876775326863862139758332786)⟩ :: xs
def a51 (xs : List Step) : List Step := ⟨1,912821,(84,311784613407473472321859719391007907518789339)⟩ :: xs
def a52 (xs : List Step) : List Step := ⟨1,910893,(88,301052217040256951808898627552967295589029643)⟩ :: xs
def a53 (xs : List Step) : List Step := ⟨1,909506,(91,293507918882102188685953018297064540926016603)⟩ :: xs
def a54 (xs : List Step) : List Step := ⟨1,907730,(95,284051434716294008713770579807264430533609406)⟩ :: xs
def a55 (xs : List Step) : List Step := ⟨1,906448,(98,277371248531571465058675252964176219405571834)⟩ :: xs
def a56 (xs : List Step) : List Step := ⟨1,905206,(101,271016817483937911931908003366001296532239463)⟩ :: xs
def a57 (xs : List Step) : List Step := ⟨1,903220,(106,261075631036943955501727825777895960517323332)⟩ :: xs
def a58 (xs : List Step) : List Step := ⟨1,902075,(109,255481640655963099386119958402753197461082072)⟩ :: xs
def a59 (xs : List Step) : List Step := ⟨1,900963,(112,250126307425755361844512047940145541432208386)⟩ :: xs
def a60 (xs : List Step) : List Step := ⟨1,899881,(115,244979575698773620893103205821820833002240178)⟩ :: xs
def a61 (xs : List Step) : List Step := ⟨1,897803,(121,235351574408376893532395773785866239973356487)⟩ :: xs
def a62 (xs : List Step) : List Step := ⟨1,896477,(125,229372422170589697773642478057015716032117121)⟩ :: xs
def a63 (xs : List Step) : List Step := ⟨1,894568,(131,220971743899007387111825357278115883155799009)⟩ :: xs
def a64 (xs : List Step) : List Step := ⟨1,893346,(135,215690933205971939776788877393416597348011596)⟩ :: xs
def a65 (xs : List Step) : List Step := ⟨1,892161,(139,210676619725441681179843377315026453167752111)⟩ :: xs
def a66 (xs : List Step) : List Step := ⟨1,890171,(146,202479362041605958732460887495219064523280830)⟩ :: xs
def a67 (xs : List Step) : List Step := ⟨1,889078,(150,198072555990499915684945210034307764948082109)⟩ :: xs
def a68 (xs : List Step) : List Step := ⟨1,886980,(158,189848970416726632093885579318597343475901116)⟩ :: xs
def a69 (xs : List Step) : List Step := ⟨1,885725,(163,185087957086975641967706086445389791599839847)⟩ :: xs
def a70 (xs : List Step) : List Step := ⟨1,883564,(172,177049640974813894766516325909438951481265279)⟩ :: xs
def a71 (xs : List Step) : List Step := ⟨1,881518,(181,169732837394009813681920992510999736836127592)⟩ :: xs
def a72 (xs : List Step) : List Step := ⟨1,879366,(191,162287940981746018284193895087642003740504429)⟩ :: xs
def a73 (xs : List Step) : List Step := ⟨1,877329,(201,155483169018321532380923560526613837450783677)⟩ :: xs
def a74 (xs : List Step) : List Step := ⟨1,876156,(207,151685832017467116376419609558977749373106458)⟩ :: xs
def a75 (xs : List Step) : List Step := ⟨1,874097,(218,145166394098520463159064021065453342873374017)⟩ :: xs
def a76 (xs : List Step) : List Step := ⟨1,873019,(224,141858289978135439990385274867219995968169653)⟩ :: xs
def a77 (xs : List Step) : List Step := ⟨1,870950,(236,135659343392727732359871790065747341781236936)⟩ :: xs
def a78 (xs : List Step) : List Step := ⟨1,869794,(243,132301175998341553578357057299211192185030474)⟩ :: xs
def a79 (xs : List Step) : List Step := ⟨1,867736,(256,126495664331163332573737137623840166393387021)⟩ :: xs
def a80 (xs : List Step) : List Step := ⟨1,866673,(263,123565424434772507385244641268447496404904015)⟩ :: xs
def a81 (xs : List Step) : List Step := ⟨1,864632,(277,118121057545508536793816396784082053793008123)⟩ :: xs
def a82 (xs : List Step) : List Step := ⟨1,863514,(285,115217963403637043013812446496488339520668340)⟩ :: xs
def a83 (xs : List Step) : List Step := ⟨1,861503,(300,110155979161853871419081902408389049473087995)⟩ :: xs
def a84 (xs : List Step) : List Step := ⟨1,860346,(309,107322832931329970562725564048335611827273078)⟩ :: xs
def a85 (xs : List Step) : List Step := ⟨1,858374,(325,102654227550213284238526734750902634766862460)⟩ :: xs
def a86 (xs : List Step) : List Step := ⟨1,856273,(343,97855260994583854814325904762902290489702555)⟩ :: xs
def a87 (xs : List Step) : List Step := ⟨1,853120,(372,91009861101176230656508858004490191408464938)⟩ :: xs
def a88 (xs : List Step) : List Step := ⟨1,851092,(392,86832601763015426617984478368178609152062183)⟩ :: xs
def a89 (xs : List Step) : List Step := ⟨1,848982,(414,82648142383200728338182353639791627563336416)⟩ :: xs
def a90 (xs : List Step) : List Step := ⟨1,846986,(436,78855196474263377527180636675131153921292195)⟩ :: xs
def a91 (xs : List Step) : List Step := ⟨1,844926,(460,75095466042338483652884221549059740481956711)⟩ :: xs
def a92 (xs : List Step) : List Step := ⟨1,841806,(499,69694148747402301375484036825114705304349361)⟩ :: xs
def a93 (xs : List Step) : List Step := ⟨1,839792,(526,66383440988955301532209692752355503323933797)⟩ :: xs
def a94 (xs : List Step) : List Step := ⟨1,837746,(555,63163933857297090189942342374901214697521541)⟩ :: xs
def a95 (xs : List Step) : List Step := ⟨1,835744,(585,60144404568022195652204044816349088992708215)⟩ :: xs
def a96 (xs : List Step) : List Step := ⟨1,833723,(617,57225475133523894886211423029527686420895051)⟩ :: xs
def a97 (xs : List Step) : List Step := ⟨1,831693,(651,54411020233628622102350833259250487382755863)⟩ :: xs
def a98 (xs : List Step) : List Step := ⟨1,829716,(686,51794367864655075994406111393166159456204990)⟩ :: xs
def a99 (xs : List Step) : List Step := ⟨1,826660,(744,47960967267439451984776556125962877028812378)⟩ :: xs
def a100 (xs : List Step) : List Step := ⟨1,824695,(784,45629675082950320090231036050753028517880171)⟩ :: xs
def a101 (xs : List Step) : List Step := ⟨1,821670,(850,42232566234020704961437987809214591550051782)⟩ :: xs
def a102 (xs : List Step) : List Step := ⟨1,818720,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a103 (xs : List Step) : List Step := ⟨1,815734,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a104 (xs : List Step) : List Step := ⟨2,811763,(555,63163933857297090189942342374901214697521541)⟩ :: xs
def a105 (xs : List Step) : List Step := ⟨2,807865,(617,57225475133523894886211423029527686420895051)⟩ :: xs
def a106 (xs : List Step) : List Step := ⟨2,803981,(686,51794367864655075994406111393166159456204990)⟩ :: xs
def a107 (xs : List Step) : List Step := ⟨2,801021,(744,47960967267439451984776556125962877028812378)⟩ :: xs
def a108 (xs : List Step) : List Step := ⟨2,796186,(850,42232566234020704961437987809214591550051782)⟩ :: xs
def a109 (xs : List Step) : List Step := ⟨2,790434,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a110 (xs : List Step) : List Step := ⟨3,784523,(784,45629675082950320090231036050753028517880171)⟩ :: xs
def a111 (xs : List Step) : List Step := ⟨3,778840,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a112 (xs : List Step) : List Step := ⟨4,773358,(806,44436901069803825097740167841270135473810811)⟩ :: xs
def a113 (xs : List Step) : List Step := ⟨4,768722,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a114 (xs : List Step) : List Step := ⟨5,762780,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a115 (xs : List Step) : List Step := ⟨5,758189,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a116 (xs : List Step) : List Step := ⟨6,751931,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a117 (xs : List Step) : List Step := ⟨7,746681,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a118 (xs : List Step) : List Step := ⟨9,738200,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a119 (xs : List Step) : List Step := ⟨13,725964,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a120 (xs : List Step) : List Step := ⟨21,710310,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a121 (xs : List Step) : List Step := ⟨1,911846,(86,306324721440536355041195335347339537117262167)⟩ :: xs
def a122 (xs : List Step) : List Step := ⟨1,898828,(118,240063188119432601845345320459028801973861288)⟩ :: xs
def a123 (xs : List Step) : List Step := ⟨1,855155,(353,95387675974549294757894638000816775505659441)⟩ :: xs
def a124 (xs : List Step) : List Step := ⟨1,904400,(103,266938071326789114601085116666944334506820836)⟩ :: xs
def a125 (xs : List Step) : List Step := ⟨1,921020,(69,360498966588607282745504473580674863280991566)⟩ :: xs
def a126 (xs : List Step) : List Step := ⟨1,888015,(154,193875187836440668469220068263271258540660240)⟩ :: xs
def a127 (xs : List Step) : List Step := ⟨1,884750,(167,181417013532893305241520081246989979178110348)⟩ :: xs
def a128 (xs : List Step) : List Step := ⟨2,793327,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a129 (xs : List Step) : List Step := ⟨1,908608,(93,288702591135116168732095148585413767657974820)⟩ :: xs
def a130 (xs : List Step) : List Step := ⟨1,880427,(186,165935974654969492849760366186588158633206758)⟩ :: xs
def a131 (xs : List Step) : List Step := ⟨1,891296,(142,207075450978694676804394755693876859200978994)⟩ :: xs
def a132 (xs : List Step) : List Step := ⟨1,895511,(128,225084004077070562759131502253521946539523331)⟩ :: xs
def a133 (xs : List Step) : List Step := ⟨1,843856,(473,73200445541025909737955002235707746207010534)⟩ :: xs
def a134 (xs : List Step) : List Step := ⟨1,882641,(176,173740083756475967585635491119099650173778444)⟩ :: xs
def a135 (xs : List Step) : List Step := ⟨17,717165,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a136 (xs : List Step) : List Step := ⟨1,878334,(196,158830700469721846526417203220632371661517341)⟩ :: xs
def a137 (xs : List Step) : List Step := ⟨3,788320,(705,50474608129564276127583816477675056349191651)⟩ :: xs
def a138 (xs : List Step) : List Step := ⟨11,731497,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a139 (xs : List Step) : List Step := ⟨1,875206,(212,148650078364681000501757272061038934225198188)⟩ :: xs
def a140 (xs : List Step) : List Step := ⟨2,799116,(784,45629675082950320090231036050753028517880171)⟩ :: xs
def a141 (xs : List Step) : List Step := ⟨2,813746,(526,66383440988955301532209692752355503323933797)⟩ :: xs
def a142 (xs : List Step) : List Step := ⟨1,871970,(230,138698200285081730355107232034867888962484056)⟩ :: xs
def a143 (xs : List Step) : List Step := ⟨3,781646,(850,42232566234020704961437987809214591550051782)⟩ :: xs
def a144 (xs : List Step) : List Step := ⟨1,868830,(249,129555240047177144822171285081418767707217608)⟩ :: xs
def a145 (xs : List Step) : List Step := ⟨1,865638,(270,120782539903232587241984292503389907272749531)⟩ :: xs
def a146 (xs : List Step) : List Step := ⟨2,809823,(585,60144404568022195652204044816349088992708215)⟩ :: xs
def a147 (xs : List Step) : List Step := ⟨3,775999,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a148 (xs : List Step) : List Step := ⟨1,828686,(705,50474608129564276127583816477675056349191651)⟩ :: xs
def a149 (xs : List Step) : List Step := ⟨2,805898,(651,54411020233628622102350833259250487382755863)⟩ :: xs
def a150 (xs : List Step) : List Step := ⟨1,862428,(293,112470446249253400784998265753398712805291678)⟩ :: xs
def a151 (xs : List Step) : List Step := ⟨1,857309,(334,100194115395738971309618911018505979561922463)⟩ :: xs
def a152 (xs : List Step) : List Step := ⟨4,765918,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a153 (xs : List Step) : List Step := ⟨1,859347,(317,104944246641270985809705271154017411102392064)⟩ :: xs
def a154 (xs : List Step) : List Step := ⟨1,823658,(806,44436901069803825097740167841270135473810811)⟩ :: xs
def a155 (xs : List Step) : List Step := ⟨8,742163,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a156 (xs : List Step) : List Step := ⟨1,854177,(362,93261549205857546631498310849457354034729288)⟩ :: xs
def a157 (xs : List Step) : List Step := ⟨1,850022,(403,84684810882267168373925046352657315579636611)⟩ :: xs
def a158 (xs : List Step) : List Step := ⟨1,852092,(382,88871231643292447658634379183710023181172129)⟩ :: xs
def a159 (xs : List Step) : List Step := ⟨1,820674,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a160 (xs : List Step) : List Step := ⟨1,817723,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a161 (xs : List Step) : List Step := ⟨1,847971,(425,80707640622324223514397791576829820221652036)⟩ :: xs
def a162 (xs : List Step) : List Step := ⟨1,845942,(448,76928676163060660861825249494913176794736139)⟩ :: xs
def a163 (xs : List Step) : List Step := ⟨1,842896,(485,71540306429764709430857904052060795446321287)⟩ :: xs
def a164 (xs : List Step) : List Step := ⟨6,754684,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a165 (xs : List Step) : List Step := ⟨1,840823,(512,68062627581828015825429379123236611394903775)⟩ :: xs
def a166 (xs : List Step) : List Step := ⟨1,838790,(540,64789241760160480089281438320582119306868905)⟩ :: xs
def a167 (xs : List Step) : List Step := ⟨3,786393,(744,47960967267439451984776556125962877028812378)⟩ :: xs
def a168 (xs : List Step) : List Step := ⟨1,836731,(570,61619532719017287532717766674323195639678635)⟩ :: xs
def a169 (xs : List Step) : List Step := ⟨1,834720,(601,58642426931891236355754671376312347673472438)⟩ :: xs
def a170 (xs : List Step) : List Step := ⟨4,771492,(850,42232566234020704961437987809214591550051782)⟩ :: xs
def a171 (xs : List Step) : List Step := ⟨1,832694,(634,55780364456586017236842945538296820863667917)⟩ :: xs
def a172 (xs : List Step) : List Step := ⟨15,721257,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a173 (xs : List Step) : List Step := ⟨1,830719,(668,53108721649590702190378869650150828716122213)⟩ :: xs
def a174 (xs : List Step) : List Step := ⟨1,827685,(724,49213351653226552500196442461330912241262069)⟩ :: xs
def a175 (xs : List Step) : List Step := ⟨2,802984,(705,50474608129564276127583816477675056349191651)⟩ :: xs
def a176 (xs : List Step) : List Step := ⟨10,734673,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a177 (xs : List Step) : List Step := ⟨1,825664,(764,46764427243960295512387416195155063285365134)⟩ :: xs
def a178 (xs : List Step) : List Step := ⟨2,798112,(806,44436901069803825097740167841270135473810811)⟩ :: xs
def a179 (xs : List Step) : List Step := ⟨1,822696,(827,43357134651713184429528634929701005185916525)⟩ :: xs
def a180 (xs : List Step) : List Step := ⟨5,760964,(920,39135772900578036395748808602031228408282995)⟩ :: xs
def a181 (xs : List Step) : List Step := ⟨2,795220,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a182 (xs : List Step) : List Step := ⟨1,819704,(896,40144753390093935604556750604768774210592426)⟩ :: xs
def a183 (xs : List Step) : List Step := ⟨1,816715,(971,37147567146939452039517722762295669789809811)⟩ :: xs
def a184 (xs : List Step) : List Step := ⟨7,748501,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a185 (xs : List Step) : List Step := ⟨2,792361,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a186 (xs : List Step) : List Step := ⟨2,814744,(512,68062627581828015825429379123236611394903775)⟩ :: xs
def a187 (xs : List Step) : List Step := ⟨2,812775,(540,64789241760160480089281438320582119306868905)⟩ :: xs
def a188 (xs : List Step) : List Step := ⟨2,810780,(570,61619532719017287532717766674323195639678635)⟩ :: xs
def a189 (xs : List Step) : List Step := ⟨3,783537,(806,44436901069803825097740167841270135473810811)⟩ :: xs
def a190 (xs : List Step) : List Step := ⟨2,808830,(601,58642426931891236355754671376312347673472438)⟩ :: xs
def a191 (xs : List Step) : List Step := ⟨2,806867,(634,55780364456586017236842945538296820863667917)⟩ :: xs
def a192 (xs : List Step) : List Step := ⟨12,728610,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a193 (xs : List Step) : List Step := ⟨19,713549,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a194 (xs : List Step) : List Step := ⟨8,743972,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a195 (xs : List Step) : List Step := ⟨3,780698,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a196 (xs : List Step) : List Step := ⟨2,804954,(668,53108721649590702190378869650150828716122213)⟩ :: xs
def a197 (xs : List Step) : List Step := ⟨3,777891,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a198 (xs : List Step) : List Step := ⟨2,802014,(724,49213351653226552500196442461330912241262069)⟩ :: xs
def a199 (xs : List Step) : List Step := ⟨6,756485,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a200 (xs : List Step) : List Step := ⟨5,764659,(827,43357134651713184429528634929701005185916525)⟩ :: xs
def a201 (xs : List Step) : List Step := ⟨2,800056,(764,46764427243960295512387416195155063285365134)⟩ :: xs
def a202 (xs : List Step) : List Step := ⟨2,797179,(827,43357134651713184429528634929701005185916525)⟩ :: xs
def a203 (xs : List Step) : List Step := ⟨3,789300,(686,51794367864655075994406111393166159456204990)⟩ :: xs
def a204 (xs : List Step) : List Step := ⟨4,774331,(784,45629675082950320090231036050753028517880171)⟩ :: xs
def a205 (xs : List Step) : List Step := ⟨4,770556,(873,41165433769212647742957393550052417388097264)⟩ :: xs
def a206 (xs : List Step) : List Step := ⟨2,794281,(896,40144753390093935604556750604768774210592426)⟩ :: xs
def a207 (xs : List Step) : List Step := ⟨9,740000,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a208 (xs : List Step) : List Step := ⟨7,750315,(896,40144753390093935604556750604768774210592426)⟩ :: xs
def a209 (xs : List Step) : List Step := ⟨2,791384,(971,37147567146939452039517722762295669789809811)⟩ :: xs
def a210 (xs : List Step) : List Step := ⟨4,767785,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a211 (xs : List Step) : List Step := ⟨14,723522,(997,36204828208726904480479641481542332541271666)⟩ :: xs
def a212 (xs : List Step) : List Step := ⟨3,787368,(724,49213351653226552500196442461330912241262069)⟩ :: xs
def a213 (xs : List Step) : List Step := ⟨3,785445,(764,46764427243960295512387416195155063285365134)⟩ :: xs
def a214 (xs : List Step) : List Step := ⟨5,760037,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a215 (xs : List Step) : List Step := ⟨3,782622,(827,43357134651713184429528634929701005185916525)⟩ :: xs
def a216 (xs : List Step) : List Step := ⟨10,736464,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a217 (xs : List Step) : List Step := ⟨3,779776,(896,40144753390093935604556750604768774210592426)⟩ :: xs
def a218 (xs : List Step) : List Step := ⟨3,776932,(971,37147567146939452039517722762295669789809811)⟩ :: xs
def a219 (xs : List Step) : List Step := ⟨6,753764,(945,38136149672068629203416225462001096930350581)⟩ :: xs
def a220 (xs : List Step) : List Step := a91 (a133 xs)
def a221 (xs : List Step) : List Step := a86 (a123 xs)
def a222 (xs : List Step) : List Step := a83 (a84 xs)
def a223 (xs : List Step) : List Step := a81 (a82 xs)
def a224 (xs : List Step) : List Step := a79 (a80 xs)
def a225 (xs : List Step) : List Step := a77 (a78 xs)
def a226 (xs : List Step) : List Step := a98 (a148 xs)
def a227 (xs : List Step) : List Step := a75 (a76 xs)
def a228 (xs : List Step) : List Step := a73 (a74 xs)
def a229 (xs : List Step) : List Step := a100 (a154 xs)
def a230 (xs : List Step) : List Step := a109 (a137 xs)
def a231 (xs : List Step) : List Step := a68 (a69 xs)
def a232 (xs : List Step) : List Step := a101 (a159 xs)
def a233 (xs : List Step) : List Step := a107 (a140 xs)
def a234 (xs : List Step) : List Step := a102 (a160 xs)
def a235 (xs : List Step) : List Step := a66 (a67 xs)
def a236 (xs : List Step) : List Step := a130 (a72 xs)
def a237 (xs : List Step) : List Step := a116 (a117 xs)
def a238 (xs : List Step) : List Step := a127 (a70 xs)
def a239 (xs : List Step) : List Step := a64 (a65 xs)
def a240 (xs : List Step) : List Step := a135 (a120 xs)
def a241 (xs : List Step) : List Step := a113 (a152 xs)
def a242 (xs : List Step) : List Step := a134 (a71 xs)
def a243 (xs : List Step) : List Step := a147 (a112 xs)
def a244 (xs : List Step) : List Step := a61 (a62 xs)
def a245 (xs : List Step) : List Step := a114 (a115 xs)
def a246 (xs : List Step) : List Step := a85 (a151 xs)
def a247 (xs : List Step) : List Step := a157 (a89 xs)
def a248 (xs : List Step) : List Step := a59 (a60 xs)
def a249 (xs : List Step) : List Step := a138 (a119 xs)
def a250 (xs : List Step) : List Step := a163 (a92 xs)
def a251 (xs : List Step) : List Step := a166 (a94 xs)
def a252 (xs : List Step) : List Step := a57 (a58 xs)
def a253 (xs : List Step) : List Step := a156 (a87 xs)
def a254 (xs : List Step) : List Step := a90 (a162 xs)
def a255 (xs : List Step) : List Step := a165 (a93 xs)
def a256 (xs : List Step) : List Step := a168 (a95 xs)
def a257 (xs : List Step) : List Step := a169 (a96 xs)
def a258 (xs : List Step) : List Step := a155 (a118 xs)
def a259 (xs : List Step) : List Step := a158 (a88 xs)
def a260 (xs : List Step) : List Step := a108 (a128 xs)
def a261 (xs : List Step) : List Step := a143 (a111 xs)
def a262 (xs : List Step) : List Step := a55 (a56 xs)
def a263 (xs : List Step) : List Step := a171 (a97 xs)
def a264 (xs : List Step) : List Step := a132 (a63 xs)
def a265 (xs : List Step) : List Step := a174 (a99 xs)
def a266 (xs : List Step) : List Step := a52 (a53 xs)
def a267 (xs : List Step) : List Step := a167 (a110 xs)
def a268 (xs : List Step) : List Step := a141 (a104 xs)
def a269 (xs : List Step) : List Step := a149 (a106 xs)
def a270 (xs : List Step) : List Step := a51 (a121 xs)
def a271 (xs : List Step) : List Step := a49 (a50 xs)
def a272 (xs : List Step) : List Step := a146 (a105 xs)
def a273 (xs : List Step) : List Step := a47 (a48 xs)
def a274 (xs : List Step) : List Step := a129 (a54 xs)
def a275 (xs : List Step) : List Step := a45 (a46 xs)
def a276 (xs : List Step) : List Step := a43 (a44 xs)
def a277 (xs : List Step) : List Step := a41 (a42 xs)
def a278 (xs : List Step) : List Step := a183 (a103 xs)
def a279 (xs : List Step) : List Step := a38 (a39 xs)
def a280 (xs : List Step) : List Step := a36 (a37 xs)
def a281 (xs : List Step) : List Step := a34 (a35 xs)
def a282 (xs : List Step) : List Step := a31 (a32 xs)
def a283 (xs : List Step) : List Step := a29 (a30 xs)
def a284 (xs : List Step) : List Step := a27 (a28 xs)
def a285 (xs : List Step) : List Step := a25 (a26 xs)
def a286 (xs : List Step) : List Step := a23 (a24 xs)
def a287 (xs : List Step) : List Step := a21 (a22 xs)
def a288 (xs : List Step) : List Step := a175 (a198 xs)
def a289 (xs : List Step) : List Step := a19 (a20 xs)
def a290 (xs : List Step) : List Step := a199 (a164 xs)
def a291 (xs : List Step) : List Step := a17 (a18 xs)
def a292 (xs : List Step) : List Step := a15 (a16 xs)
def a293 (xs : List Step) : List Step := a178 (a202 xs)
def a294 (xs : List Step) : List Step := a13 (a14 xs)
def a295 (xs : List Step) : List Step := a11 (a12 xs)
def a296 (xs : List Step) : List Step := a170 (a205 xs)
def a297 (xs : List Step) : List Step := a181 (a206 xs)
def a298 (xs : List Step) : List Step := a9 (a10 xs)
def a299 (xs : List Step) : List Step := a208 (a184 xs)
def a300 (xs : List Step) : List Step := a185 (a209 xs)
def a301 (xs : List Step) : List Step := a7 (a8 xs)
def a302 (xs : List Step) : List Step := a5 (a6 xs)
def a303 (xs : List Step) : List Step := a211 (a172 xs)
def a304 (xs : List Step) : List Step := a3 (a4 xs)
def a305 (xs : List Step) : List Step := a180 (a214 xs)
def a306 (xs : List Step) : List Step := a1 (a2 xs)
def a307 (xs : List Step) : List Step := a189 (a215 xs)
def a308 (xs : List Step) : List Step := a216 (a176 xs)
def a309 (xs : List Step) : List Step := a126 (a231 xs)
def a310 (xs : List Step) : List Step := a136 (a228 xs)
def a311 (xs : List Step) : List Step := a242 (a236 xs)
def a312 (xs : List Step) : List Step := a139 (a227 xs)
def a313 (xs : List Step) : List Step := a246 (a221 xs)
def a314 (xs : List Step) : List Step := a142 (a225 xs)
def a315 (xs : List Step) : List Step := a144 (a224 xs)
def a316 (xs : List Step) : List Step := a145 (a223 xs)
def a317 (xs : List Step) : List Step := a122 (a244 xs)
def a318 (xs : List Step) : List Step := a150 (a222 xs)
def a319 (xs : List Step) : List Step := a252 (a248 xs)
def a320 (xs : List Step) : List Step := a131 (a235 xs)
def a321 (xs : List Step) : List Step := a254 (a220 xs)
def a322 (xs : List Step) : List Step := a259 (a247 xs)
def a323 (xs : List Step) : List Step := a256 (a257 xs)
def a324 (xs : List Step) : List Step := a250 (a255 xs)
def a325 (xs : List Step) : List Step := a264 (a239 xs)
def a326 (xs : List Step) : List Step := a263 (a173 xs)
def a327 (xs : List Step) : List Step := a262 (a124 xs)
def a328 (xs : List Step) : List Step := a226 (a265 xs)
def a329 (xs : List Step) : List Step := a261 (a243 xs)
def a330 (xs : List Step) : List Step := a270 (a266 xs)
def a331 (xs : List Step) : List Step := a96 (a97 xs)
def a332 (xs : List Step) : List Step := a260 (a230 xs)
def a333 (xs : List Step) : List Step := a177 (a229 xs)
def a334 (xs : List Step) : List Step := a273 (a271 xs)
def a335 (xs : List Step) : List Step := a103 (a268 xs)
def a336 (xs : List Step) : List Step := a179 (a232 xs)
def a337 (xs : List Step) : List Step := a94 (a95 xs)
def a338 (xs : List Step) : List Step := a272 (a269 xs)
def a339 (xs : List Step) : List Step := a245 (a237 xs)
def a340 (xs : List Step) : List Step := a182 (a234 xs)
def a341 (xs : List Step) : List Step := a277 (a276 xs)
def a342 (xs : List Step) : List Step := a92 (a93 xs)
def a343 (xs : List Step) : List Step := a125 (a275 xs)
def a344 (xs : List Step) : List Step := a279 (a40 xs)
def a345 (xs : List Step) : List Step := a278 (a186 xs)
def a346 (xs : List Step) : List Step := a101 (a102 xs)
def a347 (xs : List Step) : List Step := a249 (a240 xs)
def a348 (xs : List Step) : List Step := a170 (a241 xs)
def a349 (xs : List Step) : List Step := a114 (a180 xs)
def a350 (xs : List Step) : List Step := a141 (a187 xs)
def a351 (xs : List Step) : List Step := a281 (a280 xs)
def a352 (xs : List Step) : List Step := a104 (a188 xs)
def a353 (xs : List Step) : List Step := a282 (a33 xs)
def a354 (xs : List Step) : List Step := a87 (a88 xs)
def a355 (xs : List Step) : List Step := a89 (a90 xs)
def a356 (xs : List Step) : List Step := a146 (a190 xs)
def a357 (xs : List Step) : List Step := a258 (a176 xs)
def a358 (xs : List Step) : List Step := a105 (a191 xs)
def a359 (xs : List Step) : List Step := a138 (a192 xs)
def a360 (xs : List Step) : List Step := a99 (a100 xs)
def a361 (xs : List Step) : List Step := a284 (a283 xs)
def a362 (xs : List Step) : List Step := a135 (a193 xs)
def a363 (xs : List Step) : List Step := a117 (a194 xs)
def a364 (xs : List Step) : List Step := a143 (a195 xs)
def a365 (xs : List Step) : List Step := a286 (a285 xs)
def a366 (xs : List Step) : List Step := a149 (a196 xs)
def a367 (xs : List Step) : List Step := a267 (a189 xs)
def a368 (xs : List Step) : List Step := a111 (a197 xs)
def a369 (xs : List Step) : List Step := a108 (a181 xs)
def a370 (xs : List Step) : List Step := a116 (a184 xs)
def a371 (xs : List Step) : List Step := a128 (a185 xs)
def a372 (xs : List Step) : List Step := a106 (a288 xs)
def a373 (xs : List Step) : List Step := a289 (a287 xs)
def a374 (xs : List Step) : List Step := a115 (a290 xs)
def a375 (xs : List Step) : List Step := a112 (a113 xs)
def a376 (xs : List Step) : List Step := a175 (a233 xs)
def a377 (xs : List Step) : List Step := a292 (a291 xs)
def a378 (xs : List Step) : List Step := a107 (a201 xs)
def a379 (xs : List Step) : List Step := a119 (a172 xs)
def a380 (xs : List Step) : List Step := a140 (a293 xs)
def a381 (xs : List Step) : List Step := a109 (a203 xs)
def a382 (xs : List Step) : List Step := a147 (a204 xs)
def a383 (xs : List Step) : List Step := a295 (a294 xs)
def a384 (xs : List Step) : List Step := a155 (a207 xs)
def a385 (xs : List Step) : List Step := a301 (a298 xs)
def a386 (xs : List Step) : List Step := a210 (a152 xs)
def a387 (xs : List Step) : List Step := a137 (a212 xs)
def a388 (xs : List Step) : List Step := a304 (a302 xs)
def a389 (xs : List Step) : List Step := a167 (a213 xs)
def a390 (xs : List Step) : List Step := a71 (a72 xs)
def a391 (xs : List Step) : List Step := a0 (a306 xs)
def a392 (xs : List Step) : List Step := a110 (a307 xs)
def a393 (xs : List Step) : List Step := a118 (a308 xs)
def a394 (xs : List Step) : List Step := a309 (a238 xs)
def a395 (xs : List Step) : List Step := a311 (a310 xs)
def a396 (xs : List Step) : List Step := a312 (a314 xs)
def a397 (xs : List Step) : List Step := a315 (a316 xs)
def a398 (xs : List Step) : List Step := a153 (a313 xs)
def a399 (xs : List Step) : List Step := a319 (a317 xs)
def a400 (xs : List Step) : List Step := a161 (a321 xs)
def a401 (xs : List Step) : List Step := a253 (a322 xs)
def a402 (xs : List Step) : List Step := a251 (a323 xs)
def a403 (xs : List Step) : List Step := a325 (a320 xs)
def a404 (xs : List Step) : List Step := a326 (a328 xs)
def a405 (xs : List Step) : List Step := a274 (a327 xs)
def a406 (xs : List Step) : List Step := a334 (a330 xs)
def a407 (xs : List Step) : List Step := a333 (a336 xs)
def a408 (xs : List Step) : List Step := a337 (a331 xs)
def a409 (xs : List Step) : List Step := a344 (a341 xs)
def a410 (xs : List Step) : List Step := a233 (a332 xs)
def a411 (xs : List Step) : List Step := a340 (a345 xs)
def a412 (xs : List Step) : List Step := a335 (a338 xs)
def a413 (xs : List Step) : List Step := a350 (a352 xs)
def a414 (xs : List Step) : List Step := a353 (a351 xs)
def a415 (xs : List Step) : List Step := a354 (a355 xs)
def a416 (xs : List Step) : List Step := a339 (a118 xs)
def a417 (xs : List Step) : List Step := a356 (a358 xs)
def a418 (xs : List Step) : List Step := a360 (a346 xs)
def a419 (xs : List Step) : List Step := a362 (a120 xs)
def a420 (xs : List Step) : List Step := a220 (a342 xs)
def a421 (xs : List Step) : List Step := a365 (a361 xs)
def a422 (xs : List Step) : List Step := a222 (a85 xs)
def a423 (xs : List Step) : List Step := a329 (a348 xs)
def a424 (xs : List Step) : List Step := a366 (a372 xs)
def a425 (xs : List Step) : List Step := a364 (a368 xs)
def a426 (xs : List Step) : List Step := a377 (a373 xs)
def a427 (xs : List Step) : List Step := a105 (a106 xs)
def a428 (xs : List Step) : List Step := a178 (a369 xs)
def a429 (xs : List Step) : List Step := a226 (a99 xs)
def a430 (xs : List Step) : List Step := a164 (a237 xs)
def a431 (xs : List Step) : List Step := a359 (a379 xs)
def a432 (xs : List Step) : List Step := a378 (a380 xs)
def a433 (xs : List Step) : List Step := a224 (a223 xs)
def a434 (xs : List Step) : List Step := a249 (a172 xs)
def a435 (xs : List Step) : List Step := a110 (a111 xs)
def a436 (xs : List Step) : List Step := a232 (a234 xs)
def a437 (xs : List Step) : List Step := a349 (a115 xs)
def a438 (xs : List Step) : List Step := a382 (a112 xs)
def a439 (xs : List Step) : List Step := a258 (a347 xs)
def a440 (xs : List Step) : List Step := a371 (a230 xs)
def a441 (xs : List Step) : List Step := a103 (a104 xs)
def a442 (xs : List Step) : List Step := a108 (a297 xs)
def a443 (xs : List Step) : List Step := a370 (a363 xs)
def a444 (xs : List Step) : List Step := a227 (a225 xs)
def a445 (xs : List Step) : List Step := a116 (a299 xs)
def a446 (xs : List Step) : List Step := a128 (a300 xs)
def a447 (xs : List Step) : List Step := a385 (a383 xs)
def a448 (xs : List Step) : List Step := a296 (a113 xs)
def a449 (xs : List Step) : List Step := a386 (a200 xs)
def a450 (xs : List Step) : List Step := a381 (a137 xs)
def a451 (xs : List Step) : List Step := a119 (a303 xs)
def a452 (xs : List Step) : List Step := a117 (a357 xs)
def a453 (xs : List Step) : List Step := a63 (a239 xs)
def a454 (xs : List Step) : List Step := a387 (a389 xs)
def a455 (xs : List Step) : List Step := a390 (a228 xs)
def a456 (xs : List Step) : List Step := a107 (a260 xs)
def a457 (xs : List Step) : List Step := a114 (a305 xs)
def a458 (xs : List Step) : List Step := a241 (a245 xs)
def a459 (xs : List Step) : List Step := a269 (a376 xs)
def a460 (xs : List Step) : List Step := a391 (a388 xs)
def a461 (xs : List Step) : List Step := a384 (a393 xs)
def a462 (xs : List Step) : List Step := a235 (a231 xs)
def a463 (xs : List Step) : List Step := a261 (a375 xs)
def a464 (xs : List Step) : List Step := a394 (a395 xs)
def a465 (xs : List Step) : List Step := a318 (a398 xs)
def a466 (xs : List Step) : List Step := a396 (a397 xs)
def a467 (xs : List Step) : List Step := a400 (a324 xs)
def a468 (xs : List Step) : List Step := a402 (a404 xs)
def a469 (xs : List Step) : List Step := a399 (a403 xs)
def a470 (xs : List Step) : List Step := a343 (a406 xs)
def a471 (xs : List Step) : List Step := a407 (a411 xs)
def a472 (xs : List Step) : List Step := a414 (a409 xs)
def a473 (xs : List Step) : List Step := a413 (a417 xs)
def a474 (xs : List Step) : List Step := a420 (a408 xs)
def a475 (xs : List Step) : List Step := a412 (a410 xs)
def a476 (xs : List Step) : List Step := a98 (a418 xs)
def a477 (xs : List Step) : List Step := a221 (a415 xs)
def a478 (xs : List Step) : List Step := a426 (a421 xs)
def a479 (xs : List Step) : List Step := a110 (a329 xs)
def a480 (xs : List Step) : List Step := a429 (a229 xs)
def a481 (xs : List Step) : List Step := a424 (a432 xs)
def a482 (xs : List Step) : List Step := a433 (a422 xs)
def a483 (xs : List Step) : List Step := a434 (a240 xs)
def a484 (xs : List Step) : List Step := a435 (a375 xs)
def a485 (xs : List Step) : List Step := a267 (a423 xs)
def a486 (xs : List Step) : List Step := a431 (a419 xs)
def a487 (xs : List Step) : List Step := a367 (a425 xs)
def a488 (xs : List Step) : List Step := a416 (a347 xs)
def a489 (xs : List Step) : List Step := a428 (a440 xs)
def a490 (xs : List Step) : List Step := a349 (a374 xs)
def a491 (xs : List Step) : List Step := a441 (a427 xs)
def a492 (xs : List Step) : List Step := a437 (a164 xs)
def a493 (xs : List Step) : List Step := a443 (a357 xs)
def a494 (xs : List Step) : List Step := a445 (a363 xs)
def a495 (xs : List Step) : List Step := a442 (a446 xs)
def a496 (xs : List Step) : List Step := a438 (a448 xs)
def a497 (xs : List Step) : List Step := a119 (a120 xs)
def a498 (xs : List Step) : List Step := a245 (a430 xs)
def a499 (xs : List Step) : List Step := a384 (a118 xs)
def a500 (xs : List Step) : List Step := a359 (a451 xs)
def a501 (xs : List Step) : List Step := a241 (a339 xs)
def a502 (xs : List Step) : List Step := a370 (a452 xs)
def a503 (xs : List Step) : List Step := a243 (a348 xs)
def a504 (xs : List Step) : List Step := a91 (a342 xs)
def a505 (xs : List Step) : List Step := a381 (a454 xs)
def a506 (xs : List Step) : List Step := a455 (a444 xs)
def a507 (xs : List Step) : List Step := a456 (a109 xs)
def a508 (xs : List Step) : List Step := a338 (a376 xs)
def a509 (xs : List Step) : List Step := a371 (a450 xs)
def a510 (xs : List Step) : List Step := a449 (a457 xs)
def a511 (xs : List Step) : List Step := a460 (a447 xs)
def a512 (xs : List Step) : List Step := a107 (a108 xs)
def a513 (xs : List Step) : List Step := a453 (a462 xs)
def a514 (xs : List Step) : List Step := a335 (a272 xs)
def a515 (xs : List Step) : List Step := a128 (a230 xs)
def a516 (xs : List Step) : List Step := a465 (a401 xs)
def a517 (xs : List Step) : List Step := a405 (a469 xs)
def a518 (xs : List Step) : List Step := a464 (a466 xs)
def a519 (xs : List Step) : List Step := a467 (a468 xs)
def a520 (xs : List Step) : List Step := a471 (a473 xs)
def a521 (xs : List Step) : List Step := a472 (a470 xs)
def a522 (xs : List Step) : List Step := a475 (a479 xs)
def a523 (xs : List Step) : List Step := a482 (a477 xs)
def a524 (xs : List Step) : List Step := a476 (a491 xs)
def a525 (xs : List Step) : List Step := a484 (a416 xs)
def a526 (xs : List Step) : List Step := a480 (a436 xs)
def a527 (xs : List Step) : List Step := a493 (a486 xs)
def a528 (xs : List Step) : List Step := a481 (a495 xs)
def a529 (xs : List Step) : List Step := a200 (a490 xs)
def a530 (xs : List Step) : List Step := a485 (a498 xs)
def a531 (xs : List Step) : List Step := a499 (a176 xs)
def a532 (xs : List Step) : List Step := a500 (a419 xs)
def a533 (xs : List Step) : List Step := a501 (a439 xs)
def a534 (xs : List Step) : List Step := a492 (a502 xs)
def a535 (xs : List Step) : List Step := a504 (a408 xs)
def a536 (xs : List Step) : List Step := a357 (a483 xs)
def a537 (xs : List Step) : List Step := a412 (a376 xs)
def a538 (xs : List Step) : List Step := a489 (a367 xs)
def a539 (xs : List Step) : List Step := a487 (a503 xs)
def a540 (xs : List Step) : List Step := a447 (a478 xs)
def a541 (xs : List Step) : List Step := a496 (a510 xs)
def a542 (xs : List Step) : List Step := a415 (a474 xs)
def a543 (xs : List Step) : List Step := a458 (a430 xs)
def a544 (xs : List Step) : List Step := a374 (a494 xs)
def a545 (xs : List Step) : List Step := a512 (a109 xs)
def a546 (xs : List Step) : List Step := a226 (a418 xs)
def a547 (xs : List Step) : List Step := a438 (a296 xs)
def a548 (xs : List Step) : List Step := a505 (a392 xs)
def a549 (xs : List Step) : List Step := a70 (a506 xs)
def a550 (xs : List Step) : List Step := a228 (a444 xs)
def a551 (xs : List Step) : List Step := a335 (a427 xs)
def a552 (xs : List Step) : List Step := a113 (a488 xs)
def a553 (xs : List Step) : List Step := a399 (a453 xs)
def a554 (xs : List Step) : List Step := a410 (a110 xs)
def a555 (xs : List Step) : List Step := a514 (a106 xs)
def a556 (xs : List Step) : List Step := a428 (a515 xs)
def a557 (xs : List Step) : List Step := a407 (a340 xs)
def a558 (xs : List Step) : List Step := a268 (a508 xs)
def a559 (xs : List Step) : List Step := a516 (a519 xs)
def a560 (xs : List Step) : List Step := a517 (a518 xs)
def a561 (xs : List Step) : List Step := a520 (a528 xs)
def a562 (xs : List Step) : List Step := a478 (a521 xs)
def a563 (xs : List Step) : List Step := a523 (a474 xs)
def a564 (xs : List Step) : List Step := a525 (a497 xs)
def a565 (xs : List Step) : List Step := a522 (a533 xs)
def a566 (xs : List Step) : List Step := a535 (a524 xs)
def a567 (xs : List Step) : List Step := a534 (a483 xs)
def a568 (xs : List Step) : List Step := a529 (a527 xs)
def a569 (xs : List Step) : List Step := a526 (a475 xs)
def a570 (xs : List Step) : List Step := a494 (a531 xs)
def a571 (xs : List Step) : List Step := a422 (a477 xs)
def a572 (xs : List Step) : List Step := a543 (a439 xs)
def a573 (xs : List Step) : List Step := a459 (a538 xs)
def a574 (xs : List Step) : List Step := a541 (a544 xs)
def a575 (xs : List Step) : List Step := a484 (a488 xs)
def a576 (xs : List Step) : List Step := a480 (a346 xs)
def a577 (xs : List Step) : List Step := a332 (a530 xs)
def a578 (xs : List Step) : List Step := a489 (a539 xs)
def a579 (xs : List Step) : List Step := a509 (a487 xs)
def a580 (xs : List Step) : List Step := a547 (a241 xs)
def a581 (xs : List Step) : List Step := a476 (a551 xs)
def a582 (xs : List Step) : List Step := a409 (a470 xs)
def a583 (xs : List Step) : List Step := a467 (a402 xs)
def a584 (xs : List Step) : List Step := a496 (a449 xs)
def a585 (xs : List Step) : List Step := a461 (a532 xs)
def a586 (xs : List Step) : List Step := a513 (a549 xs)
def a587 (xs : List Step) : List Step := a464 (a396 xs)
def a588 (xs : List Step) : List Step := a554 (a463 xs)
def a589 (xs : List Step) : List Step := a436 (a537 xs)
def a590 (xs : List Step) : List Step := a485 (a437 xs)
def a591 (xs : List Step) : List Step := a430 (a536 xs)
def a592 (xs : List Step) : List Step := a395 (a466 xs)
def a593 (xs : List Step) : List Step := a481 (a369 xs)
def a594 (xs : List Step) : List Step := a560 (a516 xs)
def a595 (xs : List Step) : List Step := a518 (a559 xs)
def a596 (xs : List Step) : List Step := a562 (a517 xs)
def a597 (xs : List Step) : List Step := a563 (a524 xs)
def a598 (xs : List Step) : List Step := a523 (a566 xs)
def a599 (xs : List Step) : List Step := a540 (a521 xs)
def a600 (xs : List Step) : List Step := a468 (a561 xs)
def a601 (xs : List Step) : List Step := a571 (a474 xs)
def a602 (xs : List Step) : List Step := a545 (a564 xs)
def a603 (xs : List Step) : List Step := a408 (a526 xs)
def a604 (xs : List Step) : List Step := a401 (a519 xs)
def a605 (xs : List Step) : List Step := a546 (a522 xs)
def a606 (xs : List Step) : List Step := a577 (a536 xs)
def a607 (xs : List Step) : List Step := a485 (a567 xs)
def a608 (xs : List Step) : List Step := a573 (a423 xs)
def a609 (xs : List Step) : List Step := a492 (a527 xs)
def a610 (xs : List Step) : List Step := a584 (a490 xs)
def a611 (xs : List Step) : List Step := a588 (a488 xs)
def a612 (xs : List Step) : List Step := a576 (a565 xs)
def a613 (xs : List Step) : List Step := a590 (a591 xs)
def a614 (xs : List Step) : List Step := a520 (a424 xs)
def a615 (xs : List Step) : List Step := a579 (a580 xs)
def a616 (xs : List Step) : List Step := a450 (a487 xs)
def a617 (xs : List Step) : List Step := a574 (a585 xs)
def a618 (xs : List Step) : List Step := a521 (a560 xs)
def a619 (xs : List Step) : List Step := a559 (a520 xs)
def a620 (xs : List Step) : List Step := a596 (a464 xs)
def a621 (xs : List Step) : List Step := a507 (a564 xs)
def a622 (xs : List Step) : List Step := a90 (a474 xs)
def a623 (xs : List Step) : List Step := a470 (a594 xs)
def a624 (xs : List Step) : List Step := a403 (a595 xs)
def a625 (xs : List Step) : List Step := a610 (a570 xs)
def a626 (xs : List Step) : List Step := a599 (a517 xs)
def a627 (xs : List Step) : List Step := a489 (a607 xs)
def a628 (xs : List Step) : List Step := a519 (a561 xs)
def a629 (xs : List Step) : List Step := a604 (a520 xs)
def a630 (xs : List Step) : List Step := a383 (a620 xs)
def a631 (xs : List Step) : List Step := a421 (a618 xs)
def a632 (xs : List Step) : List Step := a594 (a583 xs)
def a633 (xs : List Step) : List Step := a559 (a471 xs)
def a634 (xs : List Step) : List Step := a595 (a557 xs)
def a635 (xs : List Step) : List Step := a466 (a619 xs)
def a636 (xs : List Step) : List Step := a628 (a616 xs)
def a637 (xs : List Step) : List Step := a631 (a601 xs)
def a638 (xs : List Step) : List Step := a592 (a633 xs)
def a639 (xs : List Step) : List Step := a559 (a614 xs)
end R23
open R23 in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 300000000 in
def row23 : Row := ⟨23, 16, 71220, 431521, [⟨(16,6588925918611657336106727097293572917966193901630),1000000,a511 (a478 (a472 (a275 (a334 (a51 (a266 (a54 (a262 (a319 (a244 (a586 (a482 (a86 (a415 (a566 (a602 []))))))))))))))))⟩,
  ⟨(17,6427215046687672949305671887825938672941102641823),997981,a511 (a478 (a472 (a275 (a406 (a54 (a262 (a319 (a244 (a586 (a482 (a86 (a415 (a566 (a602 []))))))))))))))⟩,
  ⟨(18,6228605977009533883240974036186483530449025356178),995503,a511 (a478 (a472 (a275 (a406 (a54 (a262 (a399 (a586 (a482 (a86 (a415 (a566 (a602 [])))))))))))))⟩,
  ⟨(19,6041239095613396710626386987311026290205261285349),993165,a511 (a478 (a472 (a275 (a406 (a54 (a262 (a399 (a586 (a598 (a602 []))))))))))⟩,
  ⟨(20,5863898931400825226919503080721469722450216533020),990952,a511 (a478 (a472 (a275 (a406 (a54 (a327 (a399 (a586 (a598 (a602 []))))))))))⟩,
  ⟨(21,5695616894236360929253548729326339596407933153253),988852,a511 (a562 (a54 (a327 (a399 (a586 (a598 (a602 [])))))))⟩,
  ⟨(22,5535426923116912467128175426998586124708780263655),986853,a511 (a562 (a54 (a327 (a553 (a235 (a309 (a549 (a598 (a602 [])))))))))⟩,
  ⟨(23,5382707255194252320029634361525236559160226604247),984947,a511 (a562 (a54 (a327 (a553 (a235 (a394 (a506 (a598 (a602 [])))))))))⟩,
  ⟨(24,5238541698942872124320440311554585044355079325060),983126,a306 (a388 (a599 (a54 (a327 (a553 (a235 (a394 (a506 (a598 (a621 []))))))))))⟩,
  ⟨(25,5101862789476762370588649491355708948812251390921),981383,a2 (a388 (a599 (a405 (a553 (a235 (a394 (a506 (a598 (a621 [])))))))))⟩,
  ⟨(26,4973441320997101100493061242848028722339567656813),979711,a2 (a388 (a599 (a405 (a553 (a235 (a394 (a71 (a236 (a550 (a598 (a621 [])))))))))))⟩,
  ⟨(27,4851700091313254410077447905889027757730317054022),978105,a388 (a599 (a405 (a553 (a320 (a394 (a71 (a236 (a550 (a598 (a621 []))))))))))⟩,
  ⟨(28,4735756760463085226743260711836659468127102410898),976559,a4 (a302 (a626 (a394 (a71 (a236 (a550 (a598 (a621 []))))))))⟩,
  ⟨(29,4626385563227868110344119758402234283313847746436),975070,a4 (a302 (a626 (a394 (a71 (a236 (a550 (a597 (a621 []))))))))⟩,
  ⟨(30,4522031505756866827534205057631741822637890816510),973634,a302 (a626 (a394 (a311 (a550 (a597 (a621 []))))))⟩,
  ⟨(31,4422226505456875175742499536462563868717437312672),972247,a6 (a626 (a394 (a311 (a550 (a597 (a507 (a525 (a119 (a240 [])))))))))⟩,
  ⟨(32,4327423300280798957544327085988078318865175923802),970906,a6 (a626 (a394 (a311 (a550 (a597 (a507 (a525 (a119 (a240 [])))))))))⟩,
  ⟨(33,4236761044327757076597038980236508636055391601631),969608,a626 (a464 (a444 (a597 (a507 (a525 (a119 (a240 [])))))))⟩,
  ⟨(34,4149714477451475759807282312491398621895883323412),968350,a8 (a298 (a630 (a444 (a597 (a107 (a332 (a525 (a119 (a240 [])))))))))⟩,
  ⟨(35,4066810965825796787218741849243220612818924523126),967130,a8 (a298 (a630 (a444 (a597 (a107 (a332 (a525 (a119 (a240 [])))))))))⟩,
  ⟨(36,3987232967504082425282699844308341139514807539626),965947,a298 (a630 (a444 (a597 (a107 (a332 (a575 []))))))⟩,
  ⟨(37,3910823044007135708782473628422751587418437321868),964796,a298 (a630 (a312 (a225 (a597 (a107 (a332 (a575 [])))))))⟩,
  ⟨(38,3837322296285697357922062688567105588215323613054),963678,a10 (a630 (a312 (a225 (a597 (a107 (a332 (a575 [])))))))⟩,
  ⟨(39,3766761648874045875422637360033587517226343483046),962591,a630 (a312 (a225 (a597 (a410 (a575 [])))))⟩,
  ⟨(40,3698959718548566867750716615365886728220663312076),961531,a630 (a312 (a225 (a563 (a581 (a410 (a575 []))))))⟩,
  ⟨(41,3633451336736199456390661085912695159748391642947),960500,a12 (a294 (a620 (a312 (a225 (a563 (a581 (a410 (a575 []))))))))⟩,
  ⟨(42,3570348086301633709168764285643194514123298012743),959494,a294 (a596 (a587 (a563 (a581 (a410 (a575 []))))))⟩,
  ⟨(43,3509494793745164086238501212995769198564729996953),958513,a294 (a596 (a587 (a563 (a581 (a410 (a575 []))))))⟩,
  ⟨(44,3450876951591553866105861679954567798606107116034),957555,a14 (a596 (a587 (a563 (a581 (a611 [])))))⟩,
  ⟨(45,3394102286695729490492184888295272897843833519887),956620,a596 (a587 (a315 (a223 (a601 (a581 (a611 []))))))⟩,
  ⟨(46,3339305097402201176624642639915662530520856972170),955706,a596 (a587 (a315 (a223 (a601 (a581 (a611 []))))))⟩,
  ⟨(48,3234941547358776555963424584755628218191386090376),953939,a291 (a373 (a637 (a476 (a555 (a611 [])))))⟩,
  ⟨(49,3185125962210185174388415741124866977237480593451),953085,a291 (a373 (a421 (a521 (a517 (a587 (a315 (a223 (a601 (a476 (a555 (a611 [])))))))))))⟩,
  ⟨(50,3137014602681089782203764535788307520528803542763),952248,a18 (a373 (a637 (a476 (a555 (a611 [])))))⟩,
  ⟨(52,3045095892928027897175906284179939787871097059166),950625,a373 (a637 (a476 (a555 (a410 (a479 (a552 []))))))⟩,
  ⟨(53,3000916282184344652305520812928069736857972538572),949838,a20 (a287 (a637 (a476 (a555 (a410 (a479 (a552 [])))))))⟩,
  ⟨(55,2916956654025453697965310884312766968915393986532),948310,a287 (a637 (a546 (a555 (a410 (a479 (a552 []))))))⟩,
  ⟨(56,2876677736296604701729949948221331273011844729774),947567,a22 (a637 (a605 (a552 [])))⟩,
  ⟨(58,2799640240559988170554838502889802806429559250392),946123,a631 (a318 (a85 (a477 (a474 (a605 (a552 []))))))⟩,
  ⟨(59,2762534672739601175152654240991055516708769131600),945419,a24 (a285 (a361 (a618 (a318 (a313 (a542 (a605 (a552 []))))))))⟩,
  ⟨(61,2691321824237602705070352407798336746902347242840),944050,a285 (a361 (a618 (a318 (a313 (a542 (a605 (a552 [])))))))⟩,
  ⟨(62,2657106177982744604351628842073427667357720703374),943383,a26 (a361 (a618 (a318 (a313 (a542 (a605 (a241 (a488 []))))))))⟩,
  ⟨(64,2591293563645170797373118278434886344732013339710),942082,a361 (a618 (a318 (a313 (a542 (a605 (a241 (a488 [])))))))⟩,
  ⟨(66,2528875732907676349952776321595539037395417264746),940822,a28 (a283 (a618 (a465 (a542 (a605 (a241 (a488 [])))))))⟩,
  ⟨(68,2469471009398988749641521111398388397465967731277),939602,a283 (a618 (a465 (a542 (a576 (a522 (a241 (a488 [])))))))⟩,
  ⟨(69,2440657643670326328796595398882293780515442662476),939006,a30 (a618 (a465 (a542 (a576 (a522 (a241 (a488 [])))))))⟩,
  ⟨(71,2385594711436193343019644912594224643050752600036),937840,a618 (a465 (a542 (a612 [])))⟩,
  ⟨(73,2332988624934568290408038981277588847251805804834),936708,a618 (a465 (a542 (a612 [])))⟩,
  ⟨(75,2282642665410030184374397294679687928892113534680),935607,a33 (a351 (a582 (a560 (a465 (a253 (a88 (a247 (a622 (a612 [])))))))))⟩,
  ⟨(77,2234383814306898398869272035620744464349267130110),934538,a351 (a582 (a560 (a465 (a253 (a88 (a247 (a622 (a612 []))))))))⟩,
  ⟨(79,2188506244808255050389344016176627360590076578897),933496,a351 (a582 (a560 (a465 (a253 (a88 (a247 (a622 (a612 []))))))))⟩,
  ⟨(81,2144335265759129495600389539603069046798721529957),932482,a35 (a280 (a582 (a594 (a622 (a612 [])))))⟩,
  ⟨(84,2081768091238178565169626894902033158106069963815),931009,a280 (a582 (a594 (a622 (a480 (a232 (a102 (a565 [])))))))⟩,
  ⟨(86,2041717305947499578694692526278955368733099889833),930057,a37 (a582 (a594 (a622 (a480 (a232 (a102 (a565 [])))))))⟩,
  ⟨(88,2003742694265229953714371851685697387531204625022),929128,a582 (a594 (a622 (a526 (a565 []))))⟩,
  ⟨(91,1948973820214195664473634316008053129036982385068),927774,a40 (a341 (a623 (a400 (a342 (a603 (a565 []))))))⟩,
  ⟨(93,1914282132230020763419800080194773943093469367950),926898,a40 (a341 (a623 (a321 (a342 (a603 (a565 []))))))⟩,
  ⟨(95,1880786075939865850096518078370196042677729744367),926041,a341 (a623 (a400 (a342 (a603 (a565 [])))))⟩,
  ⟨(98,1832891074597428605479188256452114142580214381791),924790,a42 (a276 (a623 (a400 (a250 (a93 (a603 (a565 [])))))))⟩,
  ⟨(101,1787262865247108713618235267238149615602723428734),923578,a276 (a623 (a400 (a250 (a93 (a603 (a565 []))))))⟩,
  ⟨(103,1758214071229762795525660783482153411412435394556),922791,a44 (a623 (a400 (a250 (a93 (a603 (a522 (a572 [])))))))⟩,
  ⟨(106,1716442200342471801620990583869478840198298772498),921640,a623 (a467 (a603 (a522 (a572 []))))⟩,
  ⟨(109,1676511342008634022458785770588543930037425187483),920522,a275 (a406 (a594 (a467 (a603 (a522 (a572 []))))))⟩,
  ⟨(112,1638608328275178744079449092723263301191497921125),919436,a46 (a406 (a594 (a467 (a251 (a95 (a331 (a526 (a522 (a572 [])))))))))⟩,
  ⟨(115,1602421280338303555113765604211186462751183094925),918380,a406 (a594 (a467 (a251 (a95 (a331 (a569 (a267 (a329 (a572 [])))))))))⟩,
  ⟨(118,1567677317374984710538434506153169694952172873856),917352,a48 (a271 (a330 (a594 (a467 (a251 (a95 (a331 (a569 (a267 (a329 (a572 [])))))))))))⟩,
  ⟨(121,1534619736381234116122110387665350003140652572510),916352,a271 (a330 (a594 (a467 (a251 (a256 (a331 (a569 (a267 (a329 (a572 []))))))))))⟩,
  ⟨(125,1492691236871779612688916755647098867641636170100),915057,a50 (a330 (a632 (a97 (a569 (a267 (a329 (a572 [])))))))⟩,
  ⟨(128,1462672855865530357555395695635737346059142088324),914114,a330 (a632 (a97 (a569 (a267 (a329 (a572 []))))))⟩,
  ⟨(131,1434101958379707151243141815689840621667225104162),913193,a330 (a632 (a97 (a569 (a530 (a439 [])))))⟩,
  ⟨(135,1397421554762178027257296274807525809966120808917),912000,a266 (a632 (a263 (a569 (a530 (a439 [])))))⟩,
  ⟨(139,1362632831215827074811751834348297060121295263096),910843,a53 (a632 (a263 (a569 (a530 (a439 [])))))⟩,
  ⟨(142,1337935322277927320507412790297650974697519586585),909997,a53 (a632 (a263 (a569 (a530 (a258 (a483 []))))))⟩,
  ⟨(146,1306131227817844581522144675556539714808923506421),908899,a632 (a326 (a569 (a530 (a258 (a483 [])))))⟩,
  ⟨(150,1275725034903823962786557421322463350736169153898),907831,a327 (a469 (a595 (a229 (a436 (a475 (a530 (a258 (a483 []))))))))⟩,
  ⟨(154,1246933899306246844713466930064781859161870797529),906793,a327 (a469 (a595 (a229 (a436 (a475 (a530 (a258 (a483 []))))))))⟩,
  ⟨(158,1219471738994430449080406969061446433832011008268),905783,a56 (a124 (a469 (a595 (a229 (a589 (a577 (a258 (a483 []))))))))⟩,
  ⟨(163,1186540581469299780523554851171598095049173583303),904557,a469 (a595 (a229 (a589 (a606 []))))⟩,
  ⟨(167,1161660073831479021564240189374964610011872669764),903604,a469 (a595 (a229 (a589 (a606 []))))⟩,
  ⟨(172,1131951891024928249415263834201202900965610210166),902445,a58 (a248 (a317 (a624 (a333 (a589 (a606 []))))))⟩,
  ⟨(176,1109221123107969078133793429633027105347458960218),901544,a248 (a317 (a624 (a333 (a589 (a606 [])))))⟩,
  ⟨(181,1082137611454599070313797904471901047939050851974),900446,a60 (a317 (a624 (a333 (a589 (a178 (a606 []))))))⟩,
  ⟨(186,1056380734734447849271517664148349146884936973112),899380,a317 (a624 (a407 (a234 (a537 (a178 (a606 []))))))⟩,
  ⟨(191,1031741538337229418895913935372470957483999300784),898344,a244 (a624 (a407 (a234 (a537 (a178 (a606 []))))))⟩,
  ⟨(196,1008385038379105249437058160420855289930322935351),897335,a62 (a624 (a407 (a234 (a537 (a178 (a332 (a613 [])))))))⟩,
  ⟨(201,986014886210130371549426688629369759571061166063),896353,a624 (a407 (a234 (a537 (a556 (a613 [])))))⟩,
  ⟨(207,960348159064511474605366136388292250452820322813),895207,a453 (a320 (a595 (a407 (a234 (a537 (a556 (a613 [])))))))⟩,
  ⟨(212,940096175160268253406969276749647323455615089834),894279,a239 (a320 (a634 (a537 (a556 (a613 [])))))⟩,
  ⟨(218,916868474856004782959688273457563528814061380337),893194,a65 (a320 (a634 (a278 (a558 (a556 (a613 []))))))⟩,
  ⟨(224,894673249791779488197581212797573498797768024445),892140,a320 (a634 (a278 (a558 (a556 (a613 [])))))⟩,
  ⟨(230,873628873014358337674173013811833176950626466781),891115,a235 (a634 (a278 (a558 (a556 (a607 [])))))⟩,
  ⟨(236,853561413315686793955811781106811303574213618083),890118,a67 (a634 (a278 (a558 (a627 []))))⟩,
  ⟨(243,831219937564400458757789857495947033930606882353),888988,a634 (a278 (a558 (a627 [])))⟩,
  ⟨(249,813029770501974837339022616637083236631874959418),888046,a231 (a238 (a638 (a558 (a627 []))))⟩,
  ⟨(256,792800086240742307976432282952436279238665019467),886976,a69 (a238 (a638 (a350 (a104 (a508 (a627 []))))))⟩,
  ⟨(263,773550938703696841211790849962115740912281675379),885936,a69 (a238 (a638 (a350 (a104 (a508 (a627 []))))))⟩,
  ⟨(270,755189159759668909969440365602770620043026212590),884924,a238 (a638 (a413 (a508 (a627 []))))⟩,
  ⟨(277,737766998057349123570558987695314814154243736297),883940,a70 (a638 (a413 (a508 (a538 (a423 (a567 []))))))⟩,
  ⟨(285,718725442682744397405214775802281992919088239283),882847,a638 (a413 (a356 (a105 (a608 (a567 [])))))⟩,
  ⟨(293,700620079363686256040076278124074171240750407474),881785,a71 (a236 (a310 (a466 (a633 (a413 (a356 (a105 (a608 (a567 [])))))))))⟩,
  ⟨(300,685572493286437345896753020860009855016416297087),880880,a236 (a310 (a635 (a608 (a567 []))))⟩,
  ⟨(309,667121871545075475617316045131607362638442888718),879749,a72 (a310 (a635 (a608 (a534 (a431 (a240 []))))))⟩,
  ⟨(317,651458243883179076705433673350166722052648854756),878771,a310 (a635 (a608 (a534 (a431 (a240 [])))))⟩,
  ⟨(325,636593225091859832732577352245072122560015523619),877820,a228 (a635 (a608 (a534 (a486 []))))⟩,
  ⟨(334,620669007956812570297042394541159497248931514304),876778,a74 (a635 (a608 (a609 [])))⟩,
  ⟨(343,605488199675525255733845713938131613131262070340),875765,a635 (a573 (a364 (a111 (a503 (a609 [])))))⟩,
  ⟨(353,589414703931158886622226123191007915966953867828),874671,a227 (a314 (a397 (a619 (a573 (a364 (a111 (a503 (a609 []))))))))⟩,
  ⟨(362,575713340356841453458204233128129982671425432306),873714,a76 (a314 (a397 (a619 (a366 (a106 (a376 (a538 (a364 (a111 (a503 (a609 [])))))))))))⟩,
  ⟨(372,561215632890245117150259911481627879569310053741),872680,a314 (a397 (a619 (a366 (a106 (a376 (a578 (a609 [])))))))⟩,
  ⟨(382,547354677535018181952715477352832872583862978047),871674,a225 (a397 (a619 (a366 (a106 (a376 (a578 (a609 [])))))))⟩,
  ⟨(392,534222359329509735677982545908906443435846691708),870695,a78 (a397 (a639 (a233 (a578 (a609 [])))))⟩,
  ⟨(403,520469849533104836558809396145861683251879286755),869648,a397 (a639 (a233 (a578 (a490 (a527 [])))))⟩,
  ⟨(414,507344465585710947456000695564554351966022975955),868630,a224 (a316 (a639 (a233 (a578 (a490 (a527 []))))))⟩,
  ⟨(425,494918818128759330732716844611932340579909414628),867641,a80 (a316 (a639 (a233 (a578 (a568 [])))))⟩,
  ⟨(436,483007951783480938172732670581784217018549272290),866677,a316 (a639 (a233 (a578 (a568 []))))⟩,
  ⟨(448,470716071970783038481538766146777476608522646064),865655,a223 (a639 (a378 (a140 (a578 (a568 [])))))⟩,
  ⟨(460,459009397315294591593333933303876526024378073350),864660,a82 (a619 (a593 (a440 (a539 (a568 [])))))⟩,
  ⟨(473,446970383093703654598463086010191515911350224561),863613,a619 (a593 (a509 (a539 (a568 []))))⟩,
  ⟨(485,436398161146273834924673249029372036907652806829),862673,a619 (a593 (a509 (a539 (a568 []))))⟩,
  ⟨(499,424611775531349326104888333701802984650559150107),861606,a84 (a398 (a629 (a593 (a579 (a438 (a348 (a568 [])))))))⟩,
  ⟨(512,414276586720062249939697861883948265231592752696),860643,a84 (a398 (a629 (a593 (a579 (a438 (a348 (a568 [])))))))⟩,
  ⟨(526,403666232171940843710673672493654924198287574277),859634,a398 (a629 (a593 (a615 (a568 []))))⟩,
  ⟨(540,393579108243205058861608496548860559110772459936),858653,a313 (a629 (a481 (a442 (a615 (a568 [])))))⟩,
  ⟨(555,383272359642354208920370530151854418566732041478),857631,a151 (a221 (a629 (a481 (a442 (a615 (a568 []))))))⟩,
  ⟨(570,373518143019176491616652007067845484763572650909),856637,a221 (a629 (a481 (a442 (a615 (a529 (a443 (a531 (a486 []))))))))⟩,
  ⟨(585,364206067025736984729823756987571721471648128185),855670,a123 (a629 (a481 (a442 (a615 (a529 (a443 (a531 (a486 []))))))))⟩,
  ⟨(601,354790099362015790963771649517175493396365252363),854667,a629 (a481 (a442 (a615 (a529 (a570 (a486 []))))))⟩,
  ⟨(617,345844837796145564883015642085773868893820806025),853691,a87 (a322 (a636 (a580 (a529 (a570 (a486 []))))))⟩,
  ⟨(634,336766003329237400964082745416523849805794229856),852683,a322 (a636 (a580 (a529 (a570 (a486 [])))))⟩,
  ⟨(651,328173914495718819652035955072115279224581622342),851702,a88 (a247 (a636 (a625 (a486 []))))⟩,
  ⟨(668,319965476150382560219822678550435504068308217975),850748,a247 (a636 (a625 (a486 [])))⟩,
  ⟨(686,311736711471074951740147854599031792627844896624),849765,a89 (a636 (a625 (a532 [])))⟩,
  ⟨(705,303450802337702016447726228639713686748367723686),848757,a636 (a625 (a532 []))⟩,
  ⟨(724,295610548293102976556566471019998752169966557538),847776,a321 (a324 (a600 (a381 (a387 (a487 (a625 (a532 [])))))))⟩,
  ⟨(744,287736066615304101185562461211315704500749709958),846772,a162 (a220 (a324 (a600 (a381 (a387 (a487 (a625 (a532 []))))))))⟩,
  ⟨(764,280291737862979352597758276495468549033689831683),845796,a220 (a324 (a600 (a505 (a110 (a189 (a425 (a625 (a532 []))))))))⟩,
  ⟨(784,273209965852014391328607159324427216809161329096),844846,a133 (a324 (a600 (a505 (a110 (a189 (a425 (a574 (a531 (a532 [])))))))))⟩,
  ⟨(806,265778282447375188932909962812725036004923510001),843830,a324 (a600 (a505 (a110 (a189 (a425 (a574 (a531 (a532 []))))))))⟩,
  ⟨(827,259069288524677104253682326320268214754472740160),842887,a92 (a255 (a600 (a548 (a425 (a574 (a531 (a532 [])))))))⟩,
  ⟨(850,252087164576299181838026964396851531352926367056),841882,a255 (a600 (a548 (a425 (a617 []))))⟩,
  ⟨(873,245424855404416977265268690897275201035281304856),840905,a93 (a600 (a548 (a425 (a617 []))))⟩,
  ⟨(896,239124571604294181252676586334401161572866147854),839955,a600 (a548 (a364 (a217 (a368 (a617 [])))))⟩,
  ⟨(920,232865930850262678876051999392632928847822611631),838989,a600 (a548 (a364 (a217 (a368 (a617 [])))))⟩,
  ⟨(945,226693748153919683770872846975779874912226078355),838012,a94 (a323 (a404 (a561 (a548 (a364 (a217 (a368 (a218 (a617 [])))))))))⟩,
  ⟨(971,220559579544528075682711502661292195890037591996),837023,a323 (a404 (a561 (a548 (a364 (a217 (a368 (a218 (a617 []))))))))⟩,
  ⟨(997,214761263292544217387444338545153900342112314278),836061,a95 (a257 (a404 (a561 (a548 (a364 (a217 (a368 (a218 (a541 (a374 (a219 (a494 (a585 [])))))))))))))⟩]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step22 : link row22 state22 state23 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 750000000 in
theorem step23 : link row23 state23 state24 := by decide +kernel


end Bands
end
end A393032.Grid.Early.Meet.Radius.GroupsProof
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step22
#print axioms A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.step23
