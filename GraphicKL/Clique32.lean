import GraphicKL.SignedClique
import GraphicKL.Encoding

namespace GraphicKL.Clique32
open CompleteQuotients PartitionSums FlatSupport

/-- Forward Stirling recurrence with the previous weight carried one slot
    to the right. The final carry is the coefficient of the new block. -/
private def grow : List Nat → Nat → Nat → List Nat
  | [], _, c => [c]
  | w::ws, k, c => (k*w+c)::grow ws (k+1) w

private def dot : List Nat → (Nat → Nat) → Nat → Nat
  | [], _, _ => 0
  | w::ws, f, k => w*f k + dot ws f (k+1)

private theorem dot_grow (ws : List Nat) (f : Nat → Nat) (k c : Nat) :
    dot (grow ws k c) f k =
      c*f k + dot ws (fun i => i*f i + f (i+1)) k := by
  induction ws generalizing k c with
  | nil => simp [grow,dot]
  | cons w ws ih =>
    simp only [grow,dot,ih]
    simp [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem shift_collect (f : Nat → Nat) (r k : Nat) :
    collect (fun j => j*f j + f (j+1)) r k = collect f (r+1) k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    change k*collect _ r k + collect _ r (k+1) =
      k*collect f (r+1) k + collect f (r+1) (k+1)
    rw [ih k,ih (k+1)]
private def weights : List (List Nat) := [
  [1],
  [0, 1],
  [0, 1, 1],
  [0, 1, 3, 1],
  [0, 1, 7, 6, 1],
  [0, 1, 15, 25, 10, 1],
  [0, 1, 31, 90, 65, 15, 1],
  [0, 1, 63, 301, 350, 140, 21, 1],
  [0, 1, 127, 966, 1701, 1050, 266, 28, 1],
  [0, 1, 255, 3025, 7770, 6951, 2646, 462, 36, 1],
  [0, 1, 511, 9330, 34105, 42525, 22827, 5880, 750, 45, 1],
  [0, 1, 1023, 28501, 145750, 246730, 179487, 63987, 11880, 1155, 55, 1],
  [0, 1, 2047, 86526, 611501, 1379400, 1323652, 627396, 159027, 22275, 1705, 66, 1],
  [0, 1, 4095, 261625, 2532530, 7508501, 9321312, 5715424, 1899612, 359502, 39325, 2431, 78, 1],
  [0, 1, 8191, 788970, 10391745, 40075035, 63436373, 49329280, 20912320, 5135130, 752752, 66066, 3367, 91, 1],
  [0, 1, 16383, 2375101, 42355950, 210766920, 420693273, 408741333, 216627840, 67128490, 12662650, 1479478, 106470, 4550, 105, 1],
  [0, 1, 32767, 7141686, 171798901, 1096190550, 2734926558, 3281882604, 2141764053, 820784250, 193754990, 28936908, 2757118, 165620, 6020, 120, 1],
  [0, 1, 65535, 21457825, 694337290, 5652751651, 17505749898, 25708104786, 20415995028, 9528822303, 2758334150, 512060978, 62022324, 4910178, 249900, 7820, 136, 1],
  [0, 1, 131071, 64439010, 2798806985, 28958095545, 110687251039, 197462483400, 189036065010, 106175395755, 37112163803, 8391004908, 1256328866, 125854638, 8408778, 367200, 9996, 153, 1],
  [0, 1, 262143, 193448101, 11259666950, 147589284710, 693081601779, 1492924634839, 1709751003480, 1144614626805, 477297033785, 129413217791, 23466951300, 2892439160, 243577530, 13916778, 527136, 12597, 171, 1],
  [0, 1, 524287, 580606446, 45232115901, 749206090500, 4306078895384, 11143554045652, 15170932662679, 12011282644725, 5917584964655, 1900842429486, 411016633391, 61068660380, 6302524580, 452329200, 22350954, 741285, 15675, 190, 1],
  [0, 1, 1048575, 1742343625, 181509070050, 3791262568401, 26585679462804, 82310957214948, 132511015347084, 123272476465204, 71187132291275, 26826851689001, 6833042030178, 1204909218331, 149304004500, 13087462580, 809944464, 34952799, 1023435, 19285, 210, 1],
  [0, 1, 2097151, 5228079450, 727778623825, 19137821912055, 163305339345225, 602762379967440, 1142399079991620, 1241963303533920, 835143799377954, 366282500870286, 108823356051137, 22496861868481, 3295165281331, 345615943200, 26046574004, 1404142047, 53374629, 1389850, 23485, 231, 1],
  [0, 1, 4194303, 15686335501, 2916342574750, 96416888184100, 998969857983405, 4382641999117305, 9741955019900400, 12320068811796900, 9593401297313460, 4864251308951100, 1672162773483930, 401282560341390, 68629175807115, 8479404429331, 762361127264, 49916988803, 2364885369, 79781779, 1859550, 28336, 253, 1],
  [0, 1, 8388607, 47063200806, 11681056634501, 485000783495250, 6090236036084530, 31677463851804540, 82318282158320505, 120622574326072500, 108254081784931500, 63100165695775560, 24930204590758260, 6888836057922000, 1362091021641000, 195820242247080, 20677182465555, 1610949936915, 92484925445, 3880739170, 116972779, 2454606, 33902, 276, 1],
  [0, 1, 16777215, 141197991025, 46771289738810, 2436684974110751, 37026417000002430, 227832482998716310, 690223721118368580, 1167921451092973005, 1203163392175387500, 802355904438462660, 362262620784874680, 114485073343744260, 25958110360896000, 4299394655347200, 526655161695960, 48063331393110, 3275678594925, 166218969675, 6220194750, 168519505, 3200450, 40250, 300, 1],
  [0, 1, 33554431, 423610750290, 187226356946265, 12230196160292565, 224595186974125331, 1631853797991016600, 5749622251945664950, 11201516780955125625, 13199555372846848005, 10029078340998476760, 5149507353856958820, 1850568574253550060, 477898618396288260, 90449030191104000, 12725877242482560, 1343731795378830, 107025546101760, 6433839018750, 290622864675, 9759104355, 238929405, 4126200, 47450, 325, 1],
  [0, 1, 67108863, 1270865805301, 749329038535350, 61338207158409090, 1359801318005044551, 11647571772911241531, 47628831813556336200, 106563273280541795575, 143197070509423605675, 123519417123830092365, 71823166587281982600, 29206898819153109600, 8541149231801585700, 1834634071262848260, 294063066070824960, 35569317763922670, 3270191625210510, 229268487458010, 12246296312250, 495564056130, 15015551265, 333832005, 5265000, 55575, 351, 1],
  [0, 1, 134217727, 3812664524766, 2998587019946701, 307440364830580800, 8220146115188676396, 82892803728383735268, 392678226281361931131, 1006698291338432496375, 1538533978374777852325, 1501910658871554621690, 985397416171213883565, 451512851236272407400, 148782988064375309400, 36060660300744309600, 6539643128396047620, 898741468057510350, 94432767017711850, 7626292886912700, 474194413703010, 22653141490980, 825906183960, 22693687380, 460192005, 6654375, 64701, 378, 1],
  [0, 1, 268435455, 11438127792025, 11998160744311570, 1540200411172850701, 49628317055962639176, 588469772213874823272, 3224318613979279184316, 9452962848327254398506, 16392038075086211019625, 18059551225961878690915, 13326679652926121224470, 6855064482242755179765, 2534474684137526739000, 689692892575539953400, 140694950355081071520, 21818248085373723570, 2598531274376323650, 239332331869053150, 17110181160972900, 949910385013590, 40823077538100, 1347860993700, 33738295500, 626551380, 8336601, 74907, 406, 1],
  [0, 1, 536870911, 34314651811530, 48004081105038305, 7713000216608565075, 299310102746948685757, 4168916722553086402080, 26383018684048108297800, 88300984248924568770870, 173373343599189364594756, 215047101560666876619690, 177979707061075333384555, 102442517922081938561415, 42337710060168129525765, 12879868072770626040000, 2940812098256837097720, 511605167806434372210, 68591811024147549270, 7145845579888333500, 581535955088511150, 37058299246258290, 1848018090851790, 71823880393200, 2157580085700, 49402080000, 843303006, 10359090, 86275, 435, 1],
  [0, 1, 1073741823, 102944492305501, 192050639071964750, 38613005164147863680, 1803573616698300679617, 29481727160618553500317, 215233066194937952784480, 821091876924369227235630, 1822034420240818214718430, 2538891460766525007411346, 2350803586293570877234350, 1509732440048140534682950, 695170458764435751922125, 235535731151727520125765, 59932861644880019603520, 11638099950966221425290, 1746257766241090259070, 204362877042025885770, 18776564681658556500, 1359760239259935240, 77714697244997670, 3499967339895390, 123605802450000, 3392632085700, 71327958156, 1122998436, 12774790, 98890, 465, 1],
  [0, 1, 2147483647, 308834550658326, 768305500780164501, 193257076459811283150, 10860054705353951941382, 208175663741028175181836, 1751346256720122175776157, 7605059958514260997905150, 19041436079332551374419930, 29749840488672593296243236, 30748534496289375534223546, 21977325306919397828112700, 11242118862750241061592700, 4228206426040348553808600, 1194461517469807833782085, 257780560811305783833450, 43070739743305846088550, 5629152430039582088700, 579894170675197015770, 47331529706117196540, 3069483578649883980, 158213946062591640, 6466506598695390, 208421604592500, 5247158997756, 101648915928, 1480692556, 15642600, 112840, 496, 1]
]

private def values : List (List Nat) := [
  [1],
  [1],
  [1],
  [1],
  [1, 1],
  [1, 5],
  [1, 16, 15],
  [1, 42, 175],
  [1, 99, 1225, 735],
  [1, 219, 6769, 16065],
  [1, 466, 32830, 204400, 76545],
  [1, 968, 147466, 2001230, 2747745],
  [1, 1981, 632434, 16813720, 56143395, 13835745],
  [1, 4017, 2637206, 128172330, 864418555, 746080335],
  [1, 8100, 10811801, 915590676, 11200444255, 22495833360, 3859590735],
  [1, 16278, 43876001, 6252966720, 129344350135, 502627875750, 293349030975],
  [1, 32647, 176981207, 41362602281, 1377269949055, 9305666915545, 12290930276625, 1539272109375],
  [1, 65399, 711347303, 267347356003, 13819966094935, 151395489770525, 376566883537845, 157277996100225],
  [1, 130918, 2853229952, 1698735206324, 132618161185510, 2242336712846230, 9443716601138820, 8758018896026400, 831766748637825],
  [1, 261972, 11430715476, 10656703437054, 1229703907984734, 30941776173508200, 205809448675350520, 352844128436870070, 110176255068905025],
  [1, 524097, 45762931992, 66208557177786, 11100857399288280, 404180066561961690, 4042252614171772000, 11522756204094885750, 7879824460254822075, 585243816844111425],
  [1, 1048365, 183141334020, 408307744982340, 98104803550390056, 5055584053613719080, 73295767888998234580, 324093139809041502900, 404238242200305588075, 97659419324935042575],
  [1, 2096920, 732764507475, 2503679020395960, 852384567835666866, 61070129238477078720, 1247819903562620678290, 8148610459089319098880, 16676491146120833452425, 8731834328020356352800, 520038240188935042575],
  [1, 4194050, 2931498361155, 15284129524524960, 7304757964422914226, 717059549310188773920, 20191923746766747705730, 187749571782697920555560, 588228777305215582761225, 556039058200763906919150, 106822639345035981542175],
  [1, 8388331, 11726962243605, 92981060875463475, 61902157833250915026, 8224844260681205920686, 313449362112025386637390, 4034295664103395087407010, 18424166962584666320622585, 28288148947098221027922075, 11682416008412478951046425, 569585968715180280038175],
  [1, 16776915, 46909971190285, 564108193673534565, 519767661120818745426, 92525751098765071545150, 4701229934556144726710050, 81893290357666660637514750, 525599239957947947393226625, 1223078252319524095152532875, 904560228911820552839893125, 141312471942452073769130625],
  [1, 33554106, 187644515151730, 3415019873103014280, 4331260898408152110831, 1024075845161571871144476, 68507636558683760583445300, 1585873548607978271881839600, 13905303778443407307818215375, 46696765398495166032464636250, 55649160040992027041330048250, 18565478664496876363461210000, 753960950911045074462890625],
  [1, 67108512, 750588126793870, 20638595977705675710, 35866055561245658848671, 11180109992122116840541032, 974295180346482751241184700, 29521017771030067234179126900, 345751833367343656077993142975, 1615536785615103633512185956000, 2894837819200717707808176435750, 1718278964681284210840185300750, 222362130112433222797731470625],
  [1, 134217349, 3002374317389230, 124558667656084047100, 295443036568488101010081, 120645575606786362352018799, 13571826848495102441874720100, 531442363504278511574894004400, 8162741124038016804953429039275, 51588219333148688023101723329875, 132351865734318538796258866845750, 125770060125792703435021816108500, 34568969429102739651966312241875, 1186626209895384011075327630625],
  [1, 268435049, 12009544379784994, 750918787056282480350, 2423024941032593177894601, 1289067545793053560643538429, 185725201071874627828924983724, 9297258361846920015138701012900, 184442819189661193125428462273275, 1541501415852235962006695943405275, 5459343178167071935575368519234250, 7750458003452130276927846519039750, 3769789564586673874355627625982875, 410455744623297767946636468759375],
  [1, 536870476, 48038278987517245, 4523040382983559533580, 19798967130957417913136601, 13657142565619870618937997816, 2502966591316230260837253002365, 158691455083393340977092167343400, 4014293464507806332656202113589875, 43558052252497802609758896114887500, 207013153788190336437966425655720375, 418090804593026771200842848147647500, 323826199866911561365883354284141875, 74545197886099134491290106062950000, 2190213762744801162239116550679375],
  [1, 1073741358, 192153333919400021, 27224523500659571188080, 161280100293614307425884321, 143642549812802619580673213178, 33287572142709036749154459842941, 2651425376209488692776966215051840, 84590906482670552974280480346812675, 1173599164665324398016401622279293250, 7317845969173851270093946388557555375, 20271755342066266077192961582686912000, 23332270380133394819758880924294506875, 9461848071594951725602753732912773750, 878336526976038025386330600415029375],
  [1, 2147483151, 768613802754996419, 163772566153904613136125, 1310335409676404730561248521, 1501350668845309514792000942631, 437625008718814891984076370176419, 43483523551393923554899249089667485, 1733215727022523086912965197391264675, 30351668807441023286474720339879954925, 243770546191365122144564825076957981625, 900413847349301334738846943612866414375, 1466510316068341920553270993665804913875, 942751050480206905521181582856895148125, 184310328654733169240920033184043950625, 4685697441828007430316330600415029375]
]

private def row (n : Nat) := weights[n]?.getD []

/-- Extend a bounded family by one entry. -/
private theorem prefix_succ (P : Nat → Prop) (n : Nat)
    (earlier : ∀ m < n, P m) (last : P n) :
    ∀ m < n + 1, P m := by
  intro m hm
  have mle : m ≤ n := Nat.le_of_lt_succ hm
  by_cases e : m = n
  · rw [e]
    exact last
  · exact earlier m (Nat.lt_of_le_of_ne mle e)

private theorem prefix_zero (P : Nat → Prop) :
    ∀ m < 0, P m := by
  intro m hm
  exact False.elim (Nat.not_lt_zero m hm)

section WeightCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem weight_row_0 : grow (row 0) 0 0 = row 1 := by rfl
private theorem weight_row_1 : grow (row 1) 0 0 = row 2 := by rfl
private theorem weight_row_2 : grow (row 2) 0 0 = row 3 := by rfl
private theorem weight_row_3 : grow (row 3) 0 0 = row 4 := by rfl
private theorem weight_row_4 : grow (row 4) 0 0 = row 5 := by rfl
private theorem weight_row_5 : grow (row 5) 0 0 = row 6 := by rfl
private theorem weight_row_6 : grow (row 6) 0 0 = row 7 := by rfl
private theorem weight_row_7 : grow (row 7) 0 0 = row 8 := by rfl
private theorem weight_row_8 : grow (row 8) 0 0 = row 9 := by rfl
private theorem weight_row_9 : grow (row 9) 0 0 = row 10 := by rfl
private theorem weight_row_10 : grow (row 10) 0 0 = row 11 := by rfl
private theorem weight_row_11 : grow (row 11) 0 0 = row 12 := by rfl
private theorem weight_row_12 : grow (row 12) 0 0 = row 13 := by rfl
private theorem weight_row_13 : grow (row 13) 0 0 = row 14 := by rfl
private theorem weight_row_14 : grow (row 14) 0 0 = row 15 := by rfl
private theorem weight_row_15 : grow (row 15) 0 0 = row 16 := by rfl
private theorem weight_row_16 : grow (row 16) 0 0 = row 17 := by rfl
private theorem weight_row_17 : grow (row 17) 0 0 = row 18 := by rfl
private theorem weight_row_18 : grow (row 18) 0 0 = row 19 := by rfl
private theorem weight_row_19 : grow (row 19) 0 0 = row 20 := by rfl
private theorem weight_row_20 : grow (row 20) 0 0 = row 21 := by rfl
private theorem weight_row_21 : grow (row 21) 0 0 = row 22 := by rfl
private theorem weight_row_22 : grow (row 22) 0 0 = row 23 := by rfl
private theorem weight_row_23 : grow (row 23) 0 0 = row 24 := by rfl
private theorem weight_row_24 : grow (row 24) 0 0 = row 25 := by rfl
private theorem weight_row_25 : grow (row 25) 0 0 = row 26 := by rfl
private theorem weight_row_26 : grow (row 26) 0 0 = row 27 := by rfl
private theorem weight_row_27 : grow (row 27) 0 0 = row 28 := by rfl
private theorem weight_row_28 : grow (row 28) 0 0 = row 29 := by rfl
private theorem weight_row_29 : grow (row 29) 0 0 = row 30 := by rfl
private theorem weight_row_30 : grow (row 30) 0 0 = row 31 := by rfl
private theorem weight_row_31 : grow (row 31) 0 0 = row 32 := by rfl

private theorem weight_step : ∀ n < 32, grow (row n) 0 0 = row (n+1) := by
  refine prefix_succ _ 31 ?_ weight_row_31
  refine prefix_succ _ 30 ?_ weight_row_30
  refine prefix_succ _ 29 ?_ weight_row_29
  refine prefix_succ _ 28 ?_ weight_row_28
  refine prefix_succ _ 27 ?_ weight_row_27
  refine prefix_succ _ 26 ?_ weight_row_26
  refine prefix_succ _ 25 ?_ weight_row_25
  refine prefix_succ _ 24 ?_ weight_row_24
  refine prefix_succ _ 23 ?_ weight_row_23
  refine prefix_succ _ 22 ?_ weight_row_22
  refine prefix_succ _ 21 ?_ weight_row_21
  refine prefix_succ _ 20 ?_ weight_row_20
  refine prefix_succ _ 19 ?_ weight_row_19
  refine prefix_succ _ 18 ?_ weight_row_18
  refine prefix_succ _ 17 ?_ weight_row_17
  refine prefix_succ _ 16 ?_ weight_row_16
  refine prefix_succ _ 15 ?_ weight_row_15
  refine prefix_succ _ 14 ?_ weight_row_14
  refine prefix_succ _ 13 ?_ weight_row_13
  refine prefix_succ _ 12 ?_ weight_row_12
  refine prefix_succ _ 11 ?_ weight_row_11
  refine prefix_succ _ 10 ?_ weight_row_10
  refine prefix_succ _ 9 ?_ weight_row_9
  refine prefix_succ _ 8 ?_ weight_row_8
  refine prefix_succ _ 7 ?_ weight_row_7
  refine prefix_succ _ 6 ?_ weight_row_6
  refine prefix_succ _ 5 ?_ weight_row_5
  refine prefix_succ _ 4 ?_ weight_row_4
  refine prefix_succ _ 3 ?_ weight_row_3
  refine prefix_succ _ 2 ?_ weight_row_2
  refine prefix_succ _ 1 ?_ weight_row_1
  refine prefix_succ _ 0 ?_ weight_row_0
  exact prefix_zero _

end WeightCertificate

private theorem grouped (n : Nat) (hn : n≤32) (f : Nat → Nat) :
    collect f n 0 = dot (row n) f 0 := by
  induction n generalizing f with
  | zero => simp [row,weights,collect,dot]
  | succ n ih =>
    have prev : collect (fun j => j*f j + f (j+1)) n 0 =
        dot (row n) (fun j => j*f j + f (j+1)) 0 := by
      apply ih
      exact Nat.le_trans (Nat.le_succ n) hn
    have next : grow (row n) 0 0 = row (n+1) := weight_step n (Nat.lt_of_succ_le hn)
    rw [← shift_collect f n 0,prev,← next]
    simp only [dot_grow,Nat.zero_mul,Nat.zero_add]

/-- Coefficients outside the admissible range vanish by definition. Every
    admissible table lookup is checked below against integral subtraction. -/
def value (n i : Nat) : Nat :=
  if n≤1 then (if i=0 then 1 else 0) else
  if n-1 ≤ 2*i then 0 else ((values[n]?).getD [])[i]?.getD 0

private def summand (n d k : Nat) :=
  if k<n ∧ n-k ≤ d then value k (d-(n-k)) else 0

private def atDegree (n d : Nat) := dot (row n) (summand n d) 0

/-- Check one admissible entry using only Boolean comparisons.
    The large table is verified one order at a time. -/
private def valueCheck (n i : Nat) : Bool :=
  if 1 < n ∧ 2*i < n-1 then
    (value n i + atDegree n i == atDegree n (n-1-i)) &&
      !(value n i == 0)
  else true

section ValueCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem value_row_0 : (List.range 16).all (valueCheck 0) = true := by rfl
private theorem value_row_1 : (List.range 16).all (valueCheck 1) = true := by rfl
private theorem value_row_2 : (List.range 16).all (valueCheck 2) = true := by rfl
private theorem value_row_3 : (List.range 16).all (valueCheck 3) = true := by rfl
private theorem value_row_4 : (List.range 16).all (valueCheck 4) = true := by rfl
private theorem value_row_5 : (List.range 16).all (valueCheck 5) = true := by rfl
private theorem value_row_6 : (List.range 16).all (valueCheck 6) = true := by rfl
private theorem value_row_7 : (List.range 16).all (valueCheck 7) = true := by rfl
private theorem value_row_8 : (List.range 16).all (valueCheck 8) = true := by rfl
private theorem value_row_9 : (List.range 16).all (valueCheck 9) = true := by rfl
private theorem value_row_10 : (List.range 16).all (valueCheck 10) = true := by rfl
private theorem value_row_11 : (List.range 16).all (valueCheck 11) = true := by rfl
private theorem value_row_12 : (List.range 16).all (valueCheck 12) = true := by rfl
private theorem value_row_13 : (List.range 16).all (valueCheck 13) = true := by rfl
private theorem value_row_14 : (List.range 16).all (valueCheck 14) = true := by rfl
private theorem value_row_15 : (List.range 16).all (valueCheck 15) = true := by rfl
private theorem value_row_16 : (List.range 16).all (valueCheck 16) = true := by rfl
private theorem value_row_17 : (List.range 16).all (valueCheck 17) = true := by rfl
private theorem value_row_18 : (List.range 16).all (valueCheck 18) = true := by rfl
private theorem value_row_19 : (List.range 16).all (valueCheck 19) = true := by rfl
private theorem value_row_20 : (List.range 16).all (valueCheck 20) = true := by rfl
private theorem value_row_21 : (List.range 16).all (valueCheck 21) = true := by rfl
private theorem value_row_22 : (List.range 16).all (valueCheck 22) = true := by rfl
private theorem value_row_23 : (List.range 16).all (valueCheck 23) = true := by rfl
private theorem value_row_24 : (List.range 16).all (valueCheck 24) = true := by rfl
private theorem value_row_25 : (List.range 16).all (valueCheck 25) = true := by rfl
private theorem value_row_26 : (List.range 16).all (valueCheck 26) = true := by rfl
private theorem value_row_27 : (List.range 16).all (valueCheck 27) = true := by rfl
private theorem value_row_28 : (List.range 16).all (valueCheck 28) = true := by rfl
private theorem value_row_29 : (List.range 16).all (valueCheck 29) = true := by rfl
private theorem value_row_30 : (List.range 16).all (valueCheck 30) = true := by rfl
private theorem value_row_31 : (List.range 16).all (valueCheck 31) = true := by rfl
private theorem value_row_32 : (List.range 16).all (valueCheck 32) = true := by rfl

private theorem value_rows : ∀ n < 33, (List.range 16).all (valueCheck n) = true := by
  refine prefix_succ _ 32 ?_ value_row_32
  refine prefix_succ _ 31 ?_ value_row_31
  refine prefix_succ _ 30 ?_ value_row_30
  refine prefix_succ _ 29 ?_ value_row_29
  refine prefix_succ _ 28 ?_ value_row_28
  refine prefix_succ _ 27 ?_ value_row_27
  refine prefix_succ _ 26 ?_ value_row_26
  refine prefix_succ _ 25 ?_ value_row_25
  refine prefix_succ _ 24 ?_ value_row_24
  refine prefix_succ _ 23 ?_ value_row_23
  refine prefix_succ _ 22 ?_ value_row_22
  refine prefix_succ _ 21 ?_ value_row_21
  refine prefix_succ _ 20 ?_ value_row_20
  refine prefix_succ _ 19 ?_ value_row_19
  refine prefix_succ _ 18 ?_ value_row_18
  refine prefix_succ _ 17 ?_ value_row_17
  refine prefix_succ _ 16 ?_ value_row_16
  refine prefix_succ _ 15 ?_ value_row_15
  refine prefix_succ _ 14 ?_ value_row_14
  refine prefix_succ _ 13 ?_ value_row_13
  refine prefix_succ _ 12 ?_ value_row_12
  refine prefix_succ _ 11 ?_ value_row_11
  refine prefix_succ _ 10 ?_ value_row_10
  refine prefix_succ _ 9 ?_ value_row_9
  refine prefix_succ _ 8 ?_ value_row_8
  refine prefix_succ _ 7 ?_ value_row_7
  refine prefix_succ _ 6 ?_ value_row_6
  refine prefix_succ _ 5 ?_ value_row_5
  refine prefix_succ _ 4 ?_ value_row_4
  refine prefix_succ _ 3 ?_ value_row_3
  refine prefix_succ _ 2 ?_ value_row_2
  refine prefix_succ _ 1 ?_ value_row_1
  refine prefix_succ _ 0 ?_ value_row_0
  exact prefix_zero _

end ValueCertificate

private theorem value_step (n i : Nat) (hn : n < 33) (hi : i < 16)
    (rank : 1 < n) (low : 2*i < n-1) :
    value n i + atDegree n i = atDegree n (n-1-i) ∧
      0 < value n i := by
  have checked := List.all_eq_true.mp (value_rows n hn) i
    (List.mem_range.mpr hi)
  have checks :
      ((value n i + atDegree n i == atDegree n (n-1-i)) &&
        !(value n i == 0)) = true := by
    simpa only [valueCheck, ite_eq_left (And.intro rank low)] using checked
  simp only [Bool.and_eq_true] at checks
  have eq : value n i + atDegree n i = atDegree n (n-1-i) := by
    simpa only [beq_iff_eq] using checks.1
  have nz : value n i ≠ 0 := by
    intro h
    have bad := checks.2
    rw [h] at bad
    cases bad
  exact ⟨eq, Nat.pos_of_ne_zero nz⟩

private theorem degree_index {n i : Nat}
    (hn : n ≤ 32) (low : 2*i < n-1) : i < 16 := by
  by_cases h : i < 16
  · exact h
  · have h' : 16 ≤ i := Nat.le_of_not_gt h
    have mulBound : 32 ≤ 2*i := Nat.mul_le_mul_left 2 h'
    have high : n-1 ≤ 2*i :=
      Nat.le_trans (Nat.le_trans (Nat.sub_le n 1) hn) mulBound
    exact False.elim (Nat.not_lt_of_ge high low)

theorem nat_value (fuel : Nat) (g : Graph) (i : Nat) (c : IsClique g)
    (hn : g.order ≤ 32) (hf : g.order < fuel) :
    coeffFuel fuel g i = value g.order i := by
  induction fuel generalizing g i with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ fuel ih =>
    rw [fuel_step]
    by_cases tiny : g.order ≤ 1
    · simp only [value, ite_eq_left tiny]
    rw [ite_eq_right tiny]
    by_cases hi : g.order-1 ≤ 2*i
    · simp only [value, ite_eq_right tiny, ite_eq_left hi]
    rw [ite_eq_right hi]

    have rank : 1 < g.order := Nat.lt_of_not_ge tiny
    have low : 2*i < g.order-1 := Nat.lt_of_not_ge hi
    have fuelBound : g.order ≤ fuel := Nat.le_of_lt_succ hf

    have z (d : Nat) : properZ fuel g d = atDegree g.order d := by
      rw [proper_eq]
      change mass (term fuel g d) (flats g) =
        dot (row g.order) (summand g.order d) 0
      rw [← grouped g.order hn, ← sum_by_blocks, flats]
      rw [CompleteQuotients.mass_filter]
      apply mass_congr
      intro p hp

      have ok : (List.range (blockCount p)).all
          (fun a => connectedBlock g (members p a)) = true := by
        apply List.all_eq_true.mpr
        intro a ha
        exact clique_block c hp a (List.mem_range.mp ha)

      by_cases lt : blockCount p < g.order
      · have qsize : (quotient g p).order ≤ 32 :=
          Nat.le_trans (Nat.le_of_lt lt) hn
        have qfuel : (quotient g p).order < fuel :=
          Nat.lt_of_lt_of_le lt fuelBound
        have same (j : Nat) :=
          ih (quotient g p) j (clique_quotient c hp) qsize qfuel

        by_cases shift : g.order-blockCount p ≤ d
        · have sameBlock :
              coeffFuel fuel (quotient g p) (d-(g.order-blockCount p)) =
                value (blockCount p) (d-(g.order-blockCount p)) :=
            same (d-(g.order-blockCount p))
          simpa [ok, lt, shift, summand, term] using sameBlock
        · simp [ok, lt, shift, summand, term]
      · simp [ok, lt, summand]

    rw [z (g.order-1-i), z i]
    -- Reuse the certificate at the natural-valued indices.
    have e := value_step g.order i
      (Nat.lt_succ_of_le hn) (degree_index hn low) rank low
    have eq := e.1
    -- Keep the lookup abstract when subtracting.
    change atDegree g.order (g.order-1-i) - atDegree g.order i =
      value g.order i
    rw [← eq, Nat.add_sub_cancel]

theorem signed_agree (g : Graph) (i : Nat) (hc : IsClique g)
    (small : g.order ≤ 32) :
    SignedKL.coeff g i = (klCoeff g i : Int) := by
  let P := fun n =>
    ∀ (k : Graph) (j : Nat), k.order = n → IsClique k → n ≤ 32 →
      SignedKL.coeff k j = (klCoeff k j : Int)
  have aux (n : Nat) : P n := by
    apply Nat.strongRecOn (motive := P) n
    intro n ih k j equal clique bound

    have ksize : k.order ≤ 32 := by
      rw [equal]
      exact bound

    by_cases tiny : k.order ≤ 1
    · exact SignedClique.small_cast k (k.order+1) j tiny
        (Nat.zero_lt_succ _)

    have rank : 1 < k.order := Nat.lt_of_not_ge tiny

    by_cases hi : k.order-1 ≤ 2*j
    · have sz := SignedKL.high_degree k rank j hi
      have nz := ConstantBound.high_eq_zero (k.order+1) k j rank hi
      change SignedKL.coeff k j = (coeffFuel (k.order+1) k j : Int)
      simp only [sz, nz, Int.natCast_zero]

    have low : 2*j < k.order-1 := Nat.lt_of_not_ge hi

    have calculate (d : Nat) : SignedKL.proper SignedKL.coeff k d =
        (properZ k.order k d : Int) := by
      apply SignedClique.cast_sum_at
      intro p hp _
      let q := quotient k p
      have lt : q.order < k.order := proper_order hp
      have qn : q.order < n := by
        rw [← equal]
        exact lt
      have qs : q.order ≤ 32 := Nat.le_trans (Nat.le_of_lt lt) ksize
      have ans := ih q.order qn q (d-(k.order-blockCount p)) rfl
        (clique_quotient clique (List.mem_filter.mp hp).1) qs
      have fuels := Palindromic.fuel_irrel
        (q.order+1) k.order q (d-(k.order-blockCount p))
        (Nat.lt_succ_self _) lt
      exact ans.trans (congrArg (fun a : Nat => (a : Int)) fuels)

    have natEq := nat_value (k.order+1) k j clique ksize
      (Nat.lt_succ_self _)
    have cert : 0 < value k.order j :=
      (value_step k.order j
        (Nat.lt_succ_of_le ksize) (degree_index ksize low) rank low).2
    have positive : 0 < klCoeff k j := by
      change 0 < coeffFuel (k.order+1) k j
      rw [natEq]
      exact cert

    have natRec := split_coefficient (g := k) (i := j) rank low
    have ordered :
        properZ k.order k j ≤ properZ k.order k (k.order-1-j) := by
      by_cases h : properZ k.order k j ≤ properZ k.order k (k.order-1-j)
      · exact h
      · have reverse := Nat.le_of_lt (Nat.lt_of_not_ge h)
        have zero := Nat.sub_eq_zero_of_le reverse
        rw [natRec, zero] at positive
        exact False.elim (Nat.lt_irrefl 0 positive)

    rw [SignedKL.low_degree k rank j low,
      calculate (k.order-1-j), calculate j, natRec]
    exact (Int.ofNat_sub ordered).symm

  exact aux g.order g i rfl hc small

theorem descendants {g : Graph} (clique : IsClique g) (size : g.order ≤ 32)
    {q : Graph} (h : Palindromic.Below g q) : IsClique q ∧ q.order ≤ 32 := by
  induction h with
  | top => exact ⟨clique, size⟩
  | contract _ hp ih =>
    have drop := proper_order hp
    exact ⟨clique_quotient ih.1 (List.mem_filter.mp hp).1,
      Nat.le_trans (Nat.le_of_lt drop) ih.2⟩

/-- Every block of a covered flat meets one of the 32 core vertices. -/
theorem covered_order {p : List Nat}
    (hq : FiveSums.covered p = true) :
    blockCount p ≤ 32 := by
  let r := (List.range 32).map (Encoding.read p)

  have sub : List.range (blockCount p) ⊆ r := by
    intro b hb
    have atCore := List.all_eq_true.mp hq b hb
    obtain ⟨v, hv, e⟩ := List.any_eq_true.mp atCore

    have hit : p[v]? = some b := by
      simpa using e

    exact List.mem_map.mpr ⟨v, hv, by
      change (p[v]?).getD 0 = b
      rw [hit]
      rfl⟩

  have bound := List.nodup_range.length_le_of_subset sub
  simpa [r] using bound

/-- Signed equality and positivity for every degree of every descendant
    below a covered flat of the witness. -/
theorem covered_descendant {p : List Nat} (hp : p ∈ flats witness)
    (covered : FiveSums.covered p = true) {q : Graph}
    (h : Palindromic.Below (quotient witness p) q) (i : Nat) :
    SignedKL.coeff q i = (klCoeff q i : Int) ∧
      0 ≤ SignedKL.coeff q i := by
  have info := descendants
    (FiveSums.covered_clique p hp covered) (covered_order covered) h
  have eq := signed_agree q i info.1 info.2
  exact ⟨eq, by rw [eq]; exact Int.natCast_nonneg _⟩

end GraphicKL.Clique32
