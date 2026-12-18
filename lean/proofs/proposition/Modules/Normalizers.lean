import ExtremalData

namespace PackingFive

def unvec (v : V) : Fin 5 → ℤ := ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]

theorem unvec_vec (x : Fin 5 → ℤ) : unvec (vec x) = x := by
  funext i
  fin_cases i <;> rfl

private def transposition (code j : Nat) : Fin 5 ≃ Fin 5 :=
  let digit := (code >>> (5*j)) % 32
  Equiv.swap (Fin.ofNat 5 (digit / 5)) (Fin.ofNat 5 (digit % 5))

private def permutation (code : Nat) : Fin 5 ≃ Fin 5 :=
  (transposition code 3).trans
    ((transposition code 2).trans ((transposition code 1).trans (transposition code 0)))

private def negative (code : Nat) : Bool := code.testBit 20

private def representative (code : Nat) : Nat := code >>> 21

private def good (i code : Nat) : Bool :=
  representatives.contains (representative code) &&
    (vec (transport (permutation code) (negative code) (unvec (vertex i))) ==
      vertex (representative code))

private theorem range0 (i : Nat) (lo : 0 ≤ i) (hi : i < 20) :
    ∃ code, good i code = true := by
  let codes : List Nat := [602304, 635072, 636096, 636128, 602305, 635073, 636097, 602338, 635106, 603395, 637220, 636163, 604452, 636130, 635139, 602404, 636129, 636098, 635075, 602308]
  have checked : ((List.range' 0 20).all
      (fun k => good k (codes[k - 0]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 0 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range1 (i : Nat) (lo : 20 ≤ i) (hi : i < 40) :
    ∃ code, good i code = true := by
  let codes : List Nat := [42545344, 42578112, 42579136, 42579168, 42545345, 42578113, 42579137, 42545378, 42578146, 42546435, 42580260, 42579203, 42547492, 42579170, 42578179, 42545444, 42579169, 42579138, 42578115, 42545348]
  have checked : ((List.range' 20 20).all
      (fun k => good k (codes[k - 20]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 20 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range2 (i : Nat) (lo : 40 ≤ i) (hi : i < 60) :
    ∃ code, good i code = true := by
  let codes : List Nat := [84488384, 84489408, 84523200, 84488416, 84489472, 84523296, 84489440, 84523232, 84488448, 84521248, 84490496, 84522272, 84488417, 84489473, 84523297, 84488450, 84521250, 84522275, 84489441, 84523233]
  have checked : ((List.range' 40 20).all
      (fun k => good k (codes[k - 40]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 40 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range3 (i : Nat) (lo : 60 ≤ i) (hi : i < 80) :
    ∃ code, good i code = true := by
  let codes : List Nat := [84488449, 84521249, 84490497, 84522273, 84489474, 84523298, 84490531, 84523266, 84489506, 84488483, 147402944, 147435712, 147436736, 147436768, 147402945, 147435713, 147436737, 147402978, 147435746, 147404035]
  have checked : ((List.range' 60 20).all
      (fun k => good k (codes[k - 60]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 60 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range4 (i : Nat) (lo : 80 ≤ i) (hi : i < 100) :
    ∃ code, good i code = true := by
  let codes : List Nat := [147437860, 147436803, 147405092, 147436770, 147435779, 147403044, 147436769, 147436738, 147435715, 147402948, 189345984, 189347008, 189380800, 189346016, 189347072, 189380896, 189347040, 189380832, 189346048, 189378848]
  have checked : ((List.range' 80 20).all
      (fun k => good k (codes[k - 80]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 80 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range5 (i : Nat) (lo : 100 ≤ i) (hi : i < 120) :
    ∃ code, good i code = true := by
  let codes : List Nat := [189348096, 189379872, 189346017, 189347073, 189380897, 189346050, 189378850, 189379875, 189347041, 189380833, 189346049, 189378849, 189348097, 189379873, 189347074, 189380898, 189348131, 189380866, 189347106, 189346083]
  have checked : ((List.range' 100 20).all
      (fun k => good k (codes[k - 100]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 100 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range6 (i : Nat) (lo : 120 ≤ i) (hi : i < 140) :
    ∃ code, good i code = true := by
  let codes : List Nat := [252260544, 252260576, 252261632, 252295456, 252260545, 253311236, 253343011, 253343972, 253310179, 253341986, 253309186, 252260578, 253343940, 253310147, 252261635, 252295460, 253309122, 253344033, 253310209, 253309153]
  have checked : ((List.range' 120 20).all
      (fun k => good k (codes[k - 120]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 120 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range7 (i : Nat) (lo : 140 ≤ i) (hi : i < 160) :
    ∃ code, good i code = true := by
  let codes : List Nat := [252260577, 252261633, 252295457, 252260546, 253344036, 253310211, 252261571, 252295364, 253309154, 252260610, 252293410, 252261603, 252295396, 252294435, 252262660, 253309121, 253344032, 253310208, 253309152, 253309120]
  have checked : ((List.range' 140 20).all
      (fun k => good k (codes[k - 140]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 140 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range8 (i : Nat) (lo : 160 ≤ i) (hi : i < 180) :
    ∃ code, good i code = true := by
  let codes : List Nat := [336146624, 336147648, 336181440, 336146656, 336147712, 336181536, 336147680, 336181472, 336146688, 336179488, 336148736, 336180512, 336146657, 336147713, 336181537, 336146690, 336179490, 336180515, 336147681, 336181473]
  have checked : ((List.range' 160 20).all
      (fun k => good k (codes[k - 160]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 160 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range9 (i : Nat) (lo : 180 ≤ i) (hi : i < 200) :
    ∃ code, good i code = true := by
  let codes : List Nat := [336146689, 336179489, 336148737, 336180513, 336147714, 336181538, 336148771, 336181506, 336147746, 336146723, 399061184, 399061216, 399062272, 399096096, 399061185, 400111876, 400143651, 400144612, 400110819, 400142626]
  have checked : ((List.range' 180 20).all
      (fun k => good k (codes[k - 180]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 180 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range10 (i : Nat) (lo : 200 ≤ i) (hi : i < 220) :
    ∃ code, good i code = true := by
  let codes : List Nat := [400109826, 399061218, 400144580, 400110787, 399062275, 399096100, 400109762, 400144673, 400110849, 400109793, 399061217, 399062273, 399096097, 399061186, 400144676, 400110851, 399062211, 399096004, 400109794, 399061250]
  have checked : ((List.range' 200 20).all
      (fun k => good k (codes[k - 200]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 200 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range11 (i : Nat) (lo : 220 ≤ i) (hi : i < 240) :
    ∃ code, good i code = true := by
  let codes : List Nat := [399094050, 399062243, 399096036, 399095075, 399063300, 400109761, 400144672, 400110848, 400109792, 400109760, 482947264, 482948288, 482982080, 482948320, 482982112, 482949376, 484029668, 483997923, 484030722, 484029636]
  have checked : ((List.range' 220 20).all
      (fun k => good k (codes[k - 220]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 220 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range12 (i : Nat) (lo : 240 ≤ i) (hi : i < 260) :
    ∃ code, good i code = true := by
  let codes : List Nat := [483997891, 484028612, 483995843, 484030658, 483996866, 483997953, 484030689, 483996897, 482947265, 482948289, 482982081, 484029732, 483997955, 484028708, 483995907, 484030690, 483996898, 482947298, 484030756, 483996931]
  have checked : ((List.range' 240 20).all
      (fun k => good k (codes[k - 240]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 240 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range13 (i : Nat) (lo : 260 ≤ i) (hi : i < 280) :
    ∃ code, good i code = true := by
  let codes : List Nat := [482948355, 482982180, 483995874, 482948322, 482982114, 482947331, 482980132, 482949379, 482981156, 484030657, 483996865, 483995841, 482948321, 482982113, 482949377, 482948290, 482982082, 482947267, 482980036, 482949315]
  have checked : ((List.range' 260 20).all
      (fun k => good k (codes[k - 260]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 260 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range14 (i : Nat) (lo : 280 ≤ i) (hi : i < 300) :
    ∃ code, good i code = true := by
  let codes : List Nat := [482981060, 482982146, 482949347, 482981092, 483997952, 484030688, 483996896, 484030656, 483996864, 483995840, 608776384, 608777408, 608811200, 608777440, 608811232, 608778496, 609858788, 609827043, 609859842, 609858756]
  have checked : ((List.range' 280 20).all
      (fun k => good k (codes[k - 280]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 280 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range15 (i : Nat) (lo : 300 ≤ i) (hi : i < 320) :
    ∃ code, good i code = true := by
  let codes : List Nat := [609827011, 609857732, 609824963, 609859778, 609825986, 609827073, 609859809, 609826017, 608776385, 608777409, 608811201, 609858852, 609827075, 609857828, 609825027, 609859810, 609826018, 608776418, 609859876, 609826051]
  have checked : ((List.range' 300 20).all
      (fun k => good k (codes[k - 300]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 300 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range16 (i : Nat) (lo : 320 ≤ i) (hi : i < 340) :
    ∃ code, good i code = true := by
  let codes : List Nat := [608777475, 608811300, 609824994, 608777442, 608811234, 608776451, 608809252, 608778499, 608810276, 609859777, 609825985, 609824961, 608777441, 608811233, 608778497, 608777410, 608811202, 608776387, 608809156, 608778435]
  have checked : ((List.range' 320 20).all
      (fun k => good k (codes[k - 320]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 320 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range17 (i : Nat) (lo : 340 ≤ i) (hi : i < 360) :
    ∃ code, good i code = true := by
  let codes : List Nat := [608810180, 608811266, 608778467, 608810212, 609827072, 609859808, 609826016, 609859776, 609825984, 609824960, 734605504, 734606528, 734640320, 734606560, 734640352, 734607616, 735687908, 735656163, 735688962, 735687876]
  have checked : ((List.range' 340 20).all
      (fun k => good k (codes[k - 340]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 340 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range18 (i : Nat) (lo : 360 ≤ i) (hi : i < 380) :
    ∃ code, good i code = true := by
  let codes : List Nat := [735656131, 735686852, 735654083, 735688898, 735655106, 735656193, 735688929, 735655137, 734605505, 734606529, 734640321, 735687972, 735656195, 735686948, 735654147, 735688930, 735655138, 734605538, 735688996, 735655171]
  have checked : ((List.range' 360 20).all
      (fun k => good k (codes[k - 360]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 360 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range19 (i : Nat) (lo : 380 ≤ i) (hi : i < 400) :
    ∃ code, good i code = true := by
  let codes : List Nat := [734606595, 734640420, 735654114, 734606562, 734640354, 734605571, 734638372, 734607619, 734639396, 735688897, 735655105, 735654081, 734606561, 734640353, 734607617, 734606530, 734640322, 734605507, 734638276, 734607555]
  have checked : ((List.range' 380 20).all
      (fun k => good k (codes[k - 380]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 380 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range20 (i : Nat) (lo : 400 ≤ i) (hi : i < 420) :
    ∃ code, good i code = true := by
  let codes : List Nat := [734639300, 734640386, 734607587, 734639332, 735656192, 735688928, 735655136, 735688896, 735655104, 735654080, 860434624, 860434656, 860435712, 860469536, 861485316, 861517091, 861518052, 861484259, 861516066, 861483266]
  have checked : ((List.range' 400 20).all
      (fun k => good k (codes[k - 400]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 400 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range21 (i : Nat) (lo : 420 ≤ i) (hi : i < 440) :
    ∃ code, good i code = true := by
  let codes : List Nat := [861518020, 861484227, 861483202, 861518113, 861484289, 861483233, 860434625, 861518116, 861484291, 861483234, 860434658, 860435715, 860469540, 861483201, 860434657, 860435713, 860469537, 860434626, 860435651, 860469444]
  have checked : ((List.range' 420 20).all
      (fun k => good k (codes[k - 420]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 420 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range22 (i : Nat) (lo : 440 ≤ i) (hi : i < 460) :
    ∃ code, good i code = true := by
  let codes : List Nat := [860434690, 860467490, 860435683, 860469476, 860468515, 860436740, 861518112, 861484288, 861483232, 861483200, 944320704, 944320736, 944321792, 944355616, 945371396, 945403171, 945404132, 945370339, 945402146, 945369346]
  have checked : ((List.range' 440 20).all
      (fun k => good k (codes[k - 440]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 440 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range23 (i : Nat) (lo : 460 ≤ i) (hi : i < 480) :
    ∃ code, good i code = true := by
  let codes : List Nat := [945404100, 945370307, 945369282, 945404193, 945370369, 945369313, 944320705, 945404196, 945370371, 945369314, 944320738, 944321795, 944355620, 945369281, 944320737, 944321793, 944355617, 944320706, 944321731, 944355524]
  have checked : ((List.range' 460 20).all
      (fun k => good k (codes[k - 460]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 460 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range24 (i : Nat) (lo : 480 ≤ i) (hi : i < 500) :
    ∃ code, good i code = true := by
  let codes : List Nat := [944320770, 944353570, 944321763, 944355556, 944354595, 944322820, 945404192, 945370368, 945369312, 945369280, 1028206784, 1029290276, 1029256451, 1029255394, 1029255361, 1028206785, 1028206818, 1028207875, 1028241700, 1029255360]
  have checked : ((List.range' 480 20).all
      (fun k => good k (codes[k - 480]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 480 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range25 (i : Nat) (lo : 500 ≤ i) (hi : i < 520) :
    ∃ code, good i code = true := by
  let codes : List Nat := [1049178304, 1050261796, 1050227971, 1050226914, 1050226881, 1049178305, 1049178338, 1049179395, 1049213220, 1050226880, 1070149824, 1070149856, 1070150912, 1070184736, 1070149825, 1071200516, 1071232291, 1071233252, 1071199459, 1071231266]
  have checked : ((List.range' 500 20).all
      (fun k => good k (codes[k - 500]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 500 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range26 (i : Nat) (lo : 520 ≤ i) (hi : i < 540) :
    ∃ code, good i code = true := by
  let codes : List Nat := [1071198466, 1070149858, 1071233220, 1071199427, 1070150915, 1070184740, 1071198402, 1071233313, 1071199489, 1071198433, 1070149857, 1070150913, 1070184737, 1070149826, 1071233316, 1071199491, 1070150851, 1070184644, 1071198434, 1070149890]
  have checked : ((List.range' 520 20).all
      (fun k => good k (codes[k - 520]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 520 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range27 (i : Nat) (lo : 540 ≤ i) (hi : i < 560) :
    ∃ code, good i code = true := by
  let codes : List Nat := [1070182690, 1070150883, 1070184676, 1070183715, 1070151940, 1071198401, 1071233312, 1071199488, 1071198432, 1071198400, 1154035904, 1154035936, 1154036992, 1154070816, 1155086596, 1155118371, 1155119332, 1155085539, 1155117346, 1155084546]
  have checked : ((List.range' 540 20).all
      (fun k => good k (codes[k - 540]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 540 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range28 (i : Nat) (lo : 560 ≤ i) (hi : i < 580) :
    ∃ code, good i code = true := by
  let codes : List Nat := [1155119300, 1155085507, 1155084482, 1155119393, 1155085569, 1155084513, 1154035905, 1155119396, 1155085571, 1155084514, 1154035938, 1154036995, 1154070820, 1155084481, 1154035937, 1154036993, 1154070817, 1154035906, 1154036931, 1154070724]
  have checked : ((List.range' 560 20).all
      (fun k => good k (codes[k - 560]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 560 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

private theorem range29 (i : Nat) (lo : 580 ≤ i) (hi : i < 600) :
    ∃ code, good i code = true := by
  let codes : List Nat := [1154035970, 1154068770, 1154036963, 1154070756, 1154069795, 1154038020, 1155119392, 1155085568, 1155084512, 1155084480, 1237921984, 1239005476, 1238971651, 1238970594, 1238970561, 1237921985, 1237922018, 1237923075, 1237956900, 1238970560]
  have checked : ((List.range' 580 20).all
      (fun k => good k (codes[k - 580]?.getD 0))) = true := by decide +kernel
  have member : i ∈ List.range' 580 20 := List.mem_range'_1.mpr (by omega)
  exact ⟨_, List.all_eq_true.mp checked i member⟩

theorem normalize_index (i : Nat) (hi : i ∈ domain) :
    ∃ (e : Fin 5 ≃ Fin 5) (s : Bool) (r : Nat), r ∈ representatives ∧
      vec (transport e s (unvec (vertex i))) = vertex r := by
  have upper : i < 600 := List.mem_range.mp hi
  obtain ⟨code, hcode⟩ : ∃ code, good i code = true := by
    by_cases h0 : i < 20
    · exact range0 i (by omega) h0
    by_cases h1 : i < 40
    · exact range1 i (by omega) h1
    by_cases h2 : i < 60
    · exact range2 i (by omega) h2
    by_cases h3 : i < 80
    · exact range3 i (by omega) h3
    by_cases h4 : i < 100
    · exact range4 i (by omega) h4
    by_cases h5 : i < 120
    · exact range5 i (by omega) h5
    by_cases h6 : i < 140
    · exact range6 i (by omega) h6
    by_cases h7 : i < 160
    · exact range7 i (by omega) h7
    by_cases h8 : i < 180
    · exact range8 i (by omega) h8
    by_cases h9 : i < 200
    · exact range9 i (by omega) h9
    by_cases h10 : i < 220
    · exact range10 i (by omega) h10
    by_cases h11 : i < 240
    · exact range11 i (by omega) h11
    by_cases h12 : i < 260
    · exact range12 i (by omega) h12
    by_cases h13 : i < 280
    · exact range13 i (by omega) h13
    by_cases h14 : i < 300
    · exact range14 i (by omega) h14
    by_cases h15 : i < 320
    · exact range15 i (by omega) h15
    by_cases h16 : i < 340
    · exact range16 i (by omega) h16
    by_cases h17 : i < 360
    · exact range17 i (by omega) h17
    by_cases h18 : i < 380
    · exact range18 i (by omega) h18
    by_cases h19 : i < 400
    · exact range19 i (by omega) h19
    by_cases h20 : i < 420
    · exact range20 i (by omega) h20
    by_cases h21 : i < 440
    · exact range21 i (by omega) h21
    by_cases h22 : i < 460
    · exact range22 i (by omega) h22
    by_cases h23 : i < 480
    · exact range23 i (by omega) h23
    by_cases h24 : i < 500
    · exact range24 i (by omega) h24
    by_cases h25 : i < 520
    · exact range25 i (by omega) h25
    by_cases h26 : i < 540
    · exact range26 i (by omega) h26
    by_cases h27 : i < 560
    · exact range27 i (by omega) h27
    by_cases h28 : i < 580
    · exact range28 i (by omega) h28
    exact range29 i (by omega) upper
  simp only [good, Bool.and_eq_true] at hcode
  rcases hcode with ⟨hrep, hvec⟩
  exact ⟨permutation code, negative code, representative code, List.contains_iff_mem.mp hrep,
    beq_iff_eq.mp hvec⟩

end PackingFive
