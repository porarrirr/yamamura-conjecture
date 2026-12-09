module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_52 : List PrimeTree := [
  .step 1203402437 2 [(.small 2, 2), (.step 300850609 7 [(.small 2, 4), (.small 3, 1), (.small 251, 1), (.step 24971 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 227, 1)], 1)], 1)],
  .step 1203482551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 8023217 3 [(.small 2, 4), (.step 501451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)], 1)],
  .step 1203562649 3 [(.small 2, 3), (.step 150445331 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.small 37, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1203642779 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1), (.small 229, 1), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1)],
  .step 1203723163 3 [(.small 2, 1), (.small 3, 2), (.step 66873509 2 [(.small 2, 2), (.small 13, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1203803039 23 [(.small 2, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1), (.step 563051 6 [(.small 2, 1), (.small 5, 2), (.step 11261 2 [(.small 2, 2), (.small 5, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1203883151 7 [(.small 2, 1), (.small 5, 2), (.small 73, 1), (.small 227, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)],
  .step 1203963331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 71, 1), (.step 565241 19 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 1204043417 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 243931 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 173, 1)], 1)],
  .step 1204123559 7 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 1887341 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 61, 1)], 1)],
  .step 1204203701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 1720291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 1204283837 2 [(.small 2, 2), (.small 7, 1), (.step 43010137 10 [(.small 2, 3), (.small 3, 3), (.small 13, 1), (.small 17, 2), (.small 53, 1)], 1)],
  .step 1204364011 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1), (.step 27107 2 [(.small 2, 1), (.step 13553 3 [(.small 2, 4), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 1204444139 2 [(.small 2, 1), (.step 602222069 2 [(.small 2, 2), (.small 7, 1), (.step 21507931 15 [(.small 2, 1), (.small 3, 5), (.small 5, 1), (.small 53, 1), (.small 167, 1)], 1)], 1)],
  .step 1204524331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1), (.step 18859 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 1204604459 2 [(.small 2, 1), (.small 53, 1), (.step 11364193 5 [(.small 2, 5), (.small 3, 3), (.small 7, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1204684573 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 1103191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)],
  .step 1204764727 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 18254011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.step 10313 3 [(.small 2, 3), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1204844969 3 [(.small 2, 3), (.step 150605621 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 193, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)], 1)],
  .step 1204925063 5 [(.small 2, 1), (.small 11, 1), (.step 5347 3 [(.small 2, 1), (.small 3, 5), (.small 11, 1)], 1), (.step 10243 7 [(.small 2, 1), (.small 3, 2), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 1205005273 5 [(.small 2, 3), (.small 3, 1), (.step 50208553 5 [(.small 2, 3), (.small 3, 3), (.small 191, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 1205085389 2 [(.small 2, 2), (.small 13, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 46073 5 [(.small 2, 3), (.small 13, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1205165551 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 8034437 2 [(.small 2, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 5009 3 [(.small 2, 4), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1205245757 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.step 2107073 3 [(.small 2, 6), (.small 11, 1), (.small 41, 1), (.small 73, 1)], 1)],
  .step 1205325899 2 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 2968783 3 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)], 1)],
  .step 1205406079 6 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 877297 13 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1205486329 7 [(.small 2, 3), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 144751 15 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 193, 1)], 1)],
  .step 1205566513 5 [(.small 2, 4), (.small 3, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 42787 5 [(.small 2, 1), (.small 3, 2), (.step 2377 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1)], 1)], 1)],
  .step 1205646641 7 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.step 1370053 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1205726857 5 [(.small 2, 3), (.small 3, 1), (.small 241, 1), (.step 208459 10 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1205807033 3 [(.small 2, 3), (.small 19, 1), (.small 43, 1), (.step 184487 5 [(.small 2, 1), (.step 92243 2 [(.small 2, 1), (.small 17, 1), (.step 2713 5 [(.small 2, 3), (.small 3, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1205887273 5 [(.small 2, 3), (.small 3, 1), (.small 47, 1), (.small 139, 1), (.step 7691 2 [(.small 2, 1), (.small 5, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)]
]
private theorem block31_52 : Witnesses 60085 60149 := by
  exact certifyTable 60085 60149 data31_52 (by decide) (by decide) (by decide +kernel)

private def data31_53 : List PrimeTree := [
  .step 1205967457 13 [(.small 2, 5), (.small 3, 2), (.small 31, 1), (.step 135077 2 [(.small 2, 2), (.step 33769 11 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)],
  .step 1206047651 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.step 831757 5 [(.small 2, 2), (.small 3, 1), (.step 69313 10 [(.small 2, 6), (.small 3, 1), (.small 19, 2)], 1)], 1)],
  .step 1206127841 3 [(.small 2, 5), (.small 5, 1), (.small 239, 1), (.step 31541 3 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 83, 1)], 1)],
  .step 1206208019 2 [(.small 2, 1), (.step 603104009 6 [(.small 2, 3), (.small 13, 1), (.small 31, 1), (.step 187067 2 [(.small 2, 1), (.small 11, 2), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 1206288233 3 [(.small 2, 3), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1), (.step 166247 5 [(.small 2, 1), (.small 101, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 1206368431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 40212281 3 [(.small 2, 3), (.small 5, 1), (.small 23, 1), (.small 109, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 1206448853 3 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 137, 1), (.step 16553 3 [(.small 2, 3), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 1206528907 11 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 18280741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 1206609227 2 [(.small 2, 1), (.small 101, 1), (.step 5973313 5 [(.small 2, 6), (.small 3, 1), (.small 53, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1206689311 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 13407659 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1), (.step 14173 2 [(.small 2, 2), (.small 3, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1206769549 7 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 18661 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1206849841 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.step 23173 5 [(.small 2, 2), (.small 3, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)],
  .step 1206929993 3 [(.small 2, 3), (.small 53, 1), (.step 2846533 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 71, 1), (.small 257, 1)], 1)],
  .step 1207010221 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 1547449 17 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.small 151, 1)], 1)],
  .step 1207090583 5 [(.small 2, 1), (.small 43, 1), (.small 53, 1), (.step 264829 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1207170737 3 [(.small 2, 4), (.step 75448171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 119759 17 [(.small 2, 1), (.step 59879 14 [(.small 2, 1), (.small 7, 2), (.small 13, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1207250927 5 [(.small 2, 1), (.small 7, 3), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)],
  .step 1207331179 10 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.step 1111723 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 43, 1), (.small 139, 1)], 1)],
  .step 1207411463 5 [(.small 2, 1), (.small 29, 1), (.step 20817439 6 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 251, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1207491737 3 [(.small 2, 3), (.small 11, 1), (.step 13721497 5 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.step 30091 21 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 59, 1)], 1)], 1)],
  .step 1207571941 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 47, 2), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1207652207 5 [(.small 2, 1), (.small 71, 2), (.step 119783 5 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1207732423 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 15483749 2 [(.small 2, 2), (.small 7, 1), (.step 552991 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 18433 5 [(.small 2, 11), (.small 3, 2)], 1)], 1)], 1)],
  .step 1207812701 2 [(.small 2, 2), (.small 5, 2), (.small 31, 1), (.small 139, 1), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1207892957 2 [(.small 2, 2), (.step 301973239 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 798871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1207973323 2 [(.small 2, 1), (.small 3, 2), (.step 67109629 2 [(.small 2, 2), (.small 3, 1), (.step 5592469 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 9511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 1208053513 5 [(.small 2, 3), (.small 3, 2), (.step 16778521 26 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 223, 1)], 1)],
  .step 1208133761 3 [(.small 2, 7), (.small 5, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1208214103 5 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.small 251, 1), (.step 7789 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 59, 1)], 1)],
  .step 1208294357 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 415507 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1208374589 2 [(.small 2, 2), (.step 13633 5 [(.small 2, 6), (.small 3, 1), (.small 71, 1)], 1), (.step 22159 6 [(.small 2, 1), (.small 3, 2), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 1208454887 5 [(.small 2, 1), (.small 43, 1), (.step 14051801 15 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.step 10037 2 [(.small 2, 2), (.small 13, 1), (.small 193, 1)], 1)], 1)]
]
private theorem block31_53 : Witnesses 60149 60213 := by
  exact certifyTable 60149 60213 data31_53 (by decide) (by decide) (by decide +kernel)

private def data31_54 : List PrimeTree := [
  .step 1208535137 3 [(.small 2, 5), (.step 2833 5 [(.small 2, 4), (.small 3, 1), (.small 59, 1)], 1), (.step 13331 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 43, 1)], 1)],
  .step 1208615423 7 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.step 4543667 2 [(.small 2, 1), (.small 73, 1), (.step 31121 3 [(.small 2, 4), (.small 5, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)], 1)],
  .step 1208695711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 179, 1), (.step 4789 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1)], 1)],
  .step 1208776099 2 [(.small 2, 1), (.small 3, 1), (.step 201462683 2 [(.small 2, 1), (.small 17, 1), (.step 5925373 2 [(.small 2, 2), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 1208856283 3 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 331921 19 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1208936627 2 [(.small 2, 1), (.small 23, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1), (.step 11717 2 [(.small 2, 2), (.small 29, 1), (.small 101, 1)], 1)],
  .step 1209016909 17 [(.small 2, 2), (.small 3, 3), (.small 11, 1), (.small 47, 1), (.small 59, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)],
  .step 1209097193 3 [(.small 2, 3), (.small 157, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 1209177517 5 [(.small 2, 2), (.small 3, 1), (.step 100764793 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1), (.step 48259 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1209257843 5 [(.small 2, 1), (.small 13, 1), (.step 46509917 2 [(.small 2, 2), (.step 2711 7 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 4289 3 [(.small 2, 6), (.small 67, 1)], 1)], 1)],
  .step 1209338099 2 [(.small 2, 1), (.step 14783 5 [(.small 2, 1), (.small 19, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1), (.step 40903 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 1209418417 5 [(.small 2, 4), (.small 3, 2), (.step 8398739 2 [(.small 2, 1), (.small 163, 1), (.step 25763 5 [(.small 2, 1), (.small 11, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1209498733 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 19, 2), (.step 7159 3 [(.small 2, 1), (.small 3, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)],
  .step 1209579071 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 1016453 2 [(.small 2, 2), (.small 59, 2), (.small 73, 1)], 1)],
  .step 1209659383 5 [(.small 2, 1), (.small 3, 2), (.step 67203299 2 [(.small 2, 1), (.step 33601649 3 [(.small 2, 4), (.small 109, 1), (.step 19267 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 19, 1)], 1)], 1)], 1)],
  .step 1209739697 3 [(.small 2, 4), (.small 11, 1), (.step 6873521 3 [(.small 2, 4), (.small 5, 1), (.small 151, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 1209820037 2 [(.small 2, 2), (.small 113, 1), (.step 2676593 3 [(.small 2, 4), (.small 131, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 1209900343 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28807151 17 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.step 19867 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 1209980687 5 [(.small 2, 1), (.small 19, 1), (.step 31841597 2 [(.small 2, 2), (.step 7960399 6 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.small 113, 1), (.small 199, 1)], 1)], 1)],
  .step 1210061009 3 [(.small 2, 4), (.small 13, 1), (.step 5817601 7 [(.small 2, 8), (.small 3, 2), (.small 5, 2), (.small 101, 1)], 1)],
  .step 1210141357 5 [(.small 2, 2), (.small 3, 1), (.step 100845113 3 [(.small 2, 3), (.small 127, 1), (.step 99257 3 [(.small 2, 3), (.small 19, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 1210221689 3 [(.small 2, 3), (.small 13, 1), (.small 59, 1), (.step 197233 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1210302053 2 [(.small 2, 2), (.small 19, 1), (.step 15925027 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 61, 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)],
  .step 1210382461 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 19, 2), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1210462751 7 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.step 691693 2 [(.small 2, 2), (.small 3, 1), (.step 57641 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 131, 1)], 1)], 1)],
  .step 1210543093 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 47, 1), (.small 193, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 1210623611 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 17294623 5 [(.small 2, 1), (.small 3, 1), (.small 179, 1), (.step 16103 5 [(.small 2, 1), (.small 83, 1), (.small 97, 1)], 1)], 1)],
  .step 1210703789 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 37, 1), (.step 61507 2 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.small 67, 1)], 1)],
  .step 1210784129 3 [(.small 2, 7), (.step 9459251 2 [(.small 2, 1), (.small 5, 3), (.small 157, 1), (.small 241, 1)], 1)],
  .step 1210864517 2 [(.small 2, 2), (.small 37, 1), (.step 8181517 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 173, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1210944869 2 [(.small 2, 2), (.small 7, 1), (.small 67, 1), (.step 645493 2 [(.small 2, 2), (.small 3, 1), (.step 53791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 163, 1)], 1)], 1)],
  .step 1211025227 2 [(.small 2, 1), (.small 17, 1), (.step 35618389 14 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 19, 1), (.small 61, 1), (.small 197, 1)], 1)]
]
private theorem block31_54 : Witnesses 60213 60277 := by
  exact certifyTable 60213 60277 data31_54 (by decide) (by decide) (by decide +kernel)

private def data31_55 : List PrimeTree := [
  .step 1211105591 11 [(.small 2, 1), (.small 5, 1), (.small 61, 1), (.step 1985419 3 [(.small 2, 1), (.small 3, 3), (.step 36767 5 [(.small 2, 1), (.small 31, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 1211185993 5 [(.small 2, 3), (.small 3, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 159199 12 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 157, 1)], 1)],
  .step 1211266349 2 [(.small 2, 2), (.small 31, 1), (.small 131, 1), (.step 74567 5 [(.small 2, 1), (.small 23, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 1211346709 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 3), (.step 4177 5 [(.small 2, 4), (.small 3, 2), (.small 29, 1)], 1)],
  .step 1211427103 3 [(.small 2, 1), (.small 3, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1), (.step 113621 11 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 23, 1)], 1)],
  .step 1211507501 2 [(.small 2, 2), (.small 5, 4), (.small 7, 1), (.small 107, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 1211587847 5 [(.small 2, 1), (.small 7, 1), (.step 86541989 2 [(.small 2, 2), (.small 13, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 1211668259 2 [(.small 2, 1), (.step 21937 7 [(.small 2, 4), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1), (.step 27617 3 [(.small 2, 5), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1211748649 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 14951 19 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 23, 1)], 1)],
  .step 1211829013 5 [(.small 2, 2), (.small 3, 4), (.small 47, 1), (.step 79579 10 [(.small 2, 1), (.small 3, 2), (.step 4421 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1211909417 3 [(.small 2, 3), (.small 227, 1), (.step 667351 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 1211989819 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 15538331 2 [(.small 2, 1), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 2971 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1212070231 6 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 11251 13 [(.small 2, 1), (.small 3, 2), (.small 5, 4)], 1)],
  .step 1212150631 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 2), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)],
  .step 1212231011 6 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 7229 2 [(.small 2, 2), (.small 13, 1), (.small 139, 1)], 1)],
  .step 1212311489 3 [(.small 2, 6), (.step 18942367 3 [(.small 2, 1), (.small 3, 1), (.step 3157061 3 [(.small 2, 2), (.small 5, 1), (.small 43, 1), (.step 3671 13 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)], 1)],
  .step 1212391841 3 [(.small 2, 5), (.small 5, 1), (.small 11, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 1877 2 [(.small 2, 2), (.small 7, 1), (.small 67, 1)], 1)],
  .step 1212472367 5 [(.small 2, 1), (.small 7, 2), (.step 12372167 5 [(.small 2, 1), (.step 6186083 2 [(.small 2, 1), (.small 7, 1), (.small 131, 1), (.step 3373 5 [(.small 2, 2), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1212552673 5 [(.small 2, 5), (.small 3, 1), (.small 79, 1), (.small 101, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)],
  .step 1212633113 3 [(.small 2, 3), (.step 151579139 2 [(.small 2, 1), (.step 6917 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1)], 1), (.step 10957 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 83, 1)], 1)], 1)],
  .step 1212713587 7 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 167, 1), (.step 19211 6 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 113, 1)], 1)],
  .step 1212793943 5 [(.small 2, 1), (.step 606396971 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 19, 2), (.small 41, 1), (.small 241, 1)], 1)],
  .step 1212874409 3 [(.small 2, 3), (.step 151609301 2 [(.small 2, 2), (.small 5, 2), (.step 1516093 2 [(.small 2, 2), (.small 3, 1), (.step 126341 3 [(.small 2, 2), (.small 5, 1), (.step 6317 2 [(.small 2, 2), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1212954781 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 103, 1), (.step 196271 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 1213035251 2 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 101, 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)],
  .step 1213115663 5 [(.small 2, 1), (.small 11, 1), (.small 61, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 1213196107 2 [(.small 2, 1), (.small 3, 1), (.step 202199351 7 [(.small 2, 1), (.small 5, 2), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)],
  .step 1213276523 2 [(.small 2, 1), (.step 606638261 2 [(.small 2, 2), (.small 5, 1), (.step 2011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1), (.step 15083 2 [(.small 2, 1), (.step 7541 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1213356979 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 1105061 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 5023 3 [(.small 2, 1), (.small 3, 4), (.small 31, 1)], 1)], 1)],
  .step 1213437419 2 [(.small 2, 1), (.step 606718709 2 [(.small 2, 2), (.small 239, 1), (.step 634643 2 [(.small 2, 1), (.step 317321 3 [(.small 2, 3), (.small 5, 1), (.step 7933 2 [(.small 2, 2), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1213517933 2 [(.small 2, 2), (.small 11, 1), (.step 27579953 3 [(.small 2, 4), (.step 1723747 2 [(.small 2, 1), (.small 3, 1), (.step 287291 2 [(.small 2, 1), (.small 5, 1), (.step 28729 22 [(.small 2, 3), (.small 3, 3), (.small 7, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1213598333 2 [(.small 2, 2), (.step 303399583 3 [(.small 2, 1), (.small 3, 1), (.step 50566597 2 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.small 113, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)]
]
private theorem block31_55 : Witnesses 60277 60341 := by
  exact certifyTable 60277 60341 data31_55 (by decide) (by decide) (by decide +kernel)

theorem window31part13 : Witnesses 60085 60341 := (combine (combine (combine block31_52 block31_53) block31_54) block31_55)
end Yamamura.Research.AdaptiveBandTwoCore
