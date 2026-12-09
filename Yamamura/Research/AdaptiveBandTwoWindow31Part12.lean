module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_48 : List PrimeTree := [
  .step 1193169767 5 [(.small 2, 1), (.step 596584883 2 [(.small 2, 1), (.step 298292441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1), (.step 122251 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 163, 1)], 1)], 1)], 1)],
  .step 1193249543 5 [(.small 2, 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1), (.step 164677 2 [(.small 2, 2), (.small 3, 1), (.step 13723 2 [(.small 2, 1), (.small 3, 1), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1193329367 5 [(.small 2, 1), (.small 103, 1), (.step 5792861 2 [(.small 2, 2), (.small 5, 1), (.step 289643 2 [(.small 2, 1), (.small 97, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 1193409127 5 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 13, 1), (.step 80953 7 [(.small 2, 3), (.small 3, 1), (.step 3373 5 [(.small 2, 2), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1193488943 5 [(.small 2, 1), (.step 4231 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1)], 1), (.step 141041 3 [(.small 2, 4), (.small 5, 1), (.small 41, 1), (.small 43, 1)], 1)],
  .step 1193568703 6 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 3371663 7 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 37, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1193648441 3 [(.small 2, 3), (.small 5, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1), (.step 21179 2 [(.small 2, 1), (.step 10589 2 [(.small 2, 2), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1)], 1)], 1)],
  .step 1193728241 3 [(.small 2, 4), (.small 5, 1), (.step 14921603 2 [(.small 2, 1), (.small 29, 1), (.small 31, 1), (.small 43, 1), (.small 193, 1)], 1)],
  .step 1193808013 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 369829 2 [(.small 2, 2), (.small 3, 2), (.step 10273 10 [(.small 2, 5), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 1193887823 5 [(.small 2, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 1306223 5 [(.small 2, 1), (.step 653111 7 [(.small 2, 1), (.small 5, 1), (.small 241, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1193967611 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 10631 11 [(.small 2, 1), (.small 5, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)],
  .step 1194047417 3 [(.small 2, 3), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1), (.step 160663 5 [(.small 2, 1), (.small 3, 1), (.step 26777 3 [(.small 2, 3), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)], 1)],
  .step 1194127289 3 [(.small 2, 3), (.step 149265911 7 [(.small 2, 1), (.small 5, 1), (.step 14926591 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1), (.small 43, 1)], 1)], 1)],
  .step 1194207011 2 [(.small 2, 1), (.small 5, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1), (.step 97169 3 [(.small 2, 4), (.step 6073 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 1194286831 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 113, 1), (.step 32027 2 [(.small 2, 1), (.small 67, 1), (.small 239, 1)], 1)],
  .step 1194366643 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28437301 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 19, 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1194446467 3 [(.small 2, 1), (.small 3, 3), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1), (.step 14243 2 [(.small 2, 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)], 1)],
  .step 1194526261 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 223, 1), (.step 29759 7 [(.small 2, 1), (.step 14879 7 [(.small 2, 1), (.small 43, 1), (.small 173, 1)], 1)], 1)],
  .step 1194606113 3 [(.small 2, 5), (.small 7, 1), (.step 5333063 5 [(.small 2, 1), (.small 7, 2), (.step 54419 2 [(.small 2, 1), (.small 7, 1), (.small 13, 2), (.small 23, 1)], 1)], 1)],
  .step 1194685937 3 [(.small 2, 4), (.small 31, 1), (.small 167, 1), (.step 14423 5 [(.small 2, 1), (.step 7211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 103, 1)], 1)], 1)],
  .step 1194765727 3 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 11, 1), (.small 89, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)],
  .step 1194845611 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 5689741 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 1194925469 2 [(.small 2, 2), (.small 11, 1), (.step 27157397 2 [(.small 2, 2), (.small 7, 1), (.step 969907 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 3299 2 [(.small 2, 1), (.small 17, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 1195005223 5 [(.small 2, 1), (.small 3, 2), (.step 66389179 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.small 53, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1195085081 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 181, 1), (.step 23581 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 131, 1)], 1)],
  .step 1195164913 5 [(.small 2, 4), (.small 3, 1), (.step 24899269 6 [(.small 2, 2), (.small 3, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 1871 14 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 1195244863 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 97127 5 [(.small 2, 1), (.step 48563 2 [(.small 2, 1), (.step 24281 3 [(.small 2, 3), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)], 1)],
  .step 1195324687 3 [(.small 2, 1), (.small 3, 2), (.small 197, 1), (.step 337091 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 1195404443 2 [(.small 2, 1), (.small 191, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)],
  .step 1195484299 3 [(.small 2, 1), (.small 3, 1), (.step 199247383 6 [(.small 2, 1), (.small 3, 2), (.small 47, 2), (.step 5011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1)], 1)], 1)],
  .step 1195564133 2 [(.small 2, 2), (.small 7, 2), (.small 19, 2), (.small 61, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)],
  .step 1195643963 2 [(.small 2, 1), (.step 3727 3 [(.small 2, 1), (.small 3, 4), (.small 23, 1)], 1), (.step 160403 2 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)]
]
private theorem block31_48 : Witnesses 59829 59893 := by
  exact certifyTable 59829 59893 data31_48 (by decide) (by decide) (by decide +kernel)

private def data31_49 : List PrimeTree := [
  .step 1195723889 3 [(.small 2, 4), (.step 74732743 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 84731 2 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.small 229, 1)], 1)], 1)],
  .step 1195803743 7 [(.small 2, 1), (.small 7, 2), (.small 83, 1), (.small 113, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 1195883561 3 [(.small 2, 3), (.small 5, 1), (.small 19, 1), (.small 103, 1), (.step 15277 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 67, 1)], 1)],
  .step 1195963501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.step 797309 2 [(.small 2, 2), (.small 47, 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 1196043281 3 [(.small 2, 4), (.small 5, 1), (.small 43, 1), (.small 59, 1), (.small 71, 1), (.small 83, 1)],
  .step 1196123153 3 [(.small 2, 4), (.small 7, 1), (.step 10679671 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 107, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1196203091 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 5200883 2 [(.small 2, 1), (.small 103, 1), (.step 25247 5 [(.small 2, 1), (.small 13, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 1196282887 6 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 6875189 2 [(.small 2, 2), (.small 19, 1), (.small 61, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 1196362841 3 [(.small 2, 3), (.small 5, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1), (.step 18451 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 41, 1)], 1)],
  .step 1196442671 7 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 2257439 7 [(.small 2, 1), (.step 1128719 7 [(.small 2, 1), (.step 564359 11 [(.small 2, 1), (.small 181, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)], 1)], 1)],
  .step 1196522623 17 [(.small 2, 1), (.small 3, 2), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 150053 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.small 233, 1)], 1)],
  .step 1196602447 10 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 67, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 1196682337 10 [(.small 2, 5), (.small 3, 4), (.small 31, 1), (.small 53, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 1196762257 5 [(.small 2, 4), (.small 3, 3), (.small 29, 1), (.step 95527 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1), (.small 61, 1)], 1)],
  .step 1196842147 2 [(.small 2, 1), (.small 3, 1), (.step 199473691 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 59, 1), (.step 8669 2 [(.small 2, 2), (.small 11, 1), (.small 197, 1)], 1)], 1)],
  .step 1196921987 5 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 8747 2 [(.small 2, 1), (.step 4373 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1197001961 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.step 22861 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 127, 1)], 1)],
  .step 1197081791 23 [(.small 2, 1), (.small 5, 1), (.step 4969 11 [(.small 2, 3), (.small 3, 3), (.small 23, 1)], 1), (.step 24091 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 73, 1)], 1)],
  .step 1197161699 2 [(.small 2, 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1), (.step 381019 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.small 251, 1)], 1)],
  .step 1197241681 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 262553 3 [(.small 2, 3), (.small 37, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1197321523 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 4245821 2 [(.small 2, 2), (.small 5, 1), (.small 43, 1), (.step 4937 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1197401419 3 [(.small 2, 1), (.small 3, 2), (.step 66522301 10 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 37, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1197481367 5 [(.small 2, 1), (.step 13649 3 [(.small 2, 4), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1), (.step 43867 3 [(.small 2, 1), (.small 3, 2), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)],
  .step 1197561247 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 58549 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 41, 1)], 1)],
  .step 1197641167 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 6438931 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 214631 7 [(.small 2, 1), (.small 5, 1), (.small 13, 2), (.small 127, 1)], 1)], 1)],
  .step 1197721121 3 [(.small 2, 5), (.small 5, 1), (.step 7485757 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 20123 2 [(.small 2, 1), (.step 10061 3 [(.small 2, 2), (.small 5, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)], 1)],
  .step 1197801029 2 [(.small 2, 2), (.small 17, 1), (.step 17614721 7 [(.small 2, 7), (.small 5, 1), (.small 17, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)],
  .step 1197881053 5 [(.small 2, 2), (.small 3, 1), (.step 8311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 12011 2 [(.small 2, 1), (.small 5, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1197960923 2 [(.small 2, 1), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1), (.step 180797 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1198040827 2 [(.small 2, 1), (.small 3, 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1), (.step 120503 5 [(.small 2, 1), (.step 60251 6 [(.small 2, 1), (.small 5, 3), (.small 241, 1)], 1)], 1)],
  .step 1198120751 7 [(.small 2, 1), (.small 5, 3), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 7079 7 [(.small 2, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)],
  .step 1198200713 3 [(.small 2, 3), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1), (.step 147853 5 [(.small 2, 2), (.small 3, 3), (.small 37, 2)], 1)]
]
private theorem block31_49 : Witnesses 59893 59957 := by
  exact certifyTable 59893 59957 data31_49 (by decide) (by decide) (by decide +kernel)

private def data31_50 : List PrimeTree := [
  .step 1198280639 17 [(.small 2, 1), (.small 19, 1), (.small 29, 1), (.small 137, 1), (.step 7937 3 [(.small 2, 8), (.small 31, 1)], 1)],
  .step 1198360573 2 [(.small 2, 2), (.small 3, 1), (.step 99863381 2 [(.small 2, 2), (.small 5, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 1198440521 6 [(.small 2, 3), (.small 5, 1), (.step 29961013 5 [(.small 2, 2), (.small 3, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)], 1)],
  .step 1198520461 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 181, 1), (.step 36787 2 [(.small 2, 1), (.small 3, 1), (.step 6131 2 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1198600433 3 [(.small 2, 4), (.small 73, 1), (.step 1026199 3 [(.small 2, 1), (.small 3, 2), (.small 47, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1198680467 2 [(.small 2, 1), (.small 23, 1), (.step 26058271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 124087 3 [(.small 2, 1), (.small 3, 1), (.step 20681 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1198760323 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 8686669 7 [(.small 2, 2), (.small 3, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 1198840303 6 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 19, 1), (.step 318671 13 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)], 1)],
  .step 1198920329 3 [(.small 2, 3), (.step 1759 6 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 85199 7 [(.small 2, 1), (.small 41, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 1199000227 2 [(.small 2, 1), (.small 3, 1), (.step 199833371 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)], 1)],
  .step 1199080213 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 251, 1), (.step 36191 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 1199160217 5 [(.small 2, 3), (.small 3, 2), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1), (.step 9341 2 [(.small 2, 2), (.small 5, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1199240183 5 [(.small 2, 1), (.small 7, 1), (.step 85660013 2 [(.small 2, 2), (.step 4127 5 [(.small 2, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1), (.step 5189 2 [(.small 2, 2), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)], 1)],
  .step 1199320099 2 [(.small 2, 1), (.small 3, 1), (.step 199886683 3 [(.small 2, 1), (.small 3, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1), (.step 33617 3 [(.small 2, 4), (.small 11, 1), (.small 191, 1)], 1)], 1)],
  .step 1199400121 14 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 79, 1), (.small 181, 1), (.small 233, 1)],
  .step 1199480059 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 107, 1), (.step 88969 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1199560051 3 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 13, 1), (.step 68351 17 [(.small 2, 1), (.small 5, 2), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1199640041 3 [(.small 2, 3), (.small 5, 1), (.step 29991001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.small 13, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 1199720069 2 [(.small 2, 2), (.step 299930017 5 [(.small 2, 5), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 8513 5 [(.small 2, 6), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 1199800013 2 [(.small 2, 2), (.step 12037 5 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 59, 1)], 1), (.step 24919 3 [(.small 2, 1), (.small 3, 1), (.step 4153 5 [(.small 2, 3), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 1199880013 2 [(.small 2, 2), (.small 3, 1), (.step 99990001 13 [(.small 2, 4), (.small 3, 2), (.small 5, 4), (.small 11, 1), (.small 101, 1)], 1)],
  .step 1199960039 11 [(.small 2, 1), (.small 41, 1), (.step 14633659 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 23, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 1200040003 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 47, 1), (.step 67547 2 [(.small 2, 1), (.step 33773 2 [(.small 2, 2), (.step 8443 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)], 1)],
  .step 1200120007 3 [(.small 2, 1), (.small 3, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 351529 7 [(.small 2, 3), (.small 3, 1), (.small 97, 1), (.small 151, 1)], 1)],
  .step 1200200021 2 [(.small 2, 2), (.small 5, 1), (.step 60010001 3 [(.small 2, 4), (.small 5, 4), (.small 17, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 1200280073 3 [(.small 2, 3), (.small 29, 1), (.small 31, 1), (.small 157, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 1200360037 5 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 163, 1), (.step 32299 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 1200440053 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 12569 3 [(.small 2, 3), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1)], 1)],
  .step 1200520063 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1), (.step 4229 2 [(.small 2, 2), (.small 7, 1), (.small 151, 1)], 1)],
  .step 1200600103 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 15392309 2 [(.small 2, 2), (.small 191, 1), (.step 20147 6 [(.small 2, 1), (.small 7, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1200680147 2 [(.small 2, 1), (.step 600340073 3 [(.small 2, 3), (.small 113, 1), (.small 149, 1), (.step 4457 3 [(.small 2, 3), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)],
  .step 1200760177 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1), (.step 17099 2 [(.small 2, 1), (.small 83, 1), (.small 103, 1)], 1)]
]
private theorem block31_50 : Witnesses 59957 60021 := by
  exact certifyTable 59957 60021 data31_50 (by decide) (by decide) (by decide +kernel)

private def data31_51 : List PrimeTree := [
  .step 1200840187 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 53, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)],
  .step 1200920179 10 [(.small 2, 1), (.small 3, 1), (.step 200153363 2 [(.small 2, 1), (.step 100076681 6 [(.small 2, 3), (.small 5, 1), (.small 11, 2), (.small 23, 1), (.small 29, 1), (.small 31, 1)], 1)], 1)],
  .step 1201000219 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1), (.step 12043 2 [(.small 2, 1), (.small 3, 3), (.small 223, 1)], 1)],
  .step 1201080289 13 [(.small 2, 5), (.small 3, 1), (.small 19, 1), (.step 658487 5 [(.small 2, 1), (.step 329243 2 [(.small 2, 1), (.step 164621 2 [(.small 2, 2), (.small 5, 1), (.step 8231 11 [(.small 2, 1), (.small 5, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1201160329 7 [(.small 2, 3), (.small 3, 1), (.step 2087 5 [(.small 2, 1), (.small 7, 1), (.small 149, 1)], 1), (.step 23981 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 109, 1)], 1)],
  .step 1201240351 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 2669423 5 [(.small 2, 1), (.small 7, 2), (.step 27239 7 [(.small 2, 1), (.step 13619 2 [(.small 2, 1), (.small 11, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)], 1)],
  .step 1201320431 11 [(.small 2, 1), (.small 5, 1), (.step 120132043 2 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 241229 2 [(.small 2, 2), (.small 13, 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)], 1)],
  .step 1201400621 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.step 1225919 7 [(.small 2, 1), (.small 19, 1), (.step 32261 2 [(.small 2, 2), (.small 5, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1201480471 19 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 13349783 5 [(.small 2, 1), (.step 6674891 2 [(.small 2, 1), (.small 5, 1), (.small 19, 2), (.small 43, 2)], 1)], 1)],
  .step 1201560517 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.step 2567437 2 [(.small 2, 2), (.small 3, 1), (.step 213953 3 [(.small 2, 6), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)], 1)],
  .step 1201640611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)],
  .step 1201720627 3 [(.small 2, 1), (.small 3, 2), (.small 19, 2), (.small 173, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 1201800739 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 8708701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 1201880741 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 1018543 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 24251 6 [(.small 2, 1), (.small 5, 3), (.small 97, 1)], 1)], 1)],
  .step 1201960889 3 [(.small 2, 3), (.step 150245111 7 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 55441 38 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 1202040893 2 [(.small 2, 2), (.small 13, 2), (.small 163, 1), (.step 10909 2 [(.small 2, 2), (.small 3, 3), (.small 101, 1)], 1)],
  .step 1202120947 2 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 5471 7 [(.small 2, 1), (.small 5, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1202201027 2 [(.small 2, 1), (.small 13, 1), (.small 241, 1), (.step 191861 3 [(.small 2, 2), (.small 5, 1), (.small 53, 1), (.small 181, 1)], 1)],
  .step 1202281109 2 [(.small 2, 2), (.small 7, 1), (.small 37, 1), (.step 1160503 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 27631 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1202361331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 128047 3 [(.small 2, 1), (.small 3, 1), (.step 21341 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 97, 1)], 1)], 1)],
  .step 1202441347 2 [(.small 2, 1), (.small 3, 2), (.step 66802297 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 137, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 1202521361 3 [(.small 2, 4), (.small 5, 1), (.small 67, 1), (.step 224351 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 1202601443 2 [(.small 2, 1), (.small 7, 1), (.small 83, 1), (.step 1034941 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1202681509 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 14317637 2 [(.small 2, 2), (.small 73, 1), (.step 49033 10 [(.small 2, 3), (.small 3, 3), (.small 227, 1)], 1)], 1)],
  .step 1202761607 5 [(.small 2, 1), (.step 601380803 2 [(.small 2, 1), (.small 11, 1), (.small 113, 1), (.step 241907 2 [(.small 2, 1), (.small 7, 1), (.small 37, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 1202841697 10 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 4153 5 [(.small 2, 3), (.small 3, 1), (.small 173, 1)], 1)],
  .step 1202921803 2 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 12401 3 [(.small 2, 4), (.small 5, 2), (.small 31, 1)], 1)],
  .step 1203001883 2 [(.small 2, 1), (.step 601500941 2 [(.small 2, 2), (.small 5, 1), (.step 30075047 5 [(.small 2, 1), (.step 15037523 2 [(.small 2, 1), (.small 97, 1), (.step 77513 3 [(.small 2, 3), (.step 9689 3 [(.small 2, 3), (.small 7, 1), (.small 173, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1203082009 11 [(.small 2, 3), (.small 3, 1), (.step 50128417 5 [(.small 2, 5), (.small 3, 3), (.small 13, 1), (.step 4463 5 [(.small 2, 1), (.small 23, 1), (.small 97, 1)], 1)], 1)],
  .step 1203162113 3 [(.small 2, 10), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)],
  .step 1203242231 7 [(.small 2, 1), (.small 5, 1), (.small 137, 1), (.step 878279 19 [(.small 2, 1), (.small 23, 1), (.small 61, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1203322387 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28650533 2 [(.small 2, 2), (.step 7162633 5 [(.small 2, 3), (.small 3, 2), (.small 53, 1), (.step 1877 2 [(.small 2, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)], 1)]
]
private theorem block31_51 : Witnesses 60021 60085 := by
  exact certifyTable 60021 60085 data31_51 (by decide) (by decide) (by decide +kernel)

theorem window31part12 : Witnesses 59829 60085 := (combine (combine (combine block31_48 block31_49) block31_50) block31_51)
end Yamamura.Research.AdaptiveBandTwoCore
