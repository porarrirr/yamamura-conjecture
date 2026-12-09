module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_8 : List PrimeTree := [
  .step 1093246159 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 3437881 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 28649 3 [(.small 2, 3), (.step 3581 2 [(.small 2, 2), (.small 5, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 1093322537 3 [(.small 2, 3), (.small 181, 1), (.step 755057 3 [(.small 2, 4), (.small 41, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 1093398857 3 [(.small 2, 3), (.small 11, 1), (.small 59, 1), (.small 197, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 1093475219 2 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.small 173, 1), (.step 9907 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 127, 1)], 1)],
  .step 1093551587 2 [(.small 2, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1377269 2 [(.small 2, 2), (.small 29, 1), (.small 31, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1093627999 3 [(.small 2, 1), (.small 3, 2), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 160309 6 [(.small 2, 2), (.small 3, 2), (.small 61, 1), (.small 73, 1)], 1)],
  .step 1093704373 5 [(.small 2, 2), (.small 3, 2), (.small 19, 2), (.small 23, 1), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1)],
  .step 1093780703 5 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)],
  .step 1093857101 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 1562653 14 [(.small 2, 2), (.small 3, 4), (.small 7, 1), (.small 13, 1), (.small 53, 1)], 1)],
  .step 1093933499 2 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 3397309 2 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.step 3181 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 1094009953 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 113, 1), (.step 14407 19 [(.small 2, 1), (.small 3, 1), (.small 7, 4)], 1)],
  .step 1094086249 17 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)],
  .step 1094162749 10 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 1860821 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1094239019 2 [(.small 2, 1), (.small 251, 1), (.step 2179759 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 51899 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1094315473 5 [(.small 2, 4), (.small 3, 2), (.step 7599413 2 [(.small 2, 2), (.small 199, 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)],
  .step 1094391833 3 [(.small 2, 3), (.small 193, 1), (.step 708803 2 [(.small 2, 1), (.step 354401 3 [(.small 2, 5), (.small 5, 2), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1094468209 11 [(.small 2, 4), (.small 3, 1), (.small 139, 1), (.step 164039 7 [(.small 2, 1), (.small 7, 1), (.step 11717 2 [(.small 2, 2), (.small 29, 1), (.small 101, 1)], 1)], 1)],
  .step 1094544611 2 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 9851 2 [(.small 2, 1), (.small 5, 2), (.small 197, 1)], 1)],
  .step 1094621051 2 [(.small 2, 1), (.small 5, 2), (.small 149, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 1094697479 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 221509 11 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1094773831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.small 241, 1), (.step 2857 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1094850259 2 [(.small 2, 1), (.small 3, 1), (.step 182475043 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 97, 1), (.step 18443 2 [(.small 2, 1), (.step 9221 2 [(.small 2, 2), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1094926741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 31627 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 251, 1)], 1)],
  .step 1095003157 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1), (.step 2707 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 1095079499 2 [(.small 2, 1), (.small 29, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1), (.step 5323 5 [(.small 2, 1), (.small 3, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1095155927 5 [(.small 2, 1), (.step 17107 3 [(.small 2, 1), (.small 3, 1), (.step 2851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1)], 1)], 1), (.step 32009 3 [(.small 2, 3), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)], 1)],
  .step 1095232373 2 [(.small 2, 2), (.small 13, 1), (.small 103, 1), (.step 204487 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1), (.small 197, 1)], 1)],
  .step 1095308803 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 31, 1), (.small 61, 1), (.step 4597 5 [(.small 2, 2), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1095385289 3 [(.small 2, 3), (.step 136923161 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.step 311189 2 [(.small 2, 2), (.step 77797 5 [(.small 2, 2), (.small 3, 2), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 1095461659 2 [(.small 2, 1), (.small 3, 4), (.small 67, 1), (.step 100927 3 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 89, 1)], 1)],
  .step 1095538151 11 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 157, 1), (.step 19937 3 [(.small 2, 5), (.small 7, 1), (.small 89, 1)], 1)],
  .step 1095614543 5 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)]
]
private theorem block31_8 : Witnesses 57269 57333 := by
  exact certifyTable 57269 57333 data31_8 (by decide) (by decide) (by decide +kernel)

private def data31_9 : List PrimeTree := [
  .step 1095690971 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 31, 1), (.small 41, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1095767417 3 [(.small 2, 3), (.small 31, 1), (.step 4418417 3 [(.small 2, 4), (.step 276151 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 1095843913 7 [(.small 2, 3), (.small 3, 1), (.small 251, 1), (.step 181913 3 [(.small 2, 3), (.step 22739 2 [(.small 2, 1), (.step 11369 3 [(.small 2, 3), (.small 7, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1095920381 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 83, 1), (.step 34747 2 [(.small 2, 1), (.small 3, 1), (.step 5791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)],
  .step 1095996929 3 [(.small 2, 9), (.small 13, 1), (.step 164663 5 [(.small 2, 1), (.small 17, 1), (.small 29, 1), (.small 167, 1)], 1)],
  .step 1096073233 5 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)],
  .step 1096149683 2 [(.small 2, 1), (.step 548074841 3 [(.small 2, 3), (.small 5, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 11701 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 13, 1)], 1)], 1)],
  .step 1096226171 14 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 8432509 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 14341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 239, 1)], 1)], 1)],
  .step 1096302607 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 62297 3 [(.small 2, 3), (.small 13, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 1096379087 5 [(.small 2, 1), (.small 11, 1), (.small 131, 1), (.step 380423 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 1096455551 7 [(.small 2, 1), (.small 5, 2), (.small 179, 1), (.step 122509 6 [(.small 2, 2), (.small 3, 2), (.small 41, 1), (.small 83, 1)], 1)],
  .step 1096532029 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 19, 1), (.small 181, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 1096608683 2 [(.small 2, 1), (.small 13, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 150097 5 [(.small 2, 4), (.small 3, 1), (.small 53, 1), (.small 59, 1)], 1)],
  .step 1096684993 7 [(.small 2, 6), (.small 3, 2), (.small 13, 1), (.small 167, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)],
  .step 1096761487 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 193, 1), (.step 41179 3 [(.small 2, 1), (.small 3, 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)], 1)],
  .step 1096837993 10 [(.small 2, 3), (.small 3, 2), (.small 173, 2), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)],
  .step 1096914421 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 290189 2 [(.small 2, 2), (.step 72547 2 [(.small 2, 1), (.small 3, 1), (.small 107, 1), (.small 113, 1)], 1)], 1)],
  .step 1096990903 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 8706277 5 [(.small 2, 2), (.small 3, 2), (.small 59, 1), (.step 4099 2 [(.small 2, 1), (.small 3, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1097067407 5 [(.small 2, 1), (.step 20353 5 [(.small 2, 7), (.small 3, 1), (.small 53, 1)], 1), (.step 26951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 2), (.small 11, 1)], 1)],
  .step 1097143903 5 [(.small 2, 1), (.small 3, 2), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 16487 5 [(.small 2, 1), (.step 8243 2 [(.small 2, 1), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 1097220401 3 [(.small 2, 4), (.small 5, 2), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 4673 3 [(.small 2, 6), (.small 73, 1)], 1)],
  .step 1097296913 3 [(.small 2, 4), (.step 68581057 7 [(.small 2, 6), (.small 3, 1), (.small 29, 1), (.small 109, 1), (.small 113, 1)], 1)],
  .step 1097373413 2 [(.small 2, 2), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 587459 2 [(.small 2, 1), (.step 293729 3 [(.small 2, 5), (.small 67, 1), (.small 137, 1)], 1)], 1)],
  .step 1097449921 17 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 54437 2 [(.small 2, 2), (.small 31, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1097526407 5 [(.small 2, 1), (.step 548763203 2 [(.small 2, 1), (.small 13, 1), (.step 21106277 2 [(.small 2, 2), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 20063 5 [(.small 2, 1), (.small 7, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)], 1)], 1)],
  .step 1097602921 17 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 251, 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1097679431 17 [(.small 2, 1), (.small 5, 1), (.step 4153 5 [(.small 2, 3), (.small 3, 1), (.small 173, 1)], 1), (.step 26431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1097755933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 157, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 1097832467 2 [(.small 2, 1), (.step 15569 3 [(.small 2, 4), (.small 7, 1), (.small 139, 1)], 1), (.step 35257 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 113, 1)], 1)],
  .step 1097908963 2 [(.small 2, 1), (.small 3, 1), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1), (.step 62903 5 [(.small 2, 1), (.small 7, 1), (.step 4493 2 [(.small 2, 2), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1097985491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 825553 5 [(.small 2, 4), (.small 3, 4), (.small 7, 2), (.small 13, 1)], 1)],
  .step 1098062023 7 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 17609 3 [(.small 2, 3), (.small 31, 1), (.small 71, 1)], 1)]
]
private theorem block31_9 : Witnesses 57333 57397 := by
  exact certifyTable 57333 57397 data31_9 (by decide) (by decide) (by decide +kernel)

private def data31_10 : List PrimeTree := [
  .step 1098138557 2 [(.small 2, 2), (.step 274534639 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1), (.small 97, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 1098215089 7 [(.small 2, 4), (.small 3, 1), (.step 22879481 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.small 23, 1), (.step 1913 3 [(.small 2, 3), (.small 239, 1)], 1)], 1)],
  .step 1098291673 5 [(.small 2, 3), (.small 3, 2), (.step 15254051 6 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 41, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)],
  .step 1098368153 3 [(.small 2, 3), (.small 7, 1), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1), (.step 8629 6 [(.small 2, 2), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 1098444679 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 4947949 2 [(.small 2, 2), (.small 3, 2), (.step 137443 2 [(.small 2, 1), (.small 3, 1), (.step 22907 5 [(.small 2, 1), (.small 13, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 1098521287 5 [(.small 2, 1), (.small 3, 1), (.step 183086881 35 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 67, 1), (.step 5693 2 [(.small 2, 2), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 1098597791 7 [(.small 2, 1), (.small 5, 1), (.step 109859779 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 53, 1), (.step 16451 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1098674431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 275357 2 [(.small 2, 2), (.small 23, 1), (.small 41, 1), (.small 73, 1)], 1)],
  .step 1098750899 2 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 2706283 5 [(.small 2, 1), (.small 3, 2), (.small 251, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 1098827459 2 [(.small 2, 1), (.small 29, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 67421 2 [(.small 2, 2), (.small 5, 1), (.step 3371 2 [(.small 2, 1), (.small 5, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1098903973 5 [(.small 2, 2), (.small 3, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 59119 3 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.small 167, 1)], 1)],
  .step 1098980527 6 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1), (.step 162523 2 [(.small 2, 1), (.small 3, 2), (.step 9029 2 [(.small 2, 2), (.small 37, 1), (.small 61, 1)], 1)], 1)],
  .step 1099057151 11 [(.small 2, 1), (.small 5, 2), (.step 21981143 5 [(.small 2, 1), (.small 199, 1), (.step 55229 2 [(.small 2, 2), (.step 13807 5 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1099133687 5 [(.small 2, 1), (.small 7, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1), (.step 48673 15 [(.small 2, 5), (.small 3, 2), (.small 13, 2)], 1)],
  .step 1099210339 2 [(.small 2, 1), (.small 3, 4), (.small 31, 1), (.small 47, 1), (.step 4657 15 [(.small 2, 4), (.small 3, 1), (.small 97, 1)], 1)],
  .step 1099286803 3 [(.small 2, 1), (.small 3, 7), (.step 251323 3 [(.small 2, 1), (.small 3, 1), (.step 41887 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 179, 1)], 1)], 1)],
  .step 1099363439 11 [(.small 2, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 1147561 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 73, 1), (.small 131, 1)], 1)],
  .step 1099439977 15 [(.small 2, 3), (.small 3, 1), (.small 199, 1), (.small 211, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)],
  .step 1099516559 11 [(.small 2, 1), (.small 7, 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1), (.step 34613 2 [(.small 2, 2), (.small 17, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 1099593109 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 1099669673 3 [(.small 2, 3), (.step 137458709 2 [(.small 2, 2), (.small 73, 1), (.step 470749 2 [(.small 2, 2), (.small 3, 1), (.step 39229 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)], 1)],
  .step 1099746259 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1), (.step 742069 2 [(.small 2, 2), (.small 3, 3), (.step 6871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 229, 1)], 1)], 1)],
  .step 1099822853 2 [(.small 2, 2), (.small 193, 1), (.small 199, 1), (.step 7159 3 [(.small 2, 1), (.small 3, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)],
  .step 1099899551 7 [(.small 2, 1), (.small 5, 2), (.small 19, 1), (.small 163, 1), (.step 7103 5 [(.small 2, 1), (.small 53, 1), (.small 67, 1)], 1)],
  .step 1099976011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 748283 2 [(.small 2, 1), (.small 23, 1), (.step 16267 3 [(.small 2, 1), (.small 3, 1), (.step 2711 7 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 1100052731 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 59753 5 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 97, 1)], 1)],
  .step 1100129357 2 [(.small 2, 2), (.small 89, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 1100205817 10 [(.small 2, 3), (.small 3, 1), (.small 97, 1), (.step 472597 2 [(.small 2, 2), (.small 3, 1), (.step 39383 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.small 97, 1)], 1)], 1)],
  .step 1100282429 2 [(.small 2, 2), (.small 7, 1), (.step 39295801 17 [(.small 2, 3), (.small 3, 3), (.small 5, 2), (.small 19, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1100359067 2 [(.small 2, 1), (.small 41, 2), (.small 137, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)],
  .step 1100435641 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 9170297 3 [(.small 2, 3), (.small 31, 1), (.small 103, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1100512241 3 [(.small 2, 4), (.small 5, 1), (.step 13756403 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.small 101, 1), (.small 151, 1)], 1)]
]
private theorem block31_10 : Witnesses 57397 57461 := by
  exact certifyTable 57397 57461 data31_10 (by decide) (by decide) (by decide +kernel)

private def data31_11 : List PrimeTree := [
  .step 1100588899 2 [(.small 2, 1), (.small 3, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1), (.step 94993 10 [(.small 2, 4), (.small 3, 1), (.step 1979 2 [(.small 2, 1), (.small 23, 1), (.small 43, 1)], 1)], 1)],
  .step 1100665463 5 [(.small 2, 1), (.small 13, 1), (.step 42333287 5 [(.small 2, 1), (.step 21166643 5 [(.small 2, 1), (.small 7, 1), (.small 73, 1), (.small 139, 1), (.small 149, 1)], 1)], 1)],
  .step 1100742127 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 8933 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 1100818723 2 [(.small 2, 1), (.small 3, 1), (.small 173, 1), (.step 1060519 6 [(.small 2, 1), (.small 3, 1), (.step 176753 3 [(.small 2, 4), (.step 11047 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 1100895371 2 [(.small 2, 1), (.small 5, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 100907 2 [(.small 2, 1), (.small 13, 1), (.step 3881 13 [(.small 2, 3), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 1100971987 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 568097 3 [(.small 2, 5), (.small 41, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1101048589 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.step 1799099 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1101125219 2 [(.small 2, 1), (.step 6971 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 41, 1)], 1), (.step 78979 3 [(.small 2, 1), (.small 3, 1), (.step 13163 2 [(.small 2, 1), (.step 6581 14 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1101201947 2 [(.small 2, 1), (.small 13, 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1), (.step 15121 11 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 1101278501 3 [(.small 2, 2), (.small 5, 3), (.small 7, 1), (.step 314651 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 1101355237 2 [(.small 2, 2), (.small 3, 2), (.step 30593201 3 [(.small 2, 4), (.small 5, 2), (.small 11, 1), (.small 17, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1101431777 3 [(.small 2, 5), (.small 137, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)],
  .step 1101508493 3 [(.small 2, 2), (.small 7, 1), (.small 31, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1), (.step 1447 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1)], 1)],
  .step 1101585071 11 [(.small 2, 1), (.small 5, 1), (.step 110158507 2 [(.small 2, 1), (.small 3, 2), (.small 47, 1), (.step 130211 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)],
  .step 1101661711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 53, 2), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)],
  .step 1101738383 5 [(.small 2, 1), (.small 71, 1), (.small 137, 1), (.step 56633 3 [(.small 2, 3), (.step 7079 7 [(.small 2, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 1101815021 3 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 1777121 6 [(.small 2, 5), (.small 5, 1), (.small 29, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1101891689 3 [(.small 2, 3), (.small 47, 1), (.step 2930563 2 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 61, 1), (.small 157, 1)], 1)],
  .step 1101968359 3 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 305593 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 107, 1)], 1)],
  .step 1102045039 3 [(.small 2, 1), (.small 3, 1), (.small 223, 1), (.step 823651 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 17, 2), (.small 19, 1)], 1)],
  .step 1102121689 17 [(.small 2, 3), (.small 3, 1), (.small 233, 1), (.step 197089 11 [(.small 2, 5), (.small 3, 1), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1)], 1)],
  .step 1102198429 6 [(.small 2, 2), (.small 3, 6), (.small 31, 1), (.small 89, 1), (.small 137, 1)],
  .step 1102275017 3 [(.small 2, 3), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)],
  .step 1102351729 7 [(.small 2, 4), (.small 3, 1), (.small 19, 1), (.small 23, 1), (.step 52553 3 [(.small 2, 3), (.step 6569 3 [(.small 2, 3), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 1102428373 6 [(.small 2, 2), (.small 3, 1), (.step 91869031 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 71, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 1102505113 7 [(.small 2, 3), (.small 3, 2), (.step 15312571 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 71, 1), (.small 79, 1)], 1)],
  .step 1102581841 17 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 89, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 1102658411 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 101, 1), (.step 6781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1)], 1)],
  .step 1102735147 5 [(.small 2, 1), (.small 3, 1), (.step 5189 2 [(.small 2, 2), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1), (.step 35419 2 [(.small 2, 1), (.small 3, 1), (.step 5903 5 [(.small 2, 1), (.small 13, 1), (.small 227, 1)], 1)], 1)],
  .step 1102811791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 132709 2 [(.small 2, 2), (.small 3, 1), (.step 11059 10 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 97, 1)], 1)], 1)],
  .step 1102888513 7 [(.small 2, 6), (.small 3, 2), (.small 11, 1), (.step 174067 2 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1102965197 2 [(.small 2, 2), (.step 275741299 7 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 53, 1), (.small 157, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)]
]
private theorem block31_11 : Witnesses 57461 57525 := by
  exact certifyTable 57461 57525 data31_11 (by decide) (by decide) (by decide +kernel)

theorem window31part2 : Witnesses 57269 57525 := (combine (combine (combine block31_8 block31_9) block31_10) block31_11)
end Yamamura.Research.AdaptiveBandTwoCore
