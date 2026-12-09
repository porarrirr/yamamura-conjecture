module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_48 : List PrimeTree := [
  .step 622224011 6 [(.small 2, 1), (.small 5, 1), (.step 62222401 7 [(.small 2, 6), (.small 3, 2), (.small 5, 2), (.small 29, 1), (.small 149, 1)], 1)],
  .step 622281637 2 [(.small 2, 2), (.small 3, 3), (.step 5761867 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 67, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1)], 1)],
  .step 622339231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)],
  .step 622396883 2 [(.small 2, 1), (.small 23, 1), (.step 13530367 3 [(.small 2, 1), (.small 3, 2), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 2417 3 [(.small 2, 4), (.small 151, 1)], 1)], 1)],
  .step 622454479 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 37, 1), (.step 147571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4919 13 [(.small 2, 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 622512113 3 [(.small 2, 4), (.small 23, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 622569749 2 [(.small 2, 2), (.small 41, 1), (.small 71, 1), (.small 127, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 622627333 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 1789159 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 622684991 11 [(.small 2, 1), (.small 5, 1), (.step 5923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 47, 1)], 1), (.step 10513 7 [(.small 2, 4), (.small 3, 2), (.small 73, 1)], 1)],
  .step 622742579 2 [(.small 2, 1), (.small 29, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1), (.step 12983 5 [(.small 2, 1), (.step 6491 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 59, 1)], 1)], 1)],
  .step 622800307 2 [(.small 2, 1), (.small 3, 3), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 43853 2 [(.small 2, 2), (.small 19, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 622857923 2 [(.small 2, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1), (.step 378407 5 [(.small 2, 1), (.small 7, 1), (.small 151, 1), (.small 179, 1)], 1)],
  .step 622915493 2 [(.small 2, 2), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 121949 2 [(.small 2, 2), (.small 43, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 622973249 3 [(.small 2, 6), (.step 9733957 2 [(.small 2, 2), (.small 3, 1), (.step 811163 2 [(.small 2, 1), (.small 11, 1), (.step 36871 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 623030813 2 [(.small 2, 2), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 284749 7 [(.small 2, 2), (.small 3, 1), (.small 61, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 623088443 2 [(.small 2, 1), (.step 311544221 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 1198247 5 [(.small 2, 1), (.small 7, 2), (.step 12227 2 [(.small 2, 1), (.step 6113 3 [(.small 2, 5), (.small 191, 1)], 1)], 1)], 1)], 1)],
  .step 623146081 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.step 1298221 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 623203739 2 [(.small 2, 1), (.small 47, 1), (.small 107, 1), (.step 61961 3 [(.small 2, 3), (.small 5, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)], 1)],
  .step 623261369 3 [(.small 2, 3), (.small 59, 1), (.small 167, 1), (.step 7907 2 [(.small 2, 1), (.small 59, 1), (.small 67, 1)], 1)],
  .step 623319031 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 2308589 2 [(.small 2, 2), (.step 577147 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 2237 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 623376679 3 [(.small 2, 1), (.small 3, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1), (.step 87973 2 [(.small 2, 2), (.small 3, 1), (.step 7331 2 [(.small 2, 1), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 623434369 31 [(.small 2, 7), (.small 3, 1), (.small 239, 1), (.step 6793 10 [(.small 2, 3), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 623492003 2 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.small 43, 1), (.step 25261 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 623549737 5 [(.small 2, 3), (.small 3, 2), (.step 8660413 5 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 53, 1), (.small 89, 1)], 1)],
  .step 623607343 3 [(.small 2, 1), (.small 3, 1), (.small 71, 1), (.small 107, 1), (.step 13681 22 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 19, 1)], 1)],
  .step 623665013 2 [(.small 2, 2), (.small 229, 1), (.step 680857 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 623722699 2 [(.small 2, 1), (.small 3, 2), (.small 67, 1), (.step 517183 3 [(.small 2, 1), (.small 3, 1), (.step 86197 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 623780389 6 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.small 11, 1), (.small 17, 1), (.small 31, 1), (.small 61, 1)],
  .step 623838067 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 2417977 5 [(.small 2, 3), (.small 3, 2), (.small 11, 1), (.small 43, 1), (.small 71, 1)], 1)],
  .step 623895737 3 [(.small 2, 3), (.small 59, 1), (.step 1321813 2 [(.small 2, 2), (.small 3, 3), (.step 12239 13 [(.small 2, 1), (.small 29, 1), (.small 211, 1)], 1)], 1)],
  .step 623953439 7 [(.small 2, 1), (.small 59, 1), (.step 5287741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 88129 11 [(.small 2, 6), (.small 3, 4), (.small 17, 1)], 1)], 1)],
  .step 624011123 5 [(.small 2, 1), (.small 7, 1), (.step 44572223 5 [(.small 2, 1), (.step 22286111 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 103, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)]
]
private theorem block30_48 : Witnesses 43205 43269 := by
  exact certifyTable 43205 43269 data30_48 (by decide) (by decide) (by decide +kernel)

private def data30_49 : List PrimeTree := [
  .step 624068849 3 [(.small 2, 4), (.small 13, 1), (.step 3000331 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 37, 1), (.small 53, 1)], 1)],
  .step 624126499 2 [(.small 2, 1), (.small 3, 1), (.small 191, 1), (.step 544613 3 [(.small 2, 2), (.small 17, 1), (.step 8009 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 624184229 2 [(.small 2, 2), (.small 37, 1), (.step 4217461 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 5407 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 53, 1)], 1)], 1)],
  .step 624241997 2 [(.small 2, 2), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 82267 2 [(.small 2, 1), (.small 3, 1), (.step 13711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 624299581 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 150797 2 [(.small 2, 2), (.step 37699 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.small 103, 1)], 1)], 1)],
  .step 624357289 7 [(.small 2, 3), (.small 3, 3), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1), (.step 1913 3 [(.small 2, 3), (.small 239, 1)], 1)],
  .step 624415003 5 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 954763 5 [(.small 2, 1), (.small 3, 1), (.small 227, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 624472909 6 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)],
  .step 624530447 5 [(.small 2, 1), (.step 6203 2 [(.small 2, 1), (.small 7, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 50341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 624588163 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2557 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1)], 1), (.step 3701 2 [(.small 2, 2), (.small 5, 2), (.small 37, 1)], 1)],
  .step 624645997 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 4004141 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 37, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 624703601 3 [(.small 2, 4), (.small 5, 2), (.step 1561759 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 23663 5 [(.small 2, 1), (.step 11831 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 624761419 2 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 1254541 13 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.small 103, 1)], 1)],
  .step 624819079 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 2670167 5 [(.small 2, 1), (.small 41, 1), (.step 32563 2 [(.small 2, 1), (.small 3, 5), (.small 67, 1)], 1)], 1)],
  .step 624876767 5 [(.small 2, 1), (.step 312438383 5 [(.small 2, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 171481 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 624934481 3 [(.small 2, 4), (.small 5, 1), (.small 43, 1), (.step 181667 2 [(.small 2, 1), (.step 90833 3 [(.small 2, 4), (.small 7, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 624992227 3 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.step 1318549 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1427 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1)], 1)], 1)],
  .step 625049939 2 [(.small 2, 1), (.small 103, 1), (.small 167, 1), (.step 18169 11 [(.small 2, 3), (.small 3, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 625107757 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 211, 1), (.step 2713 5 [(.small 2, 3), (.small 3, 1), (.small 113, 1)], 1)],
  .step 625165477 6 [(.small 2, 2), (.small 3, 1), (.small 13, 2), (.small 43, 1), (.small 67, 1), (.small 107, 1)],
  .step 625223213 2 [(.small 2, 2), (.small 17, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 26497 5 [(.small 2, 7), (.small 3, 2), (.small 23, 1)], 1)],
  .step 625280923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 18869 2 [(.small 2, 2), (.small 53, 1), (.small 89, 1)], 1)],
  .step 625338751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 4), (.small 103, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 625396439 13 [(.small 2, 1), (.small 19, 1), (.small 109, 1), (.step 150989 2 [(.small 2, 2), (.step 37747 3 [(.small 2, 1), (.small 3, 4), (.small 233, 1)], 1)], 1)],
  .step 625454201 3 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.step 446753 3 [(.small 2, 5), (.small 23, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 625511947 3 [(.small 2, 1), (.small 3, 1), (.step 8971 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 11621 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 83, 1)], 1)],
  .step 625569683 2 [(.small 2, 1), (.step 14561 6 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 21481 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 179, 1)], 1)],
  .step 625627493 5 [(.small 2, 2), (.small 7, 2), (.small 31, 1), (.step 102967 3 [(.small 2, 1), (.small 3, 1), (.small 131, 2)], 1)],
  .step 625685233 7 [(.small 2, 4), (.small 3, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 20147 6 [(.small 2, 1), (.small 7, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)],
  .step 625743011 2 [(.small 2, 1), (.small 5, 1), (.step 62574301 7 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 251, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 625800863 5 [(.small 2, 1), (.step 312900431 17 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 1078967 5 [(.small 2, 1), (.small 7, 1), (.step 77069 2 [(.small 2, 2), (.step 19267 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 625858531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1), (.step 2213 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1)], 1)]
]
private theorem block30_49 : Witnesses 43269 43333 := by
  exact certifyTable 43269 43333 data30_49 (by decide) (by decide) (by decide +kernel)

private def data30_50 : List PrimeTree := [
  .step 625916321 3 [(.small 2, 5), (.small 5, 1), (.step 3911977 5 [(.small 2, 3), (.small 3, 4), (.step 6037 5 [(.small 2, 2), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 625974121 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 5011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1)], 1)],
  .step 626031863 5 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 435349 2 [(.small 2, 2), (.small 3, 3), (.small 29, 1), (.small 139, 1)], 1)],
  .step 626089661 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)],
  .step 626147441 3 [(.small 2, 4), (.small 5, 1), (.step 7826843 2 [(.small 2, 1), (.step 3913421 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 27953 3 [(.small 2, 4), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)], 1)], 1)], 1)],
  .step 626205221 2 [(.small 2, 2), (.small 5, 1), (.step 3719 7 [(.small 2, 1), (.small 11, 1), (.small 13, 2)], 1), (.step 8419 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 61, 1)], 1)],
  .step 626263019 2 [(.small 2, 1), (.step 313131509 2 [(.small 2, 2), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1), (.step 23629 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 179, 1)], 1)], 1)],
  .step 626320823 5 [(.small 2, 1), (.small 53, 1), (.small 83, 1), (.small 257, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)]
]
private theorem block30_50 : Witnesses 43333 43349 := by
  exact certifyTable 43333 43349 data30_50 (by decide) (by decide) (by decide +kernel)

theorem window30part12 : Witnesses 43205 43349 := (combine (combine block30_48 block30_49) block30_50)
end Yamamura.Research.AdaptiveBandTwoCore
