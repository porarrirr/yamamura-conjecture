module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_16 : List PrimeTree := [
  .step 564632923 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 48533 2 [(.small 2, 2), (.small 11, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 564687803 2 [(.small 2, 1), (.small 7, 1), (.step 40334843 2 [(.small 2, 1), (.small 167, 1), (.step 120763 2 [(.small 2, 1), (.small 3, 2), (.step 6709 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 564742811 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 31, 1), (.step 62819 2 [(.small 2, 1), (.small 7, 2), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 564797537 3 [(.small 2, 5), (.small 61, 1), (.step 289343 5 [(.small 2, 1), (.step 144671 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.small 37, 1)], 1)], 1)],
  .step 564852467 2 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 637531 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 564907367 5 [(.small 2, 1), (.step 1997 2 [(.small 2, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1), (.step 141439 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 564962201 6 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.step 256801 7 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 107, 1)], 1)],
  .step 565017223 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1), (.step 39451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 565071979 2 [(.small 2, 1), (.small 3, 1), (.step 94178663 5 [(.small 2, 1), (.small 101, 1), (.small 191, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 565126883 2 [(.small 2, 1), (.small 23, 1), (.step 12285367 5 [(.small 2, 1), (.small 3, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)],
  .step 565181819 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1), (.step 176509 10 [(.small 2, 2), (.small 3, 2), (.step 4903 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 43, 1)], 1)], 1)],
  .step 565236787 2 [(.small 2, 1), (.small 3, 1), (.step 94206131 2 [(.small 2, 1), (.small 5, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 9067 3 [(.small 2, 1), (.small 3, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 565291609 17 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 146297 3 [(.small 2, 3), (.step 18287 5 [(.small 2, 1), (.small 41, 1), (.small 223, 1)], 1)], 1)],
  .step 565346521 31 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 19, 1), (.step 27551 17 [(.small 2, 1), (.small 5, 2), (.small 19, 1), (.small 29, 1)], 1)],
  .step 565401427 2 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 478343 5 [(.small 2, 1), (.step 239171 2 [(.small 2, 1), (.small 5, 1), (.step 23917 2 [(.small 2, 2), (.small 3, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)], 1)],
  .step 565456343 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 546863 5 [(.small 2, 1), (.small 127, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 565511263 3 [(.small 2, 1), (.small 3, 1), (.step 94251877 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 37, 1), (.step 12487 3 [(.small 2, 1), (.small 3, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 565566193 5 [(.small 2, 4), (.small 3, 3), (.step 1309181 2 [(.small 2, 2), (.small 5, 1), (.small 67, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)],
  .step 565621181 2 [(.small 2, 2), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 49529 3 [(.small 2, 3), (.small 41, 1), (.small 151, 1)], 1)],
  .step 565676077 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 292793 3 [(.small 2, 3), (.step 36599 19 [(.small 2, 1), (.small 29, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 565731041 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.step 505117 2 [(.small 2, 2), (.small 3, 4), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 565785943 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 5546921 6 [(.small 2, 3), (.small 5, 1), (.small 101, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 565840829 2 [(.small 2, 2), (.small 7, 2), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 4679 11 [(.small 2, 1), (.step 2339 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1)], 1)], 1)],
  .step 565895777 3 [(.small 2, 5), (.small 41, 1), (.small 181, 1), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 565950703 5 [(.small 2, 1), (.small 3, 1), (.step 7621 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 127, 1)], 1), (.step 12377 6 [(.small 2, 3), (.small 7, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 566005639 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1), (.step 5297 3 [(.small 2, 4), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 566060783 5 [(.small 2, 1), (.small 7, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 44383 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 566115533 2 [(.small 2, 2), (.small 211, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 566170459 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 18143 5 [(.small 2, 1), (.small 47, 1), (.small 193, 1)], 1)],
  .step 566225437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 127, 1), (.step 53077 2 [(.small 2, 2), (.small 3, 1), (.step 4423 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 67, 1)], 1)], 1)],
  .step 566280391 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 29, 1), (.step 50069 2 [(.small 2, 2), (.step 12517 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 149, 1)], 1)], 1)],
  .step 566335411 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1), (.step 113041 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 157, 1)], 1)]
]
private theorem block30_16 : Witnesses 41157 41221 := by
  exact certifyTable 41157 41221 data30_16 (by decide) (by decide) (by decide +kernel)

private def data30_17 : List PrimeTree := [
  .step 566390291 2 [(.small 2, 1), (.small 5, 1), (.small 131, 1), (.step 432359 7 [(.small 2, 1), (.step 216179 2 [(.small 2, 1), (.step 108089 6 [(.small 2, 3), (.small 59, 1), (.small 229, 1)], 1)], 1)], 1)],
  .step 566445251 2 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 173, 1), (.step 1871 14 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 566500247 10 [(.small 2, 1), (.small 13, 1), (.step 21788471 22 [(.small 2, 1), (.small 5, 1), (.small 11, 3), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 566555191 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.small 73, 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)],
  .step 566610241 11 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 84317 2 [(.small 2, 2), (.small 107, 1), (.small 197, 1)], 1)],
  .step 566665123 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 4106269 2 [(.small 2, 2), (.small 3, 3), (.small 193, 1), (.small 197, 1)], 1)],
  .step 566720113 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 1686667 3 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 566775133 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.step 55763 2 [(.small 2, 1), (.small 7, 2), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 566830067 2 [(.small 2, 1), (.small 11, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 3821 3 [(.small 2, 2), (.small 5, 1), (.small 191, 1)], 1)],
  .step 566885047 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 1038251 2 [(.small 2, 1), (.small 5, 3), (.step 4153 5 [(.small 2, 3), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 566940229 2 [(.small 2, 2), (.small 3, 1), (.small 131, 1), (.step 360649 17 [(.small 2, 3), (.small 3, 2), (.step 5009 3 [(.small 2, 4), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 566995019 2 [(.small 2, 1), (.small 103, 1), (.step 2752403 2 [(.small 2, 1), (.small 17, 1), (.step 80953 7 [(.small 2, 3), (.small 3, 1), (.step 3373 5 [(.small 2, 2), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 567050177 3 [(.small 2, 6), (.small 7, 1), (.small 11, 1), (.step 115067 2 [(.small 2, 1), (.small 7, 1), (.step 8219 2 [(.small 2, 1), (.small 7, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 567105013 2 [(.small 2, 2), (.small 3, 2), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 4261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)],
  .step 567160021 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 450127 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 567215009 3 [(.small 2, 5), (.small 197, 1), (.step 89977 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 163, 1)], 1)],
  .step 567270013 6 [(.small 2, 2), (.small 3, 1), (.step 47272501 22 [(.small 2, 2), (.small 3, 2), (.small 5, 4), (.small 11, 1), (.small 191, 1)], 1)],
  .step 567325013 2 [(.small 2, 2), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 306331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 10211 6 [(.small 2, 1), (.small 5, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 567380131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1), (.step 6709 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 567435217 10 [(.small 2, 4), (.small 3, 1), (.step 11821567 3 [(.small 2, 1), (.small 3, 1), (.step 1970261 2 [(.small 2, 2), (.small 5, 1), (.small 29, 1), (.small 43, 1), (.small 79, 1)], 1)], 1)],
  .step 567490087 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 1370749 2 [(.small 2, 2), (.small 3, 1), (.step 114229 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.small 167, 1)], 1)], 1)],
  .step 567545081 3 [(.small 2, 3), (.small 5, 1), (.small 29, 1), (.step 489263 5 [(.small 2, 1), (.small 223, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)],
  .step 567600079 3 [(.small 2, 1), (.small 3, 1), (.step 3229 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1), (.step 29297 3 [(.small 2, 4), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 567655181 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)],
  .step 567710137 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 53, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)],
  .step 567765151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 17, 1), (.small 53, 1), (.step 4201 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1)],
  .step 567820219 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13519529 3 [(.small 2, 3), (.small 11, 1), (.small 67, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1)], 1)],
  .step 567875489 3 [(.small 2, 5), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 31079 11 [(.small 2, 1), (.small 41, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 567930269 2 [(.small 2, 2), (.step 6709 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1), (.step 21163 2 [(.small 2, 1), (.small 3, 1), (.step 3527 5 [(.small 2, 1), (.small 41, 1), (.small 43, 1)], 1)], 1)],
  .step 567985289 15 [(.small 2, 3), (.small 13, 1), (.step 5461397 2 [(.small 2, 2), (.small 23, 2), (.small 29, 1), (.small 89, 1)], 1)],
  .step 568040401 14 [(.small 2, 4), (.small 3, 2), (.small 5, 2), (.small 29, 1), (.step 5441 3 [(.small 2, 6), (.small 5, 1), (.small 17, 1)], 1)],
  .step 568095397 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 4303753 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)]
]
private theorem block30_17 : Witnesses 41221 41285 := by
  exact certifyTable 41221 41285 data30_17 (by decide) (by decide) (by decide +kernel)

private def data30_18 : List PrimeTree := [
  .step 568150463 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 61, 1), (.small 79, 1), (.small 233, 1)],
  .step 568205509 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 3642343 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 29, 1), (.small 173, 1)], 1)],
  .step 568260551 19 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.small 47, 1), (.small 89, 1)],
  .step 568315609 23 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.small 83, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)],
  .step 568370683 2 [(.small 2, 1), (.small 3, 7), (.small 11, 1), (.step 11813 2 [(.small 2, 2), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 568425743 5 [(.small 2, 1), (.small 53, 1), (.small 73, 1), (.step 73459 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 53, 1)], 1)],
  .step 568480751 11 [(.small 2, 1), (.small 5, 3), (.step 2273923 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 18047 5 [(.small 2, 1), (.small 7, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 568535831 13 [(.small 2, 1), (.small 5, 1), (.step 56853583 3 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 74611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 568590899 2 [(.small 2, 1), (.small 139, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 5573 2 [(.small 2, 2), (.small 7, 1), (.small 199, 1)], 1)],
  .step 568646011 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.small 97, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 568701019 2 [(.small 2, 1), (.small 3, 2), (.step 31594501 2 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.small 7, 1), (.small 17, 1), (.small 59, 1)], 1)],
  .step 568756087 3 [(.small 2, 1), (.small 3, 1), (.step 2837 2 [(.small 2, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1), (.step 33413 2 [(.small 2, 2), (.step 8353 5 [(.small 2, 5), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 568811261 3 [(.small 2, 2), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 105727 6 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 568866253 2 [(.small 2, 2), (.small 3, 1), (.step 47405521 13 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 17, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 568921363 2 [(.small 2, 1), (.small 3, 1), (.small 29, 2), (.small 31, 1), (.step 3637 2 [(.small 2, 2), (.small 3, 2), (.small 101, 1)], 1)],
  .step 568976437 15 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.step 322549 2 [(.small 2, 2), (.small 3, 1), (.step 26879 13 [(.small 2, 1), (.small 89, 1), (.small 151, 1)], 1)], 1)],
  .step 569031539 2 [(.small 2, 1), (.small 41, 1), (.small 47, 1), (.step 147647 5 [(.small 2, 1), (.step 73823 5 [(.small 2, 1), (.small 7, 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)], 1)],
  .step 569086607 5 [(.small 2, 1), (.small 11, 1), (.step 25867573 5 [(.small 2, 2), (.small 3, 1), (.small 71, 1), (.small 97, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 569141687 5 [(.small 2, 1), (.step 2663 5 [(.small 2, 1), (.small 11, 3)], 1), (.step 106861 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 137, 1)], 1)],
  .step 569196779 2 [(.small 2, 1), (.small 23, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 9907 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 127, 1)], 1)],
  .step 569251889 3 [(.small 2, 4), (.small 43, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 569306987 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1), (.step 271357 5 [(.small 2, 2), (.small 3, 1), (.step 22613 2 [(.small 2, 2), (.step 5653 5 [(.small 2, 2), (.small 3, 2), (.small 157, 1)], 1)], 1)], 1)],
  .step 569362163 2 [(.small 2, 1), (.small 29, 1), (.small 41, 1), (.step 239429 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 569417203 2 [(.small 2, 1), (.small 3, 4), (.small 229, 1), (.step 15349 2 [(.small 2, 2), (.small 3, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 569472301 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 632747 2 [(.small 2, 1), (.step 316373 2 [(.small 2, 2), (.small 7, 1), (.step 11299 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)], 1)],
  .step 569527447 3 [(.small 2, 1), (.small 3, 1), (.step 94921241 3 [(.small 2, 3), (.small 5, 1), (.small 239, 1), (.step 9929 3 [(.small 2, 3), (.small 17, 1), (.small 73, 1)], 1)], 1)],
  .step 569582543 5 [(.small 2, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 634279 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 569637737 3 [(.small 2, 3), (.small 89, 1), (.step 800053 6 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.small 19, 1), (.small 29, 1)], 1)],
  .step 569692787 2 [(.small 2, 1), (.small 13, 1), (.small 41, 1), (.small 61, 1), (.step 8761 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 73, 1)], 1)],
  .step 569747887 6 [(.small 2, 1), (.small 3, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 182261 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 569803151 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 23, 1), (.step 70783 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 251, 1)], 1)],
  .step 569858153 3 [(.small 2, 3), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 45691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)]
]
private theorem block30_18 : Witnesses 41285 41349 := by
  exact certifyTable 41285 41349 data30_18 (by decide) (by decide) (by decide +kernel)

private def data30_19 : List PrimeTree := [
  .step 569913431 29 [(.small 2, 1), (.small 5, 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1), (.step 34147 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 569968409 3 [(.small 2, 3), (.step 71246051 6 [(.small 2, 1), (.small 5, 2), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 570023539 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 67, 1), (.step 202567 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 13, 1), (.small 53, 1)], 1)],
  .step 570078701 2 [(.small 2, 2), (.small 5, 2), (.small 97, 1), (.step 58771 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 570133961 6 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)],
  .step 570189041 3 [(.small 2, 4), (.small 5, 1), (.step 7127363 2 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.small 61, 1), (.small 113, 1)], 1)],
  .step 570244117 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 3655411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 19, 1), (.small 53, 1)], 1)],
  .step 570299291 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5184539 2 [(.small 2, 1), (.step 2592269 2 [(.small 2, 2), (.small 7, 1), (.step 92581 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)], 1)], 1)],
  .step 570354419 2 [(.small 2, 1), (.small 149, 1), (.step 1913941 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 3), (.small 31, 1)], 1)],
  .step 570409751 7 [(.small 2, 1), (.small 5, 3), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 6217 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 37, 1)], 1)],
  .step 570464747 2 [(.small 2, 1), (.small 43, 1), (.small 59, 1), (.step 112429 6 [(.small 2, 2), (.small 3, 4), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 570519883 2 [(.small 2, 1), (.small 3, 3), (.step 10565183 5 [(.small 2, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 4679 11 [(.small 2, 1), (.step 2339 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1)], 1)], 1)], 1)],
  .step 570575077 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 37, 1), (.small 59, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 570630283 2 [(.small 2, 1), (.small 3, 1), (.step 95105047 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 689167 5 [(.small 2, 1), (.small 3, 2), (.step 38287 7 [(.small 2, 1), (.small 3, 3), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)], 1)],
  .step 570685391 19 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 10831 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 2)], 1)],
  .step 570740551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 3804937 10 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 61, 1), (.small 113, 1)], 1)],
  .step 570795749 2 [(.small 2, 2), (.small 29, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1), (.step 4231 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1)], 1)],
  .step 570850927 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 83, 1), (.small 103, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)],
  .step 570906079 6 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 2571649 7 [(.small 2, 7), (.small 3, 1), (.small 37, 1), (.small 181, 1)], 1)],
  .step 570961427 2 [(.small 2, 1), (.small 7, 2), (.step 5826137 3 [(.small 2, 3), (.step 728267 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 4729 17 [(.small 2, 3), (.small 3, 1), (.small 197, 1)], 1)], 1)], 1)],
  .step 571016461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1359563 2 [(.small 2, 1), (.step 679781 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 571071671 7 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 7237 2 [(.small 2, 2), (.small 3, 3), (.small 67, 1)], 1)],
  .step 571126867 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 79, 1), (.step 70877 2 [(.small 2, 2), (.small 13, 1), (.small 29, 1), (.small 47, 1)], 1)],
  .step 571182049 19 [(.small 2, 5), (.small 3, 2), (.small 17, 1), (.step 116663 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 571237259 2 [(.small 2, 1), (.step 12893 3 [(.small 2, 2), (.small 11, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 22153 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 71, 1)], 1)],
  .step 571292411 6 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1), (.step 102199 11 [(.small 2, 1), (.small 3, 1), (.step 17033 3 [(.small 2, 3), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 571347619 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 3089 3 [(.small 2, 4), (.small 193, 1)], 1)],
  .step 571402837 7 [(.small 2, 2), (.small 3, 5), (.step 587863 10 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 571458091 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 127, 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)],
  .step 571513219 2 [(.small 2, 1), (.small 3, 1), (.step 95252203 2 [(.small 2, 1), (.small 3, 2), (.step 5291789 2 [(.small 2, 2), (.small 41, 2), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 571568447 5 [(.small 2, 1), (.small 23, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 11959 3 [(.small 2, 1), (.small 3, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 571623643 3 [(.small 2, 1), (.small 3, 4), (.step 3528541 23 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 19603 2 [(.small 2, 1), (.small 3, 4), (.small 11, 2)], 1)], 1)]
]
private theorem block30_19 : Witnesses 41349 41413 := by
  exact certifyTable 41349 41413 data30_19 (by decide) (by decide) (by decide +kernel)

theorem window30part4 : Witnesses 41157 41413 := (combine (combine (combine block30_16 block30_17) block30_18) block30_19)
end Yamamura.Research.AdaptiveBandTwoCore
