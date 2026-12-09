module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_20 : List PrimeTree := [
  .step 571678889 3 [(.small 2, 3), (.small 11, 1), (.step 6496351 17 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 23, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 571734083 2 [(.small 2, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 931163 2 [(.small 2, 1), (.step 465581 2 [(.small 2, 2), (.small 5, 1), (.step 23279 7 [(.small 2, 1), (.small 103, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 571789313 3 [(.small 2, 12), (.step 139597 2 [(.small 2, 2), (.small 3, 1), (.step 11633 3 [(.small 2, 4), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)],
  .step 571844599 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 67, 1), (.step 109423 3 [(.small 2, 1), (.small 3, 2), (.step 6079 17 [(.small 2, 1), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 571899751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 37, 2), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)],
  .step 571954979 6 [(.small 2, 1), (.small 7, 1), (.step 40853927 5 [(.small 2, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 53897 3 [(.small 2, 3), (.step 6737 3 [(.small 2, 4), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 572010287 5 [(.small 2, 1), (.small 127, 1), (.step 2252009 3 [(.small 2, 3), (.small 11, 1), (.small 157, 1), (.small 163, 1)], 1)],
  .step 572065477 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 2072701 13 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 2), (.small 47, 1)], 1)],
  .step 572120701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 29, 1), (.step 65761 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 137, 1)], 1)],
  .step 572175983 5 [(.small 2, 1), (.small 7, 1), (.small 59, 1), (.step 692707 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 16493 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 572231167 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 7336297 7 [(.small 2, 3), (.small 3, 2), (.small 11, 1), (.small 59, 1), (.small 157, 1)], 1)],
  .step 572286413 2 [(.small 2, 2), (.small 31, 1), (.small 71, 1), (.step 65003 5 [(.small 2, 1), (.small 7, 1), (.step 4643 5 [(.small 2, 1), (.small 11, 1), (.small 211, 1)], 1)], 1)],
  .step 572341667 2 [(.small 2, 1), (.small 13, 1), (.small 233, 1), (.step 94477 2 [(.small 2, 2), (.small 3, 1), (.step 7873 5 [(.small 2, 6), (.small 3, 1), (.small 41, 1)], 1)], 1)],
  .step 572396933 2 [(.small 2, 2), (.small 109, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 572452259 2 [(.small 2, 1), (.small 7, 1), (.small 53, 1), (.step 771499 10 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 13, 1), (.small 157, 1)], 1)],
  .step 572507479 11 [(.small 2, 1), (.small 3, 2), (.small 199, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)],
  .step 572562707 2 [(.small 2, 1), (.small 151, 1), (.step 1895903 5 [(.small 2, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 572617943 5 [(.small 2, 1), (.small 13, 1), (.small 227, 1), (.step 97021 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 2), (.small 11, 1)], 1)],
  .step 572673217 5 [(.small 2, 6), (.small 3, 1), (.step 2982673 13 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 572728561 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 2386369 7 [(.small 2, 6), (.small 3, 3), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 572783759 7 [(.small 2, 1), (.step 286391879 7 [(.small 2, 1), (.small 29, 1), (.step 4937791 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 572839019 2 [(.small 2, 1), (.small 19, 1), (.small 31, 1), (.step 486281 3 [(.small 2, 3), (.small 5, 1), (.step 12157 2 [(.small 2, 2), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 572894341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 26017 5 [(.small 2, 5), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 572949569 3 [(.small 2, 6), (.small 101, 1), (.small 151, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 573004877 2 [(.small 2, 2), (.step 8803 2 [(.small 2, 1), (.small 3, 3), (.small 163, 1)], 1), (.step 16273 7 [(.small 2, 4), (.small 3, 2), (.small 113, 1)], 1)],
  .step 573060127 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 3293449 7 [(.small 2, 3), (.small 3, 1), (.small 41, 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)],
  .step 573115451 2 [(.small 2, 1), (.small 5, 2), (.step 11462309 3 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 29, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 573170699 2 [(.small 2, 1), (.step 5867 5 [(.small 2, 1), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 48847 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 573226037 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 131113 5 [(.small 2, 3), (.small 3, 3), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 573281287 6 [(.small 2, 1), (.small 3, 1), (.step 95546881 21 [(.small 2, 9), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 573336601 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 101, 1), (.step 9461 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 573391883 2 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)]
]
private theorem block30_20 : Witnesses 41413 41477 := by
  exact certifyTable 41413 41477 data30_20 (by decide) (by decide) (by decide +kernel)

private def data30_21 : List PrimeTree := [
  .step 573447181 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1), (.step 6961 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)],
  .step 573502487 5 [(.small 2, 1), (.step 286751243 2 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 323647 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 167, 1)], 1)], 1)],
  .step 573557813 2 [(.small 2, 2), (.step 143389453 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 519527 7 [(.small 2, 1), (.small 7, 1), (.small 43, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 573613111 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 2), (.small 191, 1), (.small 227, 1)],
  .step 573668443 2 [(.small 2, 1), (.small 3, 2), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 70981 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 2)], 1)],
  .step 573723767 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 97, 1), (.small 193, 1), (.small 199, 1)],
  .step 573779069 2 [(.small 2, 2), (.small 23, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 11197 2 [(.small 2, 2), (.small 3, 2), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 573834389 2 [(.small 2, 2), (.small 17, 1), (.step 8438741 3 [(.small 2, 2), (.small 5, 1), (.small 61, 1), (.step 6917 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 573889807 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 573945011 2 [(.small 2, 1), (.small 5, 1), (.step 57394501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 83, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 574000363 21 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 61, 1), (.step 40213 6 [(.small 2, 2), (.small 3, 2), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)],
  .step 574055681 3 [(.small 2, 8), (.small 5, 1), (.small 11, 1), (.step 40771 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 151, 1)], 1)],
  .step 574111051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 23, 1), (.step 166409 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1), (.small 61, 1)], 1)],
  .step 574166363 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 10159 3 [(.small 2, 1), (.small 3, 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)],
  .step 574221757 2 [(.small 2, 2), (.small 3, 1), (.step 47851813 2 [(.small 2, 2), (.small 3, 2), (.step 1329217 5 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 43, 1)], 1)], 1)],
  .step 574277021 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.step 610933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 574332371 2 [(.small 2, 1), (.small 5, 1), (.small 79, 1), (.step 727003 2 [(.small 2, 1), (.small 3, 3), (.step 13463 5 [(.small 2, 1), (.small 53, 1), (.small 127, 1)], 1)], 1)],
  .step 574387733 2 [(.small 2, 2), (.step 143596933 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1), (.step 168541 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 2)], 1)], 1)],
  .step 574443091 10 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 3209 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 574498469 2 [(.small 2, 2), (.small 29, 1), (.small 67, 1), (.small 193, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)],
  .step 574553779 3 [(.small 2, 1), (.small 3, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 246167 5 [(.small 2, 1), (.step 123083 2 [(.small 2, 1), (.small 19, 1), (.small 41, 1), (.small 79, 1)], 1)], 1)],
  .step 574609151 14 [(.small 2, 1), (.small 5, 2), (.step 11492183 5 [(.small 2, 1), (.small 13, 1), (.step 442007 5 [(.small 2, 1), (.small 61, 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)], 1)], 1)],
  .step 574664507 2 [(.small 2, 1), (.small 13, 1), (.small 239, 1), (.step 92479 6 [(.small 2, 1), (.small 3, 1), (.step 15413 2 [(.small 2, 2), (.step 3853 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1)], 1)], 1)], 1)],
  .step 574719911 17 [(.small 2, 1), (.small 5, 1), (.step 3613 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 43, 1)], 1), (.step 15907 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 241, 1)], 1)],
  .step 574775347 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 5041889 3 [(.small 2, 5), (.step 157559 17 [(.small 2, 1), (.step 78779 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 574830583 5 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 31, 1), (.step 134369 3 [(.small 2, 5), (.small 13, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 574886003 2 [(.small 2, 1), (.small 19, 2), (.small 79, 1), (.step 10079 11 [(.small 2, 1), (.step 5039 11 [(.small 2, 1), (.small 11, 1), (.small 229, 1)], 1)], 1)],
  .step 574941359 11 [(.small 2, 1), (.step 287470679 11 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 450581 7 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 574996777 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1), (.step 288653 2 [(.small 2, 2), (.small 7, 1), (.small 13, 2), (.small 61, 1)], 1)],
  .step 575052103 3 [(.small 2, 1), (.small 3, 3), (.step 10649113 5 [(.small 2, 3), (.small 3, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 575107469 2 [(.small 2, 2), (.small 13, 1), (.small 29, 1), (.step 381371 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 3467 2 [(.small 2, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 575162843 2 [(.small 2, 1), (.small 41, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 12823 3 [(.small 2, 1), (.small 3, 1), (.step 2137 10 [(.small 2, 3), (.small 3, 1), (.small 89, 1)], 1)], 1)]
]
private theorem block30_21 : Witnesses 41477 41541 := by
  exact certifyTable 41477 41541 data30_21 (by decide) (by decide) (by decide +kernel)

private def data30_22 : List PrimeTree := [
  .step 575218261 14 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.step 355073 3 [(.small 2, 8), (.small 19, 1), (.small 73, 1)], 1)],
  .step 575273663 5 [(.small 2, 1), (.small 131, 1), (.step 2195701 10 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 575329109 2 [(.small 2, 2), (.small 83, 1), (.small 89, 1), (.step 19471 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 59, 1)], 1)],
  .step 575384441 3 [(.small 2, 3), (.small 5, 1), (.step 14384611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 575439841 26 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 61, 1), (.step 6551 17 [(.small 2, 1), (.small 5, 2), (.small 131, 1)], 1)],
  .step 575495209 19 [(.small 2, 3), (.small 3, 2), (.small 73, 1), (.small 223, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 575550607 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 5642653 2 [(.small 2, 2), (.small 3, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)],
  .step 575606099 2 [(.small 2, 1), (.step 3923 2 [(.small 2, 1), (.small 37, 1), (.small 53, 1)], 1), (.step 73363 5 [(.small 2, 1), (.small 3, 1), (.step 12227 2 [(.small 2, 1), (.step 6113 3 [(.small 2, 5), (.small 191, 1)], 1)], 1)], 1)],
  .step 575661433 11 [(.small 2, 3), (.small 3, 1), (.step 23985893 2 [(.small 2, 2), (.small 7, 2), (.small 53, 1), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)],
  .step 575716861 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 3198427 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 11, 1), (.small 23, 1), (.small 43, 1)], 1)],
  .step 575772259 10 [(.small 2, 1), (.small 3, 1), (.step 95962043 5 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 575827673 6 [(.small 2, 3), (.small 7, 1), (.small 17, 1), (.step 604861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 575883101 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 442987 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 43, 1), (.small 101, 1)], 1)],
  .step 575938511 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 71, 1), (.step 115883 2 [(.small 2, 1), (.small 13, 1), (.step 4457 3 [(.small 2, 3), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)],
  .step 575993923 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1), (.small 103, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 576049361 6 [(.small 2, 4), (.small 5, 1), (.small 139, 1), (.step 51803 2 [(.small 2, 1), (.small 59, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 576104779 2 [(.small 2, 1), (.small 3, 3), (.small 29, 1), (.step 367883 2 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 576160283 2 [(.small 2, 1), (.small 139, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 4721 6 [(.small 2, 4), (.small 5, 1), (.small 59, 1)], 1)],
  .step 576215749 6 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 157, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)],
  .step 576271097 3 [(.small 2, 3), (.small 131, 1), (.step 549877 2 [(.small 2, 2), (.small 3, 1), (.step 45823 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)], 1)],
  .step 576326629 2 [(.small 2, 2), (.small 3, 2), (.small 29, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 576382057 7 [(.small 2, 3), (.small 3, 1), (.small 47, 1), (.small 227, 1), (.step 2251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 3)], 1)],
  .step 576437473 11 [(.small 2, 5), (.small 3, 4), (.small 13, 1), (.step 17107 3 [(.small 2, 1), (.small 3, 1), (.step 2851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 576492859 2 [(.small 2, 1), (.small 3, 2), (.small 163, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 576548381 2 [(.small 2, 2), (.small 5, 1), (.step 28827419 2 [(.small 2, 1), (.small 23, 1), (.step 626683 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 43, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 576603763 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13728661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 31, 1), (.small 61, 1)], 1)],
  .step 576659341 17 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 113, 1), (.step 28351 6 [(.small 2, 1), (.small 3, 4), (.small 5, 2), (.small 7, 1)], 1)],
  .step 576714709 2 [(.small 2, 2), (.small 3, 3), (.small 37, 1), (.step 144323 2 [(.small 2, 1), (.step 72161 6 [(.small 2, 5), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)], 1)],
  .step 576770143 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 7394489 3 [(.small 2, 3), (.small 233, 1), (.step 3967 6 [(.small 2, 1), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 576825629 2 [(.small 2, 2), (.step 144206407 5 [(.small 2, 1), (.small 3, 7), (.step 32969 3 [(.small 2, 3), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 576881119 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 2913541 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 576936589 2 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.step 907133 2 [(.small 2, 2), (.step 226783 3 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)]
]
private theorem block30_22 : Witnesses 41541 41605 := by
  exact certifyTable 41541 41605 data30_22 (by decide) (by decide) (by decide +kernel)

private def data30_23 : List PrimeTree := [
  .step 576992041 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 4808267 2 [(.small 2, 1), (.small 53, 1), (.step 45361 11 [(.small 2, 4), (.small 3, 4), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 577047551 11 [(.small 2, 1), (.small 5, 2), (.small 67, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 577102963 5 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)],
  .step 577158451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.step 349793 3 [(.small 2, 5), (.small 17, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 577213927 6 [(.small 2, 1), (.small 3, 1), (.step 5441 3 [(.small 2, 6), (.small 5, 1), (.small 17, 1)], 1), (.step 17681 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 577269421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 105727 6 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 577324921 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 107, 1), (.step 44963 2 [(.small 2, 1), (.step 22481 3 [(.small 2, 4), (.small 5, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 577380421 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 1069223 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 53, 1), (.small 131, 1)], 1)],
  .step 577435931 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 2510591 13 [(.small 2, 1), (.small 5, 1), (.step 251059 2 [(.small 2, 1), (.small 3, 1), (.step 41843 2 [(.small 2, 1), (.step 20921 3 [(.small 2, 3), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 577491401 6 [(.small 2, 3), (.small 5, 2), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1), (.step 3517 2 [(.small 2, 2), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 577546909 6 [(.small 2, 2), (.small 3, 1), (.step 48128909 2 [(.small 2, 2), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 27917 2 [(.small 2, 2), (.small 7, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 577602379 2 [(.small 2, 1), (.small 3, 2), (.step 3301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1)], 1), (.step 9721 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1)], 1)],
  .step 577657907 2 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 73, 1), (.step 18233 3 [(.small 2, 3), (.small 43, 1), (.small 53, 1)], 1)],
  .step 577713401 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.step 262597 6 [(.small 2, 2), (.small 3, 1), (.small 79, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 577768907 2 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.step 2020171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 67339 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1), (.small 43, 1)], 1)], 1)],
  .step 577824427 3 [(.small 2, 1), (.small 3, 2), (.step 32101357 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 257, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 577879931 2 [(.small 2, 1), (.small 5, 1), (.step 57787993 5 [(.small 2, 3), (.small 3, 4), (.small 257, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 577935443 2 [(.small 2, 1), (.small 7, 1), (.step 41281103 5 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 34807 3 [(.small 2, 1), (.small 3, 1), (.step 5801 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 577990969 7 [(.small 2, 3), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 88867 2 [(.small 2, 1), (.small 3, 2), (.step 4937 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 578046499 3 [(.small 2, 1), (.small 3, 1), (.step 96341083 2 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 263227 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)], 1)],
  .step 578102029 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 6882167 5 [(.small 2, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 5669 3 [(.small 2, 2), (.small 13, 1), (.small 109, 1)], 1)], 1)],
  .step 578157551 17 [(.small 2, 1), (.small 5, 2), (.small 79, 1), (.step 146369 3 [(.small 2, 6), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1)], 1)],
  .step 578213089 7 [(.small 2, 5), (.small 3, 1), (.small 43, 1), (.step 140071 30 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 29, 1)], 1)],
  .step 578268623 5 [(.small 2, 1), (.small 23, 1), (.step 12571057 10 [(.small 2, 4), (.small 3, 2), (.step 87299 2 [(.small 2, 1), (.step 43649 3 [(.small 2, 7), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 578324179 3 [(.small 2, 1), (.small 3, 3), (.step 10709707 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 254993 3 [(.small 2, 4), (.step 15937 7 [(.small 2, 6), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 578379691 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 7, 1), (.small 83, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 578435219 2 [(.small 2, 1), (.small 29, 1), (.step 9973021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 578490989 2 [(.small 2, 2), (.small 59, 1), (.step 2451233 3 [(.small 2, 5), (.small 7, 1), (.small 31, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 578546443 2 [(.small 2, 1), (.small 3, 3), (.step 10713823 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1), (.step 3229 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 578601899 2 [(.small 2, 1), (.small 7, 3), (.step 843443 2 [(.small 2, 1), (.small 53, 1), (.small 73, 1), (.small 109, 1)], 1)],
  .step 578657411 2 [(.small 2, 1), (.small 5, 1), (.step 57865741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 578713139 2 [(.small 2, 1), (.small 107, 1), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)]
]
private theorem block30_23 : Witnesses 41605 41669 := by
  exact certifyTable 41605 41669 data30_23 (by decide) (by decide) (by decide +kernel)

theorem window30part5 : Witnesses 41413 41669 := (combine (combine (combine block30_20 block30_21) block30_22) block30_23)
end Yamamura.Research.AdaptiveBandTwoCore
