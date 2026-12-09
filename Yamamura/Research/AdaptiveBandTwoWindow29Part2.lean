module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_8 : List PrimeTree := [
  .step 278229979 2 [(.small 2, 1), (.small 3, 4), (.small 13, 1), (.step 132113 3 [(.small 2, 4), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 278268499 2 [(.small 2, 1), (.small 3, 2), (.small 109, 1), (.step 141829 6 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.small 223, 1)], 1)],
  .step 278307013 7 [(.small 2, 2), (.small 3, 1), (.small 59, 1), (.small 67, 1), (.step 5867 5 [(.small 2, 1), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 278345549 2 [(.small 2, 2), (.small 13, 1), (.small 151, 1), (.step 35449 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 211, 1)], 1)],
  .step 278384081 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.step 267677 2 [(.small 2, 2), (.step 66919 6 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 278422609 7 [(.small 2, 4), (.small 3, 1), (.small 127, 1), (.step 45673 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 173, 1)], 1)],
  .step 278461151 11 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 19, 1), (.step 26647 3 [(.small 2, 1), (.small 3, 1), (.step 4441 21 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 278499751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 371333 2 [(.small 2, 2), (.small 13, 1), (.small 37, 1), (.small 193, 1)], 1)],
  .step 278538287 5 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.step 345581 2 [(.small 2, 2), (.small 5, 1), (.small 37, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 278576789 2 [(.small 2, 2), (.small 7, 1), (.small 31, 1), (.step 320941 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 278615333 2 [(.small 2, 2), (.step 69653833 5 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.step 78439 6 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)], 1)],
  .step 278653909 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 83, 1), (.step 21521 3 [(.small 2, 4), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 278692411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 11483 2 [(.small 2, 1), (.step 5741 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 278730967 5 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 235813 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 278769607 6 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 76543 3 [(.small 2, 1), (.small 3, 1), (.step 12757 2 [(.small 2, 2), (.small 3, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 278808149 2 [(.small 2, 2), (.step 69702037 2 [(.small 2, 2), (.small 3, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 9697 10 [(.small 2, 5), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 278846707 2 [(.small 2, 1), (.small 3, 1), (.step 46474451 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.step 84499 2 [(.small 2, 1), (.small 3, 1), (.step 14083 3 [(.small 2, 1), (.small 3, 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 278885213 2 [(.small 2, 2), (.small 23, 1), (.small 59, 1), (.small 191, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)],
  .step 278923817 3 [(.small 2, 3), (.step 34865477 2 [(.small 2, 2), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 5591 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1)], 1)], 1)],
  .step 278962361 3 [(.small 2, 3), (.small 5, 1), (.small 41, 1), (.step 170099 2 [(.small 2, 1), (.step 85049 3 [(.small 2, 3), (.step 10631 11 [(.small 2, 1), (.small 5, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)], 1)], 1)],
  .step 279000973 2 [(.small 2, 2), (.small 3, 2), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1), (.step 7517 2 [(.small 2, 2), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 279039499 2 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 1721 3 [(.small 2, 3), (.small 5, 1), (.small 43, 1)], 1)],
  .step 279078131 2 [(.small 2, 1), (.small 5, 1), (.step 27907813 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 31, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 279116701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 930389 2 [(.small 2, 2), (.step 232597 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 279155257 7 [(.small 2, 3), (.small 3, 1), (.step 11631469 7 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 23, 1), (.small 37, 1), (.small 67, 1)], 1)],
  .step 279193853 2 [(.small 2, 2), (.small 7, 1), (.step 9971209 11 [(.small 2, 3), (.small 3, 3), (.small 13, 1), (.small 53, 1), (.small 67, 1)], 1)],
  .step 279232511 17 [(.small 2, 1), (.small 5, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 99371 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 279271043 2 [(.small 2, 1), (.small 37, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 9007 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 79, 1)], 1)],
  .step 279309623 5 [(.small 2, 1), (.step 3461 2 [(.small 2, 2), (.small 5, 1), (.small 173, 1)], 1), (.step 40351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 279348313 5 [(.small 2, 3), (.small 3, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1), (.step 7817 3 [(.small 2, 3), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)],
  .step 279386837 2 [(.small 2, 2), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1), (.step 44123 2 [(.small 2, 1), (.small 13, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 279425407 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1), (.step 96821 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.small 103, 1)], 1)]
]
private theorem block29_8 : Witnesses 28891 28955 := by
  exact certifyTable 28891 28955 data29_8 (by decide) (by decide) (by decide +kernel)

private def data29_9 : List PrimeTree := [
  .step 279464089 13 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 684961 17 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.step 1427 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1)], 1)], 1)],
  .step 279502679 11 [(.small 2, 1), (.small 7, 1), (.small 13, 2), (.small 17, 1), (.step 6949 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1)], 1)],
  .step 279541247 5 [(.small 2, 1), (.step 139770623 5 [(.small 2, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 138937 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 279579887 5 [(.small 2, 1), (.small 31, 2), (.step 145463 5 [(.small 2, 1), (.small 257, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 279618467 2 [(.small 2, 1), (.small 149, 1), (.small 211, 1), (.step 4447 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 19, 1)], 1)],
  .step 279657149 2 [(.small 2, 2), (.step 69914287 3 [(.small 2, 1), (.small 3, 3), (.small 13, 2), (.small 47, 1), (.small 163, 1)], 1)],
  .step 279695699 2 [(.small 2, 1), (.step 3361 22 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 41609 3 [(.small 2, 3), (.small 7, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 279734341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 59, 1), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1)],
  .step 279772973 2 [(.small 2, 2), (.small 67, 1), (.step 1043929 11 [(.small 2, 3), (.small 3, 6), (.small 179, 1)], 1)],
  .step 279811591 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 23977 5 [(.small 2, 3), (.small 3, 4), (.small 37, 1)], 1)],
  .step 279850247 5 [(.small 2, 1), (.small 13, 1), (.small 23, 1), (.step 467977 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 31, 1), (.small 37, 1)], 1)],
  .step 279888857 3 [(.small 2, 3), (.small 13, 1), (.step 2691239 11 [(.small 2, 1), (.small 11, 1), (.small 149, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 279927493 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 149, 1), (.step 12043 2 [(.small 2, 1), (.small 3, 3), (.small 223, 1)], 1)],
  .step 279966179 2 [(.small 2, 1), (.small 19, 1), (.step 7367531 2 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 13901 2 [(.small 2, 2), (.small 5, 2), (.small 139, 1)], 1)], 1)],
  .step 280004827 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 41, 1), (.step 30763 2 [(.small 2, 1), (.small 3, 2), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)], 1)],
  .step 280043471 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 239, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)],
  .step 280082083 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 180233 3 [(.small 2, 3), (.small 13, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 280120913 3 [(.small 2, 4), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 13457 3 [(.small 2, 4), (.small 29, 2)], 1)],
  .step 280159391 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 6529 7 [(.small 2, 7), (.small 3, 1), (.small 17, 1)], 1)],
  .step 280198081 31 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 59, 1), (.small 97, 1)],
  .step 280236713 3 [(.small 2, 3), (.small 7, 1), (.step 5004227 2 [(.small 2, 1), (.step 2502113 3 [(.small 2, 5), (.step 78191 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 280275361 19 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 103, 1), (.step 5669 3 [(.small 2, 2), (.small 13, 1), (.small 109, 1)], 1)],
  .step 280314017 3 [(.small 2, 5), (.small 47, 1), (.step 186379 3 [(.small 2, 1), (.small 3, 1), (.step 31063 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 167, 1)], 1)], 1)],
  .step 280352717 2 [(.small 2, 2), (.small 7, 2), (.small 31, 1), (.step 46141 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 280391339 2 [(.small 2, 1), (.small 103, 1), (.step 1361123 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 280430023 3 [(.small 2, 1), (.small 3, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 61417 5 [(.small 2, 3), (.small 3, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 280468751 19 [(.small 2, 1), (.small 5, 8), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)],
  .step 280507373 2 [(.small 2, 2), (.small 29, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 3299 2 [(.small 2, 1), (.small 17, 1), (.small 97, 1)], 1)],
  .step 280546109 2 [(.small 2, 2), (.small 41, 1), (.step 1710647 10 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 59, 1), (.small 109, 1)], 1)],
  .step 280584743 5 [(.small 2, 1), (.small 19, 1), (.step 7383809 3 [(.small 2, 8), (.step 28843 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 280623463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 6681511 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 280662113 3 [(.small 2, 5), (.small 17, 1), (.step 515923 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 7817 3 [(.small 2, 3), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)], 1)]
]
private theorem block29_9 : Witnesses 28955 29019 := by
  exact certifyTable 28955 29019 data29_9 (by decide) (by decide) (by decide +kernel)

private def data29_10 : List PrimeTree := [
  .step 280700867 2 [(.small 2, 1), (.step 140350433 3 [(.small 2, 5), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 5573 2 [(.small 2, 2), (.small 7, 1), (.small 199, 1)], 1)], 1)],
  .step 280739549 2 [(.small 2, 2), (.step 70184887 3 [(.small 2, 1), (.small 3, 1), (.step 11697481 7 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.step 10831 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 2)], 1)], 1)], 1)],
  .step 280778287 5 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 793159 3 [(.small 2, 1), (.small 3, 1), (.small 163, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 280816919 13 [(.small 2, 1), (.small 29, 1), (.small 43, 1), (.small 109, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)],
  .step 280855591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.small 167, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)],
  .step 280894283 2 [(.small 2, 1), (.small 127, 1), (.step 1105883 2 [(.small 2, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 280933087 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 290821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 131, 1)], 1)],
  .step 280971701 2 [(.small 2, 2), (.small 5, 2), (.step 2809717 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 31, 1), (.small 83, 1)], 1)],
  .step 281010463 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 67, 1), (.small 107, 1), (.small 139, 1)],
  .step 281049133 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 257371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 281087893 5 [(.small 2, 2), (.small 3, 2), (.small 109, 1), (.step 71633 3 [(.small 2, 4), (.small 11, 2), (.small 37, 1)], 1)],
  .step 281126581 11 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 23081 3 [(.small 2, 3), (.small 5, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 281165359 3 [(.small 2, 1), (.small 3, 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1), (.step 17401 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 29, 1)], 1)],
  .step 281204171 2 [(.small 2, 1), (.small 5, 1), (.small 13, 2), (.step 166393 5 [(.small 2, 3), (.small 3, 2), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 281242763 2 [(.small 2, 1), (.small 113, 1), (.step 1244437 2 [(.small 2, 2), (.small 3, 1), (.step 103703 5 [(.small 2, 1), (.small 19, 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 281281543 5 [(.small 2, 1), (.small 3, 1), (.step 46880257 5 [(.small 2, 9), (.small 3, 1), (.small 23, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 281320223 5 [(.small 2, 1), (.small 23, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 22567 3 [(.small 2, 1), (.small 3, 1), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 281358943 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 71, 1), (.step 38851 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 37, 1)], 1)],
  .step 281397713 3 [(.small 2, 4), (.step 17587357 2 [(.small 2, 2), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)], 1)],
  .step 281436427 3 [(.small 2, 1), (.small 3, 2), (.small 241, 1), (.step 64877 3 [(.small 2, 2), (.small 7, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 281475193 5 [(.small 2, 3), (.small 3, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1), (.step 5867 5 [(.small 2, 1), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 281513977 5 [(.small 2, 3), (.small 3, 1), (.small 31, 1), (.step 378379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 281552681 3 [(.small 2, 3), (.small 5, 1), (.small 179, 1), (.step 39323 2 [(.small 2, 1), (.step 19661 2 [(.small 2, 2), (.small 5, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 281591411 2 [(.small 2, 1), (.small 5, 1), (.step 28159141 31 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 281630183 5 [(.small 2, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 182167 3 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 281668951 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 59, 1), (.small 103, 2)],
  .step 281707729 11 [(.small 2, 4), (.small 3, 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1), (.step 3371 2 [(.small 2, 1), (.small 5, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 281746483 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 999101 2 [(.small 2, 2), (.small 5, 2), (.small 97, 1), (.small 103, 1)], 1)],
  .step 281785223 5 [(.small 2, 1), (.step 7993 5 [(.small 2, 3), (.small 3, 3), (.small 37, 1)], 1), (.step 17627 2 [(.small 2, 1), (.small 7, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)],
  .step 281824057 5 [(.small 2, 3), (.small 3, 3), (.step 1304741 2 [(.small 2, 2), (.small 5, 1), (.small 89, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 281862799 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 53, 1), (.step 18089 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 281901523 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 21863 5 [(.small 2, 1), (.small 17, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)]
]
private theorem block29_10 : Witnesses 29019 29083 := by
  exact certifyTable 29019 29083 data29_10 (by decide) (by decide) (by decide +kernel)

private def data29_11 : List PrimeTree := [
  .step 281940301 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 313267 2 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 281979161 3 [(.small 2, 3), (.small 5, 1), (.step 7049479 6 [(.small 2, 1), (.small 3, 1), (.step 1174913 3 [(.small 2, 7), (.small 67, 1), (.small 137, 1)], 1)], 1)],
  .step 282017903 5 [(.small 2, 1), (.step 141008951 13 [(.small 2, 1), (.small 5, 2), (.step 2820179 2 [(.small 2, 1), (.small 97, 1), (.step 14537 3 [(.small 2, 3), (.small 23, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 282056683 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 47, 1), (.step 43487 5 [(.small 2, 1), (.small 17, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 282095477 2 [(.small 2, 2), (.small 13, 2), (.small 61, 1), (.step 6841 22 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 19, 1)], 1)],
  .step 282134233 7 [(.small 2, 3), (.small 3, 3), (.small 47, 1), (.step 27791 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 282173011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1343681 3 [(.small 2, 6), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 282211819 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.step 231701 3 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 282250663 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 2475883 3 [(.small 2, 1), (.small 3, 2), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 282289421 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 2), (.step 6977 3 [(.small 2, 6), (.small 109, 1)], 1)],
  .step 282328213 5 [(.small 2, 2), (.small 3, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 47149 2 [(.small 2, 2), (.small 3, 1), (.step 3929 3 [(.small 2, 3), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 282367027 2 [(.small 2, 1), (.small 3, 3), (.small 29, 1), (.step 180311 19 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 73, 1)], 1)],
  .step 282405839 7 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.step 987433 5 [(.small 2, 3), (.small 3, 1), (.step 41143 3 [(.small 2, 1), (.small 3, 1), (.step 6857 3 [(.small 2, 3), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)], 1)], 1)],
  .step 282444641 3 [(.small 2, 5), (.small 5, 1), (.small 43, 1), (.small 61, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)],
  .step 282483463 3 [(.small 2, 1), (.small 3, 1), (.step 47080577 3 [(.small 2, 7), (.small 37, 1), (.step 9941 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 71, 1)], 1)], 1)],
  .step 282522259 3 [(.small 2, 1), (.small 3, 2), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)],
  .step 282561109 6 [(.small 2, 2), (.small 3, 1), (.step 23546759 11 [(.small 2, 1), (.small 239, 1), (.step 49261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 282599963 2 [(.small 2, 1), (.small 41, 1), (.step 3446341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 282638747 2 [(.small 2, 1), (.small 13, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1), (.step 5179 2 [(.small 2, 1), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 282677609 3 [(.small 2, 3), (.small 73, 1), (.step 484037 2 [(.small 2, 2), (.small 7, 1), (.small 59, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 282716383 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.step 278813 2 [(.small 2, 2), (.small 43, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 282755219 2 [(.small 2, 1), (.step 141377609 3 [(.small 2, 3), (.small 31, 1), (.step 570071 13 [(.small 2, 1), (.small 5, 1), (.small 109, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 282794089 11 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.step 149153 3 [(.small 2, 5), (.small 59, 1), (.small 79, 1)], 1)],
  .step 282832939 2 [(.small 2, 1), (.small 3, 3), (.small 137, 1), (.step 38231 13 [(.small 2, 1), (.small 5, 1), (.step 3823 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 13, 1)], 1)], 1)],
  .step 282871723 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 67, 1), (.step 100523 2 [(.small 2, 1), (.step 50261 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 282910567 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2773633 13 [(.small 2, 7), (.small 3, 1), (.small 31, 1), (.small 233, 1)], 1)],
  .step 282949421 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 1088267 2 [(.small 2, 1), (.step 544133 2 [(.small 2, 2), (.step 136033 5 [(.small 2, 5), (.small 3, 1), (.small 13, 1), (.small 109, 1)], 1)], 1)], 1)],
  .step 282988291 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 42683 2 [(.small 2, 1), (.step 21341 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 97, 1)], 1)], 1)],
  .step 283027133 2 [(.small 2, 2), (.small 73, 1), (.step 969271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 32309 2 [(.small 2, 2), (.small 41, 1), (.small 197, 1)], 1)], 1)],
  .step 283066051 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 41, 1), (.step 46027 2 [(.small 2, 1), (.small 3, 2), (.step 2557 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 283104841 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 2359207 5 [(.small 2, 1), (.small 3, 4), (.step 14563 3 [(.small 2, 1), (.small 3, 2), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)],
  .step 283143701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.small 61, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)]
]
private theorem block29_11 : Witnesses 29083 29147 := by
  exact certifyTable 29083 29147 data29_11 (by decide) (by decide) (by decide +kernel)

theorem window29part2 : Witnesses 28891 29147 := (combine (combine (combine block29_8 block29_9) block29_10) block29_11)
end Yamamura.Research.AdaptiveBandTwoCore
