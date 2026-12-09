module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_12 : List PrimeTree := [
  .step 1103041897 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 14869 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 59, 1)], 1)],
  .step 1103118659 2 [(.small 2, 1), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1), (.step 99041 6 [(.small 2, 5), (.small 5, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 1103195311 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 750473 3 [(.small 2, 3), (.step 93809 3 [(.small 2, 4), (.small 11, 1), (.small 13, 1), (.small 41, 1)], 1)], 1)],
  .step 1103272007 5 [(.small 2, 1), (.small 251, 1), (.step 2197753 10 [(.small 2, 3), (.small 3, 1), (.step 91573 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 1103348699 2 [(.small 2, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 1440403 3 [(.small 2, 1), (.small 3, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 1103425417 5 [(.small 2, 3), (.small 3, 4), (.step 1702817 3 [(.small 2, 5), (.small 127, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 1103502151 6 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.step 817409 3 [(.small 2, 8), (.small 31, 1), (.small 103, 1)], 1)],
  .step 1103578849 11 [(.small 2, 5), (.small 3, 2), (.step 3831871 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 71, 1), (.small 257, 1)], 1)],
  .step 1103655563 2 [(.small 2, 1), (.step 551827781 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 137, 1), (.step 28771 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 137, 1)], 1)], 1)],
  .step 1103732351 14 [(.small 2, 1), (.small 5, 2), (.small 7, 2), (.step 450503 5 [(.small 2, 1), (.small 13, 1), (.step 17327 5 [(.small 2, 1), (.step 8663 5 [(.small 2, 1), (.small 61, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 1103809163 2 [(.small 2, 1), (.step 7411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1)], 1), (.step 74471 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 1103885753 5 [(.small 2, 3), (.small 17, 1), (.small 59, 1), (.step 137573 2 [(.small 2, 2), (.small 163, 1), (.small 211, 1)], 1)],
  .step 1103962501 2 [(.small 2, 2), (.small 3, 3), (.small 5, 5), (.step 3271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1)], 1)],
  .step 1104039217 10 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1)],
  .step 1104116003 2 [(.small 2, 1), (.small 11, 1), (.small 157, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)],
  .step 1104192707 2 [(.small 2, 1), (.small 107, 1), (.step 5159779 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 83, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 1104269423 5 [(.small 2, 1), (.small 23, 1), (.step 24005857 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 139, 1), (.small 257, 1)], 1)],
  .step 1104346171 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 31, 1), (.step 131941 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1104422941 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 6135683 2 [(.small 2, 1), (.small 7, 2), (.small 137, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 1104499661 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 5020453 2 [(.small 2, 2), (.small 3, 2), (.step 139457 3 [(.small 2, 6), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1)], 1)], 1)],
  .step 1104576467 2 [(.small 2, 1), (.small 7, 1), (.small 37, 1), (.step 2132387 2 [(.small 2, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)],
  .step 1104653171 2 [(.small 2, 1), (.small 5, 1), (.step 110465317 2 [(.small 2, 2), (.small 3, 3), (.small 13, 1), (.small 19, 1), (.small 41, 1), (.small 101, 1)], 1)],
  .step 1104729949 6 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.step 1461283 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 10589 2 [(.small 2, 2), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1)], 1)], 1)],
  .step 1104806687 5 [(.small 2, 1), (.step 552403343 5 [(.small 2, 1), (.small 67, 1), (.step 4122413 2 [(.small 2, 2), (.small 7, 1), (.step 147229 6 [(.small 2, 2), (.small 3, 1), (.step 12269 2 [(.small 2, 2), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1104883463 5 [(.small 2, 1), (.small 31, 1), (.step 17820701 3 [(.small 2, 2), (.small 5, 2), (.step 178207 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 4243 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 1104960223 3 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 1006339 2 [(.small 2, 1), (.small 3, 1), (.small 179, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 1105037023 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 3918571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 130619 2 [(.small 2, 1), (.step 65309 2 [(.small 2, 2), (.small 29, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1105113769 17 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1), (.step 3851 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1105190543 5 [(.small 2, 1), (.step 4463 5 [(.small 2, 1), (.small 23, 1), (.small 97, 1)], 1), (.step 123817 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 67, 1)], 1)],
  .step 1105267333 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 7085047 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 83, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1105344103 3 [(.small 2, 1), (.small 3, 1), (.step 184224017 3 [(.small 2, 4), (.step 11514001 13 [(.small 2, 4), (.small 3, 1), (.small 5, 3), (.small 19, 1), (.small 101, 1)], 1)], 1)],
  .step 1105420867 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 43, 1), (.step 389507 2 [(.small 2, 1), (.small 13, 1), (.small 71, 1), (.small 211, 1)], 1)]
]
private theorem block31_12 : Witnesses 57525 57589 := by
  exact certifyTable 57525 57589 data31_12 (by decide) (by decide) (by decide +kernel)

private def data31_13 : List PrimeTree := [
  .step 1105497643 3 [(.small 2, 1), (.small 3, 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1), (.step 81203 2 [(.small 2, 1), (.small 11, 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 1105574537 3 [(.small 2, 3), (.small 11, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1), (.step 5479 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 83, 1)], 1)],
  .step 1105651241 3 [(.small 2, 3), (.small 5, 1), (.step 27641281 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 28793 3 [(.small 2, 3), (.small 59, 1), (.small 61, 1)], 1)], 1)],
  .step 1105728023 5 [(.small 2, 1), (.small 7, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 31963 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1105804811 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.step 437077 2 [(.small 2, 2), (.small 3, 4), (.small 19, 1), (.small 71, 1)], 1)],
  .step 1105881709 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.small 83, 1), (.step 38287 7 [(.small 2, 1), (.small 3, 3), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 1105958417 3 [(.small 2, 4), (.small 37, 1), (.step 1868173 2 [(.small 2, 2), (.small 3, 1), (.small 151, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 1106035211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 23339 2 [(.small 2, 1), (.small 7, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 1106112149 2 [(.small 2, 2), (.step 276528037 5 [(.small 2, 2), (.small 3, 1), (.step 23044003 2 [(.small 2, 1), (.small 3, 1), (.step 3840667 2 [(.small 2, 1), (.small 3, 1), (.small 167, 1), (.step 3833 3 [(.small 2, 3), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1106188871 7 [(.small 2, 1), (.small 5, 1), (.step 110618887 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2633783 5 [(.small 2, 1), (.small 53, 1), (.step 24847 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 1106265647 5 [(.small 2, 1), (.small 157, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)],
  .step 1106342579 2 [(.small 2, 1), (.small 11, 1), (.step 50288299 2 [(.small 2, 1), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 11657 3 [(.small 2, 3), (.small 31, 1), (.small 47, 1)], 1)], 1)],
  .step 1106419333 2 [(.small 2, 2), (.small 3, 1), (.small 79, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 3251 6 [(.small 2, 1), (.small 5, 3), (.small 13, 1)], 1)],
  .step 1106496203 5 [(.small 2, 1), (.small 7, 1), (.small 61, 1), (.small 107, 1), (.step 12109 6 [(.small 2, 2), (.small 3, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 1106572913 3 [(.small 2, 4), (.small 37, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)],
  .step 1106649757 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.step 539303 5 [(.small 2, 1), (.step 269651 2 [(.small 2, 1), (.small 5, 2), (.step 5393 3 [(.small 2, 4), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1106726603 2 [(.small 2, 1), (.small 53, 1), (.small 59, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 1106803391 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1), (.step 75653 2 [(.small 2, 2), (.step 18913 7 [(.small 2, 5), (.small 3, 1), (.small 197, 1)], 1)], 1)],
  .step 1106880253 6 [(.small 2, 2), (.small 3, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 162109 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.small 79, 1)], 1)],
  .step 1106957147 2 [(.small 2, 1), (.small 127, 1), (.small 229, 1), (.step 19031 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 173, 1)], 1)],
  .step 1107033923 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1), (.step 863521 58 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 257, 1)], 1)],
  .step 1107110749 2 [(.small 2, 2), (.small 3, 1), (.step 92259229 2 [(.small 2, 2), (.small 3, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 15787 2 [(.small 2, 1), (.small 3, 2), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1107187567 3 [(.small 2, 1), (.small 3, 1), (.step 184531261 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 113, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)],
  .step 1107264419 2 [(.small 2, 1), (.small 13, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)],
  .step 1107341273 3 [(.small 2, 3), (.step 138417659 2 [(.small 2, 1), (.small 59, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1107418127 5 [(.small 2, 1), (.step 553709063 5 [(.small 2, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 1029199 3 [(.small 2, 1), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1107495061 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 376699 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 8969 3 [(.small 2, 3), (.small 19, 1), (.small 59, 1)], 1)], 1)],
  .step 1107571849 11 [(.small 2, 3), (.small 3, 1), (.step 46148827 2 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 39043 2 [(.small 2, 1), (.small 3, 4), (.small 241, 1)], 1)], 1)],
  .step 1107648769 7 [(.small 2, 8), (.small 3, 1), (.step 1442251 2 [(.small 2, 1), (.small 3, 2), (.small 5, 3), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 1107725617 5 [(.small 2, 4), (.small 3, 2), (.step 7692539 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1), (.small 67, 1), (.small 139, 1)], 1)],
  .step 1107802457 3 [(.small 2, 3), (.small 61, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 4861 11 [(.small 2, 2), (.small 3, 5), (.small 5, 1)], 1)],
  .step 1107879281 3 [(.small 2, 4), (.small 5, 1), (.small 181, 1), (.step 76511 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)]
]
private theorem block31_13 : Witnesses 57589 57653 := by
  exact certifyTable 57589 57653 data31_13 (by decide) (by decide) (by decide +kernel)

private def data31_14 : List PrimeTree := [
  .step 1107956233 5 [(.small 2, 3), (.small 3, 4), (.small 17, 1), (.small 43, 1), (.step 2339 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1)], 1)],
  .step 1108033019 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 1971589 6 [(.small 2, 2), (.small 3, 1), (.step 164299 2 [(.small 2, 1), (.small 3, 1), (.small 139, 1), (.small 197, 1)], 1)], 1)],
  .step 1108109903 5 [(.small 2, 1), (.small 53, 1), (.step 10453867 3 [(.small 2, 1), (.small 3, 1), (.small 167, 1), (.step 10433 3 [(.small 2, 6), (.small 163, 1)], 1)], 1)],
  .step 1108186763 2 [(.small 2, 1), (.step 554093381 2 [(.small 2, 2), (.small 5, 1), (.small 31, 2), (.small 127, 1), (.small 227, 1)], 1)],
  .step 1108263649 7 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.step 501931 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 13, 2)], 1)],
  .step 1108340539 3 [(.small 2, 1), (.small 3, 1), (.step 184723423 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 67, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 1108417417 5 [(.small 2, 3), (.small 3, 1), (.step 46184059 2 [(.small 2, 1), (.small 3, 2), (.small 89, 1), (.small 127, 1), (.small 227, 1)], 1)],
  .step 1108494313 7 [(.small 2, 3), (.small 3, 1), (.small 251, 1), (.step 184013 2 [(.small 2, 2), (.small 179, 1), (.small 257, 1)], 1)],
  .step 1108571201 6 [(.small 2, 6), (.small 5, 2), (.small 11, 1), (.step 62987 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1108648171 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 53, 1), (.step 33203 2 [(.small 2, 1), (.small 13, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 1108725127 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 53, 1), (.step 183503 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1108801907 2 [(.small 2, 1), (.step 554400953 3 [(.small 2, 3), (.small 7, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1), (.step 11971 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 1108878803 2 [(.small 2, 1), (.small 47, 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1), (.step 5647 3 [(.small 2, 1), (.small 3, 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 1108955689 17 [(.small 2, 3), (.small 3, 1), (.step 46206487 5 [(.small 2, 1), (.small 3, 2), (.small 89, 1), (.step 28843 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 1109032609 7 [(.small 2, 5), (.small 3, 1), (.small 43, 1), (.step 268661 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 101, 1)], 1)],
  .step 1109109511 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1109186443 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 13, 1), (.step 96737 3 [(.small 2, 5), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 1109263361 3 [(.small 2, 10), (.small 5, 1), (.step 216653 2 [(.small 2, 2), (.step 54163 2 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.small 59, 1)], 1)], 1)],
  .step 1109340257 3 [(.small 2, 5), (.step 3527 5 [(.small 2, 1), (.small 41, 1), (.small 43, 1)], 1), (.step 9829 10 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 13, 1)], 1)],
  .step 1109417189 2 [(.small 2, 2), (.small 11, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1), (.step 17377 7 [(.small 2, 5), (.small 3, 1), (.small 181, 1)], 1)],
  .step 1109494147 2 [(.small 2, 1), (.small 3, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 202981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 199, 1)], 1)],
  .step 1109571041 3 [(.small 2, 5), (.small 5, 1), (.step 6934819 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 179, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1109647993 5 [(.small 2, 3), (.small 3, 1), (.step 46235333 3 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.step 80831 7 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.small 137, 1)], 1)], 1)],
  .step 1109724877 5 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.step 2371207 5 [(.small 2, 1), (.small 3, 1), (.step 395201 6 [(.small 2, 6), (.small 5, 2), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 1109801813 2 [(.small 2, 2), (.small 7, 1), (.small 29, 1), (.small 109, 1), (.step 12539 2 [(.small 2, 1), (.step 6269 2 [(.small 2, 2), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)], 1)],
  .step 1109878769 3 [(.small 2, 4), (.small 19, 1), (.small 113, 1), (.step 32309 2 [(.small 2, 2), (.small 41, 1), (.small 197, 1)], 1)],
  .step 1109955853 2 [(.small 2, 2), (.small 3, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 16657 5 [(.small 2, 4), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1110032641 23 [(.small 2, 8), (.small 3, 3), (.small 5, 1), (.step 32119 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 101, 1)], 1)],
  .step 1110109573 6 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.small 191, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)],
  .step 1110186559 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 4744387 2 [(.small 2, 1), (.small 3, 3), (.small 103, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 1110263467 11 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 14234147 2 [(.small 2, 1), (.small 31, 1), (.step 229583 7 [(.small 2, 1), (.small 191, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)], 1)],
  .step 1110340457 3 [(.small 2, 3), (.small 23, 1), (.step 6034459 2 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 9227 2 [(.small 2, 1), (.small 7, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)]
]
private theorem block31_14 : Witnesses 57653 57717 := by
  exact certifyTable 57653 57717 data31_14 (by decide) (by decide) (by decide +kernel)

private def data31_15 : List PrimeTree := [
  .step 1110417367 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 9001 7 [(.small 2, 3), (.small 3, 2), (.small 5, 3)], 1)],
  .step 1110494327 5 [(.small 2, 1), (.small 23, 1), (.small 137, 1), (.step 176213 2 [(.small 2, 2), (.step 44053 2 [(.small 2, 2), (.small 3, 1), (.step 3671 13 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)], 1)],
  .step 1110571283 2 [(.small 2, 1), (.step 555285641 3 [(.small 2, 3), (.small 5, 1), (.small 7, 2), (.small 13, 1), (.small 19, 1), (.small 31, 1), (.small 37, 1)], 1)],
  .step 1110648271 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 29641 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 1110725249 3 [(.small 2, 7), (.step 2351 13 [(.small 2, 1), (.small 5, 2), (.small 47, 1)], 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)],
  .step 1110802207 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 151, 1), (.small 173, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 1110879163 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 29, 1), (.small 67, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1110956123 2 [(.small 2, 1), (.small 109, 1), (.small 127, 1), (.step 40127 5 [(.small 2, 1), (.step 20063 5 [(.small 2, 1), (.small 7, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)], 1)],
  .step 1111033111 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 3366767 5 [(.small 2, 1), (.small 13, 1), (.step 129491 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1111110083 2 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.step 1271293 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 9631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 107, 1)], 1)], 1)],
  .step 1111187117 2 [(.small 2, 2), (.small 13, 1), (.small 17, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)],
  .step 1111264051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 29, 1), (.small 43, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)],
  .step 1111341037 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 7123981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 3209 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 1111418023 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 2), (.step 99643 3 [(.small 2, 1), (.small 3, 1), (.step 16607 5 [(.small 2, 1), (.small 19, 2), (.small 23, 1)], 1)], 1)],
  .step 1111495097 3 [(.small 2, 3), (.small 37, 1), (.step 3755051 2 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 53, 1), (.small 109, 1)], 1)],
  .step 1111572101 3 [(.small 2, 2), (.small 5, 2), (.small 179, 1), (.step 62099 2 [(.small 2, 1), (.small 61, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 1111649167 3 [(.small 2, 1), (.small 3, 2), (.step 61758287 5 [(.small 2, 1), (.small 181, 1), (.step 170603 2 [(.small 2, 1), (.small 197, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 1111726027 2 [(.small 2, 1), (.small 3, 3), (.small 59, 1), (.small 173, 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 1111803013 5 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.small 43, 1), (.small 103, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)],
  .step 1111880041 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1), (.step 3433 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1111957043 5 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1), (.step 3467 2 [(.small 2, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 1112034037 14 [(.small 2, 2), (.small 3, 1), (.step 92669503 3 [(.small 2, 1), (.small 3, 1), (.step 3209 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1), (.step 4813 2 [(.small 2, 2), (.small 3, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 1112111051 2 [(.small 2, 1), (.small 5, 2), (.small 31, 1), (.step 717491 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 1112188081 31 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 4634117 2 [(.small 2, 2), (.step 1158529 13 [(.small 2, 7), (.small 3, 1), (.small 7, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1112265169 13 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 59, 1), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)],
  .step 1112342117 2 [(.small 2, 2), (.step 278085529 11 [(.small 2, 3), (.small 3, 3), (.small 7, 1), (.step 183919 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.small 151, 1)], 1)], 1)],
  .step 1112419129 7 [(.small 2, 3), (.small 3, 1), (.small 31, 1), (.small 179, 1), (.step 8353 5 [(.small 2, 5), (.small 3, 2), (.small 29, 1)], 1)],
  .step 1112496169 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 178973 2 [(.small 2, 2), (.small 101, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1112573221 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.step 153247 3 [(.small 2, 1), (.small 3, 1), (.step 25541 2 [(.small 2, 2), (.small 5, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1112650229 2 [(.small 2, 2), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1), (.step 95819 2 [(.small 2, 1), (.small 23, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 1112727257 3 [(.small 2, 3), (.small 47, 1), (.small 59, 1), (.step 50159 7 [(.small 2, 1), (.small 31, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 1112804347 2 [(.small 2, 1), (.small 3, 1), (.small 257, 1), (.step 721663 5 [(.small 2, 1), (.small 3, 1), (.step 120277 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 257, 1)], 1)], 1)]
]
private theorem block31_15 : Witnesses 57717 57781 := by
  exact certifyTable 57717 57781 data31_15 (by decide) (by decide) (by decide +kernel)

theorem window31part3 : Witnesses 57525 57781 := (combine (combine (combine block31_12 block31_13) block31_14) block31_15)
end Yamamura.Research.AdaptiveBandTwoCore
