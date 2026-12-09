module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_20 : List PrimeTree := [
  .step 151898161 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 33311 11 [(.small 2, 1), (.small 5, 1), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 151926631 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 13577 3 [(.small 2, 3), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 151955131 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 2713 5 [(.small 2, 3), (.small 3, 1), (.small 113, 1)], 1)],
  .step 151983551 11 [(.small 2, 1), (.small 5, 2), (.step 3039671 13 [(.small 2, 1), (.small 5, 1), (.small 43, 1), (.step 7069 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 152012039 7 [(.small 2, 1), (.step 76006019 2 [(.small 2, 1), (.small 11, 1), (.step 3454819 7 [(.small 2, 1), (.small 3, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 152040599 7 [(.small 2, 1), (.step 76020299 2 [(.small 2, 1), (.small 113, 1), (.step 336373 2 [(.small 2, 2), (.small 3, 1), (.step 28031 19 [(.small 2, 1), (.small 5, 1), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 152068997 2 [(.small 2, 2), (.small 79, 1), (.step 481231 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 5347 3 [(.small 2, 1), (.small 3, 5), (.small 11, 1)], 1)], 1)],
  .step 152097497 3 [(.small 2, 3), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 19661 2 [(.small 2, 2), (.small 5, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 152125931 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 152154439 3 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 152182903 3 [(.small 2, 1), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 66923 2 [(.small 2, 1), (.step 33461 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)],
  .step 152211419 2 [(.small 2, 1), (.step 7829 2 [(.small 2, 2), (.small 19, 1), (.small 103, 1)], 1), (.step 9721 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1)], 1)],
  .step 152239907 2 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)],
  .step 152268401 3 [(.small 2, 4), (.small 5, 2), (.small 151, 1), (.step 2521 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)],
  .step 152296883 2 [(.small 2, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 165181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)], 1)],
  .step 152325379 2 [(.small 2, 1), (.small 3, 2), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 20101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 67, 1)], 1)],
  .step 152353921 13 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 73, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 152382511 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 241877 2 [(.small 2, 2), (.small 17, 1), (.step 3557 2 [(.small 2, 2), (.small 7, 1), (.small 127, 1)], 1)], 1)],
  .step 152410939 3 [(.small 2, 1), (.small 3, 1), (.step 25401823 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 222823 3 [(.small 2, 1), (.small 3, 2), (.step 12379 2 [(.small 2, 1), (.small 3, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 152439439 15 [(.small 2, 1), (.small 3, 1), (.step 25406573 2 [(.small 2, 2), (.small 19, 1), (.step 334297 7 [(.small 2, 3), (.small 3, 2), (.step 4643 5 [(.small 2, 1), (.small 11, 1), (.small 211, 1)], 1)], 1)], 1)],
  .step 152467933 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 668719 3 [(.small 2, 1), (.small 3, 2), (.small 97, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 152496479 7 [(.small 2, 1), (.step 76248239 7 [(.small 2, 1), (.small 11, 1), (.small 53, 1), (.step 65393 3 [(.small 2, 4), (.small 61, 1), (.small 67, 1)], 1)], 1)],
  .step 152524963 2 [(.small 2, 1), (.small 3, 2), (.step 8473609 17 [(.small 2, 3), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 152553487 3 [(.small 2, 1), (.small 3, 1), (.step 25425581 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.small 31, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 152582051 6 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.step 105229 2 [(.small 2, 2), (.small 3, 2), (.small 37, 1), (.small 79, 1)], 1)],
  .step 152610553 5 [(.small 2, 3), (.small 3, 2), (.step 2119591 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 2141 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1)], 1)], 1)],
  .step 152639089 13 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 211, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 152667677 2 [(.small 2, 2), (.small 7, 1), (.step 5452417 5 [(.small 2, 7), (.small 3, 2), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)], 1)],
  .step 152696251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 4), (.small 7, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)],
  .step 152724683 2 [(.small 2, 1), (.small 11, 1), (.step 6942031 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 2), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 152753273 3 [(.small 2, 3), (.small 7, 1), (.small 61, 1), (.small 97, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 152781781 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2546363 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)]
]
private theorem block28_20 : Witnesses 21347 21411 := by
  exact certifyTable 21347 21411 data28_20 (by decide) (by decide) (by decide +kernel)

private def data28_21 : List PrimeTree := [
  .step 152810327 5 [(.small 2, 1), (.small 229, 1), (.step 333647 5 [(.small 2, 1), (.step 166823 5 [(.small 2, 1), (.small 239, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 152838871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 5094629 3 [(.small 2, 2), (.small 7, 2), (.small 11, 1), (.small 17, 1), (.small 139, 1)], 1)],
  .step 152867447 5 [(.small 2, 1), (.small 157, 1), (.step 486839 11 [(.small 2, 1), (.small 11, 1), (.step 22129 19 [(.small 2, 4), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 152896001 3 [(.small 2, 9), (.small 5, 3), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)],
  .step 152924579 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1), (.step 68209 13 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.small 29, 1)], 1)],
  .step 152953103 5 [(.small 2, 1), (.small 137, 1), (.step 558223 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 152981687 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 167, 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)],
  .step 153010223 5 [(.small 2, 1), (.step 76505111 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)], 1)],
  .step 153038819 2 [(.small 2, 1), (.step 76519409 3 [(.small 2, 4), (.small 7, 1), (.small 31, 1), (.step 22039 6 [(.small 2, 1), (.small 3, 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 153067351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 41, 1), (.step 24889 11 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 61, 1)], 1)],
  .step 153095923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1215047 5 [(.small 2, 1), (.small 7, 1), (.small 59, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 153124513 5 [(.small 2, 5), (.small 3, 1), (.step 1595047 3 [(.small 2, 1), (.small 3, 1), (.step 265841 3 [(.small 2, 4), (.small 5, 1), (.step 3323 2 [(.small 2, 1), (.small 11, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 153153079 7 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)],
  .step 153181687 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 2), (.step 10103 5 [(.small 2, 1), (.step 5051 2 [(.small 2, 1), (.small 5, 2), (.small 101, 1)], 1)], 1)],
  .step 153210263 5 [(.small 2, 1), (.small 19, 1), (.step 4031849 3 [(.small 2, 3), (.small 47, 1), (.step 10723 2 [(.small 2, 1), (.small 3, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 153238837 2 [(.small 2, 2), (.small 3, 1), (.step 12769903 6 [(.small 2, 1), (.small 3, 2), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)],
  .step 153267481 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 43, 1), (.step 9901 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 11, 1)], 1)],
  .step 153296053 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 140381 2 [(.small 2, 2), (.small 5, 1), (.step 7019 2 [(.small 2, 1), (.small 11, 2), (.small 29, 1)], 1)], 1)],
  .step 153324643 2 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.small 71, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)],
  .step 153353269 6 [(.small 2, 2), (.small 3, 2), (.small 61, 1), (.step 69833 5 [(.small 2, 3), (.small 7, 1), (.small 29, 1), (.small 43, 1)], 1)],
  .step 153381847 3 [(.small 2, 1), (.small 3, 1), (.step 25563641 3 [(.small 2, 3), (.small 5, 1), (.step 639091 2 [(.small 2, 1), (.small 3, 5), (.small 5, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 153410417 3 [(.small 2, 4), (.small 79, 1), (.step 121369 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 153439021 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 47, 1), (.step 2591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1)], 1)],
  .step 153467621 2 [(.small 2, 2), (.small 5, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 5119 3 [(.small 2, 1), (.small 3, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 153496243 2 [(.small 2, 1), (.small 3, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 10567 6 [(.small 2, 1), (.small 3, 2), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 153524893 5 [(.small 2, 2), (.small 3, 1), (.small 17, 2), (.step 44269 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 153553501 2 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.step 34123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 47, 1)], 1)],
  .step 153582089 3 [(.small 2, 3), (.small 11, 1), (.small 47, 1), (.small 71, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)],
  .step 153610703 5 [(.small 2, 1), (.small 7, 1), (.small 137, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 2)],
  .step 153639331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 393947 2 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 153667963 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 223, 1), (.step 1823 5 [(.small 2, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 153696583 6 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.step 218941 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 89, 1)], 1)]
]
private theorem block28_21 : Witnesses 21411 21475 := by
  exact certifyTable 21411 21475 data28_21 (by decide) (by decide) (by decide +kernel)

private def data28_22 : List PrimeTree := [
  .step 153725227 3 [(.small 2, 1), (.small 3, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 52181 3 [(.small 2, 2), (.small 5, 1), (.step 2609 3 [(.small 2, 4), (.small 163, 1)], 1)], 1)],
  .step 153753883 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 29, 1), (.small 59, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)],
  .step 153782501 2 [(.small 2, 2), (.small 5, 4), (.small 137, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)],
  .step 153811187 2 [(.small 2, 1), (.small 29, 1), (.small 173, 1), (.step 15329 3 [(.small 2, 5), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 153839869 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 8287 3 [(.small 2, 1), (.small 3, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 153868417 5 [(.small 2, 7), (.small 3, 1), (.small 13, 2), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1)],
  .step 153897061 11 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 181, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)],
  .step 153925763 2 [(.small 2, 1), (.step 76962881 3 [(.small 2, 6), (.small 5, 1), (.step 240509 2 [(.small 2, 2), (.step 60127 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 153954391 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 5131813 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 199, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 153983117 3 [(.small 2, 2), (.small 7, 1), (.step 5499397 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 139, 1), (.small 157, 1)], 1)],
  .step 154011743 5 [(.small 2, 1), (.small 167, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)],
  .step 154040371 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 67, 1), (.step 6967 5 [(.small 2, 1), (.small 3, 4), (.small 43, 1)], 1)],
  .step 154069031 7 [(.small 2, 1), (.small 5, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1), (.step 8641 17 [(.small 2, 6), (.small 3, 3), (.small 5, 1)], 1)],
  .step 154097689 13 [(.small 2, 3), (.small 3, 1), (.step 6420737 3 [(.small 2, 8), (.small 7, 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)], 1)],
  .step 154126439 11 [(.small 2, 1), (.small 53, 1), (.small 107, 2), (.small 127, 1)],
  .step 154155011 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 531569 3 [(.small 2, 4), (.step 33223 10 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 113, 1)], 1)], 1)],
  .step 154183709 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.step 9349 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 154212367 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 333793 5 [(.small 2, 5), (.small 3, 2), (.small 19, 1), (.small 61, 1)], 1)],
  .step 154241063 5 [(.small 2, 1), (.small 61, 1), (.step 1264271 13 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 18061 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 154269727 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1977817 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)], 1)],
  .step 154298413 2 [(.small 2, 2), (.small 3, 3), (.step 1428689 3 [(.small 2, 4), (.step 89293 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 154327123 12 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 504337 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 79, 1)], 1)],
  .step 154355797 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)],
  .step 154384523 2 [(.small 2, 1), (.small 107, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 154413179 2 [(.small 2, 1), (.step 8087 5 [(.small 2, 1), (.small 13, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)],
  .step 154441883 2 [(.small 2, 1), (.small 7, 1), (.small 109, 1), (.step 101207 5 [(.small 2, 1), (.small 7, 1), (.step 7229 2 [(.small 2, 2), (.small 13, 1), (.small 139, 1)], 1)], 1)],
  .step 154470581 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 702139 2 [(.small 2, 1), (.small 3, 1), (.step 117023 5 [(.small 2, 1), (.step 58511 13 [(.small 2, 1), (.small 5, 1), (.step 5851 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 154499329 7 [(.small 2, 8), (.small 3, 2), (.step 67057 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 127, 1)], 1)],
  .step 154528001 3 [(.small 2, 8), (.small 5, 3), (.small 11, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)],
  .step 154556783 5 [(.small 2, 1), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 20903 5 [(.small 2, 1), (.small 7, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 154585433 3 [(.small 2, 3), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1), (.step 5281 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 154614181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 368129 3 [(.small 2, 9), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)]
]
private theorem block28_22 : Witnesses 21475 21539 := by
  exact certifyTable 21475 21539 data28_22 (by decide) (by decide) (by decide +kernel)

private def data28_23 : List PrimeTree := [
  .step 154642867 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 2377 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1)], 1)],
  .step 154671607 6 [(.small 2, 1), (.small 3, 4), (.step 954763 5 [(.small 2, 1), (.small 3, 1), (.small 227, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 154700437 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.step 106543 5 [(.small 2, 1), (.small 3, 3), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)], 1)],
  .step 154729013 2 [(.small 2, 2), (.step 38682253 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 19, 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 154757741 2 [(.small 2, 2), (.small 5, 1), (.step 2671 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 1)], 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)],
  .step 154786501 10 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.small 11, 1), (.small 53, 1), (.small 59, 1)],
  .step 154815257 3 [(.small 2, 3), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1), (.step 11953 5 [(.small 2, 4), (.small 3, 2), (.small 83, 1)], 1)],
  .step 154843999 3 [(.small 2, 1), (.small 3, 1), (.step 25807333 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 74159 13 [(.small 2, 1), (.small 7, 1), (.step 5297 3 [(.small 2, 4), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 154872689 3 [(.small 2, 4), (.small 83, 1), (.small 139, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 154901419 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 3688129 23 [(.small 2, 6), (.small 3, 2), (.small 19, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 154930169 3 [(.small 2, 3), (.step 19366271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.small 11, 1), (.step 3593 3 [(.small 2, 3), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)],
  .step 154958917 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1844749 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 154987673 3 [(.small 2, 3), (.small 7, 1), (.small 37, 1), (.small 131, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 155016413 2 [(.small 2, 2), (.small 23, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 2467 2 [(.small 2, 1), (.small 3, 2), (.small 137, 1)], 1)],
  .step 155045173 5 [(.small 2, 2), (.small 3, 1), (.step 12920431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 155073937 5 [(.small 2, 4), (.small 3, 1), (.step 3230707 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1)], 1)],
  .step 155102683 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 7583 5 [(.small 2, 1), (.small 17, 1), (.small 223, 1)], 1)],
  .step 155131517 2 [(.small 2, 2), (.small 127, 1), (.step 305377 5 [(.small 2, 5), (.small 3, 1), (.step 3181 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 155160217 5 [(.small 2, 3), (.small 3, 2), (.step 2155003 3 [(.small 2, 1), (.small 3, 1), (.step 359167 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 155189003 2 [(.small 2, 1), (.small 61, 1), (.small 113, 1), (.step 11257 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 67, 1)], 1)],
  .step 155217757 2 [(.small 2, 2), (.small 3, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1), (.step 5641 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 47, 1)], 1)],
  .step 155246569 23 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.step 340453 2 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.small 193, 1)], 1)],
  .step 155275361 3 [(.small 2, 5), (.small 5, 1), (.small 191, 1), (.step 5081 3 [(.small 2, 3), (.small 5, 1), (.small 127, 1)], 1)],
  .step 155304131 2 [(.small 2, 1), (.small 5, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 59051 10 [(.small 2, 1), (.small 5, 2), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 155332861 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1609 7 [(.small 2, 3), (.small 3, 1), (.small 67, 1)], 2)],
  .step 155361643 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.step 38821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 155390449 13 [(.small 2, 4), (.small 3, 1), (.small 197, 1), (.step 16433 3 [(.small 2, 4), (.small 13, 1), (.small 79, 1)], 1)],
  .step 155419241 3 [(.small 2, 3), (.small 5, 1), (.small 19, 1), (.small 37, 1), (.step 5527 5 [(.small 2, 1), (.small 3, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 155448071 7 [(.small 2, 1), (.small 5, 1), (.step 15544807 3 [(.small 2, 1), (.small 3, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)], 1)],
  .step 155476807 3 [(.small 2, 1), (.small 3, 1), (.step 25912801 11 [(.small 2, 5), (.small 3, 2), (.small 5, 2), (.small 59, 1), (.small 61, 1)], 1)],
  .step 155505611 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 31, 1), (.small 47, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)],
  .step 155534413 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)]
]
private theorem block28_23 : Witnesses 21539 21603 := by
  exact certifyTable 21539 21603 data28_23 (by decide) (by decide) (by decide +kernel)

theorem window28part5 : Witnesses 21347 21603 := (combine (combine (combine block28_20 block28_21) block28_22) block28_23)
end Yamamura.Research.AdaptiveBandTwoCore
