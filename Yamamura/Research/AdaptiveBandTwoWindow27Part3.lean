module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data27_12 : List PrimeTree := [
  .step 74570693 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 115793 3 [(.small 2, 4), (.step 7237 2 [(.small 2, 2), (.small 3, 3), (.small 67, 1)], 1)], 1)],
  .step 74590589 2 [(.small 2, 2), (.small 31, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)],
  .step 74610527 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1), (.small 83, 1), (.small 131, 1)],
  .step 74630483 2 [(.small 2, 1), (.step 37315241 3 [(.small 2, 3), (.small 5, 1), (.small 19, 1), (.small 37, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 74650439 13 [(.small 2, 1), (.step 37325219 2 [(.small 2, 1), (.small 7, 1), (.step 2666087 5 [(.small 2, 1), (.small 29, 1), (.small 43, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)], 1)],
  .step 74670367 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 336353 3 [(.small 2, 5), (.small 23, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 74690437 7 [(.small 2, 2), (.small 3, 1), (.small 131, 1), (.step 47513 3 [(.small 2, 3), (.step 5939 2 [(.small 2, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 74710297 5 [(.small 2, 3), (.small 3, 3), (.step 345881 3 [(.small 2, 3), (.small 5, 1), (.step 8647 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 131, 1)], 1)], 1)],
  .step 74730263 5 [(.small 2, 1), (.step 37365131 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 131, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 74750231 23 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 325001 3 [(.small 2, 3), (.small 5, 5), (.small 13, 1)], 1)],
  .step 74770193 6 [(.small 2, 4), (.small 7, 1), (.small 37, 1), (.step 18043 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 97, 1)], 1)],
  .step 74790161 7 [(.small 2, 4), (.small 5, 1), (.small 47, 1), (.step 19891 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 74810143 3 [(.small 2, 1), (.small 3, 4), (.small 11, 1), (.step 41981 2 [(.small 2, 2), (.small 5, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)],
  .step 74830211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 82231 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)], 1)],
  .step 74850079 13 [(.small 2, 1), (.small 3, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 9769 13 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 74870063 5 [(.small 2, 1), (.step 37435031 7 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 47, 1), (.step 3463 3 [(.small 2, 1), (.small 3, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)],
  .step 74890097 3 [(.small 2, 4), (.small 19, 1), (.step 246349 2 [(.small 2, 2), (.small 3, 3), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 74910049 19 [(.small 2, 5), (.small 3, 1), (.small 149, 1), (.step 5237 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 74930029 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1), (.step 60623 5 [(.small 2, 1), (.small 17, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 74950021 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 416389 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 4957 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 74970013 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 157, 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)],
  .step 74990011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2499667 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 73, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 75010031 13 [(.small 2, 1), (.small 5, 1), (.step 7501003 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.step 6907 2 [(.small 2, 1), (.small 3, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 75030037 6 [(.small 2, 2), (.small 3, 1), (.step 6252503 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 7057 5 [(.small 2, 4), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 75050033 3 [(.small 2, 4), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 12781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 71, 1)], 1)],
  .step 75070027 2 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.step 219503 5 [(.small 2, 1), (.step 109751 11 [(.small 2, 1), (.small 5, 3), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 75090061 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.step 13457 3 [(.small 2, 4), (.small 29, 2)], 1)],
  .step 75110069 2 [(.small 2, 2), (.small 11, 1), (.small 59, 1), (.step 28933 2 [(.small 2, 2), (.small 3, 1), (.step 2411 6 [(.small 2, 1), (.small 5, 1), (.small 241, 1)], 1)], 1)],
  .step 75130061 2 [(.small 2, 2), (.small 5, 1), (.step 3756503 5 [(.small 2, 1), (.small 41, 1), (.small 61, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 75150113 3 [(.small 2, 5), (.step 2348441 3 [(.small 2, 3), (.small 5, 1), (.step 58711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 103, 1)], 1)], 1)],
  .step 75170129 3 [(.small 2, 4), (.small 11, 1), (.step 427103 5 [(.small 2, 1), (.small 13, 1), (.step 16427 2 [(.small 2, 1), (.small 43, 1), (.small 191, 1)], 1)], 1)],
  .step 75190139 2 [(.small 2, 1), (.step 37595069 2 [(.small 2, 2), (.small 7, 1), (.small 71, 1), (.step 18911 14 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 61, 1)], 1)], 1)]
]
private theorem block27_12 : Witnesses 14957 15021 := by
  exact certifyTable 14957 15021 data27_12 (by decide) (by decide) (by decide +kernel)

private def data27_13 : List PrimeTree := [
  .step 75210169 14 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)],
  .step 75230179 3 [(.small 2, 1), (.small 3, 1), (.step 12538363 14 [(.small 2, 1), (.small 3, 1), (.step 2089727 5 [(.small 2, 1), (.small 139, 1), (.step 7517 2 [(.small 2, 2), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 75250229 2 [(.small 2, 2), (.small 17, 1), (.step 1106621 2 [(.small 2, 2), (.small 5, 1), (.step 55331 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 75270259 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 597383 5 [(.small 2, 1), (.step 298691 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 251, 1)], 1)], 1)],
  .step 75290321 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.step 4337 3 [(.small 2, 4), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 75310351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 53, 1), (.step 9473 3 [(.small 2, 8), (.small 37, 1)], 1)],
  .step 75330373 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 31, 1), (.small 37, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 75350417 3 [(.small 2, 4), (.step 4709401 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 47, 1), (.small 167, 1)], 1)],
  .step 75370501 7 [(.small 2, 2), (.small 3, 4), (.small 5, 3), (.step 1861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 75390551 11 [(.small 2, 1), (.small 5, 2), (.small 23, 1), (.step 65557 5 [(.small 2, 2), (.small 3, 3), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 75410593 5 [(.small 2, 5), (.small 3, 1), (.step 785527 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 59, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 75430687 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 292367 5 [(.small 2, 1), (.small 17, 1), (.step 8599 3 [(.small 2, 1), (.small 3, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)], 1)],
  .step 75450679 6 [(.small 2, 1), (.small 3, 1), (.step 12575113 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 23, 1), (.small 109, 1)], 1)],
  .step 75470749 2 [(.small 2, 2), (.small 3, 1), (.step 6289229 2 [(.small 2, 2), (.small 11, 1), (.small 19, 1), (.step 7523 2 [(.small 2, 1), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 75490817 3 [(.small 2, 9), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 75510871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 5813 2 [(.small 2, 2), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 75531013 5 [(.small 2, 2), (.small 3, 1), (.step 6294251 2 [(.small 2, 1), (.small 5, 3), (.small 17, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 75551039 7 [(.small 2, 1), (.small 151, 1), (.step 250169 3 [(.small 2, 3), (.step 31271 7 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.small 59, 1)], 1)], 1)],
  .step 75571091 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)],
  .step 75591283 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 109, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)],
  .step 75611267 2 [(.small 2, 1), (.step 37805633 3 [(.small 2, 6), (.step 590713 5 [(.small 2, 3), (.small 3, 1), (.small 151, 1), (.small 163, 1)], 1)], 1)],
  .step 75631373 2 [(.small 2, 2), (.small 229, 1), (.step 82567 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 139, 1)], 1)],
  .step 75651413 2 [(.small 2, 2), (.small 223, 1), (.step 84811 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 257, 1)], 1)],
  .step 75671501 2 [(.small 2, 2), (.small 5, 3), (.step 151343 5 [(.small 2, 1), (.small 31, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 75691613 2 [(.small 2, 2), (.step 18922903 3 [(.small 2, 1), (.small 3, 1), (.small 211, 1), (.step 14947 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 53, 1)], 1)], 1)],
  .step 75711763 2 [(.small 2, 1), (.small 3, 2), (.small 7, 3), (.step 12263 5 [(.small 2, 1), (.step 6131 2 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 75731833 5 [(.small 2, 3), (.small 3, 2), (.small 11, 1), (.step 95621 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 75751889 3 [(.small 2, 4), (.small 71, 1), (.step 66683 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 75772061 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 31, 1), (.small 79, 1)],
  .step 75792089 3 [(.small 2, 3), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 20551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 137, 1)], 1)],
  .step 75812237 2 [(.small 2, 2), (.small 31, 1), (.step 611389 2 [(.small 2, 2), (.small 3, 5), (.small 17, 1), (.small 37, 1)], 1)],
  .step 75832373 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 246209 3 [(.small 2, 6), (.step 3847 5 [(.small 2, 1), (.small 3, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)], 1)]
]
private theorem block27_13 : Witnesses 15021 15085 := by
  exact certifyTable 15021 15085 data27_13 (by decide) (by decide) (by decide +kernel)

private def data27_14 : List PrimeTree := [
  .step 75852421 13 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)],
  .step 75872539 2 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 23, 1), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 75892727 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 19, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 75912841 19 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 210869 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 75932993 3 [(.small 2, 6), (.small 211, 1), (.step 5623 5 [(.small 2, 1), (.small 3, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 75953023 5 [(.small 2, 1), (.small 3, 1), (.step 12658837 5 [(.small 2, 2), (.small 3, 1), (.step 1054903 5 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 75973151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 47, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)],
  .step 75993277 5 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 67, 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)],
  .step 76013449 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.step 8537 3 [(.small 2, 3), (.small 11, 1), (.small 97, 1)], 1)],
  .step 76033577 3 [(.small 2, 3), (.small 31, 1), (.step 306587 5 [(.small 2, 1), (.small 7, 1), (.small 61, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 76053739 2 [(.small 2, 1), (.small 3, 1), (.step 12675623 5 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.step 14503 3 [(.small 2, 1), (.small 3, 1), (.step 2417 3 [(.small 2, 4), (.small 151, 1)], 1)], 1)], 1)],
  .step 76073831 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1086769 7 [(.small 2, 4), (.small 3, 2), (.step 7547 2 [(.small 2, 1), (.small 7, 3), (.small 11, 1)], 1)], 1)],
  .step 76094009 3 [(.small 2, 3), (.small 53, 1), (.small 197, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 76114111 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 233, 1), (.step 10889 3 [(.small 2, 3), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 76134287 5 [(.small 2, 1), (.small 211, 1), (.step 180413 3 [(.small 2, 2), (.small 23, 1), (.small 37, 1), (.small 53, 1)], 1)],
  .step 76154443 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 2), (.step 10729 7 [(.small 2, 3), (.small 3, 2), (.small 149, 1)], 1)],
  .step 76174633 5 [(.small 2, 3), (.small 3, 2), (.step 1057981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 229, 1)], 1)],
  .step 76194743 5 [(.small 2, 1), (.small 13, 1), (.small 137, 1), (.step 21391 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 76214989 2 [(.small 2, 2), (.small 3, 2), (.small 31, 2), (.step 2203 5 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 76235153 3 [(.small 2, 4), (.small 7, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)],
  .step 76255213 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.step 25117 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1)], 1)],
  .step 76275439 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 127, 1), (.step 3229 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 76295551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 508637 2 [(.small 2, 2), (.small 101, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)],
  .step 76315829 2 [(.small 2, 2), (.step 19078957 11 [(.small 2, 2), (.small 3, 3), (.small 13, 1), (.small 107, 1), (.small 127, 1)], 1)],
  .step 76335971 2 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.small 109, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 76356109 2 [(.small 2, 2), (.small 3, 4), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)],
  .step 76376273 3 [(.small 2, 4), (.small 7, 1), (.step 681931 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 7577 3 [(.small 2, 3), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 76396447 3 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.step 67369 19 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 76416673 10 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.small 53, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 76436881 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 24499 2 [(.small 2, 1), (.small 3, 2), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 76457071 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 849523 2 [(.small 2, 1), (.small 3, 1), (.step 141587 2 [(.small 2, 1), (.step 70793 3 [(.small 2, 3), (.step 8849 3 [(.small 2, 4), (.small 7, 1), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 76477243 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 670853 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 97, 1)], 1)]
]
private theorem block27_14 : Witnesses 15085 15149 := by
  exact certifyTable 15085 15149 data27_14 (by decide) (by decide) (by decide +kernel)

private def data27_15 : List PrimeTree := [
  .step 76497409 11 [(.small 2, 9), (.small 3, 2), (.small 13, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)],
  .step 76517653 2 [(.small 2, 2), (.small 3, 1), (.step 6376471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)], 1)],
  .step 76537843 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)],
  .step 76558039 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 83, 1), (.step 9043 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 137, 1)], 1)],
  .step 76578221 2 [(.small 2, 2), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 10433 3 [(.small 2, 6), (.small 163, 1)], 1)],
  .step 76598453 2 [(.small 2, 2), (.small 7, 1), (.small 139, 1), (.step 19681 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)],
  .step 76618687 5 [(.small 2, 1), (.small 3, 1), (.step 12769781 3 [(.small 2, 2), (.small 5, 1), (.step 638489 3 [(.small 2, 3), (.step 79811 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)], 1)],
  .step 76638911 19 [(.small 2, 1), (.small 5, 1), (.small 197, 1), (.step 38903 5 [(.small 2, 1), (.small 53, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 76659173 2 [(.small 2, 2), (.small 59, 1), (.small 137, 1), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1)],
  .step 76679329 14 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.step 72613 2 [(.small 2, 2), (.small 3, 2), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 76699589 3 [(.small 2, 2), (.small 7, 1), (.step 2739271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 91309 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)], 1)],
  .step 76719763 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 608887 3 [(.small 2, 1), (.small 3, 2), (.step 33827 2 [(.small 2, 1), (.small 13, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 76740011 2 [(.small 2, 1), (.small 5, 1), (.step 7674001 14 [(.small 2, 4), (.small 3, 1), (.small 5, 3), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 76760227 5 [(.small 2, 1), (.small 3, 2), (.small 83, 1), (.small 191, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)],
  .step 76780519 3 [(.small 2, 1), (.small 3, 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1), (.step 3929 3 [(.small 2, 3), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 76800701 3 [(.small 2, 2), (.small 5, 2), (.small 29, 1), (.small 71, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 76820959 3 [(.small 2, 1), (.small 3, 2), (.step 4267831 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 20323 2 [(.small 2, 1), (.small 3, 2), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 76841221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 76861453 2 [(.small 2, 2), (.small 3, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1), (.step 5807 5 [(.small 2, 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 76881731 2 [(.small 2, 1), (.small 5, 1), (.step 7688173 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1), (.step 10859 2 [(.small 2, 1), (.small 61, 1), (.small 89, 1)], 1)], 1)],
  .step 76901921 3 [(.small 2, 5), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)],
  .step 76922233 5 [(.small 2, 3), (.small 3, 1), (.small 41, 1), (.step 78173 2 [(.small 2, 2), (.step 19543 3 [(.small 2, 1), (.small 3, 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 76942447 6 [(.small 2, 1), (.small 3, 1), (.small 7, 6), (.small 109, 1)],
  .step 76962709 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.step 68963 2 [(.small 2, 1), (.small 29, 2), (.small 41, 1)], 1)],
  .step 76982981 2 [(.small 2, 2), (.small 5, 1), (.step 3849149 2 [(.small 2, 2), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 77003261 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 65257 5 [(.small 2, 3), (.small 3, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 77023517 2 [(.small 2, 2), (.step 19255879 6 [(.small 2, 1), (.small 3, 2), (.small 113, 1), (.step 9467 2 [(.small 2, 1), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 77043781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 167, 1), (.small 233, 1)],
  .step 77064023 5 [(.small 2, 1), (.small 7, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 77084363 2 [(.small 2, 1), (.small 23, 1), (.step 1675747 2 [(.small 2, 1), (.small 3, 2), (.step 93097 10 [(.small 2, 3), (.small 3, 3), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 77104613 2 [(.small 2, 2), (.small 13, 1), (.small 53, 1), (.small 101, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)],
  .step 77124877 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 338267 2 [(.small 2, 1), (.small 17, 1), (.step 9949 2 [(.small 2, 2), (.small 3, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)]
]
private theorem block27_15 : Witnesses 15149 15213 := by
  exact certifyTable 15149 15213 data27_15 (by decide) (by decide) (by decide +kernel)

theorem window27part3 : Witnesses 14957 15213 := (combine (combine (combine block27_12 block27_13) block27_14) block27_15)
end Yamamura.Research.AdaptiveBandTwoCore
