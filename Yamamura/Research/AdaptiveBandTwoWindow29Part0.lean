module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_0 : List PrimeTree := [
  .step 268455911 11 [(.small 2, 1), (.small 5, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 17909 2 [(.small 2, 2), (.small 11, 2), (.small 37, 1)], 1)],
  .step 268493893 6 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.small 47, 1), (.step 11071 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 41, 1)], 1)],
  .step 268531649 3 [(.small 2, 6), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 268569419 2 [(.small 2, 1), (.small 13, 1), (.step 10329593 3 [(.small 2, 3), (.small 7, 2), (.small 13, 1), (.step 2027 2 [(.small 2, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 268607323 2 [(.small 2, 1), (.small 3, 2), (.step 14922629 11 [(.small 2, 2), (.small 7, 1), (.step 532951 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 268645141 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 497491 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 103, 1)], 1)],
  .step 268683001 7 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.step 89561 3 [(.small 2, 3), (.small 5, 1), (.step 2239 3 [(.small 2, 1), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 268720831 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 426541 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 268758719 11 [(.small 2, 1), (.small 29, 1), (.small 211, 1), (.step 21961 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 61, 1)], 1)],
  .step 268796543 5 [(.small 2, 1), (.small 7, 1), (.small 131, 1), (.step 146563 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 268834403 2 [(.small 2, 1), (.step 134417201 3 [(.small 2, 4), (.small 5, 2), (.small 71, 1), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)], 1)],
  .step 268872299 2 [(.small 2, 1), (.small 197, 1), (.step 682417 10 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 268910183 5 [(.small 2, 1), (.small 17, 1), (.small 31, 1), (.step 255133 6 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 268948231 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 43, 1), (.step 10973 2 [(.small 2, 2), (.small 13, 1), (.small 211, 1)], 1)],
  .step 268985921 11 [(.small 2, 6), (.small 5, 1), (.small 7, 1), (.small 23, 2), (.small 227, 1)],
  .step 269023819 3 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 37, 1), (.step 3533 2 [(.small 2, 2), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 269061649 7 [(.small 2, 4), (.small 3, 1), (.small 31, 1), (.small 73, 1), (.step 2477 2 [(.small 2, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 269099617 7 [(.small 2, 5), (.small 3, 1), (.step 2803121 3 [(.small 2, 4), (.small 5, 1), (.small 37, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 269137447 3 [(.small 2, 1), (.small 3, 1), (.step 44856241 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 269175301 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 897251 2 [(.small 2, 1), (.small 5, 3), (.small 37, 1), (.small 97, 1)], 1)],
  .step 269213363 2 [(.small 2, 1), (.small 11, 1), (.small 31, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 269251093 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 223, 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)],
  .step 269289023 5 [(.small 2, 1), (.small 127, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)],
  .step 269326891 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 142501 11 [(.small 2, 2), (.small 3, 1), (.small 5, 4), (.small 19, 1)], 1)],
  .step 269364791 11 [(.small 2, 1), (.small 5, 1), (.small 67, 1), (.step 402037 5 [(.small 2, 2), (.small 3, 1), (.step 33503 5 [(.small 2, 1), (.small 7, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 269402797 5 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.step 575647 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 269440609 17 [(.small 2, 5), (.small 3, 1), (.step 2806673 3 [(.small 2, 4), (.small 11, 1), (.small 37, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 269478533 2 [(.small 2, 2), (.step 67369633 5 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.small 131, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 269516437 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 37, 1), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)],
  .step 269554427 2 [(.small 2, 1), (.step 6701 2 [(.small 2, 2), (.small 5, 2), (.small 67, 1)], 1), (.step 20113 10 [(.small 2, 4), (.small 3, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 269592247 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.small 23, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)],
  .step 269630237 2 [(.small 2, 2), (.small 59, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)]
]
private theorem block29_0 : Witnesses 28379 28443 := by
  exact certifyTable 28379 28443 data29_0 (by decide) (by decide) (by decide +kernel)

private def data29_1 : List PrimeTree := [
  .step 269668109 2 [(.small 2, 2), (.step 4243 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1)], 1), (.step 15889 21 [(.small 2, 4), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 269706053 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 2141 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1)], 1)],
  .step 269743963 3 [(.small 2, 1), (.small 3, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 106787 2 [(.small 2, 1), (.small 107, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 269781979 2 [(.small 2, 1), (.small 3, 1), (.small 53, 2), (.step 16007 5 [(.small 2, 1), (.small 53, 1), (.small 151, 1)], 1)],
  .step 269819843 2 [(.small 2, 1), (.step 134909921 3 [(.small 2, 5), (.small 5, 1), (.small 43, 1), (.step 19609 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.small 43, 1)], 1)], 1)],
  .step 269857739 6 [(.small 2, 1), (.small 47, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1), (.step 3463 3 [(.small 2, 1), (.small 3, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 269895709 6 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.small 71, 1), (.step 4591 11 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)],
  .step 269933639 17 [(.small 2, 1), (.small 13, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 28289 6 [(.small 2, 7), (.small 13, 1), (.small 17, 1)], 1)],
  .step 269971571 2 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 19, 1), (.step 11743 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 103, 1)], 1)],
  .step 270009511 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9000317 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1)], 1)],
  .step 270047483 2 [(.small 2, 1), (.small 17, 1), (.small 43, 1), (.step 184711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 131, 1)], 1)],
  .step 270085411 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 14783 5 [(.small 2, 1), (.small 19, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 270123401 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1), (.step 46573 2 [(.small 2, 2), (.small 3, 1), (.step 3881 13 [(.small 2, 3), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 270161363 2 [(.small 2, 1), (.step 135080681 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 270199339 3 [(.small 2, 1), (.small 3, 1), (.step 45033223 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 577349 2 [(.small 2, 2), (.small 37, 1), (.small 47, 1), (.small 83, 1)], 1)], 1)],
  .step 270237251 6 [(.small 2, 1), (.small 5, 3), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 3011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)],
  .step 270275219 2 [(.small 2, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 340397 2 [(.small 2, 2), (.small 7, 1), (.step 12157 2 [(.small 2, 2), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 270313223 5 [(.small 2, 1), (.small 43, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 270351181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 136541 2 [(.small 2, 2), (.small 5, 1), (.step 6827 2 [(.small 2, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 270389213 2 [(.small 2, 2), (.small 59, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 270427127 5 [(.small 2, 1), (.small 17, 2), (.step 467867 6 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 270465103 3 [(.small 2, 1), (.small 3, 3), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 270503063 5 [(.small 2, 1), (.small 107, 1), (.step 1264033 10 [(.small 2, 5), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 270541067 5 [(.small 2, 1), (.small 73, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 4621 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 270579079 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 11, 1), (.small 167, 2)],
  .step 270617027 2 [(.small 2, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 186119 13 [(.small 2, 1), (.step 93059 2 [(.small 2, 1), (.small 7, 1), (.small 17, 2), (.small 23, 1)], 1)], 1)],
  .step 270655013 2 [(.small 2, 2), (.step 2473 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1)], 1), (.step 27361 7 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 19, 1)], 1)],
  .step 270693011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 223, 1), (.step 17341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 2)], 1)],
  .step 270731089 7 [(.small 2, 4), (.small 3, 2), (.small 233, 1), (.step 8069 2 [(.small 2, 2), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 270769063 3 [(.small 2, 1), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 69109 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 270807007 3 [(.small 2, 1), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 160621 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)], 1)],
  .step 270845011 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 130843 2 [(.small 2, 1), (.small 3, 3), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)]
]
private theorem block29_1 : Witnesses 28443 28507 := by
  exact certifyTable 28443 28507 data29_1 (by decide) (by decide) (by decide +kernel)

private def data29_2 : List PrimeTree := [
  .step 270883079 11 [(.small 2, 1), (.small 239, 1), (.step 566701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)],
  .step 270921037 2 [(.small 2, 2), (.small 3, 1), (.step 22576753 7 [(.small 2, 4), (.small 3, 3), (.small 11, 1), (.step 4751 19 [(.small 2, 1), (.small 5, 3), (.small 19, 1)], 1)], 1)],
  .step 270959111 11 [(.small 2, 1), (.small 5, 1), (.step 27095911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 903197 2 [(.small 2, 2), (.small 7, 1), (.step 32257 15 [(.small 2, 9), (.small 3, 2), (.small 7, 1)], 1)], 1)], 1)],
  .step 270997091 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 193, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)],
  .step 271035091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1), (.step 2203 5 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 271073129 3 [(.small 2, 3), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 38461 13 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 271111199 7 [(.small 2, 1), (.small 29, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 6047 5 [(.small 2, 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 271149199 3 [(.small 2, 1), (.small 3, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1), (.step 13241 3 [(.small 2, 3), (.small 5, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 271187201 3 [(.small 2, 8), (.small 5, 2), (.step 42373 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 107, 1)], 1)],
  .step 271225237 5 [(.small 2, 2), (.small 3, 1), (.step 22602103 3 [(.small 2, 1), (.small 3, 1), (.step 3767017 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)], 1)],
  .step 271263259 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 2152883 2 [(.small 2, 1), (.small 37, 1), (.small 47, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 271301309 2 [(.small 2, 2), (.small 197, 1), (.step 344291 2 [(.small 2, 1), (.small 5, 1), (.step 34429 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 151, 1)], 1)], 1)],
  .step 271339379 2 [(.small 2, 1), (.step 135669689 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.step 220243 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 47, 1), (.small 71, 1)], 1)], 1)],
  .step 271377371 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1)],
  .step 271415423 5 [(.small 2, 1), (.step 135707711 23 [(.small 2, 1), (.small 5, 1), (.small 149, 1), (.step 91079 7 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.small 113, 1)], 1)], 1)],
  .step 271453463 5 [(.small 2, 1), (.small 7, 1), (.step 19389533 2 [(.small 2, 2), (.small 67, 1), (.small 71, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 271491613 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3232043 2 [(.small 2, 1), (.small 11, 1), (.small 107, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 271529597 2 [(.small 2, 2), (.small 13, 2), (.step 401671 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 4463 5 [(.small 2, 1), (.small 23, 1), (.small 97, 1)], 1)], 1)],
  .step 271567631 11 [(.small 2, 1), (.small 5, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 39761 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 71, 1)], 1)],
  .step 271605707 2 [(.small 2, 1), (.small 29, 1), (.small 131, 1), (.step 35747 2 [(.small 2, 1), (.small 61, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 271643767 3 [(.small 2, 1), (.small 3, 1), (.step 6551 17 [(.small 2, 1), (.small 5, 2), (.small 131, 1)], 1), (.step 6911 7 [(.small 2, 1), (.small 5, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 271681859 2 [(.small 2, 1), (.small 7, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1), (.step 8123 2 [(.small 2, 1), (.small 31, 1), (.small 131, 1)], 1)],
  .step 271719949 10 [(.small 2, 2), (.small 3, 1), (.step 4357 2 [(.small 2, 2), (.small 3, 2), (.small 11, 2)], 1), (.step 5197 7 [(.small 2, 2), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 271757939 2 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1), (.step 111103 6 [(.small 2, 1), (.small 3, 1), (.step 18517 6 [(.small 2, 2), (.small 3, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)], 1)],
  .step 271796039 7 [(.small 2, 1), (.step 135898019 2 [(.small 2, 1), (.step 67949009 3 [(.small 2, 4), (.small 89, 1), (.step 47717 2 [(.small 2, 2), (.small 79, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 271834207 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2141 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1)], 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 271872163 2 [(.small 2, 1), (.small 3, 2), (.step 15104009 3 [(.small 2, 3), (.small 23, 2), (.small 43, 1), (.small 83, 1)], 1)],
  .step 271910363 2 [(.small 2, 1), (.small 31, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 15497 3 [(.small 2, 3), (.small 13, 1), (.small 149, 1)], 1)],
  .step 271948373 2 [(.small 2, 2), (.small 37, 1), (.step 1837489 7 [(.small 2, 4), (.small 3, 1), (.step 38281 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 271986419 6 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 426311 7 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 272024563 2 [(.small 2, 1), (.small 3, 1), (.step 45337427 2 [(.small 2, 1), (.small 67, 1), (.step 338339 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 3)], 1)], 1)],
  .step 272062627 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1), (.step 2837 2 [(.small 2, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)]
]
private theorem block29_2 : Witnesses 28507 28571 := by
  exact certifyTable 28507 28571 data29_2 (by decide) (by decide) (by decide +kernel)

private def data29_3 : List PrimeTree := [
  .step 272100683 2 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.step 474043 5 [(.small 2, 1), (.small 3, 1), (.small 41, 2), (.small 47, 1)], 1)],
  .step 272138803 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3488959 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 67, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 272176909 10 [(.small 2, 2), (.small 3, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1), (.step 12071 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 71, 1)], 1)],
  .step 272214991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1), (.step 73771 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 272253169 7 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.step 171877 6 [(.small 2, 2), (.small 3, 1), (.step 14323 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 272291191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 148793 3 [(.small 2, 3), (.small 7, 1), (.step 2657 3 [(.small 2, 5), (.small 83, 1)], 1)], 1)],
  .step 272329301 7 [(.small 2, 2), (.small 5, 2), (.step 2723293 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.small 23, 2)], 1)],
  .step 272367443 2 [(.small 2, 1), (.small 139, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)],
  .step 272405563 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.step 317489 3 [(.small 2, 4), (.step 19843 19 [(.small 2, 1), (.small 3, 1), (.step 3307 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 272443681 7 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 137, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 272481791 14 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 272519921 3 [(.small 2, 4), (.small 5, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 9817 5 [(.small 2, 3), (.small 3, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 272558017 5 [(.small 2, 6), (.small 3, 2), (.step 473191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 15773 2 [(.small 2, 2), (.step 3943 3 [(.small 2, 1), (.small 3, 3), (.small 73, 1)], 1)], 1)], 1)],
  .step 272596283 2 [(.small 2, 1), (.small 7, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 9721 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1)], 1)],
  .step 272634281 3 [(.small 2, 3), (.small 5, 1), (.small 59, 1), (.step 115523 2 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.small 89, 1)], 1)],
  .step 272672437 6 [(.small 2, 2), (.small 3, 1), (.step 22722703 3 [(.small 2, 1), (.small 3, 1), (.step 3787117 2 [(.small 2, 2), (.small 3, 1), (.step 315593 3 [(.small 2, 3), (.small 103, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)], 1)],
  .step 272710649 6 [(.small 2, 3), (.small 7, 1), (.small 19, 1), (.step 256307 2 [(.small 2, 1), (.step 128153 3 [(.small 2, 3), (.small 83, 1), (.small 193, 1)], 1)], 1)],
  .step 272748691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 61, 1), (.step 49681 17 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 23, 1)], 1)],
  .step 272786827 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3497267 2 [(.small 2, 1), (.small 67, 1), (.step 26099 2 [(.small 2, 1), (.step 13049 3 [(.small 2, 3), (.small 7, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 272825227 2 [(.small 2, 1), (.small 3, 3), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 5923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 47, 1)], 1)],
  .step 272863127 5 [(.small 2, 1), (.small 61, 1), (.step 2236583 5 [(.small 2, 1), (.step 1118291 2 [(.small 2, 1), (.small 5, 1), (.step 111829 2 [(.small 2, 2), (.small 3, 1), (.step 9319 3 [(.small 2, 1), (.small 3, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 272901337 5 [(.small 2, 3), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 41959 6 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 37, 1)], 1)],
  .step 272939411 6 [(.small 2, 1), (.small 5, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1), (.step 20947 3 [(.small 2, 1), (.small 3, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 272977591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 2), (.step 5413 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 273015857 3 [(.small 2, 4), (.small 47, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 273053993 3 [(.small 2, 3), (.step 4363 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1), (.step 7823 5 [(.small 2, 1), (.step 3911 13 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 273092069 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 140191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4673 3 [(.small 2, 6), (.small 73, 1)], 1)], 1)],
  .step 273130237 2 [(.small 2, 2), (.small 3, 2), (.small 29, 1), (.step 261619 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 6229 2 [(.small 2, 2), (.small 3, 2), (.small 173, 1)], 1)], 1)],
  .step 273168437 2 [(.small 2, 2), (.step 2137 10 [(.small 2, 3), (.small 3, 1), (.small 89, 1)], 1), (.step 31957 2 [(.small 2, 2), (.small 3, 1), (.step 2663 5 [(.small 2, 1), (.small 11, 3)], 1)], 1)],
  .step 273206597 2 [(.small 2, 2), (.small 13, 1), (.small 31, 1), (.step 169483 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 273244729 17 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.step 392593 5 [(.small 2, 4), (.small 3, 1), (.step 8179 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 47, 1)], 1)], 1)],
  .step 273282913 11 [(.small 2, 5), (.small 3, 2), (.small 7, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)]
]
private theorem block29_3 : Witnesses 28571 28635 := by
  exact certifyTable 28571 28635 data29_3 (by decide) (by decide) (by decide +kernel)

theorem window29part0 : Witnesses 28379 28635 := (combine (combine (combine block29_0 block29_1) block29_2) block29_3)
end Yamamura.Research.AdaptiveBandTwoCore
