module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data27_4 : List PrimeTree := [
  .step 69552683 2 [(.small 2, 1), (.small 109, 1), (.step 319049 3 [(.small 2, 3), (.small 19, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)],
  .step 69572057 3 [(.small 2, 3), (.small 23, 1), (.small 181, 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)],
  .step 69591211 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 178439 7 [(.small 2, 1), (.small 13, 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)], 1)],
  .step 69610477 7 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 446221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 37, 1), (.small 67, 1)], 1)],
  .step 69629741 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.small 229, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 69649031 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)],
  .step 69668327 11 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.step 20147 6 [(.small 2, 1), (.small 7, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)],
  .step 69687587 2 [(.small 2, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1), (.step 22067 2 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.small 59, 1)], 1)],
  .step 69706873 5 [(.small 2, 3), (.small 3, 3), (.small 53, 1), (.step 6089 3 [(.small 2, 3), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 69726187 3 [(.small 2, 1), (.small 3, 2), (.step 3873677 2 [(.small 2, 2), (.step 968419 2 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 67, 1), (.small 73, 1)], 1)], 1)],
  .step 69745433 3 [(.small 2, 3), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)],
  .step 69764701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 232549 2 [(.small 2, 2), (.small 3, 1), (.step 19379 2 [(.small 2, 1), (.step 9689 3 [(.small 2, 3), (.small 7, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 69784037 3 [(.small 2, 2), (.small 7, 3), (.small 19, 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)],
  .step 69803291 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 240701 2 [(.small 2, 2), (.small 5, 2), (.small 29, 1), (.small 83, 1)], 1)],
  .step 69822593 3 [(.small 2, 7), (.small 7, 1), (.small 149, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)],
  .step 69841909 2 [(.small 2, 2), (.small 3, 2), (.step 1940053 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 67, 1), (.small 127, 1)], 1)],
  .step 69861229 6 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 31, 1), (.step 11047 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 69880501 6 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.small 53, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)],
  .step 69899833 5 [(.small 2, 3), (.small 3, 2), (.small 79, 1), (.step 12289 11 [(.small 2, 12), (.small 3, 1)], 1)],
  .step 69919121 6 [(.small 2, 4), (.small 5, 1), (.step 873989 2 [(.small 2, 2), (.small 151, 1), (.step 1447 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1)], 1)], 1)],
  .step 69938443 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.small 103, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)],
  .step 69957749 2 [(.small 2, 2), (.small 7, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 7159 3 [(.small 2, 1), (.small 3, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)],
  .step 69977071 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 73, 1), (.step 10651 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 71, 1)], 1)],
  .step 69996397 2 [(.small 2, 2), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 12653 2 [(.small 2, 2), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)],
  .step 70015723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.step 87739 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 70035037 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 343309 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.small 67, 1)], 1)],
  .step 70054367 5 [(.small 2, 1), (.small 23, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1), (.step 1283 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 70073687 5 [(.small 2, 1), (.small 23, 1), (.small 29, 1), (.step 52529 3 [(.small 2, 4), (.small 7, 2), (.small 67, 1)], 1)],
  .step 70093019 2 [(.small 2, 1), (.small 89, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)],
  .step 70112423 5 [(.small 2, 1), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 8429 2 [(.small 2, 2), (.small 7, 2), (.small 43, 1)], 1)],
  .step 70131683 2 [(.small 2, 1), (.small 239, 1), (.step 146719 6 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 70151023 3 [(.small 2, 1), (.small 3, 4), (.small 167, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)]
]
private theorem block27_4 : Witnesses 14445 14509 := by
  exact certifyTable 14445 14509 data27_4 (by decide) (by decide) (by decide +kernel)

private def data27_5 : List PrimeTree := [
  .step 70170377 3 [(.small 2, 3), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 28571 2 [(.small 2, 1), (.small 5, 1), (.step 2857 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 70189727 5 [(.small 2, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 57251 2 [(.small 2, 1), (.small 5, 3), (.small 229, 1)], 1)],
  .step 70209101 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.small 53, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 70228559 7 [(.small 2, 1), (.step 35114279 7 [(.small 2, 1), (.step 17557139 2 [(.small 2, 1), (.step 8778569 3 [(.small 2, 3), (.step 1097321 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.step 3919 3 [(.small 2, 1), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 70247803 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)],
  .step 70267133 2 [(.small 2, 2), (.small 13, 1), (.step 1351291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 70286497 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.step 104593 5 [(.small 2, 4), (.small 3, 1), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1)], 1)],
  .step 70305869 2 [(.small 2, 2), (.step 17576467 3 [(.small 2, 1), (.small 3, 1), (.step 2929411 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 70325249 3 [(.small 2, 10), (.small 7, 1), (.step 9811 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 109, 1)], 1)],
  .step 70344601 17 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.step 117241 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)],
  .step 70363961 3 [(.small 2, 3), (.small 5, 1), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 70383323 2 [(.small 2, 1), (.step 4663 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 37, 1)], 1), (.step 7547 2 [(.small 2, 1), (.small 7, 3), (.small 11, 1)], 1)],
  .step 70402741 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.step 28619 2 [(.small 2, 1), (.small 41, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 70422127 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 139, 1), (.step 4967 5 [(.small 2, 1), (.small 13, 1), (.small 191, 1)], 1)],
  .step 70441499 2 [(.small 2, 1), (.step 35220749 2 [(.small 2, 2), (.small 73, 1), (.step 120619 10 [(.small 2, 1), (.small 3, 2), (.step 6701 2 [(.small 2, 2), (.small 5, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 70460843 2 [(.small 2, 1), (.step 35230421 2 [(.small 2, 2), (.small 5, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)],
  .step 70480231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.step 57301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 191, 1)], 1)],
  .step 70499641 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 587497 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 70519021 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 8219 2 [(.small 2, 1), (.small 7, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 70538437 2 [(.small 2, 2), (.small 3, 2), (.step 1959401 3 [(.small 2, 3), (.small 5, 2), (.small 97, 1), (.small 101, 1)], 1)],
  .step 70557821 3 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.step 207523 2 [(.small 2, 1), (.small 3, 5), (.small 7, 1), (.small 61, 1)], 1)],
  .step 70577303 5 [(.small 2, 1), (.small 17, 1), (.step 2075803 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 47, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 70596607 5 [(.small 2, 1), (.small 3, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 3617 3 [(.small 2, 5), (.small 113, 1)], 1)],
  .step 70616083 5 [(.small 2, 1), (.small 3, 1), (.step 11769347 2 [(.small 2, 1), (.step 5884673 3 [(.small 2, 8), (.small 127, 1), (.small 181, 1)], 1)], 1)],
  .step 70635427 11 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.step 32611 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 70654877 2 [(.small 2, 2), (.step 3391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 113, 1)], 1), (.step 5209 17 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1)],
  .step 70674299 2 [(.small 2, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 90841 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 70693709 2 [(.small 2, 2), (.step 17673427 2 [(.small 2, 1), (.small 3, 2), (.small 113, 1), (.step 8689 13 [(.small 2, 4), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 70713157 2 [(.small 2, 2), (.small 3, 1), (.small 43, 2), (.step 3187 2 [(.small 2, 1), (.small 3, 3), (.small 59, 1)], 1)],
  .step 70732559 7 [(.small 2, 1), (.small 13, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 6197 2 [(.small 2, 2), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)], 1)],
  .step 70751929 11 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 226769 3 [(.small 2, 4), (.step 14173 2 [(.small 2, 2), (.small 3, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 70771423 3 [(.small 2, 1), (.small 3, 1), (.step 11795237 2 [(.small 2, 2), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)], 1)]
]
private theorem block27_5 : Witnesses 14509 14573 := by
  exact certifyTable 14509 14573 data27_5 (by decide) (by decide) (by decide +kernel)

private def data27_6 : List PrimeTree := [
  .step 70790939 2 [(.small 2, 1), (.step 35395469 2 [(.small 2, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 22067 2 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.small 59, 1)], 1)], 1)],
  .step 70810211 2 [(.small 2, 1), (.small 5, 1), (.step 7081021 2 [(.small 2, 2), (.small 3, 5), (.small 5, 1), (.small 31, 1), (.small 47, 1)], 1)],
  .step 70829651 2 [(.small 2, 1), (.small 5, 2), (.small 17, 1), (.small 23, 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 70849151 7 [(.small 2, 1), (.small 5, 2), (.small 67, 1), (.step 21149 3 [(.small 2, 2), (.small 17, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 70868591 17 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 545143 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 29, 1), (.small 241, 1)], 1)],
  .step 70887989 2 [(.small 2, 2), (.small 97, 1), (.step 182701 10 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 29, 1)], 1)],
  .step 70907423 5 [(.small 2, 1), (.step 35453711 13 [(.small 2, 1), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1), (.step 5531 10 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)],
  .step 70926923 2 [(.small 2, 1), (.small 11, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)],
  .step 70946327 5 [(.small 2, 1), (.small 11, 1), (.step 3224833 5 [(.small 2, 8), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 70965809 3 [(.small 2, 4), (.small 113, 1), (.step 39251 2 [(.small 2, 1), (.small 5, 3), (.small 157, 1)], 1)],
  .step 70985219 2 [(.small 2, 1), (.step 35492609 3 [(.small 2, 8), (.small 19, 1), (.step 7297 5 [(.small 2, 7), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 71004719 7 [(.small 2, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 23189 2 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 71024189 2 [(.small 2, 2), (.step 17756047 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 23, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 71043617 5 [(.small 2, 5), (.small 7, 1), (.step 317159 13 [(.small 2, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 71063117 2 [(.small 2, 2), (.small 19, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)],
  .step 71082563 2 [(.small 2, 1), (.step 35541281 6 [(.small 2, 5), (.small 5, 1), (.small 191, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 71102029 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 197, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)],
  .step 71121517 2 [(.small 2, 2), (.small 3, 1), (.step 5926793 3 [(.small 2, 3), (.step 740849 3 [(.small 2, 4), (.small 19, 1), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 71141029 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 846917 2 [(.small 2, 2), (.small 7, 2), (.small 29, 1), (.small 149, 1)], 1)],
  .step 71160443 2 [(.small 2, 1), (.small 43, 1), (.step 827447 5 [(.small 2, 1), (.small 79, 1), (.step 5237 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 71179939 2 [(.small 2, 1), (.small 3, 3), (.step 1318147 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 12923 2 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 71199431 7 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.step 120677 2 [(.small 2, 2), (.step 30169 7 [(.small 2, 3), (.small 3, 2), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 71218921 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 593491 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 73, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 71238397 5 [(.small 2, 2), (.small 3, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 8821 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 2)], 1)],
  .step 71257891 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 181, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)],
  .step 71277383 5 [(.small 2, 1), (.small 11, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 5923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 47, 1)], 1)],
  .step 71296879 3 [(.small 2, 1), (.small 3, 1), (.small 17, 2), (.step 41117 2 [(.small 2, 2), (.small 19, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 71316409 7 [(.small 2, 3), (.small 3, 1), (.small 67, 1), (.step 44351 19 [(.small 2, 1), (.small 5, 2), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 71336021 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 509543 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.small 23, 1), (.small 53, 1)], 1)],
  .step 71355451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1), (.step 25037 2 [(.small 2, 2), (.small 11, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 71374903 5 [(.small 2, 1), (.small 3, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 5939 2 [(.small 2, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 71394439 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 23, 1), (.small 73, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)]
]
private theorem block27_6 : Witnesses 14573 14637 := by
  exact certifyTable 14573 14637 data27_6 (by decide) (by decide) (by decide +kernel)

private def data27_7 : List PrimeTree := [
  .step 71413939 2 [(.small 2, 1), (.small 3, 2), (.step 3967441 19 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 71433463 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1), (.step 117877 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 47, 1)], 1)],
  .step 71452963 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)],
  .step 71472529 11 [(.small 2, 4), (.small 3, 2), (.small 19, 1), (.small 151, 1), (.small 173, 1)],
  .step 71492033 3 [(.small 2, 6), (.small 167, 1), (.step 6689 3 [(.small 2, 5), (.small 11, 1), (.small 19, 1)], 1)],
  .step 71511569 3 [(.small 2, 4), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 10667 2 [(.small 2, 1), (.step 5333 2 [(.small 2, 2), (.small 31, 1), (.small 43, 1)], 1)], 1)],
  .step 71531071 21 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 10789 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 71550653 2 [(.small 2, 2), (.small 109, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)],
  .step 71570179 2 [(.small 2, 1), (.small 3, 2), (.step 3976121 3 [(.small 2, 3), (.small 5, 1), (.small 107, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)],
  .step 71589733 2 [(.small 2, 2), (.small 3, 1), (.small 149, 1), (.step 40039 6 [(.small 2, 1), (.small 3, 1), (.step 6673 5 [(.small 2, 4), (.small 3, 1), (.small 139, 1)], 1)], 1)],
  .step 71609221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 397829 2 [(.small 2, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 71628793 10 [(.small 2, 3), (.small 3, 1), (.step 2984533 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1), (.step 3407 5 [(.small 2, 1), (.small 13, 1), (.small 131, 1)], 1)], 1)],
  .step 71648321 3 [(.small 2, 6), (.small 5, 1), (.small 41, 1), (.small 43, 1), (.small 127, 1)],
  .step 71667859 2 [(.small 2, 1), (.small 3, 1), (.step 11944643 2 [(.small 2, 1), (.small 17, 1), (.small 79, 1), (.step 4447 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 71687489 3 [(.small 2, 6), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 4259 2 [(.small 2, 1), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 71706967 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 412109 2 [(.small 2, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 71726527 6 [(.small 2, 1), (.small 3, 3), (.step 1328269 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 71746093 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 103, 1), (.step 1759 6 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 71765647 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 196081 31 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 71785223 5 [(.small 2, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 79939 3 [(.small 2, 1), (.small 3, 2), (.step 4441 21 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 71804791 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1), (.step 21563 2 [(.small 2, 1), (.step 10781 10 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 11, 1)], 1)], 1)],
  .step 71824397 2 [(.small 2, 2), (.small 7, 2), (.small 31, 1), (.step 11821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 197, 1)], 1)],
  .step 71843953 10 [(.small 2, 4), (.small 3, 1), (.step 1496749 14 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.small 23, 1), (.small 29, 1)], 1)],
  .step 71863501 7 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 23, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 71883103 6 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 109913 3 [(.small 2, 3), (.small 11, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 71902661 2 [(.small 2, 2), (.small 5, 1), (.step 3595133 2 [(.small 2, 2), (.small 31, 1), (.small 79, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 71922337 13 [(.small 2, 5), (.small 3, 1), (.small 197, 1), (.step 3803 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 71941931 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 167, 1), (.step 1873 10 [(.small 2, 4), (.small 3, 2), (.small 13, 1)], 1)],
  .step 71961479 7 [(.small 2, 1), (.small 31, 1), (.small 41, 1), (.step 28309 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 71981057 3 [(.small 2, 11), (.small 7, 1), (.step 5021 3 [(.small 2, 2), (.small 5, 1), (.small 251, 1)], 1)],
  .step 72000673 5 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.step 32609 3 [(.small 2, 5), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 72020213 2 [(.small 2, 2), (.small 11, 1), (.step 1636823 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)]
]
private theorem block27_7 : Witnesses 14637 14701 := by
  exact certifyTable 14637 14701 data27_7 (by decide) (by decide) (by decide +kernel)

theorem window27part1 : Witnesses 14445 14701 := (combine (combine (combine block27_4 block27_5) block27_6) block27_7)
end Yamamura.Research.AdaptiveBandTwoCore
