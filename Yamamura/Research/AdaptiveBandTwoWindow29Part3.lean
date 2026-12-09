module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_12 : List PrimeTree := [
  .step 283182539 2 [(.small 2, 1), (.step 141591269 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 59, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 283221409 31 [(.small 2, 5), (.small 3, 1), (.step 2950223 10 [(.small 2, 1), (.small 11, 2), (.small 73, 1), (.small 167, 1)], 1)],
  .step 283260293 2 [(.small 2, 2), (.small 7, 1), (.small 127, 1), (.step 79657 5 [(.small 2, 3), (.small 3, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)],
  .step 283299143 7 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 31, 1), (.small 101, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 283338059 2 [(.small 2, 1), (.small 23, 1), (.step 6159523 3 [(.small 2, 1), (.small 3, 1), (.step 1026587 2 [(.small 2, 1), (.small 11, 1), (.step 46663 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 283376971 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3148633 7 [(.small 2, 3), (.small 3, 4), (.small 43, 1), (.small 113, 1)], 1)],
  .step 283415767 5 [(.small 2, 1), (.small 3, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 107599 3 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.small 227, 1)], 1)],
  .step 283454723 2 [(.small 2, 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 46301 2 [(.small 2, 2), (.small 5, 2), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 283493533 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3374923 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 283532413 2 [(.small 2, 2), (.small 3, 1), (.step 4019 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1)], 1), (.step 5879 11 [(.small 2, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)],
  .step 283571329 11 [(.small 2, 7), (.small 3, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)],
  .step 283610203 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1152887 5 [(.small 2, 1), (.small 7, 1), (.step 82349 3 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 173, 1)], 1)], 1)],
  .step 283649129 3 [(.small 2, 3), (.small 7, 1), (.small 179, 1), (.step 28297 5 [(.small 2, 3), (.small 3, 3), (.small 131, 1)], 1)],
  .step 283688047 3 [(.small 2, 1), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 56087 5 [(.small 2, 1), (.small 29, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 283726897 10 [(.small 2, 4), (.small 3, 1), (.small 23, 1), (.small 233, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 283765891 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 227, 1), (.step 41669 2 [(.small 2, 2), (.small 11, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 283804727 5 [(.small 2, 1), (.small 37, 1), (.step 3835199 7 [(.small 2, 1), (.small 37, 1), (.step 51827 2 [(.small 2, 1), (.step 25913 3 [(.small 2, 3), (.small 41, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 283843607 5 [(.small 2, 1), (.small 89, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)],
  .step 283882519 3 [(.small 2, 1), (.small 3, 2), (.small 101, 1), (.step 156151 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 283921439 7 [(.small 2, 1), (.step 141960719 23 [(.small 2, 1), (.small 31, 1), (.step 2289689 3 [(.small 2, 3), (.small 157, 1), (.step 1823 5 [(.small 2, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 283960387 5 [(.small 2, 1), (.small 3, 2), (.step 15775577 3 [(.small 2, 3), (.small 61, 1), (.step 32327 5 [(.small 2, 1), (.small 7, 1), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)], 1)],
  .step 283999271 19 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)],
  .step 284038171 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 728303 5 [(.small 2, 1), (.small 241, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 284077093 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.step 42349 2 [(.small 2, 2), (.small 3, 1), (.step 3529 17 [(.small 2, 3), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 284116051 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 43, 1), (.step 14683 3 [(.small 2, 1), (.small 3, 1), (.step 2447 5 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 284154947 2 [(.small 2, 1), (.step 142077473 3 [(.small 2, 5), (.step 4439921 6 [(.small 2, 4), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.small 127, 1)], 1)], 1)],
  .step 284193961 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 47, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 284232811 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 23627 2 [(.small 2, 1), (.step 11813 2 [(.small 2, 2), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 284271781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 364451 2 [(.small 2, 1), (.small 5, 2), (.small 37, 1), (.small 197, 1)], 1)],
  .step 284310721 19 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.step 5807 5 [(.small 2, 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 284349623 5 [(.small 2, 1), (.step 142174811 10 [(.small 2, 1), (.small 5, 1), (.step 14217481 13 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 73, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 284388581 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 19, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)]
]
private theorem block29_12 : Witnesses 29147 29211 := by
  exact certifyTable 29147 29211 data29_12 (by decide) (by decide) (by decide +kernel)

private def data29_13 : List PrimeTree := [
  .step 284427607 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 2494979 2 [(.small 2, 1), (.small 79, 1), (.step 15791 29 [(.small 2, 1), (.small 5, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 284466493 2 [(.small 2, 2), (.small 3, 5), (.step 292661 2 [(.small 2, 2), (.small 5, 1), (.step 14633 3 [(.small 2, 3), (.small 31, 1), (.small 59, 1)], 1)], 1)],
  .step 284505443 2 [(.small 2, 1), (.small 13, 1), (.small 151, 1), (.step 72467 2 [(.small 2, 1), (.small 19, 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 284544367 3 [(.small 2, 1), (.small 3, 1), (.step 6553 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 13, 1)], 1), (.step 7237 2 [(.small 2, 2), (.small 3, 3), (.small 67, 1)], 1)],
  .step 284583421 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 143729 3 [(.small 2, 4), (.small 13, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 284622293 2 [(.small 2, 2), (.step 71155573 2 [(.small 2, 2), (.small 3, 1), (.step 5929631 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 29, 1), (.small 127, 1)], 1)], 1)],
  .step 284661269 3 [(.small 2, 2), (.small 19, 1), (.step 3745543 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 36721 37 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 284700257 3 [(.small 2, 5), (.small 19, 1), (.small 23, 1), (.step 20359 11 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 29, 1)], 1)],
  .step 284739179 2 [(.small 2, 1), (.small 41, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 10007 5 [(.small 2, 1), (.step 5003 2 [(.small 2, 1), (.small 41, 1), (.small 61, 1)], 1)], 1)],
  .step 284778209 3 [(.small 2, 5), (.small 11, 1), (.small 13, 1), (.step 62233 7 [(.small 2, 3), (.small 3, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 284817193 14 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 1078853 2 [(.small 2, 2), (.step 269713 5 [(.small 2, 4), (.small 3, 2), (.step 1873 10 [(.small 2, 4), (.small 3, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 284856107 2 [(.small 2, 1), (.step 142428053 2 [(.small 2, 2), (.small 13, 1), (.small 23, 1), (.step 119087 5 [(.small 2, 1), (.small 11, 1), (.step 5413 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 284895109 2 [(.small 2, 2), (.small 3, 2), (.step 7913753 6 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 284934073 5 [(.small 2, 3), (.small 3, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 6359 13 [(.small 2, 1), (.small 11, 1), (.small 17, 2)], 1)],
  .step 284973047 5 [(.small 2, 1), (.step 142486523 2 [(.small 2, 1), (.step 71243261 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 43, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 285012031 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9500401 31 [(.small 2, 4), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 285051047 5 [(.small 2, 1), (.small 7, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1), (.step 10247 5 [(.small 2, 1), (.small 47, 1), (.small 109, 1)], 1)],
  .step 285090011 6 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 983069 2 [(.small 2, 2), (.small 179, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 285129079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3655501 10 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)],
  .step 285168061 21 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 285207023 5 [(.small 2, 1), (.step 142603511 26 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 5237 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 285246041 3 [(.small 2, 3), (.small 5, 1), (.small 73, 1), (.step 97687 5 [(.small 2, 1), (.small 3, 6), (.small 67, 1)], 1)],
  .step 285285071 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 14713 5 [(.small 2, 3), (.small 3, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 285324029 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 285363073 5 [(.small 2, 7), (.small 3, 2), (.step 247711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 285402049 17 [(.small 2, 6), (.small 3, 1), (.small 47, 1), (.step 31627 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 251, 1)], 1)],
  .step 285441059 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)],
  .step 285480079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 73, 1), (.small 181, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)],
  .step 285519119 7 [(.small 2, 1), (.small 19, 1), (.step 7513661 14 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 11, 1), (.small 17, 1), (.small 41, 1)], 1)],
  .step 285558131 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)],
  .step 285597251 2 [(.small 2, 1), (.small 5, 3), (.step 1142389 7 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 285636257 3 [(.small 2, 5), (.step 8926133 2 [(.small 2, 2), (.step 2231533 2 [(.small 2, 2), (.small 3, 2), (.step 61987 2 [(.small 2, 1), (.small 3, 1), (.step 10331 2 [(.small 2, 1), (.small 5, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)], 1)], 1)]
]
private theorem block29_13 : Witnesses 29211 29275 := by
  exact certifyTable 29211 29275 data29_13 (by decide) (by decide) (by decide +kernel)

private def data29_14 : List PrimeTree := [
  .step 285675211 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 83, 1), (.small 167, 1), (.small 229, 1)],
  .step 285714283 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 6802721 3 [(.small 2, 5), (.small 5, 1), (.small 17, 1), (.small 41, 1), (.small 61, 1)], 1)],
  .step 285753283 2 [(.small 2, 1), (.small 3, 1), (.step 47625547 2 [(.small 2, 1), (.small 3, 1), (.step 7937591 7 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 101, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 285792341 2 [(.small 2, 2), (.small 5, 1), (.small 139, 1), (.small 223, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 285831433 5 [(.small 2, 3), (.small 3, 2), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 6763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1)], 1)],
  .step 285870439 12 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 756271 23 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 285909461 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.small 103, 1), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)],
  .step 285948521 7 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 49991 7 [(.small 2, 1), (.small 5, 1), (.step 4999 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 285987571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 866629 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1), (.small 181, 1)], 1)],
  .step 286026661 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 41, 1), (.step 12919 6 [(.small 2, 1), (.small 3, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 286065683 2 [(.small 2, 1), (.small 7, 1), (.step 20433263 5 [(.small 2, 1), (.step 2861 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 3571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 286104787 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 131, 1), (.step 33091 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 286143853 2 [(.small 2, 2), (.small 3, 1), (.small 211, 1), (.step 113011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3767 5 [(.small 2, 1), (.small 7, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 286182937 5 [(.small 2, 3), (.small 3, 3), (.small 13, 1), (.step 101917 5 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.small 149, 1)], 1)],
  .step 286222009 11 [(.small 2, 3), (.small 3, 1), (.small 31, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)],
  .step 286261021 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 47, 1), (.step 11279 7 [(.small 2, 1), (.step 5639 7 [(.small 2, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 286300109 2 [(.small 2, 2), (.small 79, 1), (.step 906013 5 [(.small 2, 2), (.small 3, 3), (.step 8389 6 [(.small 2, 2), (.small 3, 2), (.small 233, 1)], 1)], 1)],
  .step 286339199 11 [(.small 2, 1), (.step 143169599 11 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.step 26347 3 [(.small 2, 1), (.small 3, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 286378247 5 [(.small 2, 1), (.small 7, 3), (.small 11, 1), (.step 37951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 286417357 2 [(.small 2, 2), (.small 3, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 51551 11 [(.small 2, 1), (.small 5, 2), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 286456507 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 6820393 7 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.step 14957 2 [(.small 2, 2), (.step 3739 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 89, 1)], 1)], 1)], 1)],
  .step 286495523 2 [(.small 2, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1), (.step 113779 2 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.small 43, 1)], 1)],
  .step 286534601 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.small 139, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)],
  .step 286573787 2 [(.small 2, 1), (.small 149, 1), (.step 961657 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 286612793 3 [(.small 2, 3), (.small 17, 1), (.step 2107447 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 37, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 286651957 2 [(.small 2, 2), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 65089 7 [(.small 2, 6), (.small 3, 2), (.small 113, 1)], 1)],
  .step 286691003 2 [(.small 2, 1), (.small 13, 1), (.small 73, 1), (.step 151049 3 [(.small 2, 3), (.small 79, 1), (.small 239, 1)], 1)],
  .step 286730107 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.small 53, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)],
  .step 286769191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1), (.step 87697 17 [(.small 2, 4), (.small 3, 3), (.small 7, 1), (.small 29, 1)], 1)],
  .step 286808537 3 [(.small 2, 3), (.small 7, 1), (.step 5121581 2 [(.small 2, 2), (.small 5, 1), (.step 256079 13 [(.small 2, 1), (.small 61, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 286847417 3 [(.small 2, 3), (.step 35855927 5 [(.small 2, 1), (.small 19, 1), (.small 193, 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 286886539 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 261281 3 [(.small 2, 5), (.small 5, 1), (.small 23, 1), (.small 71, 1)], 1)]
]
private theorem block29_14 : Witnesses 29275 29339 := by
  exact certifyTable 29275 29339 data29_14 (by decide) (by decide) (by decide +kernel)

private def data29_15 : List PrimeTree := [
  .step 286925651 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 19, 1), (.step 27457 7 [(.small 2, 6), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 286964833 10 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 38821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 287004019 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 166669 10 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 287043047 5 [(.small 2, 1), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1), (.step 51869 2 [(.small 2, 2), (.step 12967 3 [(.small 2, 1), (.small 3, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 287082161 3 [(.small 2, 4), (.small 5, 1), (.step 3588527 5 [(.small 2, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 287121271 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9570709 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 163, 1), (.small 233, 1)], 1)],
  .step 287160439 3 [(.small 2, 1), (.small 3, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 77569 13 [(.small 2, 8), (.small 3, 1), (.small 101, 1)], 1)],
  .step 287199599 7 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 1206721 7 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 287238703 5 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1167637 2 [(.small 2, 2), (.small 3, 1), (.step 97303 3 [(.small 2, 1), (.small 3, 1), (.step 16217 3 [(.small 2, 3), (.step 2027 2 [(.small 2, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 287277827 2 [(.small 2, 1), (.small 11, 1), (.step 13058083 3 [(.small 2, 1), (.small 3, 2), (.step 725449 11 [(.small 2, 3), (.small 3, 1), (.small 167, 1), (.small 181, 1)], 1)], 1)],
  .step 287317057 5 [(.small 2, 6), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)],
  .step 287356127 5 [(.small 2, 1), (.small 41, 1), (.small 83, 1), (.step 42221 2 [(.small 2, 2), (.small 5, 1), (.step 2111 7 [(.small 2, 1), (.small 5, 1), (.small 211, 1)], 1)], 1)],
  .step 287395289 3 [(.small 2, 3), (.small 139, 1), (.step 258449 3 [(.small 2, 4), (.small 29, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 287434481 3 [(.small 2, 4), (.small 5, 1), (.small 31, 1), (.step 115901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1), (.small 61, 1)], 1)],
  .step 287473601 3 [(.small 2, 6), (.small 5, 2), (.step 179671 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.small 113, 1)], 1)],
  .step 287512727 5 [(.small 2, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1), (.step 40529 3 [(.small 2, 4), (.small 17, 1), (.small 149, 1)], 1)],
  .step 287551963 3 [(.small 2, 1), (.small 3, 2), (.step 3967 6 [(.small 2, 1), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1), (.step 4027 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 61, 1)], 1)],
  .step 287591077 5 [(.small 2, 2), (.small 3, 2), (.step 7988641 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 89, 1)], 1)],
  .step 287630219 2 [(.small 2, 1), (.step 143815109 2 [(.small 2, 2), (.small 193, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 287669479 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 53, 1), (.small 127, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 287708581 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 1598381 2 [(.small 2, 2), (.small 5, 1), (.small 7, 3), (.small 233, 1)], 1)],
  .step 287747749 2 [(.small 2, 2), (.small 3, 3), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 287787001 13 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.step 95929 26 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 287826101 2 [(.small 2, 2), (.small 5, 2), (.small 223, 1), (.step 12907 2 [(.small 2, 1), (.small 3, 3), (.small 239, 1)], 1)],
  .step 287865293 2 [(.small 2, 2), (.small 11, 2), (.small 13, 1), (.step 45751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 61, 1)], 1)],
  .step 287904443 2 [(.small 2, 1), (.small 7, 1), (.step 20564603 2 [(.small 2, 1), (.small 127, 1), (.step 80963 5 [(.small 2, 1), (.small 7, 1), (.step 5783 7 [(.small 2, 1), (.small 7, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 287943641 3 [(.small 2, 3), (.small 5, 1), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1), (.step 3167 5 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)],
  .step 287982823 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2823361 13 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 173, 1)], 1)],
  .step 288022037 2 [(.small 2, 2), (.small 109, 1), (.step 660601 13 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 288061283 2 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1), (.step 79531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 241, 1)], 1)],
  .step 288100441 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 41, 1), (.small 131, 1), (.small 149, 1)],
  .step 288139669 6 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 101, 1), (.step 7669 2 [(.small 2, 2), (.small 3, 3), (.small 71, 1)], 1)]
]
private theorem block29_15 : Witnesses 29339 29403 := by
  exact certifyTable 29339 29403 data29_15 (by decide) (by decide) (by decide +kernel)

theorem window29part3 : Witnesses 29147 29403 := (combine (combine (combine block29_12 block29_13) block29_14) block29_15)
end Yamamura.Research.AdaptiveBandTwoCore
