module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_44 : List PrimeTree := [
  .step 1182980807 7 [(.small 2, 1), (.small 7, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1), (.step 43759 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 1183060297 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1), (.small 233, 1), (.step 2137 10 [(.small 2, 3), (.small 3, 1), (.small 89, 1)], 1)],
  .step 1183139729 3 [(.small 2, 4), (.small 19, 1), (.step 3891907 3 [(.small 2, 1), (.small 3, 2), (.step 216217 15 [(.small 2, 3), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1183219087 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28171883 2 [(.small 2, 1), (.small 89, 1), (.step 158269 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.small 109, 1)], 1)], 1)],
  .step 1183298531 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 4787 2 [(.small 2, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 1183377967 5 [(.small 2, 1), (.small 3, 1), (.small 149, 1), (.step 1323689 3 [(.small 2, 3), (.small 17, 1), (.step 9733 2 [(.small 2, 2), (.small 3, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 1183457419 12 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.step 1379321 3 [(.small 2, 3), (.small 5, 1), (.step 34483 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 1183536899 2 [(.small 2, 1), (.small 23, 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1), (.step 8389 6 [(.small 2, 2), (.small 3, 2), (.small 233, 1)], 1)],
  .step 1183616339 2 [(.small 2, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1), (.step 228233 3 [(.small 2, 3), (.small 47, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1183695811 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.step 326087 5 [(.small 2, 1), (.small 47, 1), (.step 3469 2 [(.small 2, 2), (.small 3, 1), (.small 17, 2)], 1)], 1)],
  .step 1183775237 2 [(.small 2, 2), (.small 7, 1), (.small 251, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)],
  .step 1183854719 11 [(.small 2, 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1), (.step 146191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1183934189 2 [(.small 2, 2), (.step 295983547 2 [(.small 2, 1), (.small 3, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 32909 2 [(.small 2, 2), (.small 19, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 1184013673 7 [(.small 2, 3), (.small 3, 1), (.small 181, 1), (.step 272563 2 [(.small 2, 1), (.small 3, 1), (.step 45427 3 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.small 113, 1)], 1)], 1)],
  .step 1184093221 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1), (.step 9209 3 [(.small 2, 3), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 1184172589 2 [(.small 2, 2), (.small 3, 3), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1), (.step 6823 3 [(.small 2, 1), (.small 3, 2), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1184252039 11 [(.small 2, 1), (.step 592126019 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.step 656459 2 [(.small 2, 1), (.small 11, 1), (.small 53, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1184331563 2 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 867007 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 1184410973 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 347131 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 1184490449 3 [(.small 2, 4), (.step 74030653 5 [(.small 2, 2), (.small 3, 3), (.small 23, 1), (.step 29803 7 [(.small 2, 1), (.small 3, 1), (.step 4967 5 [(.small 2, 1), (.small 13, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1184569949 2 [(.small 2, 2), (.small 37, 1), (.small 241, 1), (.step 33211 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 41, 1)], 1)],
  .step 1184649443 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 732169 23 [(.small 2, 3), (.small 3, 2), (.step 10169 3 [(.small 2, 3), (.small 31, 1), (.small 41, 1)], 1)], 1)],
  .step 1184728903 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 58889 3 [(.small 2, 3), (.small 17, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1184808419 2 [(.small 2, 1), (.small 109, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 15139 2 [(.small 2, 1), (.small 3, 2), (.small 29, 2)], 1)],
  .step 1184887967 5 [(.small 2, 1), (.small 73, 1), (.step 8115671 13 [(.small 2, 1), (.small 5, 1), (.small 79, 1), (.step 10273 10 [(.small 2, 5), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 1184967437 2 [(.small 2, 2), (.small 31, 1), (.step 9556189 2 [(.small 2, 2), (.small 3, 1), (.small 131, 1), (.step 6079 17 [(.small 2, 1), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1185046879 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 61, 1), (.step 87509 2 [(.small 2, 2), (.small 131, 1), (.small 167, 1)], 1)],
  .step 1185126379 2 [(.small 2, 1), (.small 3, 1), (.step 197521063 11 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 113, 1), (.step 17137 5 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 1185205897 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 2351599 6 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 47, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 1185285547 2 [(.small 2, 1), (.small 3, 2), (.step 65849197 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 21187 2 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 107, 1)], 1)], 1)],
  .step 1185364919 7 [(.small 2, 1), (.small 31, 1), (.small 43, 1), (.step 444623 5 [(.small 2, 1), (.step 222311 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 43, 1), (.small 47, 1)], 1)], 1)],
  .step 1185444419 2 [(.small 2, 1), (.step 592722209 3 [(.small 2, 5), (.small 13, 2), (.small 127, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)]
]
private theorem block31_44 : Witnesses 59573 59637 := by
  exact certifyTable 59573 59637 data31_44 (by decide) (by decide) (by decide +kernel)

private def data31_45 : List PrimeTree := [
  .step 1185524191 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.small 43, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)],
  .step 1185603473 3 [(.small 2, 4), (.step 74100217 10 [(.small 2, 3), (.small 3, 1), (.step 3087509 2 [(.small 2, 2), (.step 771877 5 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1185682991 11 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 193423 3 [(.small 2, 1), (.small 3, 1), (.step 32237 2 [(.small 2, 2), (.step 8059 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 1185762497 3 [(.small 2, 6), (.small 43, 1), (.step 430873 19 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1185842011 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 101, 1), (.step 391367 5 [(.small 2, 1), (.small 79, 1), (.step 2477 2 [(.small 2, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1185921589 6 [(.small 2, 2), (.small 3, 1), (.step 98826799 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 5927 5 [(.small 2, 1), (.step 2963 2 [(.small 2, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 1186001077 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 229, 1), (.step 33199 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 1186080613 2 [(.small 2, 2), (.small 3, 1), (.step 98840051 2 [(.small 2, 1), (.small 5, 2), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 1186160153 3 [(.small 2, 3), (.step 148270019 2 [(.small 2, 1), (.small 13, 1), (.step 5702693 2 [(.small 2, 2), (.small 131, 1), (.step 10883 2 [(.small 2, 1), (.step 5441 3 [(.small 2, 6), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1186239683 2 [(.small 2, 1), (.step 593119841 3 [(.small 2, 5), (.small 5, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 9781 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 163, 1)], 1)], 1)],
  .step 1186319273 3 [(.small 2, 3), (.small 107, 1), (.step 1385887 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 7451 2 [(.small 2, 1), (.small 5, 2), (.small 149, 1)], 1)], 1)],
  .step 1186398781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 403537 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1186478431 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1)], 1), (.step 11981 2 [(.small 2, 2), (.small 5, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 1186557899 2 [(.small 2, 1), (.small 101, 1), (.step 5874049 14 [(.small 2, 7), (.small 3, 2), (.step 5099 2 [(.small 2, 1), (.step 2549 2 [(.small 2, 2), (.small 7, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 1186637447 5 [(.small 2, 1), (.step 593318723 2 [(.small 2, 1), (.step 16073 3 [(.small 2, 3), (.small 7, 2), (.small 41, 1)], 1), (.step 18457 5 [(.small 2, 3), (.small 3, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)], 1)],
  .step 1186717013 2 [(.small 2, 2), (.small 13, 1), (.small 97, 1), (.step 235273 5 [(.small 2, 3), (.small 3, 1), (.step 9803 2 [(.small 2, 1), (.small 13, 2), (.small 29, 1)], 1)], 1)],
  .step 1186796549 10 [(.small 2, 2), (.small 7, 1), (.step 42385591 12 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 2131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)], 1)],
  .step 1186876091 2 [(.small 2, 1), (.small 5, 1), (.small 251, 1), (.step 472859 2 [(.small 2, 1), (.step 236429 2 [(.small 2, 2), (.step 59107 2 [(.small 2, 1), (.small 3, 1), (.step 9851 2 [(.small 2, 1), (.small 5, 2), (.small 197, 1)], 1)], 1)], 1)], 1)],
  .step 1186955647 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.step 1092961 37 [(.small 2, 5), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1187035211 10 [(.small 2, 1), (.small 5, 1), (.small 43, 1), (.small 227, 1), (.step 12161 3 [(.small 2, 7), (.small 5, 1), (.small 19, 1)], 1)],
  .step 1187114881 11 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 88327 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 1187194391 11 [(.small 2, 1), (.small 5, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 358669 2 [(.small 2, 2), (.small 3, 7), (.small 41, 1)], 1)],
  .step 1187274013 5 [(.small 2, 2), (.small 3, 1), (.step 98939501 3 [(.small 2, 2), (.small 5, 3), (.small 11, 1), (.step 17989 2 [(.small 2, 2), (.small 3, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 1187353499 2 [(.small 2, 1), (.small 67, 1), (.small 241, 1), (.step 36767 5 [(.small 2, 1), (.small 31, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 1187433229 2 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 1187512663 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 1663183 3 [(.small 2, 1), (.small 3, 2), (.step 92399 13 [(.small 2, 1), (.step 46199 17 [(.small 2, 1), (.step 23099 2 [(.small 2, 1), (.step 11549 2 [(.small 2, 2), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1187592389 2 [(.small 2, 2), (.small 41, 1), (.step 2683 2 [(.small 2, 1), (.small 3, 2), (.small 149, 1)], 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)],
  .step 1187671871 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 2), (.step 140221 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 1187751421 19 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 59, 1), (.small 97, 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1)],
  .step 1187831053 5 [(.small 2, 2), (.small 3, 2), (.step 3793 5 [(.small 2, 4), (.small 3, 1), (.small 79, 1)], 1), (.step 8699 2 [(.small 2, 1), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)], 1)],
  .step 1187910623 5 [(.small 2, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 2144243 2 [(.small 2, 1), (.small 227, 1), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 1187990231 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 53, 1), (.step 320213 2 [(.small 2, 2), (.small 17, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)]
]
private theorem block31_45 : Witnesses 59637 59701 := by
  exact certifyTable 59637 59701 data31_45 (by decide) (by decide) (by decide +kernel)

private def data31_46 : List PrimeTree := [
  .step 1188069859 2 [(.small 2, 1), (.small 3, 2), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1), (.step 44507 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 17, 2)], 1)],
  .step 1188149419 2 [(.small 2, 1), (.small 3, 3), (.step 22002767 5 [(.small 2, 1), (.small 23, 1), (.step 478321 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 1188229057 10 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.small 109, 1), (.step 8111 11 [(.small 2, 1), (.small 5, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 1188308651 2 [(.small 2, 1), (.small 5, 2), (.small 37, 1), (.small 67, 1), (.step 9587 2 [(.small 2, 1), (.step 4793 3 [(.small 2, 3), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1188388277 2 [(.small 2, 2), (.small 127, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 6703 5 [(.small 2, 1), (.small 3, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)],
  .step 1188467851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 29, 1), (.small 47, 1), (.step 5813 2 [(.small 2, 2), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1188547511 13 [(.small 2, 1), (.small 5, 1), (.step 118854751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 7, 1), (.step 22639 6 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 11, 1)], 1)], 1)],
  .step 1188627173 2 [(.small 2, 2), (.small 31, 1), (.small 73, 1), (.step 131311 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)],
  .step 1188706847 5 [(.small 2, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 1323727 5 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 5381 3 [(.small 2, 2), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 1188786359 13 [(.small 2, 1), (.step 594393179 2 [(.small 2, 1), (.step 297196589 2 [(.small 2, 2), (.small 13, 1), (.step 5715319 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 1188866011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 39628867 2 [(.small 2, 1), (.small 3, 1), (.step 6604811 2 [(.small 2, 1), (.small 5, 1), (.small 199, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 1188945631 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 13210507 2 [(.small 2, 1), (.small 3, 3), (.step 244639 3 [(.small 2, 1), (.small 3, 2), (.step 13591 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 1189025249 3 [(.small 2, 5), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 88259 2 [(.small 2, 1), (.step 44129 3 [(.small 2, 5), (.small 7, 1), (.small 197, 1)], 1)], 1)],
  .step 1189104859 2 [(.small 2, 1), (.small 3, 2), (.step 66061381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 79, 1), (.small 181, 1)], 1)],
  .step 1189184497 5 [(.small 2, 4), (.small 3, 1), (.small 149, 1), (.step 166273 5 [(.small 2, 7), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1189264127 5 [(.small 2, 1), (.small 107, 1), (.step 5557309 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 14939 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 97, 1)], 1)], 1)],
  .step 1189343767 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 29, 1), (.small 157, 1), (.small 197, 1)],
  .step 1189423439 7 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.step 2740607 5 [(.small 2, 1), (.small 11, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1189503103 3 [(.small 2, 1), (.small 3, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1), (.step 162901 10 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 181, 1)], 1)],
  .step 1189582783 5 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 137, 1), (.step 39113 3 [(.small 2, 3), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 1189662401 3 [(.small 2, 6), (.small 5, 2), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1189742051 2 [(.small 2, 1), (.small 5, 2), (.small 7, 2), (.step 485609 3 [(.small 2, 3), (.small 101, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1189821719 7 [(.small 2, 1), (.step 594910859 2 [(.small 2, 1), (.step 297455429 2 [(.small 2, 2), (.small 229, 1), (.step 324733 5 [(.small 2, 2), (.small 3, 1), (.step 27061 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)], 1)], 1)], 1)],
  .step 1189901351 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 47, 1), (.small 191, 1), (.small 241, 1)],
  .step 1189981049 3 [(.small 2, 3), (.small 41, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 12911 23 [(.small 2, 1), (.small 5, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1190060689 7 [(.small 2, 4), (.small 3, 1), (.step 3119 7 [(.small 2, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1), (.step 7949 2 [(.small 2, 2), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1190140351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 1133467 2 [(.small 2, 1), (.small 3, 1), (.step 188911 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 1190220011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 47, 1), (.step 361769 3 [(.small 2, 3), (.small 11, 1), (.step 4111 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 137, 1)], 1)], 1)],
  .step 1190299787 2 [(.small 2, 1), (.small 13, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 11471 11 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 37, 1)], 1)],
  .step 1190379373 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 64123 2 [(.small 2, 1), (.small 3, 1), (.step 10687 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 137, 1)], 1)], 1)],
  .step 1190459071 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.small 191, 1), (.step 3011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)],
  .step 1190538773 2 [(.small 2, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)]
]
private theorem block31_46 : Witnesses 59701 59765 := by
  exact certifyTable 59701 59765 data31_46 (by decide) (by decide) (by decide +kernel)

private def data31_47 : List PrimeTree := [
  .step 1190618441 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.step 2705951 17 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 23, 1), (.small 181, 1)], 1)],
  .step 1190698129 7 [(.small 2, 4), (.small 3, 2), (.small 103, 1), (.step 80279 11 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.small 89, 1)], 1)],
  .step 1190777813 2 [(.small 2, 2), (.small 7, 2), (.step 6075397 2 [(.small 2, 2), (.small 3, 2), (.step 168761 3 [(.small 2, 3), (.small 5, 1), (.step 4219 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 1190857513 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 7649 3 [(.small 2, 5), (.small 239, 1)], 1)],
  .step 1190937247 3 [(.small 2, 1), (.small 3, 1), (.step 6581 14 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 30161 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 1191016933 6 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 2025539 2 [(.small 2, 1), (.step 1012769 3 [(.small 2, 5), (.step 31649 3 [(.small 2, 5), (.small 23, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1191096589 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 79, 1), (.step 114221 2 [(.small 2, 2), (.small 5, 1), (.step 5711 19 [(.small 2, 1), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1191176293 2 [(.small 2, 2), (.small 3, 1), (.step 5557 2 [(.small 2, 2), (.small 3, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1), (.step 17863 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 229, 1)], 1)],
  .step 1191256013 2 [(.small 2, 2), (.step 15667 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1), (.step 19009 23 [(.small 2, 6), (.small 3, 3), (.small 11, 1)], 1)],
  .step 1191335711 11 [(.small 2, 1), (.small 5, 1), (.small 67, 2), (.step 26539 2 [(.small 2, 1), (.small 3, 1), (.step 4423 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 67, 1)], 1)], 1)],
  .step 1191415417 5 [(.small 2, 3), (.small 3, 1), (.step 5023 3 [(.small 2, 1), (.small 3, 4), (.small 31, 1)], 1), (.step 9883 2 [(.small 2, 1), (.small 3, 4), (.small 61, 1)], 1)],
  .step 1191495209 3 [(.small 2, 3), (.step 148936901 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 1191574847 5 [(.small 2, 1), (.small 7, 2), (.small 11, 2), (.small 17, 1), (.small 23, 1), (.small 257, 1)],
  .step 1191654617 3 [(.small 2, 3), (.small 19, 1), (.step 7839833 3 [(.small 2, 3), (.small 7, 1), (.small 11, 2), (.small 13, 1), (.small 89, 1)], 1)],
  .step 1191734287 3 [(.small 2, 1), (.small 3, 1), (.step 198622381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 151, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 1191814081 14 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1191893771 2 [(.small 2, 1), (.small 5, 1), (.step 119189377 10 [(.small 2, 7), (.small 3, 2), (.small 157, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1191973477 2 [(.small 2, 2), (.small 3, 1), (.step 99331123 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 151, 1), (.step 9967 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 151, 1)], 1)], 1)],
  .step 1192053211 14 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 1192133029 2 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.small 157, 1), (.step 11939 2 [(.small 2, 1), (.small 47, 1), (.small 127, 1)], 1)],
  .step 1192212683 2 [(.small 2, 1), (.small 23, 1), (.step 25917667 3 [(.small 2, 1), (.small 3, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 8291 2 [(.small 2, 1), (.small 5, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 1192292441 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1), (.small 107, 1), (.step 7529 3 [(.small 2, 3), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 1192372169 3 [(.small 2, 3), (.small 13, 1), (.small 41, 1), (.step 279637 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1)],
  .step 1192452031 3 [(.small 2, 1), (.small 3, 5), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 6373 2 [(.small 2, 2), (.small 3, 3), (.small 59, 1)], 1)],
  .step 1192531709 2 [(.small 2, 2), (.small 17, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 18061 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)],
  .step 1192611443 2 [(.small 2, 1), (.small 11, 1), (.step 54209611 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 6619 2 [(.small 2, 1), (.small 3, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1192691231 17 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 2909003 2 [(.small 2, 1), (.small 101, 1), (.step 14401 11 [(.small 2, 6), (.small 3, 2), (.small 5, 2)], 1)], 1)],
  .step 1192771031 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.step 471451 10 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 1192850683 5 [(.small 2, 1), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 230369 3 [(.small 2, 5), (.small 23, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1192930451 2 [(.small 2, 1), (.small 5, 2), (.step 4231 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1)], 1), (.step 5639 7 [(.small 2, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)], 1)],
  .step 1193010227 2 [(.small 2, 1), (.step 596505113 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1), (.step 626581 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 59, 2)], 1)], 1)],
  .step 1193089991 7 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 6279421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 14951 19 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 23, 1)], 1)], 1)]
]
private theorem block31_47 : Witnesses 59765 59829 := by
  exact certifyTable 59765 59829 data31_47 (by decide) (by decide) (by decide +kernel)

theorem window31part11 : Witnesses 59573 59829 := (combine (combine (combine block31_44 block31_45) block31_46) block31_47)
end Yamamura.Research.AdaptiveBandTwoCore
