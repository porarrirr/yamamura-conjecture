module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_16 : List PrimeTree := [
  .step 148276763 2 [(.small 2, 1), (.small 67, 1), (.step 1106543 5 [(.small 2, 1), (.small 167, 1), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 148304887 6 [(.small 2, 1), (.small 3, 1), (.step 24717481 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 37, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 148333249 19 [(.small 2, 6), (.small 3, 3), (.small 7, 1), (.step 12263 5 [(.small 2, 1), (.step 6131 2 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 148361189 2 [(.small 2, 2), (.step 37090297 5 [(.small 2, 3), (.small 3, 2), (.step 515143 6 [(.small 2, 1), (.small 3, 2), (.step 28619 2 [(.small 2, 1), (.small 41, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 148389287 5 [(.small 2, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 224153 3 [(.small 2, 3), (.step 28019 2 [(.small 2, 1), (.step 14009 3 [(.small 2, 3), (.small 17, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 148417519 3 [(.small 2, 1), (.small 3, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1), (.step 22549 2 [(.small 2, 2), (.small 3, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 148445569 7 [(.small 2, 7), (.small 3, 3), (.step 42953 3 [(.small 2, 3), (.small 7, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 148473683 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 623839 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 148501861 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 190387 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 148530029 2 [(.small 2, 2), (.step 37132507 2 [(.small 2, 1), (.small 3, 4), (.step 229213 2 [(.small 2, 2), (.small 3, 2), (.step 6367 3 [(.small 2, 1), (.small 3, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)], 1)],
  .step 148558133 2 [(.small 2, 2), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 106417 7 [(.small 2, 4), (.small 3, 2), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 148586267 2 [(.small 2, 1), (.step 74293133 2 [(.small 2, 2), (.step 18573283 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 23, 1), (.small 29, 1)], 1)], 1)],
  .step 148614413 2 [(.small 2, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 105251 2 [(.small 2, 1), (.small 5, 3), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 148642631 7 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.small 181, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 148670741 2 [(.small 2, 2), (.small 5, 1), (.step 7433537 3 [(.small 2, 6), (.small 11, 1), (.step 10559 23 [(.small 2, 1), (.step 5279 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 148698889 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 476599 3 [(.small 2, 1), (.small 3, 1), (.step 79433 3 [(.small 2, 3), (.step 9929 3 [(.small 2, 3), (.small 17, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 148727077 5 [(.small 2, 2), (.small 3, 1), (.step 12393923 2 [(.small 2, 1), (.step 6196961 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 148755293 2 [(.small 2, 2), (.small 7, 1), (.step 5312689 11 [(.small 2, 4), (.small 3, 1), (.step 110681 3 [(.small 2, 3), (.small 5, 1), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 148783379 2 [(.small 2, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 59561 3 [(.small 2, 3), (.small 5, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 148811573 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.step 21517 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 163, 1)], 1)],
  .step 148839731 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.step 60259 3 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 83, 1)], 1)],
  .step 148867967 5 [(.small 2, 1), (.small 13, 1), (.small 41, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)],
  .step 148896161 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 6997 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)],
  .step 148924271 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1353857 3 [(.small 2, 7), (.small 7, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 148952527 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 2467 2 [(.small 2, 1), (.small 3, 2), (.small 137, 1)], 1)],
  .step 148980631 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 149, 1), (.step 33329 3 [(.small 2, 4), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 149008829 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 51241 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)],
  .step 149037059 2 [(.small 2, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1), (.step 35809 13 [(.small 2, 5), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 149065207 5 [(.small 2, 1), (.small 3, 1), (.step 24844201 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 47, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 149093491 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 2), (.step 4201 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1)],
  .step 149121629 3 [(.small 2, 2), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1), (.step 39119 11 [(.small 2, 1), (.step 19559 13 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 127, 1)], 1)], 1)],
  .step 149149807 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 112481 3 [(.small 2, 5), (.small 5, 1), (.small 19, 1), (.small 37, 1)], 1)]
]
private theorem block28_16 : Witnesses 21091 21155 := by
  exact certifyTable 21091 21155 data28_16 (by decide) (by decide) (by decide +kernel)

private def data28_17 : List PrimeTree := [
  .step 149178031 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 171469 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 149206219 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.step 122501 2 [(.small 2, 2), (.small 5, 4), (.small 7, 2)], 1)],
  .step 149234443 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 154487 5 [(.small 2, 1), (.step 77243 2 [(.small 2, 1), (.small 11, 1), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 149262643 5 [(.small 2, 1), (.small 3, 3), (.step 2764123 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 12451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 83, 1)], 1)], 1)],
  .step 149290879 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 103, 1), (.step 21961 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 61, 1)], 1)],
  .step 149319101 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.small 103, 1), (.small 109, 1)],
  .step 149347343 5 [(.small 2, 1), (.small 43, 1), (.small 73, 1), (.step 23789 2 [(.small 2, 2), (.small 19, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 149375627 2 [(.small 2, 1), (.step 74687813 2 [(.small 2, 2), (.small 53, 1), (.step 352301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 149403893 2 [(.small 2, 2), (.small 11, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 2659 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 149431981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2490533 2 [(.small 2, 2), (.small 11, 1), (.small 23, 2), (.small 107, 1)], 1)],
  .step 149460239 11 [(.small 2, 1), (.small 31, 1), (.step 2410649 3 [(.small 2, 3), (.step 301331 2 [(.small 2, 1), (.small 5, 1), (.step 30133 5 [(.small 2, 2), (.small 3, 5), (.small 31, 1)], 1)], 1)], 1)],
  .step 149488483 3 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 13, 1), (.small 47, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 149516687 5 [(.small 2, 1), (.small 11, 1), (.step 6796213 6 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.small 79, 1), (.small 107, 1)], 1)],
  .step 149544973 2 [(.small 2, 2), (.small 3, 2), (.small 19, 2), (.small 37, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 149573173 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1780633 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 3533 2 [(.small 2, 2), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)], 1)],
  .step 149601461 2 [(.small 2, 2), (.small 5, 1), (.step 2251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 3)], 1), (.step 3323 2 [(.small 2, 1), (.small 11, 1), (.small 151, 1)], 1)],
  .step 149629681 13 [(.small 2, 4), (.small 3, 5), (.small 5, 1), (.small 43, 1), (.small 179, 1)],
  .step 149657983 5 [(.small 2, 1), (.small 3, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 22093 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 149686169 3 [(.small 2, 3), (.small 29, 1), (.small 193, 1), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 149714419 19 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 3564629 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.small 31, 1), (.small 89, 1)], 1)],
  .step 149742773 2 [(.small 2, 2), (.small 31, 1), (.step 1207603 2 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 19, 1), (.small 107, 1)], 1)],
  .step 149770997 2 [(.small 2, 2), (.small 19, 1), (.small 67, 2), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)],
  .step 149799217 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 149827501 2 [(.small 2, 2), (.small 3, 2), (.small 5, 4), (.step 6659 2 [(.small 2, 1), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1)],
  .step 149855851 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 17, 1), (.small 19, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)],
  .step 149884037 2 [(.small 2, 2), (.small 17, 1), (.step 2204177 3 [(.small 2, 4), (.small 13, 1), (.step 10597 5 [(.small 2, 2), (.small 3, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)], 1)],
  .step 149912407 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 149940601 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)],
  .step 149968879 11 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 1086731 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 149997139 3 [(.small 2, 1), (.small 3, 1), (.step 24999523 3 [(.small 2, 1), (.small 3, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 7297 5 [(.small 2, 7), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 150025411 17 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 29, 1), (.small 47, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)],
  .step 150053707 2 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 53, 1), (.small 79, 1), (.small 181, 1)]
]
private theorem block28_17 : Witnesses 21155 21219 := by
  exact certifyTable 21155 21219 data28_17 (by decide) (by decide) (by decide +kernel)

private def data28_18 : List PrimeTree := [
  .step 150082039 3 [(.small 2, 1), (.small 3, 3), (.small 23, 1), (.small 149, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)],
  .step 150110297 3 [(.small 2, 3), (.small 7, 1), (.step 2680541 2 [(.small 2, 2), (.small 5, 1), (.small 101, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 150138601 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 37, 1), (.step 6763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1)], 1)],
  .step 150166981 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 278087 5 [(.small 2, 1), (.small 17, 1), (.step 8179 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 47, 1)], 1)], 1)],
  .step 150195229 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 658751 11 [(.small 2, 1), (.small 5, 4), (.small 17, 1), (.small 31, 1)], 1)],
  .step 150223517 2 [(.small 2, 2), (.step 3119 7 [(.small 2, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1), (.step 12041 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)],
  .step 150251821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 53, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)],
  .step 150280111 6 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.step 185531 2 [(.small 2, 1), (.small 5, 1), (.step 18553 5 [(.small 2, 3), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 150308423 5 [(.small 2, 1), (.small 11, 1), (.step 6832201 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 59, 1), (.small 193, 1)], 1)],
  .step 150336727 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 233, 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)],
  .step 150365071 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1670723 2 [(.small 2, 1), (.small 43, 1), (.step 19427 2 [(.small 2, 1), (.small 11, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)], 1)],
  .step 150393367 5 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 363269 2 [(.small 2, 2), (.small 197, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 150421693 2 [(.small 2, 2), (.small 3, 1), (.step 12535141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.step 3541 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 150450067 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 37, 1), (.step 17377 7 [(.small 2, 5), (.small 3, 1), (.small 181, 1)], 1)],
  .step 150478381 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 107, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)],
  .step 150506677 2 [(.small 2, 2), (.small 3, 2), (.small 19, 2), (.small 37, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)],
  .step 150535013 2 [(.small 2, 2), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 55589 2 [(.small 2, 2), (.small 13, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)],
  .step 150563377 5 [(.small 2, 4), (.small 3, 2), (.small 73, 1), (.step 14323 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1)], 1)],
  .step 150591691 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 557747 2 [(.small 2, 1), (.small 7, 1), (.step 39839 7 [(.small 2, 1), (.step 19919 7 [(.small 2, 1), (.small 23, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 150620023 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)],
  .step 150648401 6 [(.small 2, 4), (.small 5, 2), (.small 7, 1), (.small 173, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 150676723 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 41, 1), (.step 29167 3 [(.small 2, 1), (.small 3, 1), (.step 4861 11 [(.small 2, 2), (.small 3, 5), (.small 5, 1)], 1)], 1)],
  .step 150705059 2 [(.small 2, 1), (.small 7, 1), (.small 127, 1), (.step 84761 7 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.small 163, 1)], 1)],
  .step 150733417 5 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.step 216571 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 7219 2 [(.small 2, 1), (.small 3, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 150761861 2 [(.small 2, 2), (.small 5, 1), (.step 7538093 2 [(.small 2, 2), (.step 1884523 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 150790163 2 [(.small 2, 1), (.small 23, 1), (.step 3278047 3 [(.small 2, 1), (.small 3, 1), (.step 546341 3 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 150818489 3 [(.small 2, 3), (.small 47, 1), (.step 401113 5 [(.small 2, 3), (.small 3, 4), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 150846853 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 19, 1), (.step 50893 2 [(.small 2, 2), (.small 3, 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 150875251 2 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 201167 5 [(.small 2, 1), (.small 7, 1), (.step 14369 3 [(.small 2, 5), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)],
  .step 150903583 5 [(.small 2, 1), (.small 3, 1), (.small 137, 1), (.step 183581 2 [(.small 2, 2), (.small 5, 1), (.small 67, 1), (.small 137, 1)], 1)],
  .step 150931951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 17, 1), (.small 29, 1), (.small 157, 1)],
  .step 150960343 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 71, 1), (.step 27259 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 59, 1)], 1)]
]
private theorem block28_18 : Witnesses 21219 21283 := by
  exact certifyTable 21219 21283 data28_18 (by decide) (by decide) (by decide +kernel)

private def data28_19 : List PrimeTree := [
  .step 150988741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)],
  .step 151017079 3 [(.small 2, 1), (.small 3, 1), (.step 25169513 3 [(.small 2, 3), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)], 1)],
  .step 151045463 5 [(.small 2, 1), (.small 23, 1), (.small 139, 1), (.step 23623 6 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 127, 1)], 1)],
  .step 151073843 2 [(.small 2, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 128683 5 [(.small 2, 1), (.small 3, 3), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)],
  .step 151102243 2 [(.small 2, 1), (.small 3, 2), (.small 89, 1), (.step 94321 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 131, 1)], 1)],
  .step 151130621 2 [(.small 2, 2), (.small 5, 1), (.step 7556531 6 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 71, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 151159033 5 [(.small 2, 3), (.small 3, 2), (.step 2099431 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 23327 5 [(.small 2, 1), (.small 107, 1), (.small 109, 1)], 1)], 1)],
  .step 151187479 7 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1938301 18 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 71, 1)], 1)],
  .step 151215811 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 5040527 5 [(.small 2, 1), (.step 2520263 5 [(.small 2, 1), (.step 1260131 2 [(.small 2, 1), (.small 5, 1), (.step 126013 6 [(.small 2, 2), (.small 3, 1), (.step 10501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 7, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 151244207 5 [(.small 2, 1), (.small 17, 1), (.step 4448359 3 [(.small 2, 1), (.small 3, 9), (.small 113, 1)], 1)],
  .step 151272617 6 [(.small 2, 3), (.small 11, 1), (.small 41, 1), (.step 41927 5 [(.small 2, 1), (.step 20963 2 [(.small 2, 1), (.small 47, 1), (.small 223, 1)], 1)], 1)],
  .step 151301021 14 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.step 34231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 163, 1)], 1)],
  .step 151329463 5 [(.small 2, 1), (.small 3, 1), (.step 3527 5 [(.small 2, 1), (.small 41, 1), (.small 43, 1)], 1), (.step 7151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 151357847 5 [(.small 2, 1), (.step 75678923 6 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 118619 2 [(.small 2, 1), (.small 127, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 151386247 3 [(.small 2, 1), (.small 3, 4), (.small 11, 2), (.step 7723 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 13, 1)], 1)],
  .step 151414661 2 [(.small 2, 2), (.small 5, 1), (.step 7570733 2 [(.small 2, 2), (.small 13, 1), (.small 41, 1), (.small 53, 1), (.small 67, 1)], 1)],
  .step 151443139 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 327799 6 [(.small 2, 1), (.small 3, 2), (.step 18211 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 151471531 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 14143 3 [(.small 2, 1), (.small 3, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 151499927 5 [(.small 2, 1), (.step 75749963 2 [(.small 2, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 50033 5 [(.small 2, 4), (.small 53, 1), (.small 59, 1)], 1)], 1)],
  .step 151528387 2 [(.small 2, 1), (.small 3, 1), (.small 163, 1), (.step 154937 3 [(.small 2, 3), (.small 107, 1), (.small 181, 1)], 1)],
  .step 151556849 3 [(.small 2, 4), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 21577 5 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 151585229 2 [(.small 2, 2), (.step 37896307 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 83, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)],
  .step 151613851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 1010759 7 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 43, 1), (.small 73, 1)], 1)],
  .step 151642103 5 [(.small 2, 1), (.small 29, 1), (.step 2614519 3 [(.small 2, 1), (.small 3, 4), (.step 16139 2 [(.small 2, 1), (.step 8069 2 [(.small 2, 2), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 151670611 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 6173 2 [(.small 2, 2), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)],
  .step 151699013 2 [(.small 2, 2), (.small 43, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)],
  .step 151727447 5 [(.small 2, 1), (.small 13, 1), (.small 53, 1), (.small 103, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 151755917 2 [(.small 2, 2), (.small 13, 2), (.step 224491 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)],
  .step 151784333 2 [(.small 2, 2), (.small 7, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1), (.step 4987 2 [(.small 2, 1), (.small 3, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 151812809 3 [(.small 2, 3), (.small 7, 1), (.step 2710943 5 [(.small 2, 1), (.small 13, 1), (.small 127, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 151841233 7 [(.small 2, 4), (.small 3, 2), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 151869691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 47, 1), (.small 223, 1)]
]
private theorem block28_19 : Witnesses 21283 21347 := by
  exact certifyTable 21283 21347 data28_19 (by decide) (by decide) (by decide +kernel)

theorem window28part4 : Witnesses 21091 21347 := (combine (combine (combine block28_16 block28_17) block28_18) block28_19)
end Yamamura.Research.AdaptiveBandTwoCore
