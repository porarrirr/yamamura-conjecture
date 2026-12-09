module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_56 : List PrimeTree := [
  .step 1213678783 3 [(.small 2, 1), (.small 3, 3), (.small 197, 1), (.step 114089 3 [(.small 2, 3), (.small 13, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)],
  .step 1213759219 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1), (.step 286129 11 [(.small 2, 4), (.small 3, 2), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1213839709 2 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 3919 3 [(.small 2, 1), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1213920179 2 [(.small 2, 1), (.step 606960089 6 [(.small 2, 3), (.small 7, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 16447 3 [(.small 2, 1), (.small 3, 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 1214000653 2 [(.small 2, 2), (.small 3, 1), (.small 41, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 5861 3 [(.small 2, 2), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1214081083 2 [(.small 2, 1), (.small 3, 3), (.small 23, 1), (.step 977521 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1214161657 5 [(.small 2, 3), (.small 3, 1), (.small 127, 1), (.step 398347 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 5107 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 37, 1)], 1)], 1)],
  .step 1214242037 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 1885469 2 [(.small 2, 2), (.small 13, 1), (.small 101, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1214322491 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)],
  .step 1214403103 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 6133349 2 [(.small 2, 2), (.small 13, 2), (.small 43, 1), (.small 211, 1)], 1)],
  .step 1214483461 17 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 697979 2 [(.small 2, 1), (.step 348989 3 [(.small 2, 2), (.small 43, 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 1214563991 7 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 5280713 3 [(.small 2, 3), (.small 233, 1), (.step 2833 5 [(.small 2, 4), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 1214644447 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 4129 13 [(.small 2, 5), (.small 3, 1), (.small 43, 1)], 1)],
  .step 1214724913 5 [(.small 2, 4), (.small 3, 1), (.step 25306769 3 [(.small 2, 4), (.step 1581673 5 [(.small 2, 3), (.small 3, 1), (.small 59, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)], 1)],
  .step 1214805391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 40493513 5 [(.small 2, 3), (.small 29, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 1214885963 2 [(.small 2, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1), (.step 505781 3 [(.small 2, 2), (.small 5, 1), (.small 11, 3), (.small 19, 1)], 1)],
  .step 1214966437 2 [(.small 2, 2), (.small 3, 1), (.step 101247203 2 [(.small 2, 1), (.small 7, 1), (.step 7231943 5 [(.small 2, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 7549 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 1215046883 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 191, 1), (.step 26729 3 [(.small 2, 3), (.small 13, 1), (.small 257, 1)], 1)],
  .step 1215127481 6 [(.small 2, 3), (.small 5, 1), (.small 7, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1873 10 [(.small 2, 4), (.small 3, 2), (.small 13, 1)], 1)],
  .step 1215207883 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 127, 1), (.step 75941 2 [(.small 2, 2), (.small 5, 1), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)], 1)],
  .step 1215288397 6 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.step 688939 2 [(.small 2, 1), (.small 3, 1), (.small 199, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 1215368929 7 [(.small 2, 5), (.small 3, 3), (.step 1406677 2 [(.small 2, 2), (.small 3, 1), (.step 117223 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2791 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1215449449 13 [(.small 2, 3), (.small 3, 1), (.step 50643727 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.step 22751 21 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1215529963 3 [(.small 2, 1), (.small 3, 1), (.step 6737 3 [(.small 2, 4), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 30071 13 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 97, 1)], 1)],
  .step 1215610531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 83, 1), (.step 488197 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1), (.small 191, 1)], 1)],
  .step 1215690989 2 [(.small 2, 2), (.small 59, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 17581 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1215771587 2 [(.small 2, 1), (.step 9871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 61583 5 [(.small 2, 1), (.small 41, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 1215852031 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 13509467 2 [(.small 2, 1), (.small 59, 1), (.step 114487 5 [(.small 2, 1), (.small 3, 1), (.step 19081 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 1215932579 2 [(.small 2, 1), (.small 7, 1), (.step 86852327 5 [(.small 2, 1), (.small 11, 1), (.step 3947833 11 [(.small 2, 3), (.small 3, 3), (.small 7, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1216013081 3 [(.small 2, 3), (.small 5, 1), (.small 83, 1), (.step 366269 2 [(.small 2, 2), (.small 7, 1), (.small 103, 1), (.small 127, 1)], 1)],
  .step 1216093603 3 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.step 1967789 3 [(.small 2, 2), (.small 23, 1), (.small 73, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1216174213 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 5179 2 [(.small 2, 1), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)]
]
private theorem block31_56 : Witnesses 60341 60405 := by
  exact certifyTable 60341 60405 data31_56 (by decide) (by decide) (by decide +kernel)

private def data31_57 : List PrimeTree := [
  .step 1216254727 3 [(.small 2, 1), (.small 3, 2), (.small 101, 1), (.small 139, 1), (.step 4813 2 [(.small 2, 2), (.small 3, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 1216335257 3 [(.small 2, 3), (.step 152041907 2 [(.small 2, 1), (.step 76020953 3 [(.small 2, 3), (.small 7, 2), (.small 89, 1), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1)], 1)], 1)],
  .step 1216415771 2 [(.small 2, 1), (.small 5, 1), (.step 121641577 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1216496401 17 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 97, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1216576931 6 [(.small 2, 1), (.small 5, 1), (.step 121657693 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2), (.small 239, 1), (.small 251, 1)], 1)],
  .step 1216657441 7 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 113, 1), (.step 7477 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 89, 1)], 1)],
  .step 1216737971 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1), (.small 103, 1), (.step 4561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 1216818529 14 [(.small 2, 5), (.small 3, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1), (.step 5651 2 [(.small 2, 1), (.small 5, 2), (.small 113, 1)], 1)],
  .step 1216899139 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 2228753 3 [(.small 2, 4), (.step 139297 13 [(.small 2, 5), (.small 3, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1216979653 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 9463 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 83, 1)], 1)],
  .step 1217060267 2 [(.small 2, 1), (.step 608530133 2 [(.small 2, 2), (.small 7, 1), (.step 21733219 7 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 83, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1217140853 2 [(.small 2, 2), (.step 304285213 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 31, 1), (.step 3541 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 1217221367 5 [(.small 2, 1), (.small 41, 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1), (.step 8737 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 1217301923 2 [(.small 2, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)],
  .step 1217382541 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 1844519 29 [(.small 2, 1), (.small 13, 1), (.small 61, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 1217463131 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 113, 1), (.small 179, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1217543759 11 [(.small 2, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 413849 3 [(.small 2, 3), (.small 17, 2), (.small 179, 1)], 1)],
  .step 1217624257 7 [(.small 2, 6), (.small 3, 2), (.step 2113931 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.small 101, 1)], 1)],
  .step 1217704937 5 [(.small 2, 3), (.small 7, 1), (.small 61, 1), (.small 193, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)],
  .step 1217785427 2 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.step 4257991 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.small 17, 1), (.small 23, 1)], 1)],
  .step 1217866099 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 10631 11 [(.small 2, 1), (.small 5, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)],
  .step 1217946643 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 173, 1), (.step 106669 19 [(.small 2, 2), (.small 3, 2), (.step 2963 2 [(.small 2, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 1218027263 5 [(.small 2, 1), (.small 19, 1), (.small 31, 1), (.small 41, 1), (.step 25219 2 [(.small 2, 1), (.small 3, 3), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1218107819 2 [(.small 2, 1), (.step 609053909 2 [(.small 2, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 245983 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 3727 3 [(.small 2, 1), (.small 3, 4), (.small 23, 1)], 1)], 1)], 1)],
  .step 1218188417 3 [(.small 2, 7), (.small 103, 1), (.step 92399 13 [(.small 2, 1), (.step 46199 17 [(.small 2, 1), (.step 23099 2 [(.small 2, 1), (.step 11549 2 [(.small 2, 2), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1218269023 5 [(.small 2, 1), (.small 3, 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1), (.step 133319 7 [(.small 2, 1), (.small 191, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 1218349621 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 257, 1), (.step 8779 11 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 1218430243 2 [(.small 2, 1), (.small 3, 3), (.small 67, 1), (.step 336769 19 [(.small 2, 7), (.small 3, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1218510847 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 7573 2 [(.small 2, 2), (.small 3, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1218591469 2 [(.small 2, 2), (.small 3, 2), (.step 33849763 2 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.step 71413 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1218672101 2 [(.small 2, 2), (.small 5, 2), (.step 12186721 43 [(.small 2, 5), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 31, 1)], 1)],
  .step 1218752699 2 [(.small 2, 1), (.small 43, 1), (.step 14171543 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 23, 1), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)], 1)]
]
private theorem block31_57 : Witnesses 60405 60469 := by
  exact certifyTable 60405 60469 data31_57 (by decide) (by decide) (by decide +kernel)

private def data31_58 : List PrimeTree := [
  .step 1218833327 5 [(.small 2, 1), (.small 17, 1), (.step 35848039 3 [(.small 2, 1), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 17729 3 [(.small 2, 6), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1218913967 5 [(.small 2, 1), (.step 11489 3 [(.small 2, 5), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 53047 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1218994589 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 73, 1), (.step 35081 3 [(.small 2, 3), (.small 5, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1219075211 2 [(.small 2, 1), (.small 5, 1), (.small 23, 2), (.step 230449 11 [(.small 2, 4), (.small 3, 1), (.step 4801 7 [(.small 2, 6), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1219155857 3 [(.small 2, 4), (.step 76197241 11 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 10079 11 [(.small 2, 1), (.step 5039 11 [(.small 2, 1), (.small 11, 1), (.small 229, 1)], 1)], 1)], 1)],
  .step 1219236493 2 [(.small 2, 2), (.small 3, 1), (.small 211, 1), (.step 481531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1)], 1)],
  .step 1219317131 2 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)],
  .step 1219397797 5 [(.small 2, 2), (.small 3, 2), (.step 33872161 23 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 1219478417 3 [(.small 2, 4), (.small 13, 1), (.small 41, 1), (.small 151, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 1219559071 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1), (.step 27449 3 [(.small 2, 3), (.small 47, 1), (.small 73, 1)], 1)],
  .step 1219639717 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.step 1783099 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 59, 1), (.small 73, 1)], 1)],
  .step 1219720373 2 [(.small 2, 2), (.small 13, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 33461 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 239, 1)], 1)],
  .step 1219801039 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 101, 1), (.step 46811 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 151, 1)], 1)],
  .step 1219881701 3 [(.small 2, 2), (.small 5, 2), (.small 19, 1), (.small 97, 1), (.step 6619 2 [(.small 2, 1), (.small 3, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 1219962451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.step 61151 31 [(.small 2, 1), (.small 5, 2), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 1220043017 3 [(.small 2, 3), (.step 152505377 3 [(.small 2, 5), (.step 4765793 3 [(.small 2, 5), (.step 148931 2 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1220123719 6 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 6162241 13 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 131, 1)], 1)],
  .step 1220204341 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1), (.step 7297 5 [(.small 2, 7), (.small 3, 1), (.small 19, 1)], 1)],
  .step 1220285029 2 [(.small 2, 2), (.small 3, 1), (.step 101690419 2 [(.small 2, 1), (.small 3, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 37747 3 [(.small 2, 1), (.small 3, 4), (.small 233, 1)], 1)], 1)],
  .step 1220365777 5 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.step 518863 3 [(.small 2, 1), (.small 3, 1), (.step 86477 2 [(.small 2, 2), (.small 13, 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1220446417 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 137, 1), (.step 26513 3 [(.small 2, 4), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 1220527051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 43, 1), (.step 189229 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1220607737 3 [(.small 2, 3), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1), (.step 35083 2 [(.small 2, 1), (.small 3, 2), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1220688509 2 [(.small 2, 2), (.small 13, 1), (.step 23474779 2 [(.small 2, 1), (.small 3, 1), (.step 3912463 3 [(.small 2, 1), (.small 3, 4), (.step 24151 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1220769107 2 [(.small 2, 1), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1), (.step 142049 3 [(.small 2, 5), (.small 23, 1), (.small 193, 1)], 1)],
  .step 1220849837 2 [(.small 2, 2), (.step 305212459 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2992279 11 [(.small 2, 1), (.small 3, 1), (.small 29, 2), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 1220930507 2 [(.small 2, 1), (.step 610465253 2 [(.small 2, 2), (.step 152616313 5 [(.small 2, 3), (.small 3, 4), (.step 235519 13 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)], 1)], 1)],
  .step 1221011249 3 [(.small 2, 4), (.small 37, 1), (.step 2062519 6 [(.small 2, 1), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)],
  .step 1221091901 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 61, 1), (.step 28597 2 [(.small 2, 2), (.small 3, 1), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)],
  .step 1221172597 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 107, 1), (.step 45289 14 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 37, 1)], 1)],
  .step 1221253357 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 4424831 11 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.step 11959 3 [(.small 2, 1), (.small 3, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 1221334007 5 [(.small 2, 1), (.small 89, 1), (.step 6861427 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 13, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)]
]
private theorem block31_58 : Witnesses 60469 60533 := by
  exact certifyTable 60469 60533 data31_58 (by decide) (by decide) (by decide +kernel)

private def data31_59 : List PrimeTree := [
  .step 1221414707 2 [(.small 2, 1), (.step 610707353 3 [(.small 2, 3), (.small 71, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1)], 1)],
  .step 1221495433 10 [(.small 2, 3), (.small 3, 1), (.small 199, 1), (.step 255757 5 [(.small 2, 2), (.small 3, 1), (.step 21313 5 [(.small 2, 6), (.small 3, 2), (.small 37, 1)], 1)], 1)],
  .step 1221576163 2 [(.small 2, 1), (.small 3, 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1), (.step 67349 2 [(.small 2, 2), (.small 113, 1), (.small 149, 1)], 1)],
  .step 1221656903 5 [(.small 2, 1), (.step 610828451 6 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.small 47, 1), (.step 8963 2 [(.small 2, 1), (.step 4481 3 [(.small 2, 7), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1221737659 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 197, 1), (.step 54401 3 [(.small 2, 7), (.small 5, 2), (.small 17, 1)], 1)],
  .step 1221818303 5 [(.small 2, 1), (.small 251, 1), (.step 2433901 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.small 61, 1)], 1)],
  .step 1221899093 2 [(.small 2, 2), (.step 305474773 6 [(.small 2, 2), (.small 3, 1), (.step 25456231 13 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 282847 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 47, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1221979799 17 [(.small 2, 1), (.small 13, 1), (.small 59, 1), (.small 199, 1), (.step 4003 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1)], 1)],
  .step 1222060529 3 [(.small 2, 4), (.small 13, 1), (.step 5875291 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 97, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1222141231 15 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 4526449 17 [(.small 2, 4), (.small 3, 1), (.small 181, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 1222221977 3 [(.small 2, 3), (.small 53, 1), (.step 2882599 3 [(.small 2, 1), (.small 3, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 1222302713 3 [(.small 2, 3), (.step 152787839 7 [(.small 2, 1), (.small 7, 1), (.step 10913417 3 [(.small 2, 3), (.step 1364177 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1222383433 5 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.step 644717 2 [(.small 2, 2), (.small 89, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 1222464251 10 [(.small 2, 1), (.small 5, 3), (.small 7, 2), (.step 99793 5 [(.small 2, 4), (.small 3, 4), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1222544941 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.small 179, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)],
  .step 1222625689 11 [(.small 2, 3), (.small 3, 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1), (.step 15641 3 [(.small 2, 3), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)],
  .step 1222706491 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 40756883 2 [(.small 2, 1), (.step 20378441 3 [(.small 2, 3), (.small 5, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 1222787197 2 [(.small 2, 2), (.small 3, 2), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 72733 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 1222867931 6 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 6436147 2 [(.small 2, 1), (.small 3, 1), (.small 241, 1), (.step 4451 2 [(.small 2, 1), (.small 5, 2), (.small 89, 1)], 1)], 1)],
  .step 1222948687 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1223029471 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.small 29, 1), (.step 6361 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)],
  .step 1223110249 17 [(.small 2, 3), (.small 3, 1), (.small 97, 1), (.step 525391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 83, 1), (.small 211, 1)], 1)],
  .step 1223190979 2 [(.small 2, 1), (.small 3, 1), (.step 203865163 2 [(.small 2, 1), (.small 3, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 38567 5 [(.small 2, 1), (.small 11, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1223271781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 59, 1), (.small 71, 1), (.small 157, 1)],
  .step 1223352541 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 10039 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 239, 1)], 1)],
  .step 1223433391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 2398889 3 [(.small 2, 3), (.step 299861 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.small 47, 1)], 1)], 1)],
  .step 1223514109 2 [(.small 2, 2), (.small 3, 2), (.step 33986503 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 17, 1), (.small 23, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1223594863 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.small 107, 1), (.step 8783 5 [(.small 2, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1223675669 2 [(.small 2, 2), (.small 41, 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1), (.step 4271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)],
  .step 1223756483 2 [(.small 2, 1), (.small 13, 1), (.small 83, 1), (.small 191, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)],
  .step 1223837221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 89, 1), (.step 7393 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1223918051 11 [(.small 2, 1), (.small 5, 2), (.small 127, 1), (.step 192743 5 [(.small 2, 1), (.small 11, 1), (.step 8761 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 73, 1)], 1)], 1)]
]
private theorem block31_59 : Witnesses 60533 60597 := by
  exact certifyTable 60533 60597 data31_59 (by decide) (by decide) (by decide +kernel)

theorem window31part14 : Witnesses 60341 60597 := (combine (combine (combine block31_56 block31_57) block31_58) block31_59)
end Yamamura.Research.AdaptiveBandTwoCore
