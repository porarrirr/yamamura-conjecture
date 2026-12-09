module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_20 : List PrimeTree := [
  .step 1122764483 2 [(.small 2, 1), (.small 7, 1), (.small 37, 1), (.small 47, 1), (.small 107, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 1122841871 7 [(.small 2, 1), (.small 5, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 223229 2 [(.small 2, 2), (.step 55807 3 [(.small 2, 1), (.small 3, 1), (.small 71, 1), (.small 131, 1)], 1)], 1)],
  .step 1122919261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 31883 2 [(.small 2, 1), (.small 19, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1122996671 17 [(.small 2, 1), (.small 5, 1), (.step 112299667 2 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 210299 2 [(.small 2, 1), (.small 11, 3), (.small 79, 1)], 1)], 1)],
  .step 1123074019 2 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.step 1890697 5 [(.small 2, 3), (.small 3, 1), (.step 78779 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1123151489 3 [(.small 2, 7), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 14797 2 [(.small 2, 2), (.small 3, 3), (.small 137, 1)], 1)],
  .step 1123228949 2 [(.small 2, 2), (.small 41, 1), (.step 6848957 2 [(.small 2, 2), (.small 59, 1), (.step 29021 2 [(.small 2, 2), (.small 5, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1123306231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 83, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 1123383629 2 [(.small 2, 2), (.step 15241 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 127, 1)], 1), (.step 18427 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 83, 1)], 1)],
  .step 1123461023 5 [(.small 2, 1), (.small 47, 1), (.step 11951713 10 [(.small 2, 5), (.small 3, 5), (.small 29, 1), (.small 53, 1)], 1)],
  .step 1123538489 3 [(.small 2, 3), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 300733 5 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1123615853 2 [(.small 2, 2), (.small 37, 1), (.small 61, 1), (.step 124459 3 [(.small 2, 1), (.small 3, 1), (.step 20743 5 [(.small 2, 1), (.small 3, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)], 1)],
  .step 1123693283 2 [(.small 2, 1), (.step 561846641 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1), (.step 132511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1123770749 2 [(.small 2, 2), (.step 6301 10 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 44587 3 [(.small 2, 1), (.small 3, 2), (.step 2477 2 [(.small 2, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1123848191 7 [(.small 2, 1), (.small 5, 1), (.step 112384819 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 68611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1123925501 2 [(.small 2, 2), (.small 5, 3), (.step 2247851 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 61, 1), (.small 67, 1)], 1)],
  .step 1124002927 3 [(.small 2, 1), (.small 3, 3), (.step 20814869 2 [(.small 2, 2), (.small 17, 1), (.small 37, 1), (.step 8273 3 [(.small 2, 4), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 1124080423 7 [(.small 2, 1), (.small 3, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 255589 2 [(.small 2, 2), (.small 3, 1), (.small 19, 2), (.small 59, 1)], 1)],
  .step 1124157829 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.small 167, 1), (.step 15161 3 [(.small 2, 3), (.small 5, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1124235251 2 [(.small 2, 1), (.small 5, 3), (.step 4496941 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 43, 1), (.small 83, 1)], 1)],
  .step 1124312647 10 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 3001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3)], 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)],
  .step 1124390087 5 [(.small 2, 1), (.step 562195043 2 [(.small 2, 1), (.small 223, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1124467579 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 9787 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 233, 1)], 1)],
  .step 1124544989 2 [(.small 2, 2), (.small 7, 1), (.step 40162321 14 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1124622419 2 [(.small 2, 1), (.step 16361 3 [(.small 2, 3), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1), (.step 34369 7 [(.small 2, 6), (.small 3, 1), (.small 179, 1)], 1)],
  .step 1124699869 2 [(.small 2, 2), (.small 3, 2), (.small 97, 1), (.step 322079 7 [(.small 2, 1), (.step 161039 7 [(.small 2, 1), (.small 73, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1124777317 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.step 167677 7 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.small 157, 1)], 1)],
  .step 1124854889 3 [(.small 2, 3), (.small 43, 1), (.step 3269927 5 [(.small 2, 1), (.small 11, 1), (.step 148633 15 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1124932229 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.step 2363303 5 [(.small 2, 1), (.small 73, 1), (.step 16187 2 [(.small 2, 1), (.step 8093 2 [(.small 2, 2), (.small 7, 1), (.small 17, 2)], 1)], 1)], 1)],
  .step 1125009707 2 [(.small 2, 1), (.step 562504853 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 1545343 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 6961 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1125087143 5 [(.small 2, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1), (.step 216947 2 [(.small 2, 1), (.small 67, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)],
  .step 1125164603 2 [(.small 2, 1), (.step 562582301 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 23, 1), (.small 83, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)]
]
private theorem block31_20 : Witnesses 58037 58101 := by
  exact certifyTable 58037 58101 data31_20 (by decide) (by decide) (by decide +kernel)

private def data31_21 : List PrimeTree := [
  .step 1125242071 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 2206357 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 9677 2 [(.small 2, 2), (.small 41, 1), (.small 59, 1)], 1)], 1)],
  .step 1125319571 6 [(.small 2, 1), (.small 5, 1), (.step 112531957 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.step 105367 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1125397043 7 [(.small 2, 1), (.small 7, 1), (.small 11, 2), (.small 17, 1), (.step 39079 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 167, 1)], 1)],
  .step 1125474523 2 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.small 83, 1), (.step 37049 6 [(.small 2, 3), (.small 11, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1125551969 6 [(.small 2, 5), (.small 31, 1), (.small 59, 1), (.step 19231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 1125629471 13 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.step 2297203 5 [(.small 2, 1), (.small 3, 1), (.step 382867 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 5801 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1125706991 13 [(.small 2, 1), (.small 5, 1), (.step 112570699 2 [(.small 2, 1), (.small 3, 1), (.step 18761783 5 [(.small 2, 1), (.small 13, 1), (.small 29, 1), (.small 149, 1), (.small 167, 1)], 1)], 1)],
  .step 1125784433 3 [(.small 2, 4), (.step 70361527 3 [(.small 2, 1), (.small 3, 1), (.step 11726921 3 [(.small 2, 3), (.small 5, 1), (.step 293173 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 1125861901 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 37, 1), (.step 101429 2 [(.small 2, 2), (.step 25357 2 [(.small 2, 2), (.small 3, 1), (.step 2113 5 [(.small 2, 6), (.small 3, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1125939433 7 [(.small 2, 3), (.small 3, 1), (.small 137, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)],
  .step 1126016891 6 [(.small 2, 1), (.small 5, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 200003 2 [(.small 2, 1), (.small 11, 1), (.step 9091 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 101, 1)], 1)], 1)],
  .step 1126094401 14 [(.small 2, 6), (.small 3, 4), (.small 5, 2), (.step 8689 13 [(.small 2, 4), (.small 3, 1), (.small 181, 1)], 1)],
  .step 1126171883 2 [(.small 2, 1), (.small 11, 1), (.step 51189631 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1), (.step 21599 7 [(.small 2, 1), (.step 10799 19 [(.small 2, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1126249447 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 139, 1), (.step 192917 2 [(.small 2, 2), (.small 17, 1), (.step 2837 2 [(.small 2, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1126326919 6 [(.small 2, 1), (.small 3, 1), (.step 187721153 3 [(.small 2, 6), (.step 2933143 3 [(.small 2, 1), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1126404407 5 [(.small 2, 1), (.small 31, 1), (.small 61, 1), (.step 297833 3 [(.small 2, 3), (.small 59, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1126481963 2 [(.small 2, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1), (.step 283463 5 [(.small 2, 1), (.step 141731 2 [(.small 2, 1), (.small 5, 1), (.step 14173 2 [(.small 2, 2), (.small 3, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)], 1)], 1)],
  .step 1126559411 6 [(.small 2, 1), (.small 5, 1), (.small 103, 1), (.step 1093747 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 10723 2 [(.small 2, 1), (.small 3, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1126637009 3 [(.small 2, 4), (.small 7, 3), (.small 29, 1), (.step 7079 7 [(.small 2, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)],
  .step 1126714513 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 304847 5 [(.small 2, 1), (.step 152423 5 [(.small 2, 1), (.small 17, 1), (.step 4483 2 [(.small 2, 1), (.small 3, 3), (.small 83, 1)], 1)], 1)], 1)],
  .step 1126791973 2 [(.small 2, 2), (.small 3, 6), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)],
  .step 1126869551 11 [(.small 2, 1), (.small 5, 2), (.small 197, 1), (.small 233, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 1126947127 3 [(.small 2, 1), (.small 3, 1), (.small 151, 1), (.small 179, 1), (.step 6949 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1)], 1)],
  .step 1127024557 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 13416959 23 [(.small 2, 1), (.small 23, 1), (.small 137, 1), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 1127102087 5 [(.small 2, 1), (.small 11, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 105199 6 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.small 197, 1)], 1)],
  .step 1127179639 6 [(.small 2, 1), (.small 3, 4), (.small 13, 3), (.step 3167 5 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)],
  .step 1127257141 17 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 181, 1), (.step 4513 7 [(.small 2, 5), (.small 3, 1), (.small 47, 1)], 1)],
  .step 1127334709 2 [(.small 2, 2), (.small 3, 2), (.step 31314853 6 [(.small 2, 2), (.small 3, 2), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)],
  .step 1127412263 5 [(.small 2, 1), (.small 191, 1), (.step 2951341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 7027 2 [(.small 2, 1), (.small 3, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1127489767 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 40949 2 [(.small 2, 2), (.small 29, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 1127567453 2 [(.small 2, 2), (.small 11, 1), (.small 37, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1)],
  .step 1127644877 2 [(.small 2, 2), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 515377 5 [(.small 2, 4), (.small 3, 3), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)]
]
private theorem block31_21 : Witnesses 58101 58165 := by
  exact certifyTable 58101 58165 data31_21 (by decide) (by decide) (by decide +kernel)

private def data31_22 : List PrimeTree := [
  .step 1127722439 14 [(.small 2, 1), (.small 17, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1), (.step 25933 2 [(.small 2, 2), (.small 3, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1127800033 7 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1)],
  .step 1127877613 5 [(.small 2, 2), (.small 3, 1), (.small 47, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 5449 7 [(.small 2, 3), (.small 3, 1), (.small 227, 1)], 1)],
  .step 1127955161 3 [(.small 2, 3), (.small 5, 1), (.step 3119 7 [(.small 2, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1), (.step 9041 3 [(.small 2, 4), (.small 5, 1), (.small 113, 1)], 1)],
  .step 1128032687 5 [(.small 2, 1), (.small 11, 1), (.small 233, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 1128110261 2 [(.small 2, 2), (.small 5, 1), (.step 56405513 3 [(.small 2, 3), (.step 7050689 3 [(.small 2, 6), (.small 41, 1), (.step 2687 5 [(.small 2, 1), (.small 17, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 1128187829 2 [(.small 2, 2), (.step 282046957 2 [(.small 2, 2), (.small 3, 1), (.step 23503913 3 [(.small 2, 3), (.small 19, 1), (.small 101, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1128265381 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 569831 11 [(.small 2, 1), (.small 5, 1), (.step 56983 3 [(.small 2, 1), (.small 3, 1), (.step 9497 3 [(.small 2, 3), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1128342931 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.small 109, 1), (.small 127, 1)],
  .step 1128420511 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 767633 3 [(.small 2, 4), (.step 47977 7 [(.small 2, 3), (.small 3, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)], 1)], 1)],
  .step 1128498139 13 [(.small 2, 1), (.small 3, 2), (.step 62694341 2 [(.small 2, 2), (.small 5, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 4219 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 37, 1)], 1)], 1)],
  .step 1128575663 5 [(.small 2, 1), (.small 229, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 5881 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 1128653299 2 [(.small 2, 1), (.small 3, 3), (.step 20900987 2 [(.small 2, 1), (.small 59, 1), (.step 177127 5 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)],
  .step 1128730831 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1), (.step 15749 2 [(.small 2, 2), (.small 31, 1), (.small 127, 1)], 1)],
  .step 1128808423 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 8958797 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.small 29, 1), (.small 59, 1)], 1)],
  .step 1128886039 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)],
  .step 1128963683 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 7330933 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.step 9697 10 [(.small 2, 5), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1129041217 5 [(.small 2, 6), (.small 3, 2), (.step 1960141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1129118867 2 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1), (.step 389083 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 1129196407 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 2), (.step 50093 2 [(.small 2, 2), (.small 7, 1), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1)], 1)],
  .step 1129274051 2 [(.small 2, 1), (.small 5, 2), (.step 22585481 3 [(.small 2, 3), (.small 5, 1), (.small 97, 1), (.step 5821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 1129351649 3 [(.small 2, 5), (.small 139, 1), (.step 253901 2 [(.small 2, 2), (.small 5, 2), (.step 2539 2 [(.small 2, 1), (.small 3, 3), (.small 47, 1)], 1)], 1)],
  .step 1129429247 5 [(.small 2, 1), (.small 11, 2), (.step 4667063 5 [(.small 2, 1), (.step 2333531 2 [(.small 2, 1), (.small 5, 1), (.step 233353 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 1129506949 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.step 1012103 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 67, 1), (.small 83, 1)], 1)],
  .step 1129584503 5 [(.small 2, 1), (.small 79, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 21599 7 [(.small 2, 1), (.step 10799 19 [(.small 2, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 1129662091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 30689 3 [(.small 2, 5), (.small 7, 1), (.small 137, 1)], 1)],
  .step 1129739701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 3765799 7 [(.small 2, 1), (.small 3, 3), (.step 69737 3 [(.small 2, 3), (.small 23, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 1129817323 2 [(.small 2, 1), (.small 3, 8), (.small 29, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)],
  .step 1129894963 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 103, 1), (.small 107, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)],
  .step 1129972607 5 [(.small 2, 1), (.small 7, 1), (.step 8147 2 [(.small 2, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1), (.step 9907 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 127, 1)], 1)],
  .step 1130050249 7 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 5641 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 47, 1)], 1)],
  .step 1130127913 5 [(.small 2, 3), (.small 3, 2), (.small 29, 1), (.step 541249 13 [(.small 2, 6), (.small 3, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)], 1)]
]
private theorem block31_22 : Witnesses 58165 58229 := by
  exact certifyTable 58165 58229 data31_22 (by decide) (by decide) (by decide +kernel)

private def data31_23 : List PrimeTree := [
  .step 1130205511 12 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.step 77999 11 [(.small 2, 1), (.small 59, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1130283137 3 [(.small 2, 7), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1), (.step 7477 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 89, 1)], 1)],
  .step 1130360837 2 [(.small 2, 2), (.small 11, 1), (.step 2917 5 [(.small 2, 2), (.small 3, 6)], 1), (.step 8807 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 1130438447 5 [(.small 2, 1), (.step 565219223 5 [(.small 2, 1), (.small 29, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 24547 2 [(.small 2, 1), (.small 3, 1), (.step 4091 2 [(.small 2, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1130516087 5 [(.small 2, 1), (.small 7, 1), (.step 80751149 2 [(.small 2, 2), (.step 20187787 2 [(.small 2, 1), (.small 3, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1130593729 7 [(.small 2, 6), (.small 3, 1), (.small 11, 1), (.step 535319 7 [(.small 2, 1), (.small 7, 1), (.step 38237 2 [(.small 2, 2), (.small 11, 2), (.small 79, 1)], 1)], 1)],
  .step 1130671403 2 [(.small 2, 1), (.small 7, 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1), (.step 44843 5 [(.small 2, 1), (.small 7, 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)], 1)],
  .step 1130749097 3 [(.small 2, 3), (.step 141343637 2 [(.small 2, 2), (.small 7, 2), (.step 721141 13 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 101, 1)], 1)], 1)],
  .step 1130826701 3 [(.small 2, 2), (.small 5, 2), (.small 103, 1), (.step 109789 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 1130904361 23 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 223, 1), (.step 14087 5 [(.small 2, 1), (.step 7043 2 [(.small 2, 1), (.small 7, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 1130982037 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1), (.step 2473 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1)], 1)],
  .step 1131059689 26 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 4284317 2 [(.small 2, 2), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1131137443 3 [(.small 2, 1), (.small 3, 2), (.step 62840969 3 [(.small 2, 3), (.small 23, 2), (.small 31, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 1131215039 11 [(.small 2, 1), (.step 565607519 7 [(.small 2, 1), (.small 7, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 80963 5 [(.small 2, 1), (.small 7, 1), (.step 5783 7 [(.small 2, 1), (.small 7, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 1131292691 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 10284479 7 [(.small 2, 1), (.small 61, 1), (.step 84299 2 [(.small 2, 1), (.small 113, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1131370367 10 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 4753657 5 [(.small 2, 3), (.small 3, 2), (.small 103, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 1131448063 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 23, 1), (.step 431521 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 1131525739 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 1282909 30 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 9719 17 [(.small 2, 1), (.small 43, 1), (.small 113, 1)], 1)], 1)],
  .step 1131603439 14 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 26942939 7 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.small 71, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1131681119 7 [(.small 2, 1), (.step 565840559 7 [(.small 2, 1), (.small 19, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 24859 2 [(.small 2, 1), (.small 3, 2), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1131758813 2 [(.small 2, 2), (.small 37, 1), (.step 7647019 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 41113 5 [(.small 2, 3), (.small 3, 2), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1131836521 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1), (.step 5519 13 [(.small 2, 1), (.small 31, 1), (.small 89, 1)], 1)],
  .step 1131914221 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1), (.step 166949 2 [(.small 2, 2), (.step 41737 5 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.small 47, 1)], 1)], 1)],
  .step 1131991907 2 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 828691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1132069583 5 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 1132147321 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 9434561 3 [(.small 2, 6), (.small 5, 1), (.step 29483 2 [(.small 2, 1), (.step 14741 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 67, 1)], 1)], 1)], 1)],
  .step 1132225013 2 [(.small 2, 2), (.small 37, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 15331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 1132302737 3 [(.small 2, 4), (.step 70768921 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 31039 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 1132380439 11 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 1585967 5 [(.small 2, 1), (.step 792983 5 [(.small 2, 1), (.small 17, 1), (.small 83, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1132458203 2 [(.small 2, 1), (.small 113, 1), (.step 5010877 2 [(.small 2, 2), (.small 3, 3), (.small 13, 1), (.small 43, 1), (.small 83, 1)], 1)],
  .step 1132535843 2 [(.small 2, 1), (.step 14369 3 [(.small 2, 5), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1), (.step 39409 7 [(.small 2, 4), (.small 3, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 1132613611 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.step 96557 2 [(.small 2, 2), (.small 101, 1), (.small 239, 1)], 1)]
]
private theorem block31_23 : Witnesses 58229 58293 := by
  exact certifyTable 58229 58293 data31_23 (by decide) (by decide) (by decide +kernel)

theorem window31part5 : Witnesses 58037 58293 := (combine (combine (combine block31_20 block31_21) block31_22) block31_23)
end Yamamura.Research.AdaptiveBandTwoCore
