module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_32 : List PrimeTree := [
  .step 308600827 3 [(.small 2, 1), (.small 3, 1), (.step 51433471 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 308641373 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1), (.step 81307 2 [(.small 2, 1), (.small 3, 2), (.step 4517 2 [(.small 2, 2), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 308681927 5 [(.small 2, 1), (.small 7, 1), (.step 3793 5 [(.small 2, 4), (.small 3, 1), (.small 79, 1)], 1), (.step 5813 2 [(.small 2, 2), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 308722541 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 211, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 308763079 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 232853 2 [(.small 2, 2), (.small 23, 1), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 308803717 5 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 29, 1), (.small 61, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 308844323 2 [(.small 2, 1), (.small 23, 1), (.step 6714007 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 86077 5 [(.small 2, 2), (.small 3, 3), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)], 1)],
  .step 308884831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1), (.step 12541 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 308925439 3 [(.small 2, 1), (.small 3, 1), (.step 51487573 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.step 115963 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 251, 1)], 1)], 1)],
  .step 308966027 2 [(.small 2, 1), (.small 31, 1), (.step 4983323 2 [(.small 2, 1), (.step 2491661 10 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 79, 1), (.small 83, 1)], 1)], 1)],
  .step 309006631 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 149, 1), (.step 7681 17 [(.small 2, 9), (.small 3, 1), (.small 5, 1)], 1)],
  .step 309047213 2 [(.small 2, 2), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 203857 5 [(.small 2, 4), (.small 3, 1), (.small 31, 1), (.small 137, 1)], 1)],
  .step 309087803 2 [(.small 2, 1), (.small 241, 1), (.step 641261 2 [(.small 2, 2), (.small 5, 1), (.step 32063 5 [(.small 2, 1), (.small 17, 1), (.small 23, 1), (.small 41, 1)], 1)], 1)],
  .step 309128471 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1), (.step 5153 5 [(.small 2, 5), (.small 7, 1), (.small 23, 1)], 1)],
  .step 309169037 2 [(.small 2, 2), (.small 11, 2), (.small 23, 1), (.step 27773 2 [(.small 2, 2), (.small 53, 1), (.small 131, 1)], 1)],
  .step 309209627 2 [(.small 2, 1), (.small 11, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 53441 3 [(.small 2, 6), (.small 5, 1), (.small 167, 1)], 1)],
  .step 309250241 3 [(.small 2, 6), (.small 5, 1), (.small 13, 1), (.small 79, 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)],
  .step 309290857 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 239, 1), (.step 7703 5 [(.small 2, 1), (.step 3851 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 309331459 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.step 592589 2 [(.small 2, 2), (.step 148147 19 [(.small 2, 1), (.small 3, 1), (.step 24691 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)], 1)], 1)],
  .step 309372121 13 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.step 50551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 309412709 2 [(.small 2, 2), (.small 11, 1), (.step 7032107 2 [(.small 2, 1), (.small 79, 1), (.step 44507 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 17, 2)], 1)], 1)],
  .step 309453343 6 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 246773 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.small 191, 1)], 1)],
  .step 309494069 2 [(.small 2, 2), (.small 13, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 19387 2 [(.small 2, 1), (.small 3, 3), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 309534581 2 [(.small 2, 2), (.small 5, 1), (.step 15476729 3 [(.small 2, 3), (.small 127, 1), (.step 15233 3 [(.small 2, 7), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 309575237 2 [(.small 2, 2), (.small 17, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 309615847 6 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1258601 3 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 309656531 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 1821509 2 [(.small 2, 2), (.small 13, 1), (.small 23, 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 309697123 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.small 109, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 309737801 3 [(.small 2, 3), (.small 5, 2), (.small 89, 1), (.step 17401 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 29, 1)], 1)],
  .step 309778523 2 [(.small 2, 1), (.small 17, 2), (.small 29, 1), (.step 18481 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 309819109 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 1122533 2 [(.small 2, 2), (.small 29, 1), (.step 9677 2 [(.small 2, 2), (.small 41, 1), (.small 59, 1)], 1)], 1)],
  .step 309859747 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7377613 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.step 5081 3 [(.small 2, 3), (.small 5, 1), (.small 127, 1)], 1)], 1)]
]
private theorem block29_32 : Witnesses 30427 30491 := by
  exact certifyTable 30427 30491 data29_32 (by decide) (by decide) (by decide +kernel)

private def data29_33 : List PrimeTree := [
  .step 309900379 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 3038239 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 24113 3 [(.small 2, 4), (.small 11, 1), (.small 137, 1)], 1)], 1)],
  .step 309941041 26 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 1291421 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 4967 5 [(.small 2, 1), (.small 13, 1), (.small 191, 1)], 1)], 1)],
  .step 309981691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 310022341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 109937 3 [(.small 2, 4), (.step 6871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 229, 1)], 1)], 1)],
  .step 310063021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)],
  .step 310103701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 1033679 11 [(.small 2, 1), (.step 516839 11 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1), (.small 67, 1)], 1)], 1)],
  .step 310144339 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 163, 1), (.step 15101 2 [(.small 2, 2), (.small 5, 2), (.small 151, 1)], 1)],
  .step 310185017 3 [(.small 2, 3), (.step 38773127 5 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 41, 1), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1)], 1)],
  .step 310225703 7 [(.small 2, 1), (.small 23, 2), (.small 29, 1), (.step 10111 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 310266373 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 1988887 5 [(.small 2, 1), (.small 3, 1), (.small 211, 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1)], 1)],
  .step 310307057 3 [(.small 2, 4), (.step 19394191 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 113, 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 310347731 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 403049 3 [(.small 2, 3), (.small 83, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 310388447 5 [(.small 2, 1), (.small 19, 1), (.step 8168117 2 [(.small 2, 2), (.small 11, 1), (.small 73, 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)], 1)],
  .step 310429153 5 [(.small 2, 5), (.small 3, 3), (.small 11, 1), (.small 89, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)],
  .step 310469791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 10348993 5 [(.small 2, 6), (.small 3, 3), (.small 53, 1), (.small 113, 1)], 1)],
  .step 310510513 5 [(.small 2, 4), (.small 3, 2), (.small 13, 1), (.small 37, 1), (.step 4483 2 [(.small 2, 1), (.small 3, 3), (.small 83, 1)], 1)],
  .step 310551187 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 163, 1), (.step 28867 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 310591979 2 [(.small 2, 1), (.small 53, 1), (.step 2930113 5 [(.small 2, 6), (.small 3, 2), (.step 5087 5 [(.small 2, 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 310632589 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 47, 1), (.step 26227 3 [(.small 2, 1), (.small 3, 2), (.small 31, 1), (.small 47, 1)], 1)],
  .step 310673309 2 [(.small 2, 2), (.small 11, 2), (.small 229, 1), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 310714043 2 [(.small 2, 1), (.step 155357021 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 85361 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 97, 1)], 1)], 1)],
  .step 310754723 2 [(.small 2, 1), (.small 43, 1), (.small 73, 1), (.step 49499 2 [(.small 2, 1), (.step 24749 2 [(.small 2, 2), (.small 23, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 310795423 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1), (.step 3121 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1)], 1)],
  .step 310836139 10 [(.small 2, 1), (.small 3, 1), (.step 51806023 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 223, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 310876859 2 [(.small 2, 1), (.small 17, 1), (.step 9143437 5 [(.small 2, 2), (.small 3, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 310917571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 10363919 11 [(.small 2, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 8537 3 [(.small 2, 3), (.small 11, 1), (.small 97, 1)], 1)], 1)],
  .step 310958399 11 [(.small 2, 1), (.step 155479199 7 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 101, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)], 1)],
  .step 310999027 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3987167 5 [(.small 2, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 3541 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 311039779 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7405709 2 [(.small 2, 2), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 311080493 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 190147 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 43, 1), (.small 67, 1)], 1)],
  .step 311121221 2 [(.small 2, 2), (.small 5, 1), (.step 15556061 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 47, 1), (.small 67, 1)], 1)],
  .step 311162011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 10372067 2 [(.small 2, 1), (.step 5186033 3 [(.small 2, 4), (.small 191, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)], 1)]
]
private theorem block29_33 : Witnesses 30491 30555 := by
  exact certifyTable 30491 30555 data29_33 (by decide) (by decide) (by decide +kernel)

private def data29_34 : List PrimeTree := [
  .step 311202679 3 [(.small 2, 1), (.small 3, 1), (.small 113, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)],
  .step 311243453 2 [(.small 2, 2), (.small 13, 1), (.small 23, 1), (.small 197, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 311284241 3 [(.small 2, 4), (.small 5, 1), (.step 3891053 2 [(.small 2, 2), (.small 11, 1), (.small 191, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 311324957 2 [(.small 2, 2), (.small 19, 2), (.small 37, 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 311365687 5 [(.small 2, 1), (.small 3, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 105691 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 311406427 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1), (.small 139, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)],
  .step 311447179 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 227, 1), (.step 10889 3 [(.small 2, 3), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 311487971 6 [(.small 2, 1), (.small 5, 1), (.step 31148797 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.step 6079 17 [(.small 2, 1), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 311528687 5 [(.small 2, 1), (.small 7, 1), (.step 22252049 6 [(.small 2, 4), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.small 29, 1), (.small 31, 1)], 1)],
  .step 311569459 3 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 85549 2 [(.small 2, 2), (.small 3, 1), (.step 7129 7 [(.small 2, 3), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 311610217 5 [(.small 2, 3), (.small 3, 1), (.step 12983759 23 [(.small 2, 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1), (.step 3821 3 [(.small 2, 2), (.small 5, 1), (.small 191, 1)], 1)], 1)],
  .step 311651099 2 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.step 240101 3 [(.small 2, 2), (.small 5, 2), (.small 7, 4)], 1)],
  .step 311691847 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 71, 1), (.small 97, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)],
  .step 311732539 12 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 53, 1), (.step 75407 5 [(.small 2, 1), (.small 37, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 311773321 7 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.step 288679 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3701 2 [(.small 2, 2), (.small 5, 2), (.small 37, 1)], 1)], 1)],
  .step 311814131 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 181, 1), (.step 9067 3 [(.small 2, 1), (.small 3, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 311854859 2 [(.small 2, 1), (.small 7, 1), (.step 22275347 2 [(.small 2, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 29387 2 [(.small 2, 1), (.small 7, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 311895677 2 [(.small 2, 2), (.small 101, 1), (.step 772019 2 [(.small 2, 1), (.small 13, 1), (.small 23, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 311936459 2 [(.small 2, 1), (.small 107, 1), (.step 1457647 19 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 2927 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 311977291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1)],
  .step 312018011 2 [(.small 2, 1), (.small 5, 1), (.step 4561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 6841 22 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 19, 1)], 1)],
  .step 312058829 2 [(.small 2, 2), (.step 78014707 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 168863 5 [(.small 2, 1), (.step 84431 7 [(.small 2, 1), (.small 5, 1), (.step 8443 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)], 1)], 1)],
  .step 312099629 2 [(.small 2, 2), (.step 78024907 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 29, 1), (.step 7867 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 312140441 6 [(.small 2, 3), (.small 5, 1), (.small 43, 1), (.small 173, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)],
  .step 312181357 2 [(.small 2, 2), (.small 3, 1), (.step 26015113 5 [(.small 2, 3), (.small 3, 2), (.step 361321 29 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 3011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 312222037 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)],
  .step 312262831 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 47, 1), (.step 2237 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1)], 1)],
  .step 312303679 3 [(.small 2, 1), (.small 3, 1), (.step 52050613 6 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 139921 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 312344503 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 3062201 6 [(.small 2, 3), (.small 5, 2), (.small 61, 1), (.small 251, 1)], 1)],
  .step 312385267 2 [(.small 2, 1), (.small 3, 2), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 28591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 312426143 5 [(.small 2, 1), (.small 7, 1), (.step 22316153 3 [(.small 2, 3), (.small 71, 1), (.small 101, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 312466901 2 [(.small 2, 2), (.small 5, 2), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 9857 5 [(.small 2, 7), (.small 7, 1), (.small 11, 1)], 1)]
]
private theorem block29_34 : Witnesses 30555 30619 := by
  exact certifyTable 30555 30619 data29_34 (by decide) (by decide) (by decide +kernel)

private def data29_35 : List PrimeTree := [
  .step 312507733 5 [(.small 2, 2), (.small 3, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 52189 13 [(.small 2, 2), (.small 3, 1), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)], 1)],
  .step 312548609 3 [(.small 2, 8), (.step 1220893 6 [(.small 2, 2), (.small 3, 1), (.step 101741 2 [(.small 2, 2), (.small 5, 1), (.step 5087 5 [(.small 2, 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)], 1)], 1)], 1)],
  .step 312589397 2 [(.small 2, 2), (.small 7, 1), (.step 11163907 3 [(.small 2, 1), (.small 3, 6), (.small 13, 1), (.small 19, 1), (.small 31, 1)], 1)],
  .step 312630223 3 [(.small 2, 1), (.small 3, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 91573 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 312671063 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 53, 1), (.small 89, 1), (.small 131, 1)],
  .step 312711947 2 [(.small 2, 1), (.small 257, 1), (.step 608389 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 312752729 3 [(.small 2, 3), (.small 71, 1), (.step 550621 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 23, 1)], 1)],
  .step 312793609 11 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 766651 13 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 312834437 2 [(.small 2, 2), (.step 78208609 7 [(.small 2, 5), (.small 3, 1), (.small 157, 1), (.step 5189 2 [(.small 2, 2), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)], 1)],
  .step 312875273 3 [(.small 2, 3), (.small 103, 1), (.step 379703 5 [(.small 2, 1), (.step 189851 2 [(.small 2, 1), (.small 5, 2), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 312916147 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 157561 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 101, 1)], 1)],
  .step 312956981 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1), (.step 4057 5 [(.small 2, 3), (.small 3, 1), (.small 13, 2)], 1)],
  .step 312997819 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7452329 3 [(.small 2, 3), (.small 13, 1), (.small 131, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 313038743 5 [(.small 2, 1), (.step 156519371 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 67, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)],
  .step 313079551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 298171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 313120441 11 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 869779 2 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 313161319 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 31, 1), (.step 33013 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 131, 1)], 1)]
]
private theorem block29_35 : Witnesses 30619 30653 := by
  exact certifyTable 30619 30653 data29_35 (by decide) (by decide) (by decide +kernel)

theorem window29part8 : Witnesses 30427 30653 := (combine (combine (combine block29_32 block29_33) block29_34) block29_35)
end Yamamura.Research.AdaptiveBandTwoCore
