module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_4 : List PrimeTree := [
  .step 137674877 2 [(.small 2, 2), (.step 34418719 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 83137 5 [(.small 2, 6), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 137701919 11 [(.small 2, 1), (.small 29, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 4217 3 [(.small 2, 3), (.small 17, 1), (.small 31, 1)], 1)],
  .step 137728993 5 [(.small 2, 5), (.small 3, 1), (.step 1434677 2 [(.small 2, 2), (.step 358669 2 [(.small 2, 2), (.small 3, 7), (.small 41, 1)], 1)], 1)],
  .step 137756149 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 395851 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 137783257 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 441613 2 [(.small 2, 2), (.small 3, 4), (.small 29, 1), (.small 47, 1)], 1)],
  .step 137810521 22 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 382807 3 [(.small 2, 1), (.small 3, 4), (.small 17, 1), (.small 139, 1)], 1)],
  .step 137837423 5 [(.small 2, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 198613 2 [(.small 2, 2), (.small 3, 4), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 137864539 2 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.step 52103 5 [(.small 2, 1), (.small 109, 1), (.small 239, 1)], 1)],
  .step 137891707 2 [(.small 2, 1), (.small 3, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1), (.step 10949 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 23, 1)], 1)],
  .step 137918789 2 [(.small 2, 2), (.small 7, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 5591 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 137945887 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1768537 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 11, 2), (.small 29, 1)], 1)],
  .step 137973127 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 31, 1), (.step 25579 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 29, 1)], 1)],
  .step 138000143 5 [(.small 2, 1), (.small 7, 1), (.step 9857153 3 [(.small 2, 7), (.small 53, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 138027293 2 [(.small 2, 2), (.small 13, 1), (.step 2654371 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 29, 1), (.small 113, 1)], 1)],
  .step 138054419 2 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.small 191, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 138081677 2 [(.small 2, 2), (.small 47, 1), (.step 734477 2 [(.small 2, 2), (.small 139, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 138108809 3 [(.small 2, 3), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 38449 13 [(.small 2, 4), (.small 3, 3), (.small 89, 1)], 1)],
  .step 138135827 2 [(.small 2, 1), (.step 69067913 3 [(.small 2, 3), (.step 8633489 3 [(.small 2, 4), (.small 53, 1), (.step 10181 2 [(.small 2, 2), (.small 5, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)],
  .step 138162979 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 23, 1), (.small 67, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)],
  .step 138190139 2 [(.small 2, 1), (.step 69095069 2 [(.small 2, 2), (.small 7, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 138217279 6 [(.small 2, 1), (.small 3, 1), (.step 23036213 2 [(.small 2, 2), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 138244411 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1536049 13 [(.small 2, 4), (.small 3, 2), (.step 10667 2 [(.small 2, 1), (.step 5333 2 [(.small 2, 2), (.small 31, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 138271579 3 [(.small 2, 1), (.small 3, 1), (.step 23045263 5 [(.small 2, 1), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 12511 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 139, 1)], 1)], 1)],
  .step 138298729 11 [(.small 2, 3), (.small 3, 1), (.small 197, 1), (.step 29251 2 [(.small 2, 1), (.small 3, 2), (.small 5, 3), (.small 13, 1)], 1)],
  .step 138325897 5 [(.small 2, 3), (.small 3, 2), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 2621 2 [(.small 2, 2), (.small 5, 1), (.small 131, 1)], 1)],
  .step 138353077 2 [(.small 2, 2), (.small 3, 3), (.step 1281047 5 [(.small 2, 1), (.small 13, 1), (.small 29, 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 138380227 2 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)],
  .step 138407407 3 [(.small 2, 1), (.small 3, 1), (.step 23067901 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 19, 2), (.small 71, 1)], 1)],
  .step 138434669 2 [(.small 2, 2), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 10639 6 [(.small 2, 1), (.small 3, 3), (.small 197, 1)], 1)],
  .step 138461773 6 [(.small 2, 2), (.small 3, 1), (.step 11538481 17 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 131, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 138488921 3 [(.small 2, 3), (.small 5, 1), (.small 29, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 138516121 19 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 16729 13 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 41, 1)], 1)]
]
private theorem block28_4 : Witnesses 20323 20387 := by
  exact certifyTable 20323 20387 data28_4 (by decide) (by decide) (by decide +kernel)

private def data28_5 : List PrimeTree := [
  .step 138543271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1), (.step 68927 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 241, 1)], 1)],
  .step 138570463 5 [(.small 2, 1), (.small 3, 2), (.small 127, 1), (.step 60617 3 [(.small 2, 3), (.step 7577 3 [(.small 2, 3), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 138597637 2 [(.small 2, 2), (.small 3, 1), (.step 11549803 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 103, 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 138624821 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1), (.step 50593 5 [(.small 2, 5), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 138652043 2 [(.small 2, 1), (.step 69326021 2 [(.small 2, 2), (.small 5, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 138679243 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1777939 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 5591 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1)], 1)], 1)],
  .step 138706423 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 23, 1), (.step 52901 3 [(.small 2, 2), (.small 5, 2), (.small 23, 2)], 1)],
  .step 138733643 2 [(.small 2, 1), (.small 61, 1), (.step 1137161 3 [(.small 2, 3), (.small 5, 1), (.step 28429 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 103, 1)], 1)], 1)],
  .step 138760859 2 [(.small 2, 1), (.small 223, 1), (.step 311123 2 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 138788029 2 [(.small 2, 2), (.small 3, 2), (.step 3855223 5 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.small 31, 1), (.small 47, 1)], 1)],
  .step 138815227 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 138842437 5 [(.small 2, 2), (.small 3, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1), (.step 11467 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 13, 1)], 1)],
  .step 138869659 2 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 208513 5 [(.small 2, 7), (.small 3, 2), (.small 181, 1)], 1)],
  .step 138896867 2 [(.small 2, 1), (.small 181, 1), (.step 383693 2 [(.small 2, 2), (.step 95923 3 [(.small 2, 1), (.small 3, 2), (.small 73, 2)], 1)], 1)],
  .step 138924091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)],
  .step 138951343 5 [(.small 2, 1), (.small 3, 3), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 8221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 137, 1)], 1)],
  .step 138978533 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)],
  .step 139005833 3 [(.small 2, 3), (.small 7, 1), (.step 2482247 5 [(.small 2, 1), (.small 13, 1), (.step 95471 43 [(.small 2, 1), (.small 5, 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 139032979 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 181, 1), (.step 18289 13 [(.small 2, 4), (.small 3, 2), (.small 127, 1)], 1)],
  .step 139060219 2 [(.small 2, 1), (.small 3, 1), (.small 11, 4), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)],
  .step 139087633 5 [(.small 2, 4), (.small 3, 1), (.small 113, 1), (.step 25643 2 [(.small 2, 1), (.step 12821 2 [(.small 2, 2), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)], 1)],
  .step 139114697 3 [(.small 2, 3), (.small 7, 1), (.step 2484191 19 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.small 73, 1), (.small 83, 1)], 1)],
  .step 139141993 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 527053 2 [(.small 2, 2), (.small 3, 1), (.small 167, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 139169263 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 1220783 5 [(.small 2, 1), (.step 610391 17 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.small 179, 1)], 1)], 1)],
  .step 139196501 2 [(.small 2, 2), (.small 5, 3), (.step 278393 3 [(.small 2, 3), (.small 17, 1), (.small 23, 1), (.small 89, 1)], 1)],
  .step 139223701 14 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 3), (.small 11, 1), (.small 41, 1)],
  .step 139250939 2 [(.small 2, 1), (.step 69625469 2 [(.small 2, 2), (.small 11, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 139278163 2 [(.small 2, 1), (.small 3, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1), (.step 16981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 139305427 7 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 139332679 6 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 566393 3 [(.small 2, 3), (.small 83, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 139360043 2 [(.small 2, 1), (.step 69680021 2 [(.small 2, 2), (.small 5, 1), (.step 3484001 3 [(.small 2, 5), (.small 5, 3), (.small 13, 1), (.small 67, 1)], 1)], 1)],
  .step 139387207 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 7883 2 [(.small 2, 1), (.small 7, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)]
]
private theorem block28_5 : Witnesses 20387 20451 := by
  exact certifyTable 20387 20451 data28_5 (by decide) (by decide) (by decide +kernel)

private def data28_6 : List PrimeTree := [
  .step 139414577 3 [(.small 2, 4), (.small 7, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)],
  .step 139441739 2 [(.small 2, 1), (.small 41, 1), (.small 109, 1), (.step 15601 23 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 139469053 5 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.step 130589 2 [(.small 2, 2), (.step 32647 3 [(.small 2, 1), (.small 3, 1), (.step 5441 3 [(.small 2, 6), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 139496321 3 [(.small 2, 7), (.small 5, 1), (.small 211, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)],
  .step 139523567 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.step 33331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 101, 1)], 1)],
  .step 139550869 2 [(.small 2, 2), (.small 3, 2), (.step 3876413 2 [(.small 2, 2), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 2557 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 139578149 3 [(.small 2, 2), (.small 79, 1), (.step 441703 3 [(.small 2, 1), (.small 3, 2), (.small 53, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 139605413 2 [(.small 2, 2), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 112223 5 [(.small 2, 1), (.small 11, 1), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)], 1)],
  .step 139632821 2 [(.small 2, 2), (.small 5, 1), (.small 37, 1), (.step 188693 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 139660007 5 [(.small 2, 1), (.step 69830003 2 [(.small 2, 1), (.small 11, 1), (.step 3174091 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 139687307 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1), (.step 147661 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 107, 1)], 1)],
  .step 139714591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 191, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 139741897 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 22481 3 [(.small 2, 4), (.small 5, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 139769233 5 [(.small 2, 4), (.small 3, 1), (.step 2911859 2 [(.small 2, 1), (.step 1455929 3 [(.small 2, 3), (.small 127, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)], 1)],
  .step 139796513 3 [(.small 2, 5), (.step 4368641 3 [(.small 2, 8), (.small 5, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 139823807 5 [(.small 2, 1), (.small 89, 1), (.step 785527 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 59, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 139851119 11 [(.small 2, 1), (.small 11, 1), (.step 6356869 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 19, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 139878419 2 [(.small 2, 1), (.small 19, 1), (.small 257, 1), (.step 14323 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1)], 1)],
  .step 139905737 3 [(.small 2, 3), (.step 17488217 3 [(.small 2, 3), (.small 31, 1), (.small 151, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 139933061 2 [(.small 2, 2), (.small 5, 1), (.step 6996653 2 [(.small 2, 2), (.small 13, 1), (.small 197, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 139960369 7 [(.small 2, 4), (.small 3, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)],
  .step 139987711 12 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 518473 5 [(.small 2, 3), (.small 3, 2), (.small 19, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 140015039 13 [(.small 2, 1), (.small 97, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 2683 2 [(.small 2, 1), (.small 3, 2), (.small 149, 1)], 1)],
  .step 140042339 2 [(.small 2, 1), (.step 70021169 3 [(.small 2, 4), (.small 7, 1), (.small 37, 1), (.small 61, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 140069711 13 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 29, 1), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 140097019 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 29669 2 [(.small 2, 2), (.step 7417 5 [(.small 2, 3), (.small 3, 2), (.small 103, 1)], 1)], 1)],
  .step 140124379 3 [(.small 2, 1), (.small 3, 1), (.step 23354063 5 [(.small 2, 1), (.small 23, 1), (.step 507697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 140151701 2 [(.small 2, 2), (.small 5, 2), (.small 13, 2), (.step 8293 2 [(.small 2, 2), (.small 3, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 140179021 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 157, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 140206447 6 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 458191 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 140233727 5 [(.small 2, 1), (.step 70116863 5 [(.small 2, 1), (.step 35058431 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 318713 3 [(.small 2, 3), (.step 39839 7 [(.small 2, 1), (.step 19919 7 [(.small 2, 1), (.small 23, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 140261089 13 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)]
]
private theorem block28_6 : Witnesses 20451 20515 := by
  exact certifyTable 20451 20515 data28_6 (by decide) (by decide) (by decide +kernel)

private def data28_7 : List PrimeTree := [
  .step 140288413 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)],
  .step 140315797 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.step 125731 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 127, 1)], 1)],
  .step 140343227 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1), (.step 36913 5 [(.small 2, 4), (.small 3, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 140370491 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1), (.step 25111 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 31, 1)], 1)],
  .step 140397847 3 [(.small 2, 1), (.small 3, 1), (.step 23399641 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 140425223 5 [(.small 2, 1), (.small 7, 1), (.step 10030373 2 [(.small 2, 2), (.small 11, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 140452639 13 [(.small 2, 1), (.small 3, 1), (.small 47, 2), (.step 10597 5 [(.small 2, 2), (.small 3, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 140480023 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 140507357 3 [(.small 2, 2), (.small 11, 1), (.small 19, 1), (.step 168071 7 [(.small 2, 1), (.small 5, 1), (.small 7, 5)], 1)],
  .step 140534731 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 74357 2 [(.small 2, 2), (.small 29, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 140562109 2 [(.small 2, 2), (.small 3, 3), (.small 23, 1), (.small 71, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 140589469 2 [(.small 2, 2), (.small 3, 2), (.step 3905263 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 9433 5 [(.small 2, 3), (.small 3, 2), (.small 131, 1)], 1)], 1)],
  .step 140616863 5 [(.small 2, 1), (.step 70308431 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 413579 2 [(.small 2, 1), (.small 11, 2), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 140644237 2 [(.small 2, 2), (.small 3, 1), (.step 11720353 10 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 107, 1), (.small 163, 1)], 1)],
  .step 140671693 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 29, 1), (.step 19249 7 [(.small 2, 4), (.small 3, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 140699057 3 [(.small 2, 4), (.step 8793691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 293123 2 [(.small 2, 1), (.small 113, 1), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)], 1)],
  .step 140726437 6 [(.small 2, 2), (.small 3, 1), (.small 97, 1), (.step 120899 2 [(.small 2, 1), (.step 60449 3 [(.small 2, 5), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)], 1)],
  .step 140753827 2 [(.small 2, 1), (.small 3, 2), (.small 31, 2), (.small 79, 1), (.small 103, 1)],
  .step 140781211 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 140808697 15 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)],
  .step 140836019 2 [(.small 2, 1), (.small 19, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 5507 2 [(.small 2, 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)], 1)],
  .step 140863433 3 [(.small 2, 3), (.small 71, 1), (.step 247999 3 [(.small 2, 1), (.small 3, 1), (.step 41333 2 [(.small 2, 2), (.step 10333 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 140890831 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4696361 3 [(.small 2, 3), (.small 5, 1), (.small 137, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 140918291 2 [(.small 2, 1), (.small 5, 1), (.step 14091829 6 [(.small 2, 2), (.small 3, 1), (.step 1174319 11 [(.small 2, 1), (.small 223, 1), (.step 2633 3 [(.small 2, 3), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 140945683 3 [(.small 2, 1), (.small 3, 1), (.step 23490947 2 [(.small 2, 1), (.step 2381 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1), (.step 4933 2 [(.small 2, 2), (.small 3, 2), (.small 137, 1)], 1)], 1)],
  .step 140973121 29 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 141000521 3 [(.small 2, 3), (.small 5, 1), (.small 19, 1), (.step 185527 5 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 141027947 2 [(.small 2, 1), (.small 41, 1), (.step 1719853 5 [(.small 2, 2), (.small 3, 1), (.small 251, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 141055357 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 904201 19 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 137, 1)], 1)],
  .step 141082789 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 179, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)],
  .step 141110257 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 141137651 2 [(.small 2, 1), (.small 5, 2), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1), (.step 2207 5 [(.small 2, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)]
]
private theorem block28_7 : Witnesses 20515 20579 := by
  exact certifyTable 20515 20579 data28_7 (by decide) (by decide) (by decide +kernel)

theorem window28part1 : Witnesses 20323 20579 := (combine (combine (combine block28_4 block28_5) block28_6) block28_7)
end Yamamura.Research.AdaptiveBandTwoCore
