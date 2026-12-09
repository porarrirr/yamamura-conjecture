module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_4 : List PrimeTree := [
  .step 273321101 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 210247 3 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 273359321 6 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.small 17, 3), (.small 107, 1)],
  .step 273397577 3 [(.small 2, 3), (.step 4157 2 [(.small 2, 2), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1), (.step 8221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 137, 1)], 1)],
  .step 273435727 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 2398559 7 [(.small 2, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 2671 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 1)], 1)], 1)],
  .step 273473831 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 3906769 19 [(.small 2, 4), (.small 3, 1), (.small 199, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 273512081 7 [(.small 2, 4), (.small 5, 1), (.step 3418901 3 [(.small 2, 2), (.small 5, 2), (.small 179, 1), (.small 191, 1)], 1)],
  .step 273550273 7 [(.small 2, 6), (.small 3, 1), (.small 29, 1), (.small 73, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)],
  .step 273588439 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 860341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 273626609 3 [(.small 2, 4), (.step 17101663 3 [(.small 2, 1), (.small 3, 1), (.small 199, 1), (.step 14323 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 273664823 5 [(.small 2, 1), (.small 29, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 11261 2 [(.small 2, 2), (.small 5, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 273703019 2 [(.small 2, 1), (.small 19, 1), (.step 7202711 31 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 167, 1), (.small 227, 1)], 1)],
  .step 273741277 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 1341869 2 [(.small 2, 2), (.small 11, 1), (.step 30497 3 [(.small 2, 5), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 273779453 2 [(.small 2, 2), (.small 43, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)],
  .step 273817651 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 1825451 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)],
  .step 273855931 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 480449 3 [(.small 2, 6), (.step 7507 2 [(.small 2, 1), (.small 3, 3), (.small 139, 1)], 1)], 1)],
  .step 273894113 3 [(.small 2, 5), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 24247 3 [(.small 2, 1), (.small 3, 3), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 273932303 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1), (.step 369181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 273970523 2 [(.small 2, 1), (.small 7, 1), (.step 19569323 2 [(.small 2, 1), (.step 9784661 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.small 89, 1), (.small 239, 1)], 1)], 1)],
  .step 274008799 6 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 23, 1), (.step 31517 2 [(.small 2, 2), (.step 7879 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 101, 1)], 1)], 1)],
  .step 274047023 5 [(.small 2, 1), (.small 131, 1), (.step 1045981 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.small 149, 1)], 1)],
  .step 274085269 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 531173 2 [(.small 2, 2), (.small 37, 2), (.small 97, 1)], 1)],
  .step 274123481 6 [(.small 2, 3), (.small 5, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 15263 5 [(.small 2, 1), (.small 13, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 274161707 2 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 31, 1), (.step 48593 3 [(.small 2, 4), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 274199969 3 [(.small 2, 5), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 4517 2 [(.small 2, 2), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 274238201 6 [(.small 2, 3), (.small 5, 2), (.small 23, 1), (.step 59617 7 [(.small 2, 5), (.small 3, 4), (.small 23, 1)], 1)],
  .step 274276433 3 [(.small 2, 4), (.small 29, 1), (.step 591113 3 [(.small 2, 3), (.small 37, 1), (.step 1997 2 [(.small 2, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 274314757 2 [(.small 2, 2), (.small 3, 1), (.step 22859563 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 23, 1), (.small 37, 2)], 1)],
  .step 274352927 5 [(.small 2, 1), (.small 113, 1), (.step 1213951 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 8093 2 [(.small 2, 2), (.small 7, 1), (.small 17, 2)], 1)], 1)],
  .step 274391167 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 6533123 2 [(.small 2, 1), (.step 3266561 3 [(.small 2, 11), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 274429433 3 [(.small 2, 3), (.step 34303679 7 [(.small 2, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 21149 3 [(.small 2, 2), (.small 17, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 274467679 6 [(.small 2, 1), (.small 3, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 77141 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 274506013 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1), (.step 30139 2 [(.small 2, 1), (.small 3, 1), (.step 5023 3 [(.small 2, 1), (.small 3, 4), (.small 31, 1)], 1)], 1)]
]
private theorem block29_4 : Witnesses 28635 28699 := by
  exact certifyTable 28635 28699 data29_4 (by decide) (by decide) (by decide +kernel)

private def data29_5 : List PrimeTree := [
  .step 274544219 2 [(.small 2, 1), (.small 13, 2), (.small 29, 1), (.small 37, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)],
  .step 274582499 2 [(.small 2, 1), (.small 29, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 6221 3 [(.small 2, 2), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 274620757 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 1204477 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 274659019 10 [(.small 2, 1), (.small 3, 1), (.step 45776503 6 [(.small 2, 1), (.small 3, 4), (.step 282571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9419 2 [(.small 2, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 274697329 38 [(.small 2, 4), (.small 3, 1), (.small 47, 1), (.step 121763 2 [(.small 2, 1), (.small 23, 1), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1)], 1)],
  .step 274735579 12 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 31, 1), (.step 113621 11 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 23, 1)], 1)],
  .step 274773881 11 [(.small 2, 3), (.small 5, 1), (.small 149, 1), (.step 46103 10 [(.small 2, 1), (.small 7, 1), (.small 37, 1), (.small 89, 1)], 1)],
  .step 274812199 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 750853 2 [(.small 2, 2), (.small 3, 2), (.step 20857 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 79, 1)], 1)], 1)],
  .step 274850431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 247613 2 [(.small 2, 2), (.small 103, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 274888787 2 [(.small 2, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1), (.step 185987 2 [(.small 2, 1), (.step 92993 3 [(.small 2, 6), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)],
  .step 274927001 3 [(.small 2, 3), (.small 5, 3), (.small 61, 1), (.step 4507 2 [(.small 2, 1), (.small 3, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 274965323 2 [(.small 2, 1), (.small 23, 1), (.small 47, 1), (.small 89, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 275003593 5 [(.small 2, 3), (.small 3, 1), (.small 89, 1), (.step 128747 2 [(.small 2, 1), (.step 64373 2 [(.small 2, 2), (.small 7, 1), (.small 11, 2), (.small 19, 1)], 1)], 1)],
  .step 275041937 5 [(.small 2, 4), (.small 13, 1), (.step 1322317 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 275080181 2 [(.small 2, 2), (.small 5, 1), (.small 181, 1), (.step 75989 2 [(.small 2, 2), (.small 11, 2), (.small 157, 1)], 1)],
  .step 275118509 2 [(.small 2, 2), (.small 7, 1), (.step 9825661 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 2), (.small 17, 1), (.small 19, 1)], 1)],
  .step 275156809 13 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.small 113, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 275195131 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 67, 1), (.step 19559 13 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 127, 1)], 1)],
  .step 275233447 3 [(.small 2, 1), (.small 3, 2), (.step 15290747 2 [(.small 2, 1), (.small 197, 3)], 1)],
  .step 275271817 5 [(.small 2, 3), (.small 3, 1), (.small 31, 1), (.small 59, 1), (.step 6271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 275310047 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 275348377 5 [(.small 2, 3), (.small 3, 3), (.small 37, 1), (.small 131, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)],
  .step 275386799 14 [(.small 2, 1), (.small 19, 1), (.step 7247021 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 32941 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 275425037 2 [(.small 2, 2), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 113437 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.small 137, 1)], 1)],
  .step 275463367 5 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 89, 1), (.step 9733 2 [(.small 2, 2), (.small 3, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 275501689 23 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 43, 1), (.step 3467 2 [(.small 2, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 275540009 3 [(.small 2, 3), (.small 41, 1), (.step 840061 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 275578379 2 [(.small 2, 1), (.small 109, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 275616709 6 [(.small 2, 2), (.small 3, 1), (.step 22968059 2 [(.small 2, 1), (.small 29, 1), (.step 396001 13 [(.small 2, 5), (.small 3, 2), (.small 5, 3), (.small 11, 1)], 1)], 1)],
  .step 275655041 3 [(.small 2, 7), (.small 5, 1), (.small 19, 1), (.step 22669 2 [(.small 2, 2), (.small 3, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)],
  .step 275693513 3 [(.small 2, 3), (.small 37, 1), (.small 41, 1), (.step 22717 2 [(.small 2, 2), (.small 3, 2), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 275731723 2 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.step 104207 5 [(.small 2, 1), (.step 52103 5 [(.small 2, 1), (.small 109, 1), (.small 239, 1)], 1)], 1)]
]
private theorem block29_5 : Witnesses 28699 28763 := by
  exact certifyTable 28699 28763 data29_5 (by decide) (by decide) (by decide +kernel)

private def data29_6 : List PrimeTree := [
  .step 275770063 3 [(.small 2, 1), (.small 3, 3), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)],
  .step 275808413 2 [(.small 2, 2), (.small 11, 1), (.step 6268373 2 [(.small 2, 2), (.small 11, 1), (.small 109, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 275846789 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.step 518509 7 [(.small 2, 2), (.small 3, 3), (.step 4801 7 [(.small 2, 6), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 275885167 3 [(.small 2, 1), (.small 3, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1), (.step 27583 3 [(.small 2, 1), (.small 3, 1), (.step 4597 5 [(.small 2, 2), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 275923489 11 [(.small 2, 5), (.small 3, 1), (.small 179, 1), (.step 16057 7 [(.small 2, 3), (.small 3, 2), (.small 223, 1)], 1)],
  .step 275961853 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.small 79, 1), (.step 5107 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 276000227 2 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1), (.step 135427 2 [(.small 2, 1), (.small 3, 1), (.step 22571 6 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.small 61, 1)], 1)], 1)],
  .step 276038621 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 96517 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 276076961 3 [(.small 2, 5), (.small 5, 1), (.step 1725481 11 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 4793 3 [(.small 2, 3), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 276115369 7 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 500209 11 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 276153707 2 [(.small 2, 1), (.small 241, 1), (.step 572933 2 [(.small 2, 2), (.small 43, 1), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 276192101 2 [(.small 2, 2), (.small 5, 2), (.small 199, 1), (.step 13879 6 [(.small 2, 1), (.small 3, 3), (.small 257, 1)], 1)],
  .step 276230459 2 [(.small 2, 1), (.small 7, 1), (.step 19730747 2 [(.small 2, 1), (.small 7, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1)], 1)],
  .step 276268879 3 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 251611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 8387 2 [(.small 2, 1), (.small 7, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 276307289 3 [(.small 2, 3), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 74597 2 [(.small 2, 2), (.small 17, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)],
  .step 276345631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 279137 3 [(.small 2, 5), (.small 11, 1), (.small 13, 1), (.small 61, 1)], 1)],
  .step 276384139 2 [(.small 2, 1), (.small 3, 1), (.step 46064023 3 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.small 251, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 276422411 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 41, 1), (.step 61291 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 227, 1)], 1)],
  .step 276460837 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1), (.step 228103 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 5431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 276499231 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.step 42473 3 [(.small 2, 3), (.step 5309 2 [(.small 2, 2), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 276537607 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2711153 3 [(.small 2, 4), (.small 29, 1), (.step 5843 2 [(.small 2, 1), (.small 23, 1), (.small 127, 1)], 1)], 1)],
  .step 276576089 3 [(.small 2, 3), (.small 113, 1), (.step 305947 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 276614467 3 [(.small 2, 1), (.small 3, 1), (.step 46102411 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 512249 3 [(.small 2, 3), (.small 11, 1), (.step 5821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 276652843 5 [(.small 2, 1), (.small 3, 1), (.step 4021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1), (.step 11467 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 13, 1)], 1)],
  .step 276691351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 47, 1), (.step 3019 2 [(.small 2, 1), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 276729659 2 [(.small 2, 1), (.small 29, 1), (.small 89, 1), (.step 53609 3 [(.small 2, 3), (.step 6701 2 [(.small 2, 2), (.small 5, 2), (.small 67, 1)], 1)], 1)],
  .step 276768133 2 [(.small 2, 2), (.small 3, 1), (.small 163, 1), (.step 141497 3 [(.small 2, 3), (.small 23, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 276806501 2 [(.small 2, 2), (.small 5, 3), (.small 47, 1), (.step 11779 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 151, 1)], 1)],
  .step 276844963 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 61, 1), (.step 26083 7 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 23, 1)], 1)],
  .step 276883393 5 [(.small 2, 6), (.small 3, 1), (.small 47, 1), (.small 61, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)],
  .step 276921779 6 [(.small 2, 1), (.small 7, 1), (.small 107, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 276960269 2 [(.small 2, 2), (.small 13, 1), (.step 5326159 3 [(.small 2, 1), (.small 3, 1), (.step 887693 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)]
]
private theorem block29_6 : Witnesses 28763 28827 := by
  exact certifyTable 28763 28827 data29_6 (by decide) (by decide) (by decide +kernel)

private def data29_7 : List PrimeTree := [
  .step 276998653 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 241, 1), (.step 4561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 277037177 3 [(.small 2, 3), (.small 13, 1), (.small 19, 2), (.small 47, 1), (.small 157, 1)],
  .step 277075567 13 [(.small 2, 1), (.small 3, 4), (.step 1710343 3 [(.small 2, 1), (.small 3, 3), (.small 19, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 277113989 2 [(.small 2, 2), (.small 79, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 277152437 2 [(.small 2, 2), (.small 11, 2), (.step 572629 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 277190863 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3553729 23 [(.small 2, 6), (.small 3, 1), (.small 83, 1), (.small 223, 1)], 1)],
  .step 277229321 6 [(.small 2, 3), (.small 5, 1), (.step 6930733 5 [(.small 2, 2), (.small 3, 1), (.small 31, 2), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 277267787 2 [(.small 2, 1), (.small 59, 1), (.step 2349727 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 17027 2 [(.small 2, 1), (.step 8513 5 [(.small 2, 6), (.small 7, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 277306223 5 [(.small 2, 1), (.small 31, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 277344679 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3555701 2 [(.small 2, 2), (.small 5, 2), (.small 31, 2), (.small 37, 1)], 1)],
  .step 277383157 2 [(.small 2, 2), (.small 3, 1), (.step 23115263 5 [(.small 2, 1), (.small 29, 1), (.step 398539 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 277421609 3 [(.small 2, 3), (.small 73, 1), (.step 475037 2 [(.small 2, 2), (.small 103, 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1)], 1)],
  .step 277460083 2 [(.small 2, 1), (.small 3, 2), (.small 47, 1), (.step 327967 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 277498547 2 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.step 344291 2 [(.small 2, 1), (.small 5, 1), (.step 34429 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 151, 1)], 1)], 1)],
  .step 277537171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9251239 3 [(.small 2, 1), (.small 3, 1), (.step 1541873 3 [(.small 2, 4), (.small 29, 1), (.step 3323 2 [(.small 2, 1), (.small 11, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 277575553 5 [(.small 2, 7), (.small 3, 3), (.step 80317 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.small 97, 1)], 1)],
  .step 277613971 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 257, 1), (.step 36007 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 277652497 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 29, 1), (.step 18133 5 [(.small 2, 2), (.small 3, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 277690951 3 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 29, 1), (.small 41, 1), (.small 173, 1)],
  .step 277729427 2 [(.small 2, 1), (.small 13, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 36457 5 [(.small 2, 3), (.small 3, 1), (.small 7, 2), (.small 31, 1)], 1)],
  .step 277767943 3 [(.small 2, 1), (.small 3, 1), (.step 4783 6 [(.small 2, 1), (.small 3, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1), (.step 9679 3 [(.small 2, 1), (.small 3, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)],
  .step 277806421 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 67103 5 [(.small 2, 1), (.small 7, 1), (.step 4793 3 [(.small 2, 3), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 277844929 7 [(.small 2, 6), (.small 3, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)],
  .step 277883393 3 [(.small 2, 9), (.small 59, 1), (.step 9199 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 73, 1)], 1)],
  .step 277921879 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 97, 1), (.small 109, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 277960381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 4632673 5 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.small 41, 1), (.small 107, 1)], 1)],
  .step 277998967 3 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.step 245149 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 278037407 5 [(.small 2, 1), (.step 3121 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1)], 1), (.step 44543 5 [(.small 2, 1), (.step 22271 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 131, 1)], 1)], 1)],
  .step 278075939 2 [(.small 2, 1), (.small 7, 1), (.step 19862567 5 [(.small 2, 1), (.step 9931283 2 [(.small 2, 1), (.small 29, 1), (.small 83, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)], 1)],
  .step 278114449 13 [(.small 2, 4), (.small 3, 1), (.small 179, 1), (.step 32369 6 [(.small 2, 4), (.small 7, 1), (.small 17, 2)], 1)],
  .step 278152969 7 [(.small 2, 3), (.small 3, 1), (.small 197, 1), (.step 58831 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 53, 1)], 1)],
  .step 278191447 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)]
]
private theorem block29_7 : Witnesses 28827 28891 := by
  exact certifyTable 28827 28891 data29_7 (by decide) (by decide) (by decide +kernel)

theorem window29part1 : Witnesses 28635 28891 := (combine (combine (combine block29_4 block29_5) block29_6) block29_7)
end Yamamura.Research.AdaptiveBandTwoCore
