module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_8 : List PrimeTree := [
  .step 141165121 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 147047 5 [(.small 2, 1), (.step 73523 2 [(.small 2, 1), (.step 36761 6 [(.small 2, 3), (.small 5, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 141192523 2 [(.small 2, 1), (.small 3, 2), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 9967 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 151, 1)], 1)],
  .step 141220039 3 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)],
  .step 141247453 2 [(.small 2, 2), (.small 3, 1), (.small 61, 1), (.step 192961 11 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 67, 1)], 1)],
  .step 141274867 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 547577 3 [(.small 2, 3), (.step 68447 5 [(.small 2, 1), (.small 7, 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 141302467 3 [(.small 2, 1), (.small 3, 2), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 27739 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 67, 1)], 1)],
  .step 141329849 3 [(.small 2, 3), (.small 11, 1), (.small 23, 1), (.step 69827 2 [(.small 2, 1), (.step 34913 3 [(.small 2, 5), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)], 1)],
  .step 141357221 2 [(.small 2, 2), (.small 5, 1), (.step 7067861 3 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.small 73, 1), (.small 103, 1)], 1)],
  .step 141384679 6 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)],
  .step 141412217 3 [(.small 2, 3), (.small 11, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 141439603 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)],
  .step 141467071 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.small 193, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 141494543 7 [(.small 2, 1), (.small 7, 1), (.step 1979 2 [(.small 2, 1), (.small 23, 1), (.small 43, 1)], 1), (.step 5107 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 141522019 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2144273 3 [(.small 2, 4), (.small 13, 3), (.small 61, 1)], 1)],
  .step 141549511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4718317 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 101, 1), (.small 229, 1)], 1)],
  .step 141576979 2 [(.small 2, 1), (.small 3, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1), (.step 13807 5 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 59, 1)], 1)],
  .step 141604453 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 357587 2 [(.small 2, 1), (.step 178793 3 [(.small 2, 3), (.step 22349 2 [(.small 2, 2), (.small 37, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 141631949 2 [(.small 2, 2), (.step 35407987 5 [(.small 2, 1), (.small 3, 1), (.step 5901331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 229, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 141659417 3 [(.small 2, 3), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 20759 7 [(.small 2, 1), (.small 97, 1), (.small 107, 1)], 1)],
  .step 141687041 6 [(.small 2, 8), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)],
  .step 141714427 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 257, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 141741907 2 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 186013 5 [(.small 2, 2), (.small 3, 2), (.step 5167 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 141769427 2 [(.small 2, 1), (.small 17, 1), (.step 4169689 7 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.step 2447 5 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 141796927 3 [(.small 2, 1), (.small 3, 3), (.step 2625869 2 [(.small 2, 2), (.small 7, 1), (.small 191, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 141824447 5 [(.small 2, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1), (.step 95957 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.small 149, 1)], 1)],
  .step 141851947 2 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 216899 2 [(.small 2, 1), (.small 11, 1), (.step 9859 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 53, 1)], 1)], 1)],
  .step 141879391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 16141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 141906971 13 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 267749 2 [(.small 2, 2), (.small 13, 1), (.small 19, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 141934421 2 [(.small 2, 2), (.small 5, 1), (.small 149, 1), (.step 47629 10 [(.small 2, 2), (.small 3, 5), (.small 7, 2)], 1)],
  .step 141961969 11 [(.small 2, 4), (.small 3, 2), (.small 17, 1), (.step 57991 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 141989479 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 577193 5 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 142016981 11 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 59671 12 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1)]
]
private theorem block28_8 : Witnesses 20579 20643 := by
  exact certifyTable 20579 20643 data28_8 (by decide) (by decide) (by decide +kernel)

private def data28_9 : List PrimeTree := [
  .step 142044491 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 2029207 3 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 2663 5 [(.small 2, 1), (.small 11, 3)], 1)], 1)],
  .step 142072033 5 [(.small 2, 5), (.small 3, 1), (.small 107, 1), (.step 13831 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 142099541 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 645907 3 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)],
  .step 142127119 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1127993 3 [(.small 2, 3), (.small 19, 1), (.small 41, 1), (.small 181, 1)], 1)],
  .step 142154707 2 [(.small 2, 1), (.small 3, 1), (.step 23692451 6 [(.small 2, 1), (.small 5, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 142182259 3 [(.small 2, 1), (.small 3, 1), (.step 23697043 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 53, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 142209701 2 [(.small 2, 2), (.small 5, 2), (.step 1422097 5 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.small 53, 1)], 1)],
  .step 142237237 5 [(.small 2, 2), (.small 3, 1), (.small 137, 1), (.small 241, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)],
  .step 142264777 10 [(.small 2, 3), (.small 3, 1), (.step 5927699 2 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 41, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 142292369 3 [(.small 2, 4), (.small 19, 1), (.step 468067 2 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 142319887 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 1395293 2 [(.small 2, 2), (.small 17, 3), (.small 71, 1)], 1)],
  .step 142347419 2 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 160663 5 [(.small 2, 1), (.small 3, 1), (.step 26777 3 [(.small 2, 3), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)], 1)],
  .step 142375049 3 [(.small 2, 3), (.small 97, 1), (.step 183473 3 [(.small 2, 4), (.step 11467 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 13, 1)], 1)], 1)],
  .step 142402643 2 [(.small 2, 1), (.small 17, 1), (.step 4188313 7 [(.small 2, 3), (.small 3, 2), (.step 58171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 142430087 5 [(.small 2, 1), (.small 157, 1), (.step 453599 11 [(.small 2, 1), (.step 226799 11 [(.small 2, 1), (.small 11, 1), (.small 13, 2), (.small 61, 1)], 1)], 1)],
  .step 142457663 5 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 198409 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 142485223 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 173, 1), (.step 12479 23 [(.small 2, 1), (.small 17, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 142512779 2 [(.small 2, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 174221 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 142540471 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.step 83357 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 229, 1)], 1)],
  .step 142567937 3 [(.small 2, 9), (.small 7, 1), (.step 39779 2 [(.small 2, 1), (.step 19889 3 [(.small 2, 4), (.small 11, 1), (.small 113, 1)], 1)], 1)],
  .step 142595501 2 [(.small 2, 2), (.small 5, 3), (.step 285191 7 [(.small 2, 1), (.small 5, 1), (.small 19, 2), (.small 79, 1)], 1)],
  .step 142623109 2 [(.small 2, 2), (.small 3, 2), (.step 3961753 5 [(.small 2, 3), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 142650749 2 [(.small 2, 2), (.small 113, 1), (.step 315599 7 [(.small 2, 1), (.step 157799 11 [(.small 2, 1), (.small 257, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 142678271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 97, 1), (.step 21013 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 103, 1)], 1)],
  .step 142705847 5 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.small 67, 1), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)],
  .step 142733533 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 43891 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 142761067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 3399073 5 [(.small 2, 5), (.small 3, 1), (.step 35407 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 142788631 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4759621 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 3449 3 [(.small 2, 3), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 142816237 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)],
  .step 142843873 10 [(.small 2, 5), (.small 3, 1), (.small 137, 1), (.step 10861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 181, 1)], 1)],
  .step 142871441 3 [(.small 2, 4), (.small 5, 1), (.small 257, 1), (.step 6949 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1)], 1)],
  .step 142899017 3 [(.small 2, 3), (.small 13, 1), (.step 1374029 2 [(.small 2, 2), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)]
]
private theorem block28_9 : Witnesses 20643 20707 := by
  exact certifyTable 20643 20707 data28_9 (by decide) (by decide) (by decide +kernel)

private def data28_10 : List PrimeTree := [
  .step 142926649 7 [(.small 2, 3), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 9811 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 109, 1)], 1)],
  .step 142954283 2 [(.small 2, 1), (.small 29, 1), (.small 67, 1), (.step 36787 2 [(.small 2, 1), (.small 3, 1), (.step 6131 2 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 142981913 3 [(.small 2, 3), (.small 37, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)],
  .step 143009501 2 [(.small 2, 2), (.small 5, 3), (.step 286019 2 [(.small 2, 1), (.small 83, 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 143037127 3 [(.small 2, 1), (.small 3, 2), (.step 7946507 2 [(.small 2, 1), (.step 3973253 2 [(.small 2, 2), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 143064781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1), (.step 21101 2 [(.small 2, 2), (.small 5, 2), (.small 211, 1)], 1)],
  .step 143092429 2 [(.small 2, 2), (.small 3, 1), (.step 11924369 3 [(.small 2, 4), (.step 745273 5 [(.small 2, 3), (.small 3, 2), (.small 11, 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 143119993 5 [(.small 2, 3), (.small 3, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 10159 3 [(.small 2, 1), (.small 3, 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)],
  .step 143147591 13 [(.small 2, 1), (.small 5, 1), (.step 14314759 3 [(.small 2, 1), (.small 3, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 143175229 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 127, 1), (.step 13421 10 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 61, 1)], 1)],
  .step 143202877 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 37, 2), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)],
  .step 143230489 7 [(.small 2, 3), (.small 3, 1), (.step 5967937 5 [(.small 2, 6), (.small 3, 2), (.small 13, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 143258131 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.step 51347 2 [(.small 2, 1), (.step 25673 3 [(.small 2, 3), (.step 3209 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)], 1)],
  .step 143285773 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 103, 1), (.step 16561 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 143313557 2 [(.small 2, 2), (.step 5077 2 [(.small 2, 2), (.small 3, 3), (.small 47, 1)], 1), (.step 7057 5 [(.small 2, 4), (.small 3, 2), (.small 7, 2)], 1)],
  .step 143341123 3 [(.small 2, 1), (.small 3, 1), (.step 2111 7 [(.small 2, 1), (.small 5, 1), (.small 211, 1)], 1), (.step 11317 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 41, 1)], 1)],
  .step 143368723 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 83, 1), (.step 13709 2 [(.small 2, 2), (.small 23, 1), (.small 149, 1)], 1)],
  .step 143396381 2 [(.small 2, 2), (.small 5, 1), (.step 7169819 2 [(.small 2, 1), (.small 17, 1), (.small 61, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)],
  .step 143424031 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 11689 7 [(.small 2, 3), (.small 3, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 143451709 2 [(.small 2, 2), (.small 3, 1), (.small 47, 1), (.small 53, 1), (.step 4799 7 [(.small 2, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)],
  .step 143479409 3 [(.small 2, 4), (.small 31, 1), (.step 289273 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 143507017 5 [(.small 2, 3), (.small 3, 2), (.small 37, 1), (.small 103, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)],
  .step 143534693 2 [(.small 2, 2), (.small 7, 1), (.small 37, 1), (.step 138547 14 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.small 179, 1)], 1)],
  .step 143562379 2 [(.small 2, 1), (.small 3, 1), (.step 1721 3 [(.small 2, 3), (.small 5, 1), (.small 43, 1)], 1), (.step 13903 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 143590039 6 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 451541 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1), (.small 211, 1)], 1)],
  .step 143617781 2 [(.small 2, 2), (.small 5, 1), (.step 7180889 3 [(.small 2, 3), (.small 11, 1), (.small 13, 1), (.step 6277 2 [(.small 2, 2), (.small 3, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 143645371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 43, 1), (.small 53, 1), (.small 191, 1)],
  .step 143673151 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 957821 2 [(.small 2, 2), (.small 5, 1), (.small 83, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 143700751 3 [(.small 2, 1), (.small 3, 3), (.small 5, 3), (.small 61, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)],
  .step 143728433 3 [(.small 2, 4), (.step 8983027 2 [(.small 2, 1), (.small 3, 2), (.small 13, 2), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 143756317 2 [(.small 2, 2), (.small 3, 3), (.small 11, 1), (.step 121007 5 [(.small 2, 1), (.small 17, 1), (.step 3559 3 [(.small 2, 1), (.small 3, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 143783803 2 [(.small 2, 1), (.small 3, 3), (.small 41, 1), (.small 101, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)]
]
private theorem block28_10 : Witnesses 20707 20771 := by
  exact certifyTable 20707 20771 data28_10 (by decide) (by decide) (by decide +kernel)

private def data28_11 : List PrimeTree := [
  .step 143811523 3 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.small 43, 2), (.small 149, 1)],
  .step 143839229 2 [(.small 2, 2), (.small 13, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 6301 10 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 1)], 1)],
  .step 143866907 2 [(.small 2, 1), (.small 43, 1), (.small 47, 1), (.step 35593 5 [(.small 2, 3), (.small 3, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 143894609 3 [(.small 2, 4), (.small 11, 1), (.small 13, 1), (.small 61, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)],
  .step 143922287 5 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 121351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 143949991 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4798333 14 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 143977699 2 [(.small 2, 1), (.small 3, 2), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 12101 3 [(.small 2, 2), (.small 5, 2), (.small 11, 2)], 1)],
  .step 144005423 5 [(.small 2, 1), (.small 11, 1), (.step 6545701 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 144033143 5 [(.small 2, 1), (.small 11, 1), (.step 6546961 13 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 144060857 3 [(.small 2, 3), (.small 17, 1), (.step 1059271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 31, 1), (.small 67, 1)], 1)],
  .step 144088621 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 31, 1), (.small 59, 1), (.small 101, 1)],
  .step 144116377 5 [(.small 2, 3), (.small 3, 1), (.small 149, 1), (.small 191, 1), (.small 211, 1)],
  .step 144144019 2 [(.small 2, 1), (.small 3, 2), (.small 47, 1), (.step 170383 3 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 144171763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.step 110731 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 144199541 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 122203 2 [(.small 2, 1), (.small 3, 3), (.small 31, 1), (.small 73, 1)], 1)],
  .step 144227207 5 [(.small 2, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1), (.step 62653 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 227, 1)], 1)],
  .step 144254963 2 [(.small 2, 1), (.small 17, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 12157 2 [(.small 2, 2), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 144282679 3 [(.small 2, 1), (.small 3, 1), (.step 24047113 5 [(.small 2, 3), (.small 3, 1), (.small 17, 2), (.step 3467 2 [(.small 2, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 144310421 2 [(.small 2, 2), (.small 5, 1), (.small 163, 1), (.step 44267 2 [(.small 2, 1), (.step 22133 2 [(.small 2, 2), (.small 11, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 144338189 2 [(.small 2, 2), (.step 36084547 3 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 54181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 144365911 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 370169 3 [(.small 2, 3), (.step 46271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 144393661 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.small 113, 1), (.small 229, 1)],
  .step 144421441 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 150439 3 [(.small 2, 1), (.small 3, 1), (.step 25073 3 [(.small 2, 4), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)], 1)],
  .step 144449309 2 [(.small 2, 2), (.step 36112327 3 [(.small 2, 1), (.small 3, 1), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)],
  .step 144476923 2 [(.small 2, 1), (.small 3, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 44021 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.small 71, 1)], 1)],
  .step 144504719 7 [(.small 2, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 81457 5 [(.small 2, 4), (.small 3, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 144532457 3 [(.small 2, 3), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 18379 3 [(.small 2, 1), (.small 3, 2), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 144560237 2 [(.small 2, 2), (.step 36140059 3 [(.small 2, 1), (.small 3, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 4909 6 [(.small 2, 2), (.small 3, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 144587983 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.small 23, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)],
  .step 144615773 2 [(.small 2, 2), (.small 7, 1), (.step 5164849 17 [(.small 2, 4), (.small 3, 2), (.small 13, 1), (.small 31, 1), (.small 89, 1)], 1)],
  .step 144643571 2 [(.small 2, 1), (.small 5, 1), (.small 173, 1), (.step 83609 3 [(.small 2, 3), (.small 7, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 144671323 11 [(.small 2, 1), (.small 3, 1), (.step 24111887 5 [(.small 2, 1), (.step 12055943 5 [(.small 2, 1), (.small 59, 1), (.small 71, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)], 1)]
]
private theorem block28_11 : Witnesses 20771 20835 := by
  exact certifyTable 20771 20835 data28_11 (by decide) (by decide) (by decide +kernel)

theorem window28part2 : Witnesses 20579 20835 := (combine (combine (combine block28_8 block28_9) block28_10) block28_11)
end Yamamura.Research.AdaptiveBandTwoCore
