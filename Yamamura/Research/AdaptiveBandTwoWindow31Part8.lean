module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_32 : List PrimeTree := [
  .step 1152676037 2 [(.small 2, 2), (.small 227, 1), (.step 1269467 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 1152754517 2 [(.small 2, 2), (.step 10949 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 23, 1)], 1), (.step 26321 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1152832861 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 59, 1), (.step 108553 5 [(.small 2, 3), (.small 3, 1), (.step 4523 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 1152911257 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1), (.step 3433 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1152989699 6 [(.small 2, 1), (.small 7, 3), (.step 1680743 5 [(.small 2, 1), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1153068149 2 [(.small 2, 2), (.small 37, 1), (.step 7791001 17 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.small 7, 2), (.small 53, 1)], 1)],
  .step 1153146509 2 [(.small 2, 2), (.step 288286627 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 59, 1), (.step 17327 5 [(.small 2, 1), (.step 8663 5 [(.small 2, 1), (.small 61, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 1153224973 2 [(.small 2, 2), (.small 3, 3), (.step 10678009 7 [(.small 2, 3), (.small 3, 1), (.small 11, 2), (.step 3677 2 [(.small 2, 2), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 1153303351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 41, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)],
  .step 1153381799 11 [(.small 2, 1), (.small 97, 1), (.step 5945267 2 [(.small 2, 1), (.small 43, 1), (.small 73, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 1153460389 2 [(.small 2, 2), (.small 3, 1), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 87943 3 [(.small 2, 1), (.small 3, 1), (.step 14657 3 [(.small 2, 6), (.small 229, 1)], 1)], 1)],
  .step 1153538801 3 [(.small 2, 4), (.small 5, 2), (.small 29, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)],
  .step 1153617097 5 [(.small 2, 3), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 79979 2 [(.small 2, 1), (.step 39989 2 [(.small 2, 2), (.small 13, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)], 1)],
  .step 1153695551 13 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 7867 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 23, 1)], 1)],
  .step 1153774051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1), (.small 19, 2), (.small 149, 1)],
  .step 1153852423 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1), (.step 4603 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 1153930873 5 [(.small 2, 3), (.small 3, 1), (.step 2857 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1), (.step 16829 2 [(.small 2, 2), (.small 7, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1154009359 6 [(.small 2, 1), (.small 3, 2), (.small 199, 1), (.step 322169 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 1154087821 26 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 47, 1), (.step 136417 5 [(.small 2, 5), (.small 3, 1), (.small 7, 2), (.small 29, 1)], 1)],
  .step 1154166241 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.step 27017 5 [(.small 2, 3), (.small 11, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 1154244697 13 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.step 190093 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.small 73, 1)], 1)],
  .step 1154323249 11 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.step 1849877 3 [(.small 2, 2), (.small 7, 1), (.step 66067 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.small 13, 1)], 1)], 1)],
  .step 1154401627 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 1616809 34 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.small 101, 1)], 1)],
  .step 1154480077 2 [(.small 2, 2), (.small 3, 2), (.step 32068891 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 109, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1154558549 10 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 71, 1), (.step 28429 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 103, 1)], 1)],
  .step 1154637047 5 [(.small 2, 1), (.step 20143 5 [(.small 2, 1), (.small 3, 3), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1), (.step 28661 2 [(.small 2, 2), (.small 5, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)],
  .step 1154715539 2 [(.small 2, 1), (.small 19, 2), (.small 107, 1), (.step 14947 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 53, 1)], 1)],
  .step 1154794001 6 [(.small 2, 4), (.small 5, 3), (.step 577397 2 [(.small 2, 2), (.step 144349 10 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1154872447 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)],
  .step 1154950933 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 2238277 5 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 9817 5 [(.small 2, 3), (.small 3, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1155029423 5 [(.small 2, 1), (.step 577514711 13 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 813401 3 [(.small 2, 3), (.small 5, 2), (.small 7, 2), (.small 83, 1)], 1)], 1)],
  .step 1155107927 5 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.small 127, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)]
]
private theorem block31_32 : Witnesses 58805 58869 := by
  exact certifyTable 58805 58869 data31_32 (by decide) (by decide) (by decide +kernel)

private def data31_33 : List PrimeTree := [
  .step 1155186413 2 [(.small 2, 2), (.small 127, 1), (.step 2273989 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 71, 1), (.small 157, 1)], 1)],
  .step 1155264893 2 [(.small 2, 2), (.small 103, 1), (.step 2804041 13 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 7789 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 59, 1)], 1)], 1)],
  .step 1155343381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 19255723 3 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 29443 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)], 1)],
  .step 1155421931 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 8887861 7 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 109, 1), (.small 151, 1)], 1)],
  .step 1155500393 3 [(.small 2, 3), (.step 3631 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2)], 1), (.step 39779 2 [(.small 2, 1), (.step 19889 3 [(.small 2, 4), (.small 11, 1), (.small 113, 1)], 1)], 1)],
  .step 1155578929 11 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.step 64891 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 103, 1)], 1)],
  .step 1155657407 5 [(.small 2, 1), (.small 19, 1), (.small 41, 1), (.small 67, 1), (.step 11071 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 41, 1)], 1)],
  .step 1155735899 2 [(.small 2, 1), (.small 29, 1), (.step 19926481 19 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1155814417 5 [(.small 2, 4), (.small 3, 2), (.small 31, 1), (.step 258919 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 3923 2 [(.small 2, 1), (.small 37, 1), (.small 53, 1)], 1)], 1)],
  .step 1155892963 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.small 233, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 1155971473 5 [(.small 2, 4), (.small 3, 1), (.small 61, 1), (.small 103, 1), (.step 3833 3 [(.small 2, 3), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 1156050013 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 23, 1), (.small 43, 1), (.small 59, 1), (.small 127, 1)],
  .step 1156128569 3 [(.small 2, 3), (.small 7, 1), (.small 19, 1), (.step 1086587 2 [(.small 2, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)],
  .step 1156207067 2 [(.small 2, 1), (.small 7, 1), (.step 6827 2 [(.small 2, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1), (.step 12097 5 [(.small 2, 6), (.small 3, 3), (.small 7, 1)], 1)],
  .step 1156285579 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 229, 1), (.step 5227 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 67, 1)], 1)],
  .step 1156364093 5 [(.small 2, 2), (.small 13, 1), (.small 19, 1), (.small 73, 1), (.step 16033 5 [(.small 2, 5), (.small 3, 1), (.small 167, 1)], 1)],
  .step 1156442611 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38548087 6 [(.small 2, 1), (.small 3, 1), (.step 6424681 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 1447 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1)], 1)], 1)], 1)],
  .step 1156521161 3 [(.small 2, 3), (.small 5, 1), (.small 29, 1), (.step 997001 3 [(.small 2, 3), (.small 5, 3), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 1156599707 2 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1156678241 6 [(.small 2, 5), (.small 5, 1), (.step 7229239 3 [(.small 2, 1), (.small 3, 1), (.step 1204873 15 [(.small 2, 3), (.small 3, 1), (.small 61, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 1156756781 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 1410679 6 [(.small 2, 1), (.small 3, 2), (.small 109, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 1156835327 5 [(.small 2, 1), (.step 578417663 5 [(.small 2, 1), (.small 23, 1), (.small 131, 1), (.step 95987 2 [(.small 2, 1), (.small 11, 1), (.step 4363 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)], 1)],
  .step 1156913881 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 11491 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1156992427 5 [(.small 2, 1), (.small 3, 2), (.small 17, 2), (.small 197, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)],
  .step 1157070977 3 [(.small 2, 7), (.step 9039617 3 [(.small 2, 8), (.step 35311 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 107, 1)], 1)], 1)],
  .step 1157149597 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 4192571 2 [(.small 2, 1), (.small 5, 1), (.small 211, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1157228101 11 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.small 7, 2), (.step 8747 2 [(.small 2, 1), (.step 4373 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1157306681 6 [(.small 2, 3), (.small 5, 1), (.step 28932667 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 61, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 1157385227 2 [(.small 2, 1), (.step 8059 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 79, 1)], 1), (.step 71807 5 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 223, 1)], 1)],
  .step 1157463841 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 185491 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 229, 1)], 1)],
  .step 1157542363 2 [(.small 2, 1), (.small 3, 2), (.step 64307909 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.small 61, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1157620943 5 [(.small 2, 1), (.small 19, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1), (.step 6163 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 79, 1)], 1)]
]
private theorem block31_33 : Witnesses 58869 58933 := by
  exact certifyTable 58869 58933 data31_33 (by decide) (by decide) (by decide +kernel)

private def data31_34 : List PrimeTree := [
  .step 1157699563 2 [(.small 2, 1), (.small 3, 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1), (.step 41593 5 [(.small 2, 3), (.small 3, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 1157778227 2 [(.small 2, 1), (.small 11, 1), (.small 97, 1), (.step 542539 2 [(.small 2, 1), (.small 3, 4), (.small 17, 1), (.small 197, 1)], 1)],
  .step 1157856671 11 [(.small 2, 1), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 202777 15 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 71, 1)], 1)],
  .step 1157935333 2 [(.small 2, 2), (.small 3, 1), (.step 96494611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3216487 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 43, 1), (.small 137, 1)], 1)], 1)],
  .step 1158013847 5 [(.small 2, 1), (.small 11, 1), (.step 52636993 5 [(.small 2, 6), (.small 3, 1), (.small 19, 1), (.small 47, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 1158092423 5 [(.small 2, 1), (.step 579046211 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 4877 2 [(.small 2, 2), (.small 23, 1), (.small 53, 1)], 1)], 1)],
  .step 1158171023 5 [(.small 2, 1), (.step 579085511 7 [(.small 2, 1), (.small 5, 1), (.step 57908551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 131, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1158249619 2 [(.small 2, 1), (.small 3, 4), (.small 29, 1), (.small 101, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)],
  .step 1158328267 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 4441 21 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)],
  .step 1158406807 3 [(.small 2, 1), (.small 3, 1), (.step 193067801 3 [(.small 2, 3), (.small 5, 2), (.small 131, 1), (.step 7369 7 [(.small 2, 3), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1158485411 2 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.step 1301669 3 [(.small 2, 2), (.small 41, 1), (.step 7937 3 [(.small 2, 8), (.small 31, 1)], 1)], 1)],
  .step 1158564041 3 [(.small 2, 3), (.small 5, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1), (.step 13799 7 [(.small 2, 1), (.step 6899 2 [(.small 2, 1), (.step 3449 3 [(.small 2, 3), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 1158642623 5 [(.small 2, 1), (.step 579321311 14 [(.small 2, 1), (.small 5, 1), (.step 57932131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 131, 1), (.step 14741 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 67, 1)], 1)], 1)], 1)],
  .step 1158721243 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 27588601 7 [(.small 2, 3), (.small 3, 4), (.small 5, 2), (.small 13, 1), (.small 131, 1)], 1)],
  .step 1158799909 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 13795237 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 4211 6 [(.small 2, 1), (.small 5, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1158878527 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 42089 3 [(.small 2, 3), (.step 5261 2 [(.small 2, 2), (.small 5, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 1158957139 2 [(.small 2, 1), (.small 3, 1), (.step 193159523 2 [(.small 2, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1), (.step 54167 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1), (.small 73, 1)], 1)], 1)],
  .step 1159035797 2 [(.small 2, 2), (.small 19, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1), (.step 5189 2 [(.small 2, 2), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)],
  .step 1159114357 5 [(.small 2, 2), (.small 3, 2), (.step 32197621 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 5897 3 [(.small 2, 3), (.small 11, 1), (.small 67, 1)], 1)], 1)],
  .step 1159192967 5 [(.small 2, 1), (.step 579596483 2 [(.small 2, 1), (.small 19, 1), (.step 15252539 2 [(.small 2, 1), (.small 7, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1159271623 6 [(.small 2, 1), (.small 3, 3), (.small 23, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)],
  .step 1159350233 3 [(.small 2, 3), (.step 144918779 2 [(.small 2, 1), (.small 17, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1), (.step 5179 2 [(.small 2, 1), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 1159428859 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 109, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 1159507483 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1), (.step 2663 5 [(.small 2, 1), (.small 11, 3)], 1)],
  .step 1159586171 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 29, 1), (.step 173851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1), (.small 61, 1)], 1)],
  .step 1159664879 7 [(.small 2, 1), (.small 37, 1), (.small 83, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)],
  .step 1159743439 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 9204313 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 29501 2 [(.small 2, 2), (.small 5, 3), (.small 59, 1)], 1)], 1)],
  .step 1159822211 2 [(.small 2, 1), (.small 5, 1), (.small 97, 1), (.step 1195693 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1159900711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38663357 2 [(.small 2, 2), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 9833 3 [(.small 2, 3), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1159979413 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 53, 1), (.small 59, 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1160058157 2 [(.small 2, 2), (.small 3, 1), (.step 96671513 3 [(.small 2, 3), (.small 7, 2), (.step 246611 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1160136683 2 [(.small 2, 1), (.step 10037 2 [(.small 2, 2), (.small 13, 1), (.small 193, 1)], 1), (.step 57793 5 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.small 43, 1)], 1)]
]
private theorem block31_34 : Witnesses 58933 58997 := by
  exact certifyTable 58933 58997 data31_34 (by decide) (by decide) (by decide +kernel)

private def data31_35 : List PrimeTree := [
  .step 1160215363 5 [(.small 2, 1), (.small 3, 2), (.small 31, 1), (.step 2079239 7 [(.small 2, 1), (.small 7, 1), (.step 148517 2 [(.small 2, 2), (.small 107, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 1160294011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1), (.step 18839 7 [(.small 2, 1), (.step 9419 2 [(.small 2, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1160372753 5 [(.small 2, 4), (.small 7, 1), (.small 11, 1), (.step 941861 2 [(.small 2, 2), (.small 5, 1), (.step 47093 2 [(.small 2, 2), (.small 61, 1), (.small 193, 1)], 1)], 1)],
  .step 1160451343 5 [(.small 2, 1), (.small 3, 2), (.step 64469519 7 [(.small 2, 1), (.small 53, 1), (.small 127, 1), (.step 4789 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 1160530099 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 3), (.step 12577 10 [(.small 2, 5), (.small 3, 1), (.small 131, 1)], 1)],
  .step 1160608699 2 [(.small 2, 1), (.small 3, 2), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1), (.step 68521 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1160687459 2 [(.small 2, 1), (.small 7, 1), (.step 1979 2 [(.small 2, 1), (.small 23, 1), (.small 43, 1)], 1), (.step 41893 2 [(.small 2, 2), (.small 3, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1160766053 2 [(.small 2, 2), (.small 17, 1), (.step 17070089 3 [(.small 2, 3), (.small 7, 1), (.small 31, 1), (.step 9833 3 [(.small 2, 3), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1160844757 5 [(.small 2, 2), (.small 3, 1), (.step 96737063 5 [(.small 2, 1), (.step 48368531 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1160923411 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 12899149 2 [(.small 2, 2), (.small 3, 1), (.step 1074929 6 [(.small 2, 4), (.small 23, 2), (.small 127, 1)], 1)], 1)],
  .step 1161002137 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 22079 7 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 83, 1)], 1)],
  .step 1161080939 2 [(.small 2, 1), (.small 227, 1), (.step 2557447 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 25073 3 [(.small 2, 4), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)], 1)],
  .step 1161159523 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 3172567 3 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)],
  .step 1161238361 3 [(.small 2, 3), (.small 5, 1), (.step 29030959 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 151, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 1161316921 22 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.small 53, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)],
  .step 1161395597 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.small 29, 1), (.small 139, 1), (.small 223, 1)],
  .step 1161474283 2 [(.small 2, 1), (.small 3, 3), (.small 61, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)],
  .step 1161553009 13 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.step 10837 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 43, 1)], 1)],
  .step 1161631741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 365293 2 [(.small 2, 2), (.small 3, 2), (.small 73, 1), (.small 139, 1)], 1)],
  .step 1161710437 5 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 5694659 2 [(.small 2, 1), (.small 193, 1), (.step 14753 3 [(.small 2, 5), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1161789131 2 [(.small 2, 1), (.small 5, 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1), (.step 31891 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)],
  .step 1161867851 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1), (.step 162499 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.small 73, 1)], 1)],
  .step 1161946603 3 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.step 1501223 5 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 1162025383 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 197, 1), (.step 140443 2 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 1162104077 2 [(.small 2, 2), (.small 7, 1), (.small 53, 1), (.step 783089 3 [(.small 2, 4), (.small 17, 1), (.step 2879 7 [(.small 2, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1162182751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 1549577 3 [(.small 2, 3), (.small 7, 2), (.small 59, 1), (.small 67, 1)], 1)],
  .step 1162261571 2 [(.small 2, 1), (.small 5, 1), (.step 116226157 2 [(.small 2, 2), (.small 3, 1), (.step 9685513 5 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 41, 1), (.small 193, 1)], 1)], 1)],
  .step 1162340203 2 [(.small 2, 1), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)],
  .step 1162418951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1), (.step 301927 3 [(.small 2, 1), (.small 3, 1), (.step 50321 6 [(.small 2, 4), (.small 5, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)],
  .step 1162497781 14 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 6458321 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 41, 1), (.small 179, 1)], 1)],
  .step 1162576511 13 [(.small 2, 1), (.small 5, 1), (.step 116257651 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 1162655167 3 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.step 2452859 2 [(.small 2, 1), (.small 23, 1), (.step 53323 2 [(.small 2, 1), (.small 3, 1), (.step 8887 3 [(.small 2, 1), (.small 3, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)], 1)]
]
private theorem block31_35 : Witnesses 58997 59061 := by
  exact certifyTable 58997 59061 data31_35 (by decide) (by decide) (by decide +kernel)

theorem window31part8 : Witnesses 58805 59061 := (combine (combine (combine block31_32 block31_33) block31_34) block31_35)
end Yamamura.Research.AdaptiveBandTwoCore
