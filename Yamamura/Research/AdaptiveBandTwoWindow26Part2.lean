module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data26_8 : List PrimeTree := [
  .step 37079759 13 [(.small 2, 1), (.step 18539879 7 [(.small 2, 1), (.small 7, 1), (.small 79, 1), (.step 16763 2 [(.small 2, 1), (.small 17, 2), (.small 29, 1)], 1)], 1)],
  .step 37093817 3 [(.small 2, 3), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 9521 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 37107881 7 [(.small 2, 3), (.small 5, 1), (.small 79, 1), (.step 11743 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 103, 1)], 1)],
  .step 37121939 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1), (.step 24781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 37136081 3 [(.small 2, 4), (.small 5, 1), (.step 464201 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.small 211, 1)], 1)],
  .step 37150097 3 [(.small 2, 4), (.step 2321881 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 1759 6 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 37164287 5 [(.small 2, 1), (.small 41, 1), (.small 79, 1), (.step 5737 5 [(.small 2, 3), (.small 3, 1), (.small 239, 1)], 1)],
  .step 37178279 13 [(.small 2, 1), (.step 18589139 2 [(.small 2, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 32843 2 [(.small 2, 1), (.step 16421 2 [(.small 2, 2), (.small 5, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)], 1)],
  .step 37192339 2 [(.small 2, 1), (.small 3, 3), (.step 688747 5 [(.small 2, 1), (.small 3, 1), (.small 191, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 37206437 2 [(.small 2, 2), (.step 9301609 13 [(.small 2, 3), (.small 3, 3), (.step 43063 3 [(.small 2, 1), (.small 3, 1), (.step 7177 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 37220537 3 [(.small 2, 3), (.step 4652567 5 [(.small 2, 1), (.step 2326283 2 [(.small 2, 1), (.small 7, 1), (.small 89, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 37234597 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.small 79, 1), (.small 181, 1)],
  .step 37248709 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 443437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 5279 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 29, 1)], 1)], 1)],
  .step 37262791 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 414031 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 37276891 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 6121 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)],
  .step 37291021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 47809 7 [(.small 2, 6), (.small 3, 2), (.small 83, 1)], 1)],
  .step 37305083 2 [(.small 2, 1), (.step 18652541 3 [(.small 2, 2), (.small 5, 1), (.small 23, 2), (.small 41, 1), (.small 43, 1)], 1)],
  .step 37319203 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 109, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 37333313 3 [(.small 2, 6), (.small 59, 1), (.step 9887 5 [(.small 2, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)], 1)],
  .step 37347437 3 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 31, 1), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 37361531 2 [(.small 2, 1), (.small 5, 1), (.step 3736153 5 [(.small 2, 3), (.small 3, 3), (.small 7, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 37375691 11 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 17, 1), (.small 23, 1), (.small 79, 1)],
  .step 37389791 23 [(.small 2, 1), (.small 5, 1), (.small 43, 1), (.small 89, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)],
  .step 37403909 2 [(.small 2, 2), (.small 151, 1), (.step 61927 3 [(.small 2, 1), (.small 3, 1), (.step 10321 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 37418021 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.small 167, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 37432237 2 [(.small 2, 2), (.small 3, 1), (.small 137, 1), (.step 22769 3 [(.small 2, 4), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)],
  .step 37446271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1248209 3 [(.small 2, 4), (.small 13, 1), (.small 17, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 37460407 19 [(.small 2, 1), (.small 3, 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1), (.step 2539 2 [(.small 2, 1), (.small 3, 3), (.small 47, 1)], 1)],
  .step 37474589 2 [(.small 2, 2), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 21737 6 [(.small 2, 3), (.small 11, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 37488679 6 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 152393 3 [(.small 2, 3), (.small 43, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 37502831 7 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.step 101359 3 [(.small 2, 1), (.small 3, 3), (.step 1877 2 [(.small 2, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)],
  .step 37516991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 535957 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)]
]
private theorem block26_8 : Witnesses 10547 10611 := by
  exact certifyTable 10547 10611 data26_8 (by decide) (by decide) (by decide +kernel)

private def data26_9 : List PrimeTree := [
  .step 37531127 5 [(.small 2, 1), (.small 239, 1), (.step 78517 2 [(.small 2, 2), (.small 3, 3), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 37545283 2 [(.small 2, 1), (.small 3, 4), (.small 17, 1), (.step 13633 5 [(.small 2, 6), (.small 3, 1), (.small 71, 1)], 1)],
  .step 37559413 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 94847 5 [(.small 2, 1), (.small 47, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 37573579 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 99401 3 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.small 71, 1)], 1)],
  .step 37587817 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.small 41, 1), (.small 107, 1)],
  .step 37601891 2 [(.small 2, 1), (.small 5, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1), (.step 2297 5 [(.small 2, 3), (.small 7, 1), (.small 41, 1)], 1)],
  .step 37616069 2 [(.small 2, 2), (.small 7, 1), (.step 1343431 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.small 59, 1)], 1)],
  .step 37630253 2 [(.small 2, 2), (.small 11, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)],
  .step 37644391 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 59753 5 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 97, 1)], 1)],
  .step 37658573 2 [(.small 2, 2), (.small 7, 1), (.step 1344949 10 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 37672741 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)],
  .step 37686967 3 [(.small 2, 1), (.small 3, 1), (.step 6281161 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 3079 6 [(.small 2, 1), (.small 3, 4), (.small 19, 1)], 1)], 1)],
  .step 37701089 3 [(.small 2, 5), (.step 1178159 11 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 37715261 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 251, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)],
  .step 37729451 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 181, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)],
  .step 37743631 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)],
  .step 37757831 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 343253 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.small 41, 1)], 1)],
  .step 37772047 5 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 151, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 37786211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)],
  .step 37800449 3 [(.small 2, 9), (.small 7, 1), (.small 53, 1), (.small 199, 1)],
  .step 37814633 3 [(.small 2, 3), (.small 61, 1), (.step 77489 3 [(.small 2, 4), (.small 29, 1), (.small 167, 1)], 1)],
  .step 37828807 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1), (.step 26161 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 109, 1)], 1)],
  .step 37843049 3 [(.small 2, 3), (.step 4730381 3 [(.small 2, 2), (.small 5, 1), (.step 236519 19 [(.small 2, 1), (.step 118259 2 [(.small 2, 1), (.small 7, 1), (.step 8447 5 [(.small 2, 1), (.small 41, 1), (.small 103, 1)], 1)], 1)], 1)], 1)],
  .step 37857223 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 161783 5 [(.small 2, 1), (.small 23, 1), (.step 3517 2 [(.small 2, 2), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 37871447 5 [(.small 2, 1), (.small 19, 1), (.step 996617 3 [(.small 2, 3), (.step 124577 3 [(.small 2, 5), (.small 17, 1), (.small 229, 1)], 1)], 1)],
  .step 37885657 7 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 92857 5 [(.small 2, 3), (.small 3, 1), (.small 53, 1), (.small 73, 1)], 1)],
  .step 37899859 3 [(.small 2, 1), (.small 3, 1), (.step 6316643 2 [(.small 2, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 6763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1)], 1)], 1)],
  .step 37914157 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1), (.small 73, 1), (.small 229, 1)],
  .step 37928333 3 [(.small 2, 2), (.small 13, 2), (.small 19, 1), (.step 2953 13 [(.small 2, 3), (.small 3, 2), (.small 41, 1)], 1)],
  .step 37942559 7 [(.small 2, 1), (.small 223, 1), (.small 241, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)],
  .step 37956781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)],
  .step 37970993 3 [(.small 2, 4), (.step 2373187 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)]
]
private theorem block26_9 : Witnesses 10611 10675 := by
  exact certifyTable 10611 10675 data26_9 (by decide) (by decide) (by decide +kernel)

private def data26_10 : List PrimeTree := [
  .step 37985219 2 [(.small 2, 1), (.small 19, 1), (.step 999611 2 [(.small 2, 1), (.small 5, 1), (.step 99961 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 37999447 3 [(.small 2, 1), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 18793 5 [(.small 2, 3), (.small 3, 4), (.small 29, 1)], 1)],
  .step 38013691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.step 8861 2 [(.small 2, 2), (.small 5, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 38027923 2 [(.small 2, 1), (.small 3, 1), (.step 6337987 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 38042227 3 [(.small 2, 1), (.small 3, 2), (.small 17, 2), (.small 71, 1), (.small 103, 1)],
  .step 38056451 6 [(.small 2, 1), (.small 5, 2), (.step 761129 3 [(.small 2, 3), (.small 89, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)],
  .step 38070691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 199, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 38084939 2 [(.small 2, 1), (.small 107, 1), (.step 177967 11 [(.small 2, 1), (.small 3, 2), (.step 9887 5 [(.small 2, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 38099177 3 [(.small 2, 3), (.small 17, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 38113421 2 [(.small 2, 2), (.small 5, 1), (.step 1905671 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 107, 1), (.small 137, 1)], 1)],
  .step 38127697 5 [(.small 2, 4), (.small 3, 1), (.step 794327 5 [(.small 2, 1), (.small 13, 1), (.small 137, 1), (.small 223, 1)], 1)],
  .step 38141941 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)],
  .step 38156207 5 [(.small 2, 1), (.small 11, 1), (.step 1734373 2 [(.small 2, 2), (.small 3, 4), (.small 53, 1), (.small 101, 1)], 1)],
  .step 38170499 2 [(.small 2, 1), (.small 43, 1), (.small 89, 1), (.step 4987 2 [(.small 2, 1), (.small 3, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 38184743 5 [(.small 2, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 37957 2 [(.small 2, 2), (.small 3, 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)],
  .step 38199047 5 [(.small 2, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 22391 13 [(.small 2, 1), (.small 5, 1), (.step 2239 3 [(.small 2, 1), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 38213377 5 [(.small 2, 8), (.small 3, 1), (.step 49757 2 [(.small 2, 2), (.small 7, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 38227571 6 [(.small 2, 1), (.small 5, 1), (.step 3822757 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)], 1)],
  .step 38241869 2 [(.small 2, 2), (.small 7, 1), (.small 37, 1), (.step 36913 5 [(.small 2, 4), (.small 3, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 38256143 5 [(.small 2, 1), (.small 53, 1), (.step 360907 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 38270431 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.small 31, 1), (.small 43, 1)],
  .step 38284781 2 [(.small 2, 2), (.small 5, 1), (.step 1914239 13 [(.small 2, 1), (.step 957119 7 [(.small 2, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 1283 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 38298991 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)],
  .step 38313299 2 [(.small 2, 1), (.small 83, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 38327609 3 [(.small 2, 3), (.small 11, 1), (.step 435541 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 61, 1)], 1)],
  .step 38341883 2 [(.small 2, 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 11783 5 [(.small 2, 1), (.small 43, 1), (.small 137, 1)], 1)],
  .step 38356217 3 [(.small 2, 3), (.small 17, 1), (.small 139, 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)],
  .step 38370587 2 [(.small 2, 1), (.small 61, 1), (.step 314513 3 [(.small 2, 4), (.small 11, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)],
  .step 38384821 10 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 31, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1)],
  .step 38399233 5 [(.small 2, 8), (.small 3, 1), (.step 49999 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 38413447 6 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 113, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 38427731 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 349343 5 [(.small 2, 1), (.small 7, 1), (.step 24953 3 [(.small 2, 3), (.step 3119 7 [(.small 2, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)], 1)], 1)]
]
private theorem block26_10 : Witnesses 10675 10739 := by
  exact certifyTable 10675 10739 data26_10 (by decide) (by decide) (by decide +kernel)

private def data26_11 : List PrimeTree := [
  .step 38442067 11 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 53, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 38456371 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 197, 1), (.small 241, 1)],
  .step 38470727 5 [(.small 2, 1), (.small 7, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1)],
  .step 38485121 3 [(.small 2, 7), (.small 5, 1), (.step 60133 6 [(.small 2, 2), (.small 3, 1), (.step 5011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1)], 1)], 1)],
  .step 38499343 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 916651 10 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 7, 1), (.small 97, 1)], 1)],
  .step 38513689 23 [(.small 2, 3), (.small 3, 1), (.step 1604737 5 [(.small 2, 7), (.small 3, 2), (.small 7, 1), (.small 199, 1)], 1)],
  .step 38528023 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 181, 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)],
  .step 38542351 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1), (.small 47, 1), (.small 71, 1)],
  .step 38556703 3 [(.small 2, 1), (.small 3, 3), (.small 73, 1), (.step 9781 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 163, 1)], 1)],
  .step 38571041 3 [(.small 2, 5), (.small 5, 1), (.step 241069 2 [(.small 2, 2), (.small 3, 1), (.step 20089 7 [(.small 2, 3), (.small 3, 4), (.small 31, 1)], 1)], 1)],
  .step 38585411 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 59, 1), (.step 3847 5 [(.small 2, 1), (.small 3, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 38599801 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.step 64333 2 [(.small 2, 2), (.small 3, 2), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)],
  .step 38614097 3 [(.small 2, 4), (.small 31, 1), (.small 127, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 38628427 3 [(.small 2, 1), (.small 3, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 38642803 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 17, 1), (.small 31, 1), (.small 101, 1)],
  .step 38657131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1288571 2 [(.small 2, 1), (.small 5, 1), (.step 128857 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 59, 1)], 1)], 1)],
  .step 38671489 7 [(.small 2, 7), (.small 3, 2), (.step 33569 3 [(.small 2, 5), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 38685847 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 379273 5 [(.small 2, 3), (.small 3, 1), (.step 15803 2 [(.small 2, 1), (.step 7901 2 [(.small 2, 2), (.small 5, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 38700247 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 167, 1), (.step 2971 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1)], 1)],
  .step 38714579 2 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.step 67447 3 [(.small 2, 1), (.small 3, 3), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 38728993 5 [(.small 2, 5), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)],
  .step 38743373 2 [(.small 2, 2), (.step 9685843 3 [(.small 2, 1), (.small 3, 1), (.step 1614307 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 6257 3 [(.small 2, 4), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 38757811 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 14197 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 2)], 1)],
  .step 38772091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 61543 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 38786477 2 [(.small 2, 2), (.step 9696619 2 [(.small 2, 1), (.small 3, 3), (.small 79, 1), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1)], 1)],
  .step 38800961 3 [(.small 2, 6), (.small 5, 1), (.small 11, 1), (.small 73, 1), (.small 151, 1)],
  .step 38815243 3 [(.small 2, 1), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 9787 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 233, 1)], 1)],
  .step 38829691 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 431441 6 [(.small 2, 4), (.small 5, 1), (.step 5393 3 [(.small 2, 4), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 38844011 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 168887 5 [(.small 2, 1), (.step 84443 2 [(.small 2, 1), (.step 42221 2 [(.small 2, 2), (.small 5, 1), (.step 2111 7 [(.small 2, 1), (.small 5, 1), (.small 211, 1)], 1)], 1)], 1)], 1)],
  .step 38858453 2 [(.small 2, 2), (.step 9714613 2 [(.small 2, 2), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 2333 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 38872831 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1295761 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 38887207 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 209071 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.small 101, 1)], 1)]
]
private theorem block26_11 : Witnesses 10739 10803 := by
  exact certifyTable 10739 10803 data26_11 (by decide) (by decide) (by decide +kernel)

theorem window26part2 : Witnesses 10547 10803 := (combine (combine (combine block26_8 block26_9) block26_10) block26_11)
end Yamamura.Research.AdaptiveBandTwoCore
