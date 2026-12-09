module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_40 : List PrimeTree := [
  .step 1172835511 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 71, 1), (.step 7151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1172914619 2 [(.small 2, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 2), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1172993707 2 [(.small 2, 1), (.small 3, 2), (.small 107, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1173072931 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 2300143 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 1173151883 2 [(.small 2, 1), (.small 7, 1), (.step 83796563 2 [(.small 2, 1), (.step 41898281 3 [(.small 2, 3), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1173230987 2 [(.small 2, 1), (.small 173, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 7079 7 [(.small 2, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)],
  .step 1173310123 3 [(.small 2, 1), (.small 3, 1), (.step 195551687 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 467827 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 1173389237 2 [(.small 2, 2), (.step 293347309 7 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 75683 2 [(.small 2, 1), (.small 79, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)], 1)],
  .step 1173468313 7 [(.small 2, 3), (.small 3, 2), (.step 3727 3 [(.small 2, 1), (.small 3, 4), (.small 23, 1)], 1), (.step 4373 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1173547477 2 [(.small 2, 2), (.small 3, 2), (.step 32598541 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.step 13931 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 199, 1)], 1)], 1)],
  .step 1173626591 7 [(.small 2, 1), (.small 5, 1), (.step 117362659 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 61, 1), (.step 2411 6 [(.small 2, 1), (.small 5, 1), (.small 241, 1)], 1)], 1)],
  .step 1173705727 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 167, 1), (.step 27241 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 227, 1)], 1)],
  .step 1173784789 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 17, 1), (.small 113, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)],
  .step 1173863969 3 [(.small 2, 5), (.step 36683249 3 [(.small 2, 4), (.small 7, 1), (.step 327529 7 [(.small 2, 3), (.small 3, 2), (.step 4549 6 [(.small 2, 2), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1173943051 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 1118041 26 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 3)], 1)],
  .step 1174022233 7 [(.small 2, 3), (.small 3, 1), (.step 48917593 5 [(.small 2, 3), (.small 3, 2), (.small 41, 1), (.small 73, 1), (.small 227, 1)], 1)],
  .step 1174101281 3 [(.small 2, 5), (.small 5, 1), (.small 11, 1), (.step 667103 5 [(.small 2, 1), (.small 43, 1), (.step 7757 2 [(.small 2, 2), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1174180529 3 [(.small 2, 4), (.step 73386283 2 [(.small 2, 1), (.small 3, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1), (.step 5507 2 [(.small 2, 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)], 1)], 1)],
  .step 1174259539 3 [(.small 2, 1), (.small 3, 3), (.step 21745547 2 [(.small 2, 1), (.step 10872773 2 [(.small 2, 2), (.step 2718193 5 [(.small 2, 4), (.small 3, 1), (.step 56629 2 [(.small 2, 2), (.small 3, 2), (.small 11, 2), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 1174338691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 5592089 3 [(.small 2, 3), (.small 67, 1), (.step 10433 3 [(.small 2, 6), (.small 163, 1)], 1)], 1)],
  .step 1174417859 2 [(.small 2, 1), (.small 23, 1), (.small 41, 1), (.small 47, 1), (.step 13249 7 [(.small 2, 6), (.small 3, 2), (.small 23, 1)], 1)],
  .step 1174496971 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 149, 1), (.step 13829 2 [(.small 2, 2), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)],
  .step 1174576229 2 [(.small 2, 2), (.small 7, 1), (.small 61, 1), (.step 687691 3 [(.small 2, 1), (.small 3, 5), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1174655267 2 [(.small 2, 1), (.small 29, 1), (.small 79, 1), (.step 256363 5 [(.small 2, 1), (.small 3, 1), (.step 42727 3 [(.small 2, 1), (.small 3, 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)], 1)], 1)],
  .step 1174734511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1), (.step 2417 3 [(.small 2, 4), (.small 151, 1)], 1)],
  .step 1174813597 6 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1), (.step 128987 5 [(.small 2, 1), (.small 11, 2), (.small 13, 1), (.small 41, 1)], 1)],
  .step 1174892743 3 [(.small 2, 1), (.small 3, 3), (.small 107, 1), (.step 203339 2 [(.small 2, 1), (.small 19, 1), (.step 5351 11 [(.small 2, 1), (.small 5, 2), (.small 107, 1)], 1)], 1)],
  .step 1174971887 5 [(.small 2, 1), (.small 11, 1), (.step 53407813 5 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 97, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)],
  .step 1175051077 2 [(.small 2, 2), (.small 3, 1), (.step 97920923 2 [(.small 2, 1), (.small 11, 1), (.step 4450951 6 [(.small 2, 1), (.small 3, 4), (.small 5, 2), (.small 7, 1), (.small 157, 1)], 1)], 1)],
  .step 1175130227 2 [(.small 2, 1), (.step 587565113 3 [(.small 2, 3), (.step 73445639 14 [(.small 2, 1), (.small 7, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 1175209391 11 [(.small 2, 1), (.small 5, 1), (.step 117520939 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 31, 1), (.step 9157 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 109, 1)], 1)], 1)],
  .step 1175288579 2 [(.small 2, 1), (.step 4093 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 143573 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 251, 1)], 1)]
]
private theorem block31_40 : Witnesses 59317 59381 := by
  exact certifyTable 59317 59381 data31_40 (by decide) (by decide) (by decide +kernel)

private def data31_41 : List PrimeTree := [
  .step 1175367839 7 [(.small 2, 1), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1), (.step 301531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 23, 2)], 1)],
  .step 1175446957 2 [(.small 2, 2), (.small 3, 1), (.step 97953913 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 194353 5 [(.small 2, 4), (.small 3, 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1175526179 2 [(.small 2, 1), (.small 83, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 1175605273 7 [(.small 2, 3), (.small 3, 3), (.small 89, 1), (.step 61153 10 [(.small 2, 5), (.small 3, 1), (.small 7, 2), (.small 13, 1)], 1)],
  .step 1175684483 5 [(.small 2, 1), (.small 7, 1), (.small 89, 1), (.step 943567 7 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 12097 5 [(.small 2, 6), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1175763647 5 [(.small 2, 1), (.small 29, 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1), (.step 6329 3 [(.small 2, 3), (.small 7, 1), (.small 113, 1)], 1)],
  .step 1175842819 2 [(.small 2, 1), (.small 3, 4), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 1175922019 2 [(.small 2, 1), (.small 3, 2), (.step 2957 2 [(.small 2, 2), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1), (.step 22093 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 1176001217 3 [(.small 2, 6), (.small 13, 1), (.small 59, 1), (.step 23957 2 [(.small 2, 2), (.small 53, 1), (.small 113, 1)], 1)],
  .step 1176080447 5 [(.small 2, 1), (.small 37, 1), (.step 15892979 2 [(.small 2, 1), (.step 7946489 3 [(.small 2, 3), (.small 11, 1), (.small 73, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1176159617 3 [(.small 2, 7), (.step 9188747 2 [(.small 2, 1), (.small 7, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 1176238849 13 [(.small 2, 8), (.small 3, 1), (.step 1531561 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 12763 2 [(.small 2, 1), (.small 3, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1176318029 2 [(.small 2, 2), (.step 294079507 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7001893 2 [(.small 2, 2), (.small 3, 2), (.small 17, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1176397219 2 [(.small 2, 1), (.small 3, 2), (.step 65355401 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.small 61, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 1176476479 3 [(.small 2, 1), (.small 3, 1), (.step 7561 13 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 25933 2 [(.small 2, 2), (.small 3, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1176555643 2 [(.small 2, 1), (.small 3, 1), (.step 196092607 23 [(.small 2, 1), (.small 3, 1), (.small 29, 2), (.step 38861 14 [(.small 2, 2), (.small 5, 1), (.small 29, 1), (.small 67, 1)], 1)], 1)],
  .step 1176634903 3 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 995461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 1176714197 2 [(.small 2, 2), (.small 7, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 12919 6 [(.small 2, 1), (.small 3, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 1176793301 2 [(.small 2, 2), (.small 5, 2), (.small 113, 1), (.small 223, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)],
  .step 1176872537 3 [(.small 2, 3), (.small 7, 1), (.step 21015581 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.small 79, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1176951767 5 [(.small 2, 1), (.small 31, 1), (.step 18983093 2 [(.small 2, 2), (.step 4745773 2 [(.small 2, 2), (.small 3, 2), (.small 241, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1177030997 2 [(.small 2, 2), (.small 53, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 12647 5 [(.small 2, 1), (.step 6323 2 [(.small 2, 1), (.small 29, 1), (.small 109, 1)], 1)], 1)],
  .step 1177110217 5 [(.small 2, 3), (.small 3, 2), (.step 16348753 13 [(.small 2, 4), (.small 3, 2), (.small 7, 3), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1177189451 2 [(.small 2, 1), (.small 5, 2), (.small 23, 1), (.step 1023643 5 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.small 37, 1), (.small 53, 1)], 1)],
  .step 1177268753 3 [(.small 2, 4), (.small 11, 1), (.small 41, 1), (.step 163147 2 [(.small 2, 1), (.small 3, 1), (.step 27191 26 [(.small 2, 1), (.small 5, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)], 1)],
  .step 1177347929 3 [(.small 2, 3), (.small 211, 1), (.step 697481 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 47, 1), (.small 53, 1)], 1)],
  .step 1177427189 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.step 2213209 7 [(.small 2, 3), (.small 3, 2), (.small 59, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 1177506487 3 [(.small 2, 1), (.small 3, 2), (.small 13, 2), (.step 387083 2 [(.small 2, 1), (.step 193541 2 [(.small 2, 2), (.small 5, 1), (.step 9677 2 [(.small 2, 2), (.small 41, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1177585681 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 132611 2 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.small 149, 1)], 1)],
  .step 1177664923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 83, 1), (.step 16087 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1177744163 2 [(.small 2, 1), (.small 7, 1), (.step 84124583 5 [(.small 2, 1), (.step 42062291 2 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.small 167, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1177823443 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 5305511 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 75793 10 [(.small 2, 4), (.small 3, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)]
]
private theorem block31_41 : Witnesses 59381 59445 := by
  exact certifyTable 59381 59445 data31_41 (by decide) (by decide) (by decide +kernel)

private def data31_42 : List PrimeTree := [
  .step 1177902697 5 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.step 1326467 5 [(.small 2, 1), (.small 19, 1), (.small 67, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 1177981963 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 6397 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 41, 1)], 1)],
  .step 1178061211 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)],
  .step 1178140487 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1), (.small 113, 1), (.step 9461 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 1178219789 2 [(.small 2, 2), (.small 41, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1), (.step 3449 3 [(.small 2, 3), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1178299081 26 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 2), (.step 66797 2 [(.small 2, 2), (.step 16699 3 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 23, 1)], 1)], 1)],
  .step 1178378371 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.step 1007161 53 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 109, 1)], 1)],
  .step 1178457583 3 [(.small 2, 1), (.small 3, 1), (.step 196409597 2 [(.small 2, 2), (.step 49102399 3 [(.small 2, 1), (.small 3, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 7433 3 [(.small 2, 3), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1178536847 5 [(.small 2, 1), (.step 589268423 5 [(.small 2, 1), (.small 47, 2), (.step 133379 2 [(.small 2, 1), (.small 7, 2), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1178616139 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28062289 7 [(.small 2, 4), (.small 3, 4), (.small 59, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1178695417 5 [(.small 2, 3), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 110863 5 [(.small 2, 1), (.small 3, 3), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1)], 1)],
  .step 1178774717 2 [(.small 2, 2), (.small 7, 1), (.small 29, 1), (.small 197, 1), (.step 7369 7 [(.small 2, 3), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 1178854133 2 [(.small 2, 2), (.small 127, 1), (.step 2320579 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 47, 1), (.small 211, 1)], 1)],
  .step 1178933309 2 [(.small 2, 2), (.small 7, 1), (.step 42104761 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 59, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1179012589 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 7557773 2 [(.small 2, 2), (.small 79, 1), (.step 23917 2 [(.small 2, 2), (.small 3, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 1179091919 13 [(.small 2, 1), (.small 23, 1), (.small 29, 1), (.step 883877 2 [(.small 2, 2), (.small 7, 1), (.step 31567 6 [(.small 2, 1), (.small 3, 1), (.step 5261 2 [(.small 2, 2), (.small 5, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 1179171229 7 [(.small 2, 2), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 176417 3 [(.small 2, 5), (.small 37, 1), (.small 149, 1)], 1)],
  .step 1179250547 2 [(.small 2, 1), (.step 2659 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 221747 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1179329803 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 28079281 11 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 59, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1179409109 2 [(.small 2, 2), (.step 294852277 5 [(.small 2, 2), (.small 3, 2), (.small 193, 1), (.step 42437 2 [(.small 2, 2), (.small 103, 2)], 1)], 1)],
  .step 1179488413 2 [(.small 2, 2), (.small 3, 3), (.small 191, 1), (.step 57179 2 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 113, 1)], 1)],
  .step 1179567791 17 [(.small 2, 1), (.small 5, 1), (.step 117956779 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 83, 1), (.step 13933 2 [(.small 2, 2), (.small 3, 4), (.small 43, 1)], 1)], 1)],
  .step 1179647057 3 [(.small 2, 4), (.small 7, 1), (.step 10532563 3 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 29753 3 [(.small 2, 3), (.step 3719 7 [(.small 2, 1), (.small 11, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 1179726437 2 [(.small 2, 2), (.small 7, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 121421 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1179805699 2 [(.small 2, 1), (.small 3, 2), (.step 65544761 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1), (.small 67, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1179885013 5 [(.small 2, 2), (.small 3, 1), (.step 98323751 11 [(.small 2, 1), (.small 5, 4), (.small 7, 1), (.small 17, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1179964343 5 [(.small 2, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)],
  .step 1180043693 2 [(.small 2, 2), (.step 13627 2 [(.small 2, 1), (.small 3, 2), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1), (.step 21649 14 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 1180123081 29 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 1180202341 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 19670039 7 [(.small 2, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 14879 7 [(.small 2, 1), (.small 43, 1), (.small 173, 1)], 1)], 1)],
  .step 1180281679 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 41, 1), (.step 282229 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 1180361023 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1), (.step 6659 2 [(.small 2, 1), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1)]
]
private theorem block31_42 : Witnesses 59445 59509 := by
  exact certifyTable 59445 59509 data31_42 (by decide) (by decide) (by decide +kernel)

private def data31_43 : List PrimeTree := [
  .step 1180440397 2 [(.small 2, 2), (.small 3, 2), (.step 32790011 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 29, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1180519793 3 [(.small 2, 4), (.small 73, 1), (.step 1010719 13 [(.small 2, 1), (.small 3, 4), (.small 17, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1180599061 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 19676651 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.step 3307 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 1180678427 2 [(.small 2, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1), (.step 134443 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 97, 1)], 1)],
  .step 1180757807 5 [(.small 2, 1), (.step 590378903 5 [(.small 2, 1), (.small 103, 1), (.step 2865917 2 [(.small 2, 2), (.step 716479 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1180837159 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 8556791 17 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 107, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1180916483 2 [(.small 2, 1), (.small 29, 1), (.small 43, 1), (.step 473503 6 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1180995853 5 [(.small 2, 2), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 215353 5 [(.small 2, 3), (.small 3, 3), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 1181075213 2 [(.small 2, 2), (.small 89, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 7489 7 [(.small 2, 6), (.small 3, 2), (.small 13, 1)], 1)],
  .step 1181154599 7 [(.small 2, 1), (.small 13, 1), (.step 45429023 5 [(.small 2, 1), (.small 29, 1), (.step 783259 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)], 1)],
  .step 1181233969 14 [(.small 2, 4), (.small 3, 1), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 9011 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 53, 1)], 1)],
  .step 1181313431 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 37, 1), (.step 290249 6 [(.small 2, 3), (.small 7, 1), (.small 71, 1), (.small 73, 1)], 1)],
  .step 1181392717 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 2), (.step 38959 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 151, 1)], 1)],
  .step 1181472157 6 [(.small 2, 2), (.small 3, 4), (.small 61, 1), (.step 59779 10 [(.small 2, 1), (.small 3, 6), (.small 41, 1)], 1)],
  .step 1181551519 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 19, 1), (.small 47, 1), (.step 10501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 7, 1)], 1)],
  .step 1181630899 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 9378023 5 [(.small 2, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 13513 5 [(.small 2, 3), (.small 3, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 1181710249 7 [(.small 2, 3), (.small 3, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 137153 3 [(.small 2, 6), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 1181789659 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 41, 1), (.small 103, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)],
  .step 1181869033 5 [(.small 2, 3), (.small 3, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 57731 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 251, 1)], 1)],
  .step 1181948437 2 [(.small 2, 2), (.small 3, 4), (.step 3647989 2 [(.small 2, 2), (.small 3, 2), (.step 101333 2 [(.small 2, 2), (.small 7, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 1182027857 3 [(.small 2, 4), (.step 73876741 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 175897 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1182107209 14 [(.small 2, 3), (.small 3, 1), (.step 49254467 2 [(.small 2, 1), (.small 97, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 1182186617 5 [(.small 2, 3), (.small 13, 1), (.small 43, 1), (.step 264353 3 [(.small 2, 5), (.small 11, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 1182266053 15 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 2551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 1182345419 2 [(.small 2, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 1213907 2 [(.small 2, 1), (.small 67, 1), (.step 9059 2 [(.small 2, 1), (.small 7, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1182424849 13 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.step 97367 5 [(.small 2, 1), (.small 89, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1182504259 2 [(.small 2, 1), (.small 3, 4), (.small 13, 1), (.small 17, 1), (.step 33029 2 [(.small 2, 2), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1182583667 2 [(.small 2, 1), (.small 11, 1), (.step 53753803 2 [(.small 2, 1), (.small 3, 1), (.small 139, 1), (.step 64453 2 [(.small 2, 2), (.small 3, 1), (.small 41, 1), (.small 131, 1)], 1)], 1)],
  .step 1182663121 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 80783 5 [(.small 2, 1), (.small 13, 2), (.small 239, 1)], 1)],
  .step 1182742523 2 [(.small 2, 1), (.small 13, 1), (.small 101, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)],
  .step 1182821929 29 [(.small 2, 3), (.small 3, 1), (.small 47, 1), (.step 1048601 3 [(.small 2, 3), (.small 5, 2), (.small 7, 2), (.small 107, 1)], 1)],
  .step 1182901367 5 [(.small 2, 1), (.step 4139 2 [(.small 2, 1), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1), (.step 142897 5 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.small 229, 1)], 1)]
]
private theorem block31_43 : Witnesses 59509 59573 := by
  exact certifyTable 59509 59573 data31_43 (by decide) (by decide) (by decide +kernel)

theorem window31part10 : Witnesses 59317 59573 := (combine (combine (combine block31_40 block31_41) block31_42) block31_43)
end Yamamura.Research.AdaptiveBandTwoCore
