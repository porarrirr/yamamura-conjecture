module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data27_8 : List PrimeTree := [
  .step 72039827 2 [(.small 2, 1), (.small 53, 1), (.small 59, 1), (.step 11519 7 [(.small 2, 1), (.small 13, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 72059467 2 [(.small 2, 1), (.small 3, 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)],
  .step 72079019 2 [(.small 2, 1), (.small 11, 1), (.step 3276319 3 [(.small 2, 1), (.small 3, 1), (.step 546053 2 [(.small 2, 2), (.small 13, 1), (.step 10501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 72098657 5 [(.small 2, 5), (.small 7, 1), (.small 53, 1), (.step 6073 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 72118259 2 [(.small 2, 1), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1), (.step 15767 5 [(.small 2, 1), (.step 7883 2 [(.small 2, 1), (.small 7, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 72137881 11 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 200383 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 72157471 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 31237 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 137, 1)], 1)],
  .step 72177107 2 [(.small 2, 1), (.step 36088553 3 [(.small 2, 3), (.small 17, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 72196769 3 [(.small 2, 5), (.small 7, 1), (.small 31, 1), (.small 37, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 72216371 2 [(.small 2, 1), (.small 5, 1), (.small 131, 1), (.step 55127 5 [(.small 2, 1), (.small 43, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 72236053 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 286651 7 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 2), (.small 13, 1)], 1)],
  .step 72255607 5 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 388471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 72275311 21 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 803059 10 [(.small 2, 1), (.small 3, 1), (.step 133843 2 [(.small 2, 1), (.small 3, 1), (.step 22307 2 [(.small 2, 1), (.small 19, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 72294917 2 [(.small 2, 2), (.step 18073729 13 [(.small 2, 7), (.small 3, 2), (.small 29, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 72314527 17 [(.small 2, 1), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 18457 5 [(.small 2, 3), (.small 3, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 72334181 2 [(.small 2, 2), (.small 5, 1), (.small 101, 1), (.step 35809 13 [(.small 2, 5), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 72353773 2 [(.small 2, 2), (.small 3, 2), (.step 2009827 19 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 13, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 72373507 2 [(.small 2, 1), (.small 3, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1), (.step 5431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 181, 1)], 1)],
  .step 72393131 2 [(.small 2, 1), (.small 5, 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 5669 3 [(.small 2, 2), (.small 13, 1), (.small 109, 1)], 1)],
  .step 72412721 7 [(.small 2, 4), (.small 5, 1), (.small 137, 1), (.step 6607 3 [(.small 2, 1), (.small 3, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 72432379 2 [(.small 2, 1), (.small 3, 2), (.step 4024021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 67, 1)], 1)],
  .step 72452057 3 [(.small 2, 3), (.step 9056507 2 [(.small 2, 1), (.step 4528253 2 [(.small 2, 2), (.step 1132063 3 [(.small 2, 1), (.small 3, 1), (.step 188677 2 [(.small 2, 2), (.small 3, 3), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 72471701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.step 5449 7 [(.small 2, 3), (.small 3, 1), (.small 227, 1)], 1)],
  .step 72491347 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 127, 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)],
  .step 72511007 5 [(.small 2, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 59729 3 [(.small 2, 4), (.step 3733 2 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 72530713 5 [(.small 2, 3), (.small 3, 2), (.small 53, 1), (.small 83, 1), (.small 229, 1)],
  .step 72550363 2 [(.small 2, 1), (.small 3, 1), (.small 239, 1), (.step 50593 5 [(.small 2, 5), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 72570011 6 [(.small 2, 1), (.small 5, 1), (.step 7257001 7 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.small 41, 1), (.small 59, 1)], 1)],
  .step 72589739 2 [(.small 2, 1), (.small 13, 1), (.step 2791913 3 [(.small 2, 3), (.step 348989 3 [(.small 2, 2), (.small 43, 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 72609379 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 390373 2 [(.small 2, 2), (.small 3, 1), (.step 32531 2 [(.small 2, 1), (.small 5, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 72629149 2 [(.small 2, 2), (.small 3, 1), (.step 6052429 2 [(.small 2, 2), (.small 3, 3), (.step 56041 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 72648733 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 97, 1), (.step 4801 7 [(.small 2, 6), (.small 3, 1), (.small 5, 2)], 1)]
]
private theorem block27_8 : Witnesses 14701 14765 := by
  exact certifyTable 14701 14765 data27_8 (by decide) (by decide) (by decide +kernel)

private def data27_9 : List PrimeTree := [
  .step 72668417 3 [(.small 2, 8), (.step 283861 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.small 83, 1)], 1)],
  .step 72688247 5 [(.small 2, 1), (.small 83, 1), (.step 437881 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 89, 1)], 1)],
  .step 72707867 2 [(.small 2, 1), (.small 7, 2), (.small 11, 1), (.step 67447 3 [(.small 2, 1), (.small 3, 3), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 72727511 37 [(.small 2, 1), (.small 5, 1), (.step 7272751 13 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 9697 10 [(.small 2, 5), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 72747223 5 [(.small 2, 1), (.small 3, 1), (.step 12124537 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 29717 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 72766927 5 [(.small 2, 1), (.small 3, 2), (.step 4042607 5 [(.small 2, 1), (.small 251, 1), (.step 8053 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 61, 1)], 1)], 1)],
  .step 72786629 2 [(.small 2, 2), (.small 23, 1), (.step 791159 13 [(.small 2, 1), (.small 107, 1), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 72806299 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 418427 2 [(.small 2, 1), (.step 209213 2 [(.small 2, 2), (.small 193, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 72826007 7 [(.small 2, 1), (.small 11, 1), (.small 31, 1), (.step 106783 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 2)], 1)],
  .step 72845719 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1103723 2 [(.small 2, 1), (.step 551861 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 72865421 3 [(.small 2, 2), (.small 5, 1), (.step 3643271 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 29, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 72885187 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 368107 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 3229 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 72904873 5 [(.small 2, 3), (.small 3, 1), (.step 3037703 5 [(.small 2, 1), (.small 23, 1), (.step 66037 2 [(.small 2, 2), (.small 3, 1), (.step 5503 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 72924629 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 23, 1), (.step 6661 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)],
  .step 72944317 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.small 37, 1), (.step 2381 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 72964013 2 [(.small 2, 2), (.small 11, 1), (.step 1658273 6 [(.small 2, 5), (.small 7, 1), (.small 11, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 72983773 2 [(.small 2, 2), (.small 3, 2), (.small 41, 1), (.small 197, 1), (.small 251, 1)],
  .step 73003531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2433451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 16223 5 [(.small 2, 1), (.step 8111 11 [(.small 2, 1), (.small 5, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 73023239 7 [(.small 2, 1), (.small 59, 1), (.step 618841 13 [(.small 2, 3), (.small 3, 4), (.small 5, 1), (.small 191, 1)], 1)],
  .step 73042943 5 [(.small 2, 1), (.small 7, 1), (.step 5217353 3 [(.small 2, 3), (.small 7, 1), (.small 151, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 73062683 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 474433 10 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 73082497 5 [(.small 2, 7), (.small 3, 1), (.small 83, 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1)],
  .step 73102163 2 [(.small 2, 1), (.small 7, 1), (.step 5221583 5 [(.small 2, 1), (.step 2610791 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 151, 1)], 1)], 1)],
  .step 73121929 37 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 276977 3 [(.small 2, 4), (.small 7, 1), (.step 2473 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 73141703 5 [(.small 2, 1), (.small 23, 1), (.step 1590037 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 73161449 3 [(.small 2, 3), (.small 61, 1), (.step 149921 6 [(.small 2, 5), (.small 5, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 73181177 5 [(.small 2, 3), (.small 79, 1), (.step 115793 3 [(.small 2, 4), (.step 7237 2 [(.small 2, 2), (.small 3, 3), (.small 67, 1)], 1)], 1)],
  .step 73200931 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.step 7649 3 [(.small 2, 5), (.small 239, 1)], 1)],
  .step 73220767 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 420809 3 [(.small 2, 3), (.small 23, 1), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1)], 1)],
  .step 73240493 2 [(.small 2, 2), (.small 13, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 73260211 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 8629 6 [(.small 2, 2), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 73279981 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 37, 1), (.step 11003 2 [(.small 2, 1), (.step 5501 2 [(.small 2, 2), (.small 5, 3), (.small 11, 1)], 1)], 1)]
]
private theorem block27_9 : Witnesses 14765 14829 := by
  exact certifyTable 14765 14829 data27_9 (by decide) (by decide) (by decide +kernel)

private def data27_10 : List PrimeTree := [
  .step 73299769 23 [(.small 2, 3), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)],
  .step 73319527 6 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 31, 1), (.step 6257 3 [(.small 2, 4), (.small 17, 1), (.small 23, 1)], 1)],
  .step 73339303 3 [(.small 2, 1), (.small 3, 1), (.small 131, 1), (.step 93307 2 [(.small 2, 1), (.small 3, 1), (.step 15551 7 [(.small 2, 1), (.small 5, 2), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 73359103 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 73378873 11 [(.small 2, 3), (.small 3, 4), (.small 7, 2), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 73398649 17 [(.small 2, 3), (.small 3, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 5591 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 73418567 5 [(.small 2, 1), (.small 13, 1), (.step 2823791 11 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.step 9109 10 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 73438289 3 [(.small 2, 4), (.small 7, 1), (.small 11, 2), (.step 5419 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 43, 1)], 1)],
  .step 73458029 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.step 138079 3 [(.small 2, 1), (.small 3, 3), (.step 2557 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 73477813 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 197521 23 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 73497649 23 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.step 31249 23 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 31, 1)], 1)],
  .step 73517419 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 17, 1), (.step 18481 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 73537237 2 [(.small 2, 2), (.small 3, 2), (.small 113, 1), (.step 18077 2 [(.small 2, 2), (.step 4519 3 [(.small 2, 1), (.small 3, 2), (.small 251, 1)], 1)], 1)],
  .step 73557041 3 [(.small 2, 4), (.small 5, 1), (.small 97, 1), (.step 9479 7 [(.small 2, 1), (.small 7, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 73576823 5 [(.small 2, 1), (.small 11, 1), (.step 3344401 26 [(.small 2, 4), (.small 3, 2), (.small 5, 2), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)],
  .step 73596631 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 6577 5 [(.small 2, 4), (.small 3, 1), (.small 137, 1)], 1)],
  .step 73616461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 72173 2 [(.small 2, 2), (.step 18043 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 97, 1)], 1)], 1)],
  .step 73636309 2 [(.small 2, 2), (.small 3, 2), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 3911 13 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)],
  .step 73656113 3 [(.small 2, 4), (.small 113, 1), (.step 40739 2 [(.small 2, 1), (.step 20369 3 [(.small 2, 4), (.small 19, 1), (.small 67, 1)], 1)], 1)],
  .step 73675999 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 233, 1), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1)],
  .step 73695781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)],
  .step 73715623 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 41, 1), (.step 10333 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)],
  .step 73735381 7 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 136547 2 [(.small 2, 1), (.small 67, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 73755257 3 [(.small 2, 3), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 25121 3 [(.small 2, 5), (.small 5, 1), (.small 157, 1)], 1)],
  .step 73775059 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1756549 2 [(.small 2, 2), (.small 3, 2), (.small 59, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 73794883 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 251003 2 [(.small 2, 1), (.small 41, 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 73814737 5 [(.small 2, 4), (.small 3, 1), (.step 1537807 3 [(.small 2, 1), (.small 3, 1), (.step 256301 2 [(.small 2, 2), (.small 5, 2), (.small 11, 1), (.small 233, 1)], 1)], 1)],
  .step 73834567 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 149, 1), (.step 6353 3 [(.small 2, 4), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 73854457 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 236713 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)],
  .step 73874291 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1055347 2 [(.small 2, 1), (.small 3, 1), (.step 175891 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 41, 1)], 1)], 1)],
  .step 73894129 19 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 19993 10 [(.small 2, 3), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1)],
  .step 73913963 2 [(.small 2, 1), (.step 36956981 11 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.small 73, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)]
]
private theorem block27_10 : Witnesses 14829 14893 := by
  exact certifyTable 14829 14893 data27_10 (by decide) (by decide) (by decide +kernel)

private def data27_11 : List PrimeTree := [
  .step 73933823 5 [(.small 2, 1), (.small 23, 1), (.small 31, 1), (.small 139, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 73953707 2 [(.small 2, 1), (.small 17, 1), (.step 2175109 26 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 73, 1), (.small 191, 1)], 1)],
  .step 73973567 5 [(.small 2, 1), (.small 23, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 73993481 6 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 211, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 74013301 7 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 82237 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 89, 1)], 1)],
  .step 74033149 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 211, 1), (.step 4177 5 [(.small 2, 4), (.small 3, 2), (.small 29, 1)], 1)],
  .step 74053033 5 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.small 251, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 74072923 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 67, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)],
  .step 74092763 2 [(.small 2, 1), (.step 37046381 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 71, 1), (.step 3727 3 [(.small 2, 1), (.small 3, 4), (.small 23, 1)], 1)], 1)],
  .step 74112659 2 [(.small 2, 1), (.step 37056329 3 [(.small 2, 3), (.small 17, 1), (.small 53, 2), (.small 97, 1)], 1)],
  .step 74132537 3 [(.small 2, 3), (.small 47, 1), (.step 197161 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 53, 1)], 1)],
  .step 74152537 5 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.step 106541 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 74172317 2 [(.small 2, 2), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 11971 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)],
  .step 74192303 5 [(.small 2, 1), (.small 19, 1), (.small 71, 1), (.small 107, 1), (.small 257, 1)],
  .step 74212139 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 74231981 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.small 67, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)],
  .step 74251951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 73, 1), (.step 6781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1)], 1)],
  .step 74271781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 37511 11 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 31, 1)], 1)],
  .step 74291687 7 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.step 171179 2 [(.small 2, 1), (.small 7, 1), (.step 12227 2 [(.small 2, 1), (.step 6113 3 [(.small 2, 5), (.small 191, 1)], 1)], 1)], 1)],
  .step 74311661 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 167, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)],
  .step 74331503 5 [(.small 2, 1), (.small 7, 1), (.small 211, 1), (.step 25163 2 [(.small 2, 1), (.small 23, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 74351507 5 [(.small 2, 1), (.small 17, 1), (.step 2186809 17 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 43, 1), (.small 163, 1)], 1)],
  .step 74371357 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.small 103, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 74391263 7 [(.small 2, 1), (.small 11, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 9419 2 [(.small 2, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 74411167 5 [(.small 2, 1), (.small 3, 1), (.step 12401861 3 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.small 83, 1), (.small 241, 1)], 1)],
  .step 74431099 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 84389 2 [(.small 2, 2), (.small 17, 2), (.small 73, 1)], 1)],
  .step 74451011 2 [(.small 2, 1), (.small 5, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 8627 2 [(.small 2, 1), (.small 19, 1), (.small 227, 1)], 1)],
  .step 74470943 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)],
  .step 74490971 6 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 140549 2 [(.small 2, 2), (.small 41, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 74510827 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 955267 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 74530751 7 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.step 42589 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 2)], 1)],
  .step 74550703 3 [(.small 2, 1), (.small 3, 1), (.step 12425117 2 [(.small 2, 2), (.small 11, 1), (.step 282389 2 [(.small 2, 2), (.small 227, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)]
]
private theorem block27_11 : Witnesses 14893 14957 := by
  exact certifyTable 14893 14957 data27_11 (by decide) (by decide) (by decide +kernel)

theorem window27part2 : Witnesses 14701 14957 := (combine (combine (combine block27_8 block27_9) block27_10) block27_11)
end Yamamura.Research.AdaptiveBandTwoCore
