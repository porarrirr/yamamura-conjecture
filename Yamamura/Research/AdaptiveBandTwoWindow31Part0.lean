module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_0 : List PrimeTree := [
  .step 1073785759 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 2801 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1)], 1)],
  .step 1073861377 11 [(.small 2, 8), (.small 3, 1), (.small 7, 1), (.step 199751 13 [(.small 2, 1), (.small 5, 3), (.small 17, 1), (.small 47, 1)], 1)],
  .step 1073937047 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 5900753 5 [(.small 2, 4), (.small 11, 1), (.small 13, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1074012739 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.small 167, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1)],
  .step 1074088417 5 [(.small 2, 5), (.small 3, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 20681 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 1074164213 2 [(.small 2, 2), (.small 11, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 50129 3 [(.small 2, 4), (.small 13, 1), (.small 241, 1)], 1)],
  .step 1074239791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 89, 1), (.step 30949 10 [(.small 2, 2), (.small 3, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1074315589 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)],
  .step 1074391289 3 [(.small 2, 3), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 71933 2 [(.small 2, 2), (.small 7, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1074466879 6 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 29, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)],
  .step 1074542621 2 [(.small 2, 2), (.small 5, 1), (.step 53727131 2 [(.small 2, 1), (.small 5, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1), (.step 4871 11 [(.small 2, 1), (.small 5, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1074618319 3 [(.small 2, 1), (.small 3, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 135787 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.small 61, 1)], 1)],
  .step 1074694051 7 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 31, 1), (.small 41, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1074769711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1), (.step 138323 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1), (.small 97, 1)], 1)],
  .step 1074845411 2 [(.small 2, 1), (.small 5, 1), (.step 107484541 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 167, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1074921137 3 [(.small 2, 4), (.step 67182571 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 13, 2), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1074996929 3 [(.small 2, 6), (.step 16796827 2 [(.small 2, 1), (.small 3, 2), (.step 933157 17 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.small 23, 2)], 1)], 1)],
  .step 1075072633 10 [(.small 2, 3), (.small 3, 1), (.step 44794693 2 [(.small 2, 2), (.small 3, 2), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)],
  .step 1075148297 3 [(.small 2, 3), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 160183 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 1075224047 7 [(.small 2, 1), (.small 13, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 66809 6 [(.small 2, 3), (.small 7, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)],
  .step 1075299779 2 [(.small 2, 1), (.small 7, 1), (.step 76807127 5 [(.small 2, 1), (.small 11, 1), (.step 3491233 5 [(.small 2, 5), (.small 3, 1), (.small 41, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1075375501 10 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.step 716917 7 [(.small 2, 2), (.small 3, 1), (.step 59743 3 [(.small 2, 1), (.small 3, 2), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 1075451323 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 199, 1), (.step 81883 3 [(.small 2, 1), (.small 3, 2), (.step 4549 6 [(.small 2, 2), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 1075527043 2 [(.small 2, 1), (.small 3, 1), (.step 2011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1), (.step 89137 5 [(.small 2, 4), (.small 3, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 1075602679 3 [(.small 2, 1), (.small 3, 1), (.step 179267113 5 [(.small 2, 3), (.small 3, 2), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 9467 2 [(.small 2, 1), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 1075678507 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 73, 1), (.small 83, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)],
  .step 1075754233 5 [(.small 2, 3), (.small 3, 2), (.small 7, 2), (.small 101, 1), (.step 3019 2 [(.small 2, 1), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 1075829927 5 [(.small 2, 1), (.step 537914963 2 [(.small 2, 1), (.small 13, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 67391 7 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1075905749 2 [(.small 2, 2), (.step 268976437 6 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 72073 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1075981451 2 [(.small 2, 1), (.small 5, 2), (.small 41, 1), (.step 524869 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1), (.small 229, 1)], 1)],
  .step 1076057237 2 [(.small 2, 2), (.small 37, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 16193 5 [(.small 2, 6), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1076132951 11 [(.small 2, 1), (.small 5, 2), (.small 157, 1), (.step 137087 5 [(.small 2, 1), (.step 68543 5 [(.small 2, 1), (.small 43, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)], 1)]
]
private theorem block31_0 : Witnesses 56757 56821 := by
  exact certifyTable 56757 56821 data31_0 (by decide) (by decide) (by decide +kernel)

private def data31_1 : List PrimeTree := [
  .step 1076208691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 35873623 5 [(.small 2, 1), (.small 3, 2), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 6287 7 [(.small 2, 1), (.small 7, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)],
  .step 1076284499 2 [(.small 2, 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1), (.step 146513 3 [(.small 2, 4), (.step 9157 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 109, 1)], 1)], 1)],
  .step 1076360267 2 [(.small 2, 1), (.small 37, 1), (.step 14545409 3 [(.small 2, 9), (.step 28409 3 [(.small 2, 3), (.small 53, 1), (.small 67, 1)], 1)], 1)],
  .step 1076436037 5 [(.small 2, 2), (.small 3, 2), (.small 13, 2), (.small 29, 1), (.step 6101 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1)], 1)],
  .step 1076511841 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.step 2242733 2 [(.small 2, 2), (.step 560683 2 [(.small 2, 1), (.small 3, 4), (.step 3461 2 [(.small 2, 2), (.small 5, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 1076587537 5 [(.small 2, 4), (.small 3, 1), (.small 61, 1), (.step 367687 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 1076663299 2 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 2941703 5 [(.small 2, 1), (.small 29, 1), (.small 67, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1076739107 2 [(.small 2, 1), (.step 538369553 3 [(.small 2, 4), (.small 7, 1), (.step 4806871 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 163, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 1076814877 2 [(.small 2, 2), (.small 3, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 144967 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1076890691 2 [(.small 2, 1), (.small 5, 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1), (.step 39461 2 [(.small 2, 2), (.small 5, 1), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)], 1)],
  .step 1076966491 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.step 91813 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1077042221 2 [(.small 2, 2), (.small 5, 1), (.step 5743 10 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 9377 3 [(.small 2, 5), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1077118123 2 [(.small 2, 1), (.small 3, 1), (.step 179519687 5 [(.small 2, 1), (.small 29, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 2837 2 [(.small 2, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1077193829 3 [(.small 2, 2), (.small 19, 1), (.small 31, 1), (.step 457213 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 5443 2 [(.small 2, 1), (.small 3, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 1077269773 2 [(.small 2, 2), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 137477 2 [(.small 2, 2), (.step 34369 7 [(.small 2, 6), (.small 3, 1), (.small 179, 1)], 1)], 1)],
  .step 1077345569 3 [(.small 2, 5), (.small 13, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 5981 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 23, 1)], 1)],
  .step 1077421207 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 41, 1), (.small 53, 1), (.step 4861 11 [(.small 2, 2), (.small 3, 5), (.small 5, 1)], 1)],
  .step 1077497021 7 [(.small 2, 2), (.small 5, 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 33113 3 [(.small 2, 3), (.step 4139 2 [(.small 2, 1), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1077572833 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.step 1603531 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 5939 2 [(.small 2, 1), (.step 2969 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 1077648709 10 [(.small 2, 2), (.small 3, 1), (.step 89804059 2 [(.small 2, 1), (.small 3, 1), (.small 193, 1), (.step 77551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 1077724553 3 [(.small 2, 3), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 138739 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 1077800267 2 [(.small 2, 1), (.step 538900133 2 [(.small 2, 2), (.step 8741 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 23, 1)], 1), (.step 15413 2 [(.small 2, 2), (.step 3853 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1)], 1)], 1)], 1)],
  .step 1077876083 2 [(.small 2, 1), (.small 37, 1), (.step 14565893 2 [(.small 2, 2), (.small 11, 1), (.step 331043 2 [(.small 2, 1), (.small 103, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1077951937 5 [(.small 2, 6), (.small 3, 1), (.step 5614333 2 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.step 6983 5 [(.small 2, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1078027747 5 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 4967 5 [(.small 2, 1), (.small 13, 1), (.small 191, 1)], 1)],
  .step 1078103641 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 8984197 2 [(.small 2, 2), (.small 3, 7), (.small 13, 1), (.small 79, 1)], 1)],
  .step 1078179469 2 [(.small 2, 2), (.small 3, 1), (.step 89848289 3 [(.small 2, 5), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1)], 1)],
  .step 1078255219 2 [(.small 2, 1), (.small 3, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1), (.step 111829 2 [(.small 2, 2), (.small 3, 1), (.step 9319 3 [(.small 2, 1), (.small 3, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)], 1)],
  .step 1078331077 5 [(.small 2, 2), (.small 3, 3), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 23059 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 61, 1)], 1)],
  .step 1078406941 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.step 72767 5 [(.small 2, 1), (.step 36383 5 [(.small 2, 1), (.step 18191 29 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 1078482739 2 [(.small 2, 1), (.small 3, 1), (.step 179747123 2 [(.small 2, 1), (.step 89873561 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 79, 1), (.small 239, 1)], 1)], 1)],
  .step 1078558567 5 [(.small 2, 1), (.small 3, 1), (.step 179759761 28 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 79, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)]
]
private theorem block31_1 : Witnesses 56821 56885 := by
  exact certifyTable 56821 56885 data31_1 (by decide) (by decide) (by decide +kernel)

private def data31_2 : List PrimeTree := [
  .step 1078634539 2 [(.small 2, 1), (.small 3, 2), (.small 227, 1), (.step 263983 3 [(.small 2, 1), (.small 3, 1), (.step 43997 2 [(.small 2, 2), (.small 17, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1078710263 5 [(.small 2, 1), (.small 7, 1), (.small 157, 1), (.step 490769 3 [(.small 2, 4), (.small 37, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 1078786117 2 [(.small 2, 2), (.small 3, 2), (.small 73, 1), (.step 410497 5 [(.small 2, 7), (.small 3, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)],
  .step 1078861967 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.step 257731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 71, 1)], 1)],
  .step 1078937863 3 [(.small 2, 1), (.small 3, 1), (.step 179822977 5 [(.small 2, 7), (.small 3, 1), (.step 468289 11 [(.small 2, 6), (.small 3, 3), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1079013707 2 [(.small 2, 1), (.small 43, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1), (.step 6793 10 [(.small 2, 3), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1079089559 7 [(.small 2, 1), (.small 43, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 33107 2 [(.small 2, 1), (.step 16553 3 [(.small 2, 3), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1079165407 6 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.small 89, 1), (.small 101, 1), (.small 107, 1)],
  .step 1079241337 5 [(.small 2, 3), (.small 3, 2), (.step 14989463 10 [(.small 2, 1), (.small 29, 1), (.small 109, 1), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1)], 1)],
  .step 1079317153 5 [(.small 2, 5), (.small 3, 2), (.step 3747629 2 [(.small 2, 2), (.step 936907 2 [(.small 2, 1), (.small 3, 1), (.step 156151 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)], 1)],
  .step 1079393099 2 [(.small 2, 1), (.small 7, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 58453 2 [(.small 2, 2), (.small 3, 1), (.step 4871 11 [(.small 2, 1), (.small 5, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1079468899 3 [(.small 2, 1), (.small 3, 1), (.step 179911483 14 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 447541 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 7459 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1079544773 2 [(.small 2, 2), (.step 269886193 5 [(.small 2, 4), (.small 3, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 17737 7 [(.small 2, 3), (.small 3, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 1079620643 2 [(.small 2, 1), (.small 29, 1), (.step 18614149 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 107, 1), (.small 109, 1)], 1)],
  .step 1079696587 2 [(.small 2, 1), (.small 3, 1), (.step 179949431 7 [(.small 2, 1), (.small 5, 1), (.small 251, 1), (.step 71693 2 [(.small 2, 2), (.step 17923 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1079772427 2 [(.small 2, 1), (.small 3, 2), (.step 3853 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1)], 1), (.step 15569 3 [(.small 2, 4), (.small 7, 1), (.small 139, 1)], 1)],
  .step 1079848309 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)],
  .step 1079924191 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 35997473 3 [(.small 2, 5), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 1080000151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 83, 1), (.small 223, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)],
  .step 1080076003 2 [(.small 2, 1), (.small 3, 1), (.step 180012667 2 [(.small 2, 1), (.small 3, 1), (.step 30002111 31 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 31, 1), (.step 5693 2 [(.small 2, 2), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 1080151913 3 [(.small 2, 3), (.small 7, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 13967 5 [(.small 2, 1), (.step 6983 5 [(.small 2, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1080227803 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 4865891 2 [(.small 2, 1), (.small 5, 1), (.step 486589 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 41, 1), (.small 43, 1)], 1)], 1)],
  .step 1080303803 2 [(.small 2, 1), (.step 540151901 2 [(.small 2, 2), (.small 5, 2), (.small 37, 1), (.step 145987 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1080379609 17 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 584621 13 [(.small 2, 2), (.small 5, 1), (.step 29231 13 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.small 79, 1)], 1)], 1)],
  .step 1080455503 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)],
  .step 1080531437 2 [(.small 2, 2), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1), (.step 93053 2 [(.small 2, 2), (.small 43, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1080607343 5 [(.small 2, 1), (.step 20287 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 23, 1)], 1), (.step 26633 3 [(.small 2, 3), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1)],
  .step 1080683249 6 [(.small 2, 4), (.small 41, 1), (.step 1647383 5 [(.small 2, 1), (.small 11, 1), (.small 103, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1080759181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1080835127 7 [(.small 2, 1), (.small 7, 1), (.small 193, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1080911021 10 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 191, 1), (.step 40423 3 [(.small 2, 1), (.small 3, 1), (.step 6737 3 [(.small 2, 4), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1080986953 5 [(.small 2, 3), (.small 3, 1), (.step 45041123 2 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.small 113, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)]
]
private theorem block31_2 : Witnesses 56885 56949 := by
  exact certifyTable 56885 56949 data31_2 (by decide) (by decide) (by decide +kernel)

private def data31_3 : List PrimeTree := [
  .step 1081062877 6 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 2797 2 [(.small 2, 2), (.small 3, 1), (.small 233, 1)], 1)],
  .step 1081138829 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 23, 1), (.step 152617 7 [(.small 2, 3), (.small 3, 1), (.step 6359 13 [(.small 2, 1), (.small 11, 1), (.small 17, 2)], 1)], 1)],
  .step 1081214791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 43, 1), (.small 47, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)],
  .step 1081290733 2 [(.small 2, 2), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 161773 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 61, 1)], 1)],
  .step 1081366633 5 [(.small 2, 3), (.small 3, 3), (.small 53, 1), (.small 59, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)],
  .step 1081442591 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 6361427 2 [(.small 2, 1), (.small 181, 1), (.step 17573 2 [(.small 2, 2), (.small 23, 1), (.small 191, 1)], 1)], 1)],
  .step 1081518511 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1)],
  .step 1081594531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 79, 1), (.step 152123 5 [(.small 2, 1), (.small 23, 1), (.step 3307 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1)], 1)], 1)],
  .step 1081670411 2 [(.small 2, 1), (.small 5, 1), (.step 108167041 14 [(.small 2, 7), (.small 3, 2), (.small 5, 1), (.small 89, 1), (.small 211, 1)], 1)],
  .step 1081746389 2 [(.small 2, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 441169 38 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 101, 1)], 1)],
  .step 1081822331 2 [(.small 2, 1), (.small 5, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1), (.step 110729 3 [(.small 2, 3), (.step 13841 6 [(.small 2, 4), (.small 5, 1), (.small 173, 1)], 1)], 1)],
  .step 1081898291 10 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 35507 2 [(.small 2, 1), (.small 41, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1081974259 2 [(.small 2, 1), (.small 3, 2), (.step 60109681 29 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 211, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 1082050213 2 [(.small 2, 2), (.small 3, 1), (.step 2381 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1), (.step 37871 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1082126189 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.step 1891829 2 [(.small 2, 2), (.small 17, 1), (.small 43, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 1082202181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 191, 1), (.step 94433 5 [(.small 2, 5), (.small 13, 1), (.small 227, 1)], 1)],
  .step 1082278147 3 [(.small 2, 1), (.small 3, 1), (.step 180379691 6 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 1061057 5 [(.small 2, 6), (.small 59, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1082354099 6 [(.small 2, 1), (.small 7, 1), (.small 89, 1), (.step 868663 6 [(.small 2, 1), (.small 3, 2), (.step 48259 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1082430119 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 7028767 3 [(.small 2, 1), (.small 3, 2), (.step 390487 5 [(.small 2, 1), (.small 3, 1), (.small 151, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1082506121 6 [(.small 2, 3), (.small 5, 1), (.small 193, 1), (.step 140221 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 1082582063 5 [(.small 2, 1), (.small 31, 1), (.step 17461001 3 [(.small 2, 3), (.small 5, 3), (.small 19, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 1082658127 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 71, 1), (.step 231041 3 [(.small 2, 7), (.small 5, 1), (.small 19, 2)], 1)],
  .step 1082734031 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 15467629 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 37, 1), (.step 3167 5 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1082810023 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1), (.small 179, 1), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)],
  .step 1082886031 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 37, 1), (.small 61, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)],
  .step 1082962003 2 [(.small 2, 1), (.small 3, 1), (.step 3881 13 [(.small 2, 3), (.small 5, 1), (.small 97, 1)], 1), (.step 46507 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1083038051 2 [(.small 2, 1), (.small 5, 2), (.step 21660761 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.step 2591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1)], 1)], 1)],
  .step 1083114073 7 [(.small 2, 3), (.small 3, 3), (.step 5014417 10 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 9497 3 [(.small 2, 3), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 1083190067 2 [(.small 2, 1), (.small 7, 1), (.step 77370719 31 [(.small 2, 1), (.step 38685359 11 [(.small 2, 1), (.small 103, 1), (.step 187793 3 [(.small 2, 4), (.small 11, 2), (.small 97, 1)], 1)], 1)], 1)],
  .step 1083266039 7 [(.small 2, 1), (.small 19, 1), (.small 103, 1), (.step 276767 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1083342077 2 [(.small 2, 2), (.small 19, 1), (.small 157, 1), (.step 90793 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1), (.small 97, 1)], 1)],
  .step 1083418159 6 [(.small 2, 1), (.small 3, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 138793 5 [(.small 2, 3), (.small 3, 1), (.step 5783 7 [(.small 2, 1), (.small 7, 2), (.small 59, 1)], 1)], 1)]
]
private theorem block31_3 : Witnesses 56949 57013 := by
  exact certifyTable 56949 57013 data31_3 (by decide) (by decide) (by decide +kernel)

theorem window31part0 : Witnesses 56757 57013 := (combine (combine (combine block31_0 block31_1) block31_2) block31_3)
end Yamamura.Research.AdaptiveBandTwoCore
