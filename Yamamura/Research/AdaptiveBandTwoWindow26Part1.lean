module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data26_4 : List PrimeTree := [
  .step 35301611 2 [(.small 2, 1), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 11351 7 [(.small 2, 1), (.small 5, 2), (.small 227, 1)], 1)],
  .step 35315297 3 [(.small 2, 5), (.step 1103603 2 [(.small 2, 1), (.step 551801 3 [(.small 2, 3), (.small 5, 2), (.small 31, 1), (.small 89, 1)], 1)], 1)],
  .step 35329121 3 [(.small 2, 5), (.small 5, 1), (.step 220807 3 [(.small 2, 1), (.small 3, 4), (.small 29, 1), (.small 47, 1)], 1)],
  .step 35342767 5 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 85369 17 [(.small 2, 3), (.small 3, 1), (.step 3557 2 [(.small 2, 2), (.small 7, 1), (.small 127, 1)], 1)], 1)],
  .step 35356487 5 [(.small 2, 1), (.small 11, 1), (.step 1607113 10 [(.small 2, 3), (.small 3, 2), (.small 13, 1), (.small 17, 1), (.small 101, 1)], 1)],
  .step 35370211 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 62053 2 [(.small 2, 2), (.small 3, 1), (.step 5171 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 35383939 2 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 16069 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 103, 1)], 1)],
  .step 35397707 2 [(.small 2, 1), (.small 17, 1), (.step 1041109 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 35411419 7 [(.small 2, 1), (.small 3, 5), (.small 7, 2), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 35425171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 35439017 3 [(.small 2, 3), (.small 17, 1), (.step 260581 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 43, 1), (.small 101, 1)], 1)],
  .step 35452679 11 [(.small 2, 1), (.step 17726339 6 [(.small 2, 1), (.small 7, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 35466439 13 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 844439 7 [(.small 2, 1), (.small 7, 1), (.step 60317 2 [(.small 2, 2), (.small 17, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 35480183 5 [(.small 2, 1), (.small 19, 1), (.small 31, 1), (.step 30119 11 [(.small 2, 1), (.small 11, 1), (.small 37, 2)], 1)],
  .step 35493929 3 [(.small 2, 3), (.small 59, 1), (.small 139, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)],
  .step 35507729 3 [(.small 2, 4), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)],
  .step 35521463 5 [(.small 2, 1), (.small 29, 1), (.step 612439 3 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 35535221 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 253823 5 [(.small 2, 1), (.small 179, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 35548987 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 538621 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 191, 1)], 1)],
  .step 35562773 2 [(.small 2, 2), (.small 7, 1), (.small 37, 1), (.step 34327 5 [(.small 2, 1), (.small 3, 2), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 35576551 6 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 19, 2), (.small 73, 1)],
  .step 35590319 7 [(.small 2, 1), (.step 17795159 7 [(.small 2, 1), (.small 17, 1), (.step 523387 2 [(.small 2, 1), (.small 3, 2), (.step 29077 2 [(.small 2, 2), (.small 3, 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)], 1)], 1)],
  .step 35604169 11 [(.small 2, 3), (.small 3, 1), (.step 1483507 3 [(.small 2, 1), (.small 3, 2), (.small 73, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 35617859 2 [(.small 2, 1), (.small 29, 1), (.step 614101 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 23, 1), (.small 89, 1)], 1)],
  .step 35631653 2 [(.small 2, 2), (.small 7, 1), (.step 1272559 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 35645431 19 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 37, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)],
  .step 35659243 2 [(.small 2, 1), (.small 3, 2), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 2617 5 [(.small 2, 3), (.small 3, 1), (.small 109, 1)], 1)],
  .step 35673031 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 127, 1), (.step 3121 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1)], 1)],
  .step 35686817 3 [(.small 2, 5), (.small 11, 1), (.step 101383 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 35700607 3 [(.small 2, 1), (.small 3, 2), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 5683 2 [(.small 2, 1), (.small 3, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 35714461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 107, 1), (.step 5563 2 [(.small 2, 1), (.small 3, 3), (.small 103, 1)], 1)],
  .step 35728229 2 [(.small 2, 2), (.small 103, 1), (.step 86719 6 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.small 149, 1)], 1)]
]
private theorem block26_4 : Witnesses 10291 10355 := by
  exact certifyTable 10291 10355 data26_4 (by decide) (by decide) (by decide +kernel)

private def data26_5 : List PrimeTree := [
  .step 35742011 2 [(.small 2, 1), (.small 5, 1), (.step 3574201 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 35755877 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1), (.step 15991 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 41, 1)], 1)],
  .step 35769703 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 241, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)],
  .step 35783467 14 [(.small 2, 1), (.small 3, 1), (.step 5963911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 10463 5 [(.small 2, 1), (.step 5231 7 [(.small 2, 1), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 35797297 5 [(.small 2, 4), (.small 3, 1), (.small 67, 1), (.step 11131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 53, 1)], 1)],
  .step 35811089 3 [(.small 2, 4), (.small 43, 1), (.step 52051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 35824907 2 [(.small 2, 1), (.small 13, 1), (.step 1377881 3 [(.small 2, 3), (.small 5, 1), (.small 7, 2), (.small 19, 1), (.small 37, 1)], 1)],
  .step 35838727 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 77573 2 [(.small 2, 2), (.small 11, 1), (.small 41, 1), (.small 43, 1)], 1)],
  .step 35852569 17 [(.small 2, 3), (.small 3, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 35866393 7 [(.small 2, 3), (.small 3, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 35880263 5 [(.small 2, 1), (.small 11, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 2011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1)],
  .step 35894081 12 [(.small 2, 6), (.small 5, 1), (.small 223, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)],
  .step 35907901 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 17099 2 [(.small 2, 1), (.small 83, 1), (.small 103, 1)], 1)],
  .step 35921779 10 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 206447 5 [(.small 2, 1), (.small 109, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 35935577 3 [(.small 2, 3), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)],
  .step 35949421 2 [(.small 2, 2), (.small 3, 5), (.small 5, 1), (.small 13, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)],
  .step 35963269 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 272449 13 [(.small 2, 6), (.small 3, 2), (.small 11, 1), (.small 43, 1)], 1)],
  .step 35977157 2 [(.small 2, 2), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1), (.step 7489 7 [(.small 2, 6), (.small 3, 2), (.small 13, 1)], 1)],
  .step 35990963 5 [(.small 2, 1), (.small 7, 1), (.step 2570783 5 [(.small 2, 1), (.small 41, 1), (.small 107, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 36004831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1200161 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 36018691 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 52201 17 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.small 29, 1)], 1)],
  .step 36032603 2 [(.small 2, 1), (.small 31, 1), (.step 581171 10 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 36046403 2 [(.small 2, 1), (.small 7, 1), (.small 67, 1), (.small 83, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 36060287 5 [(.small 2, 1), (.step 18030143 10 [(.small 2, 1), (.small 13, 1), (.small 107, 1), (.step 6481 7 [(.small 2, 4), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 36074147 2 [(.small 2, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 26801 3 [(.small 2, 4), (.small 5, 2), (.small 67, 1)], 1)],
  .step 36088067 2 [(.small 2, 1), (.small 7, 1), (.small 127, 1), (.step 20297 3 [(.small 2, 3), (.small 43, 1), (.small 59, 1)], 1)],
  .step 36101911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 92569 31 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 36115763 2 [(.small 2, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 30763 2 [(.small 2, 1), (.small 3, 2), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)], 1)],
  .step 36129647 5 [(.small 2, 1), (.small 7, 1), (.step 2580689 3 [(.small 2, 4), (.small 11, 2), (.small 31, 1), (.small 43, 1)], 1)],
  .step 36143543 5 [(.small 2, 1), (.step 18071771 2 [(.small 2, 1), (.small 5, 1), (.step 1807177 23 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 36157417 10 [(.small 2, 3), (.small 3, 1), (.step 1506559 3 [(.small 2, 1), (.small 3, 1), (.small 193, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)], 1)],
  .step 36171301 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 97, 1), (.small 113, 1)]
]
private theorem block26_5 : Witnesses 10355 10419 := by
  exact certifyTable 10355 10419 data26_5 (by decide) (by decide) (by decide +kernel)

private def data26_6 : List PrimeTree := [
  .step 36185249 3 [(.small 2, 5), (.small 11, 1), (.small 17, 1), (.step 6047 5 [(.small 2, 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 36199109 2 [(.small 2, 2), (.small 11, 1), (.small 61, 1), (.step 13487 5 [(.small 2, 1), (.small 11, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 36212989 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 431107 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 5527 5 [(.small 2, 1), (.small 3, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 36226999 3 [(.small 2, 1), (.small 3, 2), (.step 2012611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 73, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 36240803 5 [(.small 2, 1), (.small 13, 1), (.small 41, 1), (.step 33997 2 [(.small 2, 2), (.small 3, 1), (.step 2833 5 [(.small 2, 4), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 36254737 5 [(.small 2, 4), (.small 3, 3), (.small 7, 1), (.small 19, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)],
  .step 36268607 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 86767 3 [(.small 2, 1), (.small 3, 1), (.step 14461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 241, 1)], 1)], 1)],
  .step 36282517 2 [(.small 2, 2), (.small 3, 1), (.step 3023543 5 [(.small 2, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 4861 11 [(.small 2, 2), (.small 3, 5), (.small 5, 1)], 1)], 1)],
  .step 36296501 2 [(.small 2, 2), (.small 5, 3), (.small 229, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)],
  .step 36310363 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 31, 1), (.step 17747 2 [(.small 2, 1), (.small 19, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 36324331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 172973 2 [(.small 2, 2), (.small 83, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 36338167 3 [(.small 2, 1), (.small 3, 3), (.small 89, 1), (.step 7561 13 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 36352231 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1211741 3 [(.small 2, 2), (.small 5, 1), (.small 43, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)],
  .step 36366037 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 23, 1), (.step 2689 19 [(.small 2, 7), (.small 3, 1), (.small 7, 1)], 1)],
  .step 36379963 2 [(.small 2, 1), (.small 3, 3), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)],
  .step 36393893 2 [(.small 2, 2), (.small 19, 1), (.small 241, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 36407807 5 [(.small 2, 1), (.small 71, 1), (.step 256393 13 [(.small 2, 3), (.small 3, 3), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 36421739 2 [(.small 2, 1), (.small 29, 1), (.step 627961 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 5233 10 [(.small 2, 4), (.small 3, 1), (.small 109, 1)], 1)], 1)],
  .step 36435697 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 151, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)],
  .step 36449627 2 [(.small 2, 1), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1), (.step 5501 2 [(.small 2, 2), (.small 5, 3), (.small 11, 1)], 1)],
  .step 36463591 13 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 36477527 5 [(.small 2, 1), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1), (.step 13037 2 [(.small 2, 2), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)], 1)],
  .step 36491461 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 608191 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 97, 1)], 1)],
  .step 36505453 5 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)],
  .step 36519437 2 [(.small 2, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 24877 5 [(.small 2, 2), (.small 3, 2), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 36533369 3 [(.small 2, 3), (.step 4566671 13 [(.small 2, 1), (.small 5, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)],
  .step 36547289 3 [(.small 2, 3), (.small 173, 1), (.step 26407 5 [(.small 2, 1), (.small 3, 4), (.small 163, 1)], 1)],
  .step 36561311 13 [(.small 2, 1), (.small 5, 1), (.small 167, 1), (.step 21893 2 [(.small 2, 2), (.small 13, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 36575243 2 [(.small 2, 1), (.small 11, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 3191 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 36589249 13 [(.small 2, 6), (.small 3, 2), (.small 139, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)],
  .step 36603199 6 [(.small 2, 1), (.small 3, 3), (.small 71, 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)],
  .step 36617149 10 [(.small 2, 2), (.small 3, 2), (.small 127, 1), (.step 8009 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)]
]
private theorem block26_6 : Witnesses 10419 10483 := by
  exact certifyTable 10419 10483 data26_6 (by decide) (by decide) (by decide +kernel)

private def data26_7 : List PrimeTree := [
  .step 36631103 5 [(.small 2, 1), (.step 18315551 11 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.step 33301 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 37, 1)], 1)], 1)],
  .step 36645137 3 [(.small 2, 4), (.small 11, 1), (.small 59, 1), (.step 3529 17 [(.small 2, 3), (.small 3, 2), (.small 7, 2)], 1)],
  .step 36659083 2 [(.small 2, 1), (.small 3, 1), (.small 37, 2), (.step 4463 5 [(.small 2, 1), (.small 23, 1), (.small 97, 1)], 1)],
  .step 36673061 7 [(.small 2, 2), (.small 5, 1), (.step 1833653 3 [(.small 2, 2), (.small 19, 1), (.small 23, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 36687067 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 470347 2 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 36701047 3 [(.small 2, 1), (.small 3, 3), (.small 19, 1), (.step 35771 6 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.small 73, 1)], 1)],
  .step 36715111 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.step 20743 5 [(.small 2, 1), (.small 3, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)],
  .step 36729013 5 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.step 82723 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 36743089 7 [(.small 2, 4), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 36757003 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 142469 2 [(.small 2, 2), (.step 35617 11 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 36771013 5 [(.small 2, 2), (.small 3, 2), (.step 1021417 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 53, 1), (.small 73, 1)], 1)],
  .step 36785017 10 [(.small 2, 3), (.small 3, 4), (.step 56767 3 [(.small 2, 1), (.small 3, 1), (.step 9461 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 36799027 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 47, 1), (.step 11863 3 [(.small 2, 1), (.small 3, 2), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 36813103 5 [(.small 2, 1), (.small 3, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 10009 11 [(.small 2, 3), (.small 3, 2), (.small 139, 1)], 1)],
  .step 36827047 5 [(.small 2, 1), (.small 3, 2), (.small 107, 1), (.step 19121 6 [(.small 2, 4), (.small 5, 1), (.small 239, 1)], 1)],
  .step 36841139 2 [(.small 2, 1), (.small 47, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 36855101 2 [(.small 2, 2), (.small 5, 2), (.step 368551 7 [(.small 2, 1), (.small 3, 4), (.small 5, 2), (.small 7, 1), (.small 13, 1)], 1)],
  .step 36869149 2 [(.small 2, 2), (.small 3, 3), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 36883243 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 31, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 36897173 2 [(.small 2, 2), (.small 13, 1), (.step 709561 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1), (.small 73, 1)], 1)],
  .step 36911201 3 [(.small 2, 5), (.small 5, 2), (.small 29, 1), (.small 37, 1), (.small 43, 1)],
  .step 36925243 3 [(.small 2, 1), (.small 3, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 8087 5 [(.small 2, 1), (.small 13, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 36939247 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 166393 5 [(.small 2, 3), (.small 3, 2), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 36953303 5 [(.small 2, 1), (.small 31, 1), (.step 596021 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 36967349 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1), (.step 36529 7 [(.small 2, 4), (.small 3, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 36981379 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 23, 1), (.step 1823 5 [(.small 2, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 36995411 2 [(.small 2, 1), (.small 5, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 37009471 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.step 30089 3 [(.small 2, 3), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 37023527 5 [(.small 2, 1), (.step 18511763 2 [(.small 2, 1), (.step 9255881 3 [(.small 2, 3), (.small 5, 1), (.small 149, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)], 1)],
  .step 37037573 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 73, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 37051649 3 [(.small 2, 8), (.small 101, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)],
  .step 37065701 10 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 52951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)]
]
private theorem block26_7 : Witnesses 10483 10547 := by
  exact certifyTable 10483 10547 data26_7 (by decide) (by decide) (by decide +kernel)

theorem window26part1 : Witnesses 10291 10547 := (combine (combine (combine block26_4 block26_5) block26_6) block26_7)
end Yamamura.Research.AdaptiveBandTwoCore
