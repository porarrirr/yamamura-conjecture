module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_0 : List PrimeTree := [
  .step 536885929 7 [(.small 2, 3), (.small 3, 3), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)],
  .step 536939503 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1), (.step 153499 3 [(.small 2, 1), (.small 3, 1), (.step 25583 5 [(.small 2, 1), (.step 12791 7 [(.small 2, 1), (.small 5, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 536992997 2 [(.small 2, 2), (.step 134248249 13 [(.small 2, 3), (.small 3, 2), (.step 1864559 7 [(.small 2, 1), (.small 79, 1), (.step 11801 3 [(.small 2, 3), (.small 5, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 537046493 2 [(.small 2, 2), (.small 101, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 4799 7 [(.small 2, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)],
  .step 537100033 5 [(.small 2, 8), (.small 3, 1), (.small 7, 1), (.step 99907 2 [(.small 2, 1), (.small 3, 1), (.step 16651 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 37, 1)], 1)], 1)],
  .step 537153557 3 [(.small 2, 2), (.small 17, 1), (.small 61, 1), (.step 129497 3 [(.small 2, 3), (.step 16187 2 [(.small 2, 1), (.step 8093 2 [(.small 2, 2), (.small 7, 1), (.small 17, 2)], 1)], 1)], 1)],
  .step 537207101 2 [(.small 2, 2), (.small 5, 2), (.small 257, 1), (.step 20903 5 [(.small 2, 1), (.small 7, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 537260539 2 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 1336469 2 [(.small 2, 2), (.small 7, 1), (.small 59, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 537314081 3 [(.small 2, 5), (.small 5, 1), (.step 3358213 6 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.small 103, 1)], 1)],
  .step 537367751 7 [(.small 2, 1), (.small 5, 3), (.step 2149471 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 19, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 537421139 2 [(.small 2, 1), (.small 43, 1), (.small 227, 1), (.step 27529 7 [(.small 2, 3), (.small 3, 1), (.small 31, 1), (.small 37, 1)], 1)],
  .step 537474739 2 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 1006507 3 [(.small 2, 1), (.small 3, 5), (.small 19, 1), (.small 109, 1)], 1)],
  .step 537528223 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 2), (.step 35257 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 113, 1)], 1)],
  .step 537581767 3 [(.small 2, 1), (.small 3, 1), (.step 89596961 7 [(.small 2, 5), (.small 5, 1), (.small 23, 1), (.small 97, 1), (.small 251, 1)], 1)],
  .step 537635363 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 1286209 13 [(.small 2, 6), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 537688861 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 22573 6 [(.small 2, 2), (.small 3, 3), (.small 11, 1), (.small 19, 1)], 1)],
  .step 537742411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 107, 1), (.step 167521 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 537795971 6 [(.small 2, 1), (.small 5, 1), (.step 53779597 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 103, 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)],
  .step 537849541 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 2988053 2 [(.small 2, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 2777 3 [(.small 2, 3), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 537903089 3 [(.small 2, 4), (.step 33618943 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.small 151, 1)], 1)],
  .step 537956701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 199, 1), (.step 9011 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 53, 1)], 1)],
  .step 538010299 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 609989 2 [(.small 2, 2), (.small 73, 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 538063837 2 [(.small 2, 2), (.small 3, 1), (.step 44838653 2 [(.small 2, 2), (.step 11209663 3 [(.small 2, 1), (.small 3, 2), (.small 31, 1), (.step 20089 7 [(.small 2, 3), (.small 3, 4), (.small 31, 1)], 1)], 1)], 1)],
  .step 538117397 2 [(.small 2, 2), (.step 134529349 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 590041 23 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 149, 1)], 1)], 1)],
  .step 538170967 3 [(.small 2, 1), (.small 3, 4), (.step 3322043 2 [(.small 2, 1), (.step 1661021 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)], 1)],
  .step 538224509 2 [(.small 2, 2), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 32353 15 [(.small 2, 5), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 538278163 2 [(.small 2, 1), (.small 3, 1), (.step 89713027 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 151, 1), (.step 2539 2 [(.small 2, 1), (.small 3, 3), (.small 47, 1)], 1)], 1)],
  .step 538331701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 1794439 6 [(.small 2, 1), (.small 3, 2), (.small 131, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 538385581 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 29, 1), (.step 6067 2 [(.small 2, 1), (.small 3, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 538438847 5 [(.small 2, 1), (.small 11, 1), (.step 24474493 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.small 29, 1), (.small 197, 1)], 1)],
  .step 538492421 2 [(.small 2, 2), (.small 5, 1), (.step 26924621 2 [(.small 2, 2), (.small 5, 1), (.small 67, 1), (.small 71, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 538546093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 6411263 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 29, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)]
]
private theorem block30_0 : Witnesses 40133 40197 := by
  exact certifyTable 40133 40197 data30_0 (by decide) (by decide) (by decide +kernel)

private def data30_1 : List PrimeTree := [
  .step 538599641 6 [(.small 2, 3), (.small 5, 1), (.step 13464991 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.small 67, 1)], 1)],
  .step 538653209 3 [(.small 2, 3), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 43189 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1), (.small 61, 1)], 1)],
  .step 538706837 2 [(.small 2, 2), (.step 134676709 6 [(.small 2, 2), (.small 3, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 12739 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 193, 1)], 1)], 1)],
  .step 538760429 2 [(.small 2, 2), (.small 19, 1), (.step 7088953 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 22721 3 [(.small 2, 6), (.small 5, 1), (.small 71, 1)], 1)], 1)],
  .step 538814011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 89, 1), (.small 127, 1), (.small 227, 1)],
  .step 538867627 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 429719 11 [(.small 2, 1), (.small 37, 1), (.step 5807 5 [(.small 2, 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 538921247 5 [(.small 2, 1), (.step 269460623 5 [(.small 2, 1), (.small 19, 1), (.step 7091069 2 [(.small 2, 2), (.step 1772767 3 [(.small 2, 1), (.small 3, 4), (.small 31, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 538974899 6 [(.small 2, 1), (.small 7, 1), (.small 11, 2), (.small 103, 1), (.step 3089 3 [(.small 2, 4), (.small 193, 1)], 1)],
  .step 539028473 3 [(.small 2, 3), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1), (.step 64109 2 [(.small 2, 2), (.small 11, 1), (.small 31, 1), (.small 47, 1)], 1)],
  .step 539082101 2 [(.small 2, 2), (.small 5, 2), (.step 5390821 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 67, 1), (.small 149, 1)], 1)],
  .step 539135711 7 [(.small 2, 1), (.small 5, 1), (.step 53913571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 97, 2), (.small 191, 1)], 1)],
  .step 539189347 2 [(.small 2, 1), (.small 3, 1), (.step 3391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 113, 1)], 1), (.step 26501 2 [(.small 2, 2), (.small 5, 3), (.small 53, 1)], 1)],
  .step 539242967 5 [(.small 2, 1), (.step 269621483 2 [(.small 2, 1), (.small 13, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1), (.step 8521 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)], 1)],
  .step 539296691 6 [(.small 2, 1), (.small 5, 1), (.step 53929669 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 539350327 6 [(.small 2, 1), (.small 3, 4), (.small 41, 1), (.step 81203 2 [(.small 2, 1), (.small 11, 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 539403859 2 [(.small 2, 1), (.small 3, 2), (.small 7, 5), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)],
  .step 539457509 2 [(.small 2, 2), (.step 134864377 15 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.small 83, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 539511139 2 [(.small 2, 1), (.small 3, 3), (.small 23, 1), (.step 434389 6 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 539564777 3 [(.small 2, 3), (.step 67445597 2 [(.small 2, 2), (.small 17, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 539618461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1), (.small 197, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)],
  .step 539672141 10 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 226753 5 [(.small 2, 6), (.small 3, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 539725733 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 1482763 2 [(.small 2, 1), (.small 3, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 539779367 5 [(.small 2, 1), (.small 7, 1), (.step 4973 2 [(.small 2, 2), (.small 11, 1), (.small 113, 1)], 1), (.step 7753 10 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 539833097 3 [(.small 2, 3), (.small 11, 1), (.small 17, 1), (.step 360851 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 539886679 3 [(.small 2, 1), (.small 3, 1), (.small 29, 2), (.step 106993 5 [(.small 2, 4), (.small 3, 2), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 539940403 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 539994073 5 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.step 284807 5 [(.small 2, 1), (.step 142403 2 [(.small 2, 1), (.small 13, 1), (.step 5477 2 [(.small 2, 2), (.small 37, 2)], 1)], 1)], 1)],
  .step 540047689 7 [(.small 2, 3), (.small 3, 1), (.small 127, 1), (.small 163, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 540101357 2 [(.small 2, 2), (.small 17, 1), (.step 7942667 2 [(.small 2, 1), (.step 3971333 2 [(.small 2, 2), (.small 163, 1), (.step 6091 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 540155017 5 [(.small 2, 3), (.small 3, 2), (.step 7502153 3 [(.small 2, 3), (.small 7, 1), (.step 133967 5 [(.small 2, 1), (.small 7, 2), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 540208727 5 [(.small 2, 1), (.small 251, 1), (.step 1076113 7 [(.small 2, 4), (.small 3, 3), (.small 47, 1), (.small 53, 1)], 1)],
  .step 540262381 18 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 2), (.step 4451 2 [(.small 2, 1), (.small 5, 2), (.small 89, 1)], 1)]
]
private theorem block30_1 : Witnesses 40197 40261 := by
  exact certifyTable 40197 40261 data30_1 (by decide) (by decide) (by decide +kernel)

private def data30_2 : List PrimeTree := [
  .step 540316057 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 83, 1), (.step 38749 2 [(.small 2, 2), (.small 3, 1), (.step 3229 6 [(.small 2, 2), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 540369743 7 [(.small 2, 1), (.small 11, 1), (.small 31, 1), (.small 257, 1), (.step 3083 2 [(.small 2, 1), (.small 23, 1), (.small 67, 1)], 1)],
  .step 540423449 3 [(.small 2, 3), (.step 67552931 6 [(.small 2, 1), (.small 5, 1), (.small 227, 1), (.step 29759 7 [(.small 2, 1), (.step 14879 7 [(.small 2, 1), (.small 43, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 540477109 2 [(.small 2, 2), (.small 3, 2), (.small 73, 1), (.step 205661 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 113, 1)], 1)],
  .step 540530833 5 [(.small 2, 4), (.small 3, 1), (.small 47, 1), (.step 239597 3 [(.small 2, 2), (.small 7, 1), (.small 43, 1), (.small 199, 1)], 1)],
  .step 540584489 3 [(.small 2, 3), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 111323 2 [(.small 2, 1), (.step 55661 2 [(.small 2, 2), (.small 5, 1), (.small 11, 2), (.small 23, 1)], 1)], 1)],
  .step 540638249 3 [(.small 2, 3), (.step 67579781 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 57271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 83, 1)], 1)], 1)],
  .step 540691897 10 [(.small 2, 3), (.small 3, 1), (.step 22528829 2 [(.small 2, 2), (.small 7, 2), (.small 137, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 540745631 19 [(.small 2, 1), (.small 5, 1), (.step 54074563 5 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 152753 3 [(.small 2, 4), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 540799387 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 1700627 2 [(.small 2, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 540853123 13 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)],
  .step 540906719 13 [(.small 2, 1), (.small 11, 1), (.small 43, 1), (.step 571783 3 [(.small 2, 1), (.small 3, 1), (.small 233, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 540960473 3 [(.small 2, 3), (.small 13, 1), (.small 193, 1), (.step 26951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 2), (.small 11, 1)], 1)],
  .step 541014161 3 [(.small 2, 4), (.small 5, 1), (.step 6762677 2 [(.small 2, 2), (.step 1690669 10 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 6709 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 541067861 2 [(.small 2, 2), (.small 5, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1), (.step 15139 2 [(.small 2, 1), (.small 3, 2), (.small 29, 2)], 1)],
  .step 541121593 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 2049703 3 [(.small 2, 1), (.small 3, 1), (.step 341617 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 541175311 42 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.step 154181 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 541229033 3 [(.small 2, 3), (.step 67653629 2 [(.small 2, 2), (.small 7, 1), (.small 71, 1), (.step 34031 7 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.small 83, 1)], 1)], 1)],
  .step 541282741 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 9021379 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 139, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 541336501 2 [(.small 2, 2), (.small 3, 3), (.small 5, 3), (.step 40099 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 163, 1)], 1)],
  .step 541390243 2 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 1087129 11 [(.small 2, 3), (.small 3, 3), (.small 7, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 541443971 6 [(.small 2, 1), (.small 5, 1), (.step 54144397 6 [(.small 2, 2), (.small 3, 3), (.small 43, 1), (.small 89, 1), (.small 131, 1)], 1)],
  .step 541497689 3 [(.small 2, 3), (.small 71, 1), (.step 953341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 15889 21 [(.small 2, 4), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 541551523 2 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.step 1236419 2 [(.small 2, 1), (.small 67, 1), (.step 9227 2 [(.small 2, 1), (.small 7, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 541605187 2 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 813221 2 [(.small 2, 2), (.small 5, 1), (.small 73, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 541658921 3 [(.small 2, 3), (.small 5, 1), (.small 11, 2), (.step 111913 10 [(.small 2, 3), (.small 3, 1), (.step 4663 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 37, 1)], 1)], 1)],
  .step 541712683 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 53, 1), (.step 81119 11 [(.small 2, 1), (.step 40559 7 [(.small 2, 1), (.small 7, 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)], 1)], 1)],
  .step 541766419 3 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.step 250123 2 [(.small 2, 1), (.small 3, 1), (.step 41687 5 [(.small 2, 1), (.small 19, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)], 1)],
  .step 541820233 5 [(.small 2, 3), (.small 3, 3), (.small 31, 1), (.step 80917 6 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 541873979 2 [(.small 2, 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1), (.step 155087 5 [(.small 2, 1), (.step 77543 5 [(.small 2, 1), (.small 137, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 541927693 5 [(.small 2, 2), (.small 3, 3), (.small 167, 1), (.step 30047 5 [(.small 2, 1), (.small 83, 1), (.small 181, 1)], 1)],
  .step 541981483 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 71, 1), (.step 181751 13 [(.small 2, 1), (.small 5, 3), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)]
]
private theorem block30_2 : Witnesses 40261 40325 := by
  exact certifyTable 40261 40325 data30_2 (by decide) (by decide) (by decide +kernel)

private def data30_3 : List PrimeTree := [
  .step 542035223 5 [(.small 2, 1), (.step 2333 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1)], 1), (.step 116167 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 542089063 3 [(.small 2, 1), (.small 3, 2), (.step 30116059 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 17489 3 [(.small 2, 4), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 542142781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1), (.step 6581 14 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 542196533 2 [(.small 2, 2), (.small 103, 1), (.small 173, 1), (.step 7607 5 [(.small 2, 1), (.step 3803 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)], 1)],
  .step 542250311 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 407707 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 5227 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 67, 1)], 1)], 1)],
  .step 542304101 2 [(.small 2, 2), (.small 5, 2), (.small 13, 2), (.step 32089 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 191, 1)], 1)],
  .step 542357861 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 2465263 3 [(.small 2, 1), (.small 3, 3), (.small 71, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 542411759 7 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 2279041 19 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 542465449 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 3228961 23 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 31, 2)], 1)],
  .step 542519221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 291677 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 542573023 5 [(.small 2, 1), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 179779 2 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.small 83, 1)], 1)],
  .step 542626817 3 [(.small 2, 10), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)],
  .step 542680639 3 [(.small 2, 1), (.small 3, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1), (.step 49943 5 [(.small 2, 1), (.step 24971 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 227, 1)], 1)], 1)],
  .step 542734429 6 [(.small 2, 2), (.small 3, 1), (.step 45227869 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.step 10159 3 [(.small 2, 1), (.small 3, 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)], 1)],
  .step 542788249 7 [(.small 2, 3), (.small 3, 1), (.small 61, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)],
  .step 542842037 2 [(.small 2, 2), (.small 11, 1), (.step 12337319 7 [(.small 2, 1), (.small 7, 2), (.small 31, 2), (.small 131, 1)], 1)],
  .step 542895823 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 4308697 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 83, 1), (.small 103, 1)], 1)],
  .step 542949637 2 [(.small 2, 2), (.small 3, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1), (.step 51241 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)],
  .step 543003449 3 [(.small 2, 3), (.small 13, 1), (.step 5221187 2 [(.small 2, 1), (.small 41, 2), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)],
  .step 543057283 2 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 1774697 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 43, 1), (.small 67, 1)], 1)],
  .step 543111083 2 [(.small 2, 1), (.step 271555541 2 [(.small 2, 2), (.small 5, 1), (.step 13577777 3 [(.small 2, 4), (.step 848611 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 543164899 7 [(.small 2, 1), (.small 3, 1), (.small 149, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 543218729 6 [(.small 2, 3), (.small 13, 2), (.small 71, 1), (.step 5659 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 41, 1)], 1)],
  .step 543272593 5 [(.small 2, 4), (.small 3, 1), (.small 173, 1), (.step 65423 5 [(.small 2, 1), (.small 7, 1), (.step 4673 3 [(.small 2, 6), (.small 73, 1)], 1)], 1)],
  .step 543326393 6 [(.small 2, 3), (.small 7, 1), (.small 17, 1), (.small 47, 1), (.step 12143 10 [(.small 2, 1), (.small 13, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 543380351 13 [(.small 2, 1), (.small 5, 2), (.small 17, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 543434081 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.step 485209 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 543487963 2 [(.small 2, 1), (.small 3, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 102121 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 543541723 5 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 3123803 2 [(.small 2, 1), (.small 11, 1), (.step 141991 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 543595609 17 [(.small 2, 3), (.small 3, 2), (.small 47, 1), (.step 160637 2 [(.small 2, 2), (.small 7, 1), (.step 5737 5 [(.small 2, 3), (.small 3, 1), (.small 239, 1)], 1)], 1)],
  .step 543649453 2 [(.small 2, 2), (.small 3, 1), (.small 107, 1), (.step 423403 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 543703267 5 [(.small 2, 1), (.small 3, 5), (.small 43, 1), (.step 26017 5 [(.small 2, 5), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)]
]
private theorem block30_3 : Witnesses 40325 40389 := by
  exact certifyTable 40325 40389 data30_3 (by decide) (by decide) (by decide +kernel)

theorem window30part0 : Witnesses 40133 40389 := (combine (combine (combine block30_0 block30_1) block30_2) block30_3)
end Yamamura.Research.AdaptiveBandTwoCore
