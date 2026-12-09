module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data27_16 : List PrimeTree := [
  .step 77145127 3 [(.small 2, 1), (.small 3, 1), (.step 12857521 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 2), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 77165423 5 [(.small 2, 1), (.small 19, 1), (.step 2030669 2 [(.small 2, 2), (.step 507667 2 [(.small 2, 1), (.small 3, 1), (.small 211, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 77185781 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 17, 1), (.small 41, 1), (.small 113, 1)],
  .step 77205991 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2573533 2 [(.small 2, 2), (.small 3, 4), (.small 13, 2), (.small 47, 1)], 1)],
  .step 77226283 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 109, 1), (.step 5623 5 [(.small 2, 1), (.small 3, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 77246597 3 [(.small 2, 2), (.small 7, 1), (.step 2758807 3 [(.small 2, 1), (.small 3, 3), (.small 47, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 77266883 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1), (.step 26407 5 [(.small 2, 1), (.small 3, 4), (.small 163, 1)], 1)],
  .step 77287187 2 [(.small 2, 1), (.step 38643593 3 [(.small 2, 3), (.small 13, 1), (.step 371573 2 [(.small 2, 2), (.step 92893 5 [(.small 2, 2), (.small 3, 1), (.step 7741 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 77307493 5 [(.small 2, 2), (.small 3, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1)],
  .step 77327797 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.step 3727 3 [(.small 2, 1), (.small 3, 4), (.small 23, 1)], 1)],
  .step 77348171 2 [(.small 2, 1), (.small 5, 1), (.step 7734817 5 [(.small 2, 5), (.small 3, 2), (.small 107, 1), (.small 251, 1)], 1)],
  .step 77368427 2 [(.small 2, 1), (.step 38684213 2 [(.small 2, 2), (.small 7, 1), (.small 101, 1), (.step 13679 7 [(.small 2, 1), (.small 7, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)], 1)],
  .step 77388749 2 [(.small 2, 2), (.small 19, 1), (.small 61, 1), (.step 16693 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 107, 1)], 1)],
  .step 77409089 3 [(.small 2, 6), (.step 1209517 5 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 11, 2), (.small 17, 1)], 1)],
  .step 77429393 3 [(.small 2, 4), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 10103 5 [(.small 2, 1), (.step 5051 2 [(.small 2, 1), (.small 5, 2), (.small 101, 1)], 1)], 1)],
  .step 77449733 2 [(.small 2, 2), (.small 37, 1), (.small 109, 1), (.step 4801 7 [(.small 2, 6), (.small 3, 1), (.small 5, 2)], 1)],
  .step 77470051 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 89, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)],
  .step 77490461 2 [(.small 2, 2), (.small 5, 1), (.small 83, 1), (.step 46681 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 77510683 2 [(.small 2, 1), (.small 3, 5), (.small 43, 1), (.step 3709 2 [(.small 2, 2), (.small 3, 2), (.small 103, 1)], 1)],
  .step 77531053 5 [(.small 2, 2), (.small 3, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 12401 3 [(.small 2, 4), (.small 5, 2), (.small 31, 1)], 1)],
  .step 77551381 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 430841 3 [(.small 2, 3), (.small 5, 1), (.step 10771 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 77571743 5 [(.small 2, 1), (.small 43, 1), (.step 901997 2 [(.small 2, 2), (.step 225499 10 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 13, 1), (.small 59, 1)], 1)], 1)],
  .step 77592019 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 47, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 77612383 3 [(.small 2, 1), (.small 3, 2), (.small 239, 1), (.step 18041 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 77632729 7 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 140639 7 [(.small 2, 1), (.small 19, 1), (.step 3701 2 [(.small 2, 2), (.small 5, 2), (.small 37, 1)], 1)], 1)],
  .step 77653063 3 [(.small 2, 1), (.small 3, 2), (.step 4314059 2 [(.small 2, 1), (.small 7, 2), (.step 44021 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.small 71, 1)], 1)], 1)],
  .step 77673413 2 [(.small 2, 2), (.small 163, 1), (.step 119131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 2)], 1)],
  .step 77693921 6 [(.small 2, 5), (.small 5, 1), (.step 485587 2 [(.small 2, 1), (.small 3, 2), (.small 53, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 77714167 11 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)],
  .step 77734487 5 [(.small 2, 1), (.step 38867243 2 [(.small 2, 1), (.small 31, 1), (.small 37, 1), (.step 16943 5 [(.small 2, 1), (.small 43, 1), (.small 197, 1)], 1)], 1)],
  .step 77754857 3 [(.small 2, 3), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1), (.step 6299 2 [(.small 2, 1), (.small 47, 1), (.small 67, 1)], 1)],
  .step 77775251 2 [(.small 2, 1), (.small 5, 3), (.small 7, 3), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)]
]
private theorem block27_16 : Witnesses 15213 15277 := by
  exact certifyTable 15213 15277 data27_16 (by decide) (by decide) (by decide +kernel)

private def data27_17 : List PrimeTree := [
  .step 77795617 15 [(.small 2, 5), (.small 3, 1), (.small 31, 1), (.step 26141 2 [(.small 2, 2), (.small 5, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 77816003 2 [(.small 2, 1), (.small 11, 1), (.small 257, 1), (.step 13763 2 [(.small 2, 1), (.small 7, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 77836337 3 [(.small 2, 4), (.small 17, 1), (.step 286163 2 [(.small 2, 1), (.small 199, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 77856733 2 [(.small 2, 2), (.small 3, 2), (.small 37, 1), (.step 58451 10 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 167, 1)], 1)],
  .step 77877097 17 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 294989 2 [(.small 2, 2), (.small 29, 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)], 1)],
  .step 77897503 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 193, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 77917901 2 [(.small 2, 2), (.small 5, 2), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 77938307 2 [(.small 2, 1), (.small 23, 1), (.step 1694311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 56477 2 [(.small 2, 2), (.small 7, 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)], 1)], 1)],
  .step 77958623 5 [(.small 2, 1), (.small 7, 1), (.small 79, 1), (.step 70487 5 [(.small 2, 1), (.small 13, 1), (.step 2711 7 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 77979053 2 [(.small 2, 2), (.step 19494763 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 11321 3 [(.small 2, 3), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 77999423 5 [(.small 2, 1), (.small 89, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)],
  .step 78019807 3 [(.small 2, 1), (.small 3, 1), (.step 13003301 2 [(.small 2, 2), (.small 5, 2), (.small 17, 1), (.step 7649 3 [(.small 2, 5), (.small 239, 1)], 1)], 1)],
  .step 78040243 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 23, 1), (.step 3847 5 [(.small 2, 1), (.small 3, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 78060613 14 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 929293 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 78081011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.step 159349 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 78101447 5 [(.small 2, 1), (.step 5011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1)], 1), (.step 7793 3 [(.small 2, 4), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 78121843 5 [(.small 2, 1), (.small 3, 1), (.step 13020307 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 79, 1), (.step 2113 5 [(.small 2, 6), (.small 3, 1), (.small 11, 1)], 1)], 1)],
  .step 78142277 2 [(.small 2, 2), (.step 19535569 37 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.step 31307 2 [(.small 2, 1), (.small 11, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 78162703 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 766301 2 [(.small 2, 2), (.small 5, 2), (.small 79, 1), (.small 97, 1)], 1)],
  .step 78183107 2 [(.small 2, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 84431 7 [(.small 2, 1), (.small 5, 1), (.step 8443 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 67, 1)], 1)], 1)],
  .step 78203501 2 [(.small 2, 2), (.small 5, 3), (.small 229, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)],
  .step 78223927 10 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 78244373 3 [(.small 2, 2), (.small 31, 1), (.step 631003 3 [(.small 2, 1), (.small 3, 1), (.step 105167 5 [(.small 2, 1), (.step 52583 5 [(.small 2, 1), (.small 61, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 78264779 2 [(.small 2, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1), (.step 21187 2 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 107, 1)], 1)],
  .step 78285223 3 [(.small 2, 1), (.small 3, 2), (.step 4349179 2 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 61, 1), (.small 233, 1)], 1)]
]
private theorem block27_17 : Witnesses 15277 15327 := by
  exact certifyTable 15277 15327 data27_17 (by decide) (by decide) (by decide +kernel)

theorem window27part4 : Witnesses 15213 15327 := (combine block27_16 block27_17)
end Yamamura.Research.AdaptiveBandTwoCore
