module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_24 : List PrimeTree := [
  .step 298302469 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 29, 1), (.step 50423 5 [(.small 2, 1), (.small 17, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 298342349 2 [(.small 2, 2), (.step 74585587 13 [(.small 2, 1), (.small 3, 1), (.step 12430931 2 [(.small 2, 1), (.small 5, 1), (.step 1243093 2 [(.small 2, 2), (.small 3, 1), (.step 103591 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 298382239 6 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.step 71761 44 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 23, 1)], 1)],
  .step 298422139 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7105289 3 [(.small 2, 3), (.step 888161 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 61, 1)], 1)], 1)],
  .step 298462069 6 [(.small 2, 2), (.small 3, 2), (.step 8290613 3 [(.small 2, 2), (.small 11, 1), (.small 19, 1), (.small 47, 1), (.small 211, 1)], 1)],
  .step 298501927 3 [(.small 2, 1), (.small 3, 1), (.step 4129 13 [(.small 2, 5), (.small 3, 1), (.small 43, 1)], 1), (.step 12049 13 [(.small 2, 4), (.small 3, 1), (.small 251, 1)], 1)],
  .step 298541807 5 [(.small 2, 1), (.step 149270903 5 [(.small 2, 1), (.small 11, 1), (.small 229, 1), (.step 29629 7 [(.small 2, 2), (.small 3, 2), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 298581757 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 103, 1), (.step 21961 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 61, 1)], 1)],
  .step 298621637 2 [(.small 2, 2), (.small 31, 1), (.step 2408239 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 23, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 298661549 2 [(.small 2, 2), (.small 41, 1), (.step 1821107 2 [(.small 2, 1), (.small 7, 1), (.step 130079 11 [(.small 2, 1), (.small 13, 1), (.step 5003 2 [(.small 2, 1), (.small 41, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 298701427 2 [(.small 2, 1), (.small 3, 1), (.step 49783571 10 [(.small 2, 1), (.small 5, 1), (.small 109, 1), (.step 45673 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 173, 1)], 1)], 1)],
  .step 298741343 5 [(.small 2, 1), (.small 23, 1), (.small 67, 1), (.step 96931 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 298781257 15 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 47, 1), (.step 15581 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 298821181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 711479 13 [(.small 2, 1), (.small 43, 1), (.step 8273 3 [(.small 2, 4), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 298861097 3 [(.small 2, 3), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 105829 2 [(.small 2, 2), (.small 3, 1), (.step 8819 2 [(.small 2, 1), (.step 4409 3 [(.small 2, 3), (.small 19, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 298901063 5 [(.small 2, 1), (.step 149450531 2 [(.small 2, 1), (.small 5, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 23099 2 [(.small 2, 1), (.step 11549 2 [(.small 2, 2), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 298940947 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 298980943 5 [(.small 2, 1), (.small 3, 1), (.small 13, 3), (.small 37, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 299020807 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 53, 1), (.step 44777 3 [(.small 2, 3), (.small 29, 1), (.small 193, 1)], 1)],
  .step 299060771 6 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 1759181 2 [(.small 2, 2), (.small 5, 1), (.step 87959 7 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.small 199, 1)], 1)], 1)],
  .step 299100701 2 [(.small 2, 2), (.small 5, 2), (.small 157, 1), (.step 19051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 127, 1)], 1)],
  .step 299140627 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 127, 1), (.step 13537 7 [(.small 2, 5), (.small 3, 2), (.small 47, 1)], 1)],
  .step 299180611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 299220527 5 [(.small 2, 1), (.small 11, 1), (.small 67, 1), (.step 202999 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 299260463 5 [(.small 2, 1), (.step 149630231 7 [(.small 2, 1), (.small 5, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1), (.step 14771 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 211, 1)], 1)], 1)],
  .step 299300459 2 [(.small 2, 1), (.step 149650229 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 411127 3 [(.small 2, 1), (.small 3, 1), (.step 68521 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 299340463 5 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1)],
  .step 299380331 2 [(.small 2, 1), (.small 5, 1), (.small 31, 2), (.step 31153 10 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 59, 1)], 1)],
  .step 299420291 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 4091 2 [(.small 2, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 299460251 2 [(.small 2, 1), (.small 5, 3), (.small 71, 1), (.step 16871 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 241, 1)], 1)],
  .step 299500213 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 2268941 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 299540231 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)]
]
private theorem block29_24 : Witnesses 29915 29979 := by
  exact certifyTable 29915 29979 data29_24 (by decide) (by decide) (by decide +kernel)

private def data29_25 : List PrimeTree := [
  .step 299580161 6 [(.small 2, 8), (.small 5, 1), (.small 11, 1), (.step 21277 6 [(.small 2, 2), (.small 3, 3), (.small 197, 1)], 1)],
  .step 299620129 11 [(.small 2, 5), (.small 3, 1), (.small 41, 1), (.step 76123 3 [(.small 2, 1), (.small 3, 2), (.step 4229 2 [(.small 2, 2), (.small 7, 1), (.small 151, 1)], 1)], 1)],
  .step 299660131 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 11, 2), (.step 3931 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 131, 1)], 1)],
  .step 299700161 3 [(.small 2, 6), (.small 5, 1), (.small 41, 1), (.small 53, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 299740087 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.step 876433 7 [(.small 2, 4), (.small 3, 1), (.small 19, 1), (.small 31, 2)], 1)],
  .step 299780051 2 [(.small 2, 1), (.small 5, 2), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 12211 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 299820047 5 [(.small 2, 1), (.small 53, 1), (.step 2828491 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 13469 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)],
  .step 299860123 3 [(.small 2, 1), (.small 3, 1), (.small 71, 1), (.step 703897 5 [(.small 2, 3), (.small 3, 1), (.small 139, 1), (.small 211, 1)], 1)],
  .step 299900021 12 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 73867 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 299940031 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.step 85453 2 [(.small 2, 2), (.small 3, 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)], 1)],
  .step 299980039 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 67, 1), (.step 15877 5 [(.small 2, 2), (.small 3, 4), (.small 7, 2)], 1)],
  .step 300020003 2 [(.small 2, 1), (.step 150010001 3 [(.small 2, 4), (.small 5, 4), (.small 7, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 300060031 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 2), (.small 53, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 300100043 2 [(.small 2, 1), (.small 11, 1), (.step 13640911 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 223, 1), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)],
  .step 300140023 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 549707 2 [(.small 2, 1), (.step 274853 2 [(.small 2, 2), (.step 68713 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 300180043 2 [(.small 2, 1), (.small 3, 2), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1), (.step 4603 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 300220043 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1), (.step 234181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)], 1)],
  .step 300260071 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 303293 2 [(.small 2, 2), (.small 11, 1), (.small 61, 1), (.small 113, 1)], 1)],
  .step 300300079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 9601 13 [(.small 2, 7), (.small 3, 1), (.small 5, 2)], 1)],
  .step 300340123 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 43, 1), (.step 68477 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.small 53, 1)], 1)],
  .step 300380147 2 [(.small 2, 1), (.small 11, 1), (.small 127, 1), (.step 107509 6 [(.small 2, 2), (.small 3, 1), (.small 17, 2), (.small 31, 1)], 1)],
  .step 300420187 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 4551821 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 41, 1), (.small 61, 1)], 1)],
  .step 300460187 2 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 300500237 2 [(.small 2, 2), (.small 31, 1), (.small 37, 1), (.step 65497 7 [(.small 2, 3), (.small 3, 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 300540269 2 [(.small 2, 2), (.small 7, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 17683 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 300580297 5 [(.small 2, 3), (.small 3, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 25717 2 [(.small 2, 2), (.small 3, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 300620387 5 [(.small 2, 1), (.small 11, 2), (.step 1242233 3 [(.small 2, 3), (.small 31, 1), (.step 5009 3 [(.small 2, 4), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 300660391 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 1113557 2 [(.small 2, 2), (.small 167, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 300700417 7 [(.small 2, 8), (.small 3, 1), (.step 391537 5 [(.small 2, 4), (.small 3, 2), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 300740459 2 [(.small 2, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 227489 3 [(.small 2, 5), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 300780539 2 [(.small 2, 1), (.small 31, 1), (.step 4851299 2 [(.small 2, 1), (.small 23, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 300820579 3 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.step 138883 3 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)]
]
private theorem block29_25 : Witnesses 29979 30043 := by
  exact certifyTable 29979 30043 data29_25 (by decide) (by decide) (by decide +kernel)

private def data29_26 : List PrimeTree := [
  .step 300860633 3 [(.small 2, 3), (.small 97, 1), (.step 387707 2 [(.small 2, 1), (.small 11, 1), (.step 17623 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 89, 1)], 1)], 1)],
  .step 300900679 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 61, 1), (.step 63241 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 300940793 3 [(.small 2, 3), (.step 37617599 13 [(.small 2, 1), (.small 53, 1), (.step 354883 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 300980819 2 [(.small 2, 1), (.small 17, 1), (.step 8852377 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)], 1)],
  .step 301020877 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 19, 1), (.small 97, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)],
  .step 301060951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 41, 1), (.step 48953 3 [(.small 2, 3), (.small 29, 1), (.small 211, 1)], 1)],
  .step 301101041 3 [(.small 2, 4), (.small 5, 1), (.step 3763763 2 [(.small 2, 1), (.step 1881881 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 301141129 31 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 199, 1), (.step 3709 2 [(.small 2, 2), (.small 3, 2), (.small 103, 1)], 1)],
  .step 301181171 2 [(.small 2, 1), (.small 5, 1), (.small 47, 1), (.small 109, 1), (.step 5879 11 [(.small 2, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)],
  .step 301221257 3 [(.small 2, 3), (.small 7, 1), (.step 5378951 7 [(.small 2, 1), (.small 5, 2), (.small 179, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 301261349 2 [(.small 2, 2), (.small 31, 1), (.step 2429527 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 131, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 301301467 3 [(.small 2, 1), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 163573 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 301341511 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3348239 11 [(.small 2, 1), (.small 43, 1), (.step 38933 2 [(.small 2, 2), (.step 9733 2 [(.small 2, 2), (.small 3, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 301381609 29 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 1141597 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)], 1)],
  .step 301421683 2 [(.small 2, 1), (.small 3, 3), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 8681 15 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 31, 1)], 1)],
  .step 301461803 2 [(.small 2, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 434383 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 301501883 2 [(.small 2, 1), (.small 11, 1), (.step 13704631 23 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 456821 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 251, 1)], 1)], 1)],
  .step 301542077 2 [(.small 2, 2), (.small 11, 1), (.small 67, 1), (.small 233, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)],
  .step 301582097 3 [(.small 2, 4), (.step 18848881 31 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 47, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 301622287 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1), (.step 6833 3 [(.small 2, 4), (.small 7, 1), (.small 61, 1)], 1)],
  .step 301662391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 16787 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 109, 1)], 1)],
  .step 301702411 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3352249 11 [(.small 2, 3), (.small 3, 2), (.step 46559 7 [(.small 2, 1), (.step 23279 7 [(.small 2, 1), (.small 103, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 301742533 6 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 92107 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.small 43, 1)], 1)],
  .step 301782661 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1), (.step 70841 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 301822769 3 [(.small 2, 4), (.small 13, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1), (.step 2447 5 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 301862887 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3870037 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 301903109 2 [(.small 2, 2), (.small 13, 1), (.small 29, 1), (.step 200201 3 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 301943219 2 [(.small 2, 1), (.small 23, 1), (.step 6563983 5 [(.small 2, 1), (.small 3, 1), (.step 1093997 2 [(.small 2, 2), (.small 29, 1), (.step 9431 7 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 301983289 7 [(.small 2, 3), (.small 3, 1), (.step 12582637 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 29, 1), (.small 173, 1)], 1)],
  .step 302023409 3 [(.small 2, 4), (.step 18876463 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 15053 2 [(.small 2, 2), (.small 53, 1), (.small 71, 1)], 1)], 1)],
  .step 302063617 5 [(.small 2, 13), (.small 3, 2), (.small 17, 1), (.small 241, 1)],
  .step 302103707 2 [(.small 2, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 358793 3 [(.small 2, 3), (.small 7, 1), (.small 43, 1), (.small 149, 1)], 1)]
]
private theorem block29_26 : Witnesses 30043 30107 := by
  exact certifyTable 30043 30107 data29_26 (by decide) (by decide) (by decide +kernel)

private def data29_27 : List PrimeTree := [
  .step 302143819 3 [(.small 2, 1), (.small 3, 1), (.small 107, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 302183969 3 [(.small 2, 5), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 12409 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 302224199 7 [(.small 2, 1), (.small 17, 1), (.step 8888947 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 134681 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)],
  .step 302264273 3 [(.small 2, 4), (.small 61, 2), (.step 5077 2 [(.small 2, 2), (.small 3, 3), (.small 47, 1)], 1)],
  .step 302304449 3 [(.small 2, 6), (.small 43, 1), (.step 109849 7 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 199, 1)], 1)],
  .step 302344571 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 89, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)],
  .step 302384767 5 [(.small 2, 1), (.small 3, 1), (.step 50397461 2 [(.small 2, 2), (.small 5, 1), (.step 2519873 3 [(.small 2, 6), (.step 39373 22 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 302424893 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 103, 1), (.step 9533 2 [(.small 2, 2), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)],
  .step 302465057 3 [(.small 2, 5), (.small 167, 1), (.step 56599 3 [(.small 2, 1), (.small 3, 1), (.step 9433 5 [(.small 2, 3), (.small 3, 2), (.small 131, 1)], 1)], 1)],
  .step 302505221 2 [(.small 2, 2), (.small 5, 1), (.small 79, 1), (.step 191459 2 [(.small 2, 1), (.small 29, 1), (.step 3301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1)], 1)], 1)],
  .step 302545387 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.step 117539 2 [(.small 2, 1), (.small 17, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)],
  .step 302585587 2 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)],
  .step 302625769 7 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.step 663653 2 [(.small 2, 2), (.small 11, 1), (.step 15083 2 [(.small 2, 1), (.step 7541 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 302665981 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1), (.step 44641 19 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)],
  .step 302706091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 101, 1), (.step 33301 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 37, 1)], 1)],
  .step 302746289 3 [(.small 2, 4), (.small 13, 1), (.small 101, 1), (.step 14411 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 131, 1)], 1)],
  .step 302786581 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 8179 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 47, 1)], 1)],
  .step 302826653 2 [(.small 2, 2), (.step 75706663 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 37, 1), (.step 14827 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)], 1)],
  .step 302866819 2 [(.small 2, 1), (.small 3, 1), (.step 50477803 2 [(.small 2, 1), (.small 3, 1), (.step 8412967 5 [(.small 2, 1), (.small 3, 2), (.small 31, 1), (.step 15077 2 [(.small 2, 2), (.step 3769 7 [(.small 2, 3), (.small 3, 1), (.small 157, 1)], 1)], 1)], 1)], 1)],
  .step 302907013 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)],
  .step 302947279 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 89, 1), (.small 101, 1), (.small 137, 1)],
  .step 302987431 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.step 198031 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 41, 1)], 1)],
  .step 303027631 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1), (.step 92669 2 [(.small 2, 2), (.step 23167 3 [(.small 2, 1), (.small 3, 4), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 303067829 2 [(.small 2, 2), (.small 7, 1), (.step 10823851 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 67, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 303108031 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.small 181, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)],
  .step 303148229 2 [(.small 2, 2), (.step 75787057 5 [(.small 2, 4), (.small 3, 3), (.step 175433 3 [(.small 2, 3), (.step 21929 3 [(.small 2, 3), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)], 1)], 1)], 1)],
  .step 303188437 2 [(.small 2, 2), (.small 3, 2), (.step 8421901 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 67, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 303228649 17 [(.small 2, 3), (.small 3, 2), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1)],
  .step 303268871 11 [(.small 2, 1), (.small 5, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 70039 3 [(.small 2, 1), (.small 3, 3), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)],
  .step 303309133 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 303349363 2 [(.small 2, 1), (.small 3, 1), (.step 50558227 3 [(.small 2, 1), (.small 3, 1), (.step 2659 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 3169 7 [(.small 2, 5), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 303389551 6 [(.small 2, 1), (.small 3, 4), (.small 5, 2), (.small 23, 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1)]
]
private theorem block29_27 : Witnesses 30107 30171 := by
  exact certifyTable 30107 30171 data29_27 (by decide) (by decide) (by decide +kernel)

theorem window29part6 : Witnesses 29915 30171 := (combine (combine (combine block29_24 block29_25) block29_26) block29_27)
end Yamamura.Research.AdaptiveBandTwoCore
