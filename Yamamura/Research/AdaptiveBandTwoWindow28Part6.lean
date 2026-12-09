module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_24 : List PrimeTree := [
  .step 155563361 3 [(.small 2, 5), (.small 5, 1), (.step 972271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 155592097 7 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.step 147341 3 [(.small 2, 2), (.small 5, 1), (.small 53, 1), (.small 139, 1)], 1)],
  .step 155620841 6 [(.small 2, 3), (.small 5, 1), (.step 3890521 21 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 101, 1), (.small 107, 1)], 1)],
  .step 155649631 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 11353 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 155678477 2 [(.small 2, 2), (.small 19, 1), (.small 41, 1), (.small 47, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 155707289 6 [(.small 2, 3), (.small 11, 1), (.step 1769401 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 155736109 6 [(.small 2, 2), (.small 3, 4), (.small 11, 1), (.small 37, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)],
  .step 155764913 3 [(.small 2, 4), (.small 71, 1), (.step 137117 2 [(.small 2, 2), (.small 7, 1), (.small 59, 1), (.small 83, 1)], 1)],
  .step 155793751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 5), (.small 7, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 155822551 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 41, 1), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 155851513 7 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 381989 2 [(.small 2, 2), (.small 29, 1), (.small 37, 1), (.small 89, 1)], 1)],
  .step 155880229 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 4133 2 [(.small 2, 2), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 155909051 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 257, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 155937919 3 [(.small 2, 1), (.small 3, 1), (.step 25989653 2 [(.small 2, 2), (.small 13, 1), (.step 499801 23 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 155966791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 742699 2 [(.small 2, 1), (.small 3, 2), (.small 11, 3), (.small 31, 1)], 1)],
  .step 155995573 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.step 302317 15 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 59, 1), (.small 61, 1)], 1)],
  .step 156024431 17 [(.small 2, 1), (.small 5, 1), (.step 15602443 2 [(.small 2, 1), (.small 3, 1), (.step 2600407 5 [(.small 2, 1), (.small 3, 2), (.small 73, 1), (.step 1979 2 [(.small 2, 1), (.small 23, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 156053267 2 [(.small 2, 1), (.small 163, 1), (.small 173, 1), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 156082123 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1238747 2 [(.small 2, 1), (.step 619373 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 156110963 2 [(.small 2, 1), (.small 7, 3), (.step 227567 5 [(.small 2, 1), (.step 113783 5 [(.small 2, 1), (.step 56891 2 [(.small 2, 1), (.small 5, 1), (.step 5689 11 [(.small 2, 3), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 156139843 2 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 441073 5 [(.small 2, 4), (.small 3, 3), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 156168697 5 [(.small 2, 3), (.small 3, 1), (.small 211, 1), (.step 30839 7 [(.small 2, 1), (.small 17, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)],
  .step 156197563 2 [(.small 2, 1), (.small 3, 1), (.step 26032927 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 228359 19 [(.small 2, 1), (.small 13, 1), (.step 8783 5 [(.small 2, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 156226463 5 [(.small 2, 1), (.small 7, 1), (.step 11159033 3 [(.small 2, 3), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 156255293 2 [(.small 2, 2), (.small 37, 1), (.small 43, 2), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 156284143 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 3721051 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 8269 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 53, 1)], 1)], 1)],
  .step 156313043 2 [(.small 2, 1), (.step 2213 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1)], 1), (.step 35317 5 [(.small 2, 2), (.small 3, 4), (.small 109, 1)], 1)],
  .step 156341947 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 704243 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 156370793 3 [(.small 2, 3), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1), (.step 9181 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)],
  .step 156399647 5 [(.small 2, 1), (.small 13, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 16127 5 [(.small 2, 1), (.small 11, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 156428603 2 [(.small 2, 1), (.small 11, 1), (.small 97, 1), (.step 73303 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 156457429 2 [(.small 2, 2), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 46399 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 37, 1)], 1)]
]
private theorem block28_24 : Witnesses 21603 21667 := by
  exact certifyTable 21603 21667 data28_24 (by decide) (by decide) (by decide +kernel)

private def data28_25 : List PrimeTree := [
  .step 156486347 2 [(.small 2, 1), (.step 5653 5 [(.small 2, 2), (.small 3, 2), (.small 157, 1)], 1), (.step 13841 6 [(.small 2, 4), (.small 5, 1), (.small 173, 1)], 1)],
  .step 156515231 22 [(.small 2, 1), (.small 5, 1), (.small 23, 2), (.step 29587 2 [(.small 2, 1), (.small 3, 1), (.step 4931 6 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 29, 1)], 1)], 1)],
  .step 156544121 3 [(.small 2, 3), (.small 5, 1), (.small 73, 1), (.step 53611 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)],
  .step 156573013 2 [(.small 2, 2), (.small 3, 1), (.step 13047751 3 [(.small 2, 1), (.small 3, 3), (.small 5, 3), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)]
]
private theorem block28_25 : Witnesses 21667 21675 := by
  exact certifyTable 21667 21675 data28_25 (by decide) (by decide) (by decide +kernel)

theorem window28part6 : Witnesses 21603 21675 := (combine block28_24 block28_25)
end Yamamura.Research.AdaptiveBandTwoCore
