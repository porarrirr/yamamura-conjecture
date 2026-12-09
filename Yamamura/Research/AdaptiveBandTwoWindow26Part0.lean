module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data26_0 : List PrimeTree := [
  .step 33567113 3 [(.small 2, 3), (.small 17, 1), (.step 246817 5 [(.small 2, 5), (.small 3, 2), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 33580489 7 [(.small 2, 3), (.small 3, 1), (.step 1399187 2 [(.small 2, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 33593849 3 [(.small 2, 3), (.step 4199231 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 239, 1), (.small 251, 1)], 1)],
  .step 33607243 2 [(.small 2, 1), (.small 3, 2), (.step 1867069 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 31, 1), (.small 239, 1)], 1)],
  .step 33620621 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 152821 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 33634057 5 [(.small 2, 3), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 4783 6 [(.small 2, 1), (.small 3, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 33647477 2 [(.small 2, 2), (.step 8411869 10 [(.small 2, 2), (.small 3, 2), (.step 233663 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.small 43, 1)], 1)], 1)],
  .step 33660839 7 [(.small 2, 1), (.step 16830419 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.small 47, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 33674261 3 [(.small 2, 2), (.small 5, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 33687611 2 [(.small 2, 1), (.small 5, 1), (.small 11, 3), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 33701039 7 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 141601 7 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 59, 1)], 1)],
  .step 33714449 3 [(.small 2, 4), (.step 2107153 5 [(.small 2, 4), (.small 3, 2), (.step 14633 3 [(.small 2, 3), (.small 31, 1), (.small 59, 1)], 1)], 1)],
  .step 33727861 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 62459 6 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.small 167, 1)], 1)],
  .step 33741263 5 [(.small 2, 1), (.small 37, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)],
  .step 33754723 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 173, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)],
  .step 33768079 6 [(.small 2, 1), (.small 3, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 11057 3 [(.small 2, 4), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 33781507 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 19, 1), (.small 31, 1), (.small 79, 1)],
  .step 33794983 5 [(.small 2, 1), (.small 3, 6), (.small 13, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)],
  .step 33808351 11 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 257, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)],
  .step 33821807 5 [(.small 2, 1), (.small 17, 1), (.small 31, 1), (.step 32089 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 191, 1)], 1)],
  .step 33835237 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 61, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)],
  .step 33848681 3 [(.small 2, 3), (.small 5, 1), (.step 846217 5 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 23, 1), (.small 73, 1)], 1)],
  .step 33862093 5 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.step 23321 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 53, 1)], 1)],
  .step 33875539 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 194687 5 [(.small 2, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 33888997 2 [(.small 2, 2), (.small 3, 3), (.small 179, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)],
  .step 33902501 2 [(.small 2, 2), (.small 5, 4), (.small 71, 1), (.small 191, 1)],
  .step 33915859 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 127, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 33929317 2 [(.small 2, 2), (.small 3, 2), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 33942763 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 269387 2 [(.small 2, 1), (.small 13, 2), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 33956239 7 [(.small 2, 1), (.small 3, 1), (.step 5659373 2 [(.small 2, 2), (.small 37, 1), (.step 38239 13 [(.small 2, 1), (.small 3, 1), (.step 6373 2 [(.small 2, 2), (.small 3, 3), (.small 59, 1)], 1)], 1)], 1)],
  .step 33969679 3 [(.small 2, 1), (.small 3, 1), (.step 5661613 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 17, 1), (.small 29, 2)], 1)],
  .step 33983203 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 103, 1), (.step 4999 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1)]
]
private theorem block26_0 : Witnesses 10035 10099 := by
  exact certifyTable 10035 10099 data26_0 (by decide) (by decide) (by decide +kernel)

private def data26_1 : List PrimeTree := [
  .step 33996649 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 202361 3 [(.small 2, 3), (.small 5, 1), (.step 5059 2 [(.small 2, 1), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 34010083 2 [(.small 2, 1), (.small 3, 2), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)],
  .step 34023553 5 [(.small 2, 7), (.small 3, 1), (.small 251, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)],
  .step 34037063 5 [(.small 2, 1), (.step 17018531 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 100109 2 [(.small 2, 2), (.small 29, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 34050487 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 107077 2 [(.small 2, 2), (.small 3, 1), (.step 8923 2 [(.small 2, 1), (.small 3, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)], 1)],
  .step 34063999 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 43, 1), (.step 6949 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1)], 1)],
  .step 34077451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 19, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 34090963 2 [(.small 2, 1), (.small 3, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1), (.step 3821 3 [(.small 2, 2), (.small 5, 1), (.small 191, 1)], 1)],
  .step 34104479 13 [(.small 2, 1), (.small 59, 1), (.step 289021 11 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 4817 3 [(.small 2, 4), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 34117943 5 [(.small 2, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1), (.step 14821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 34131437 2 [(.small 2, 2), (.small 151, 1), (.step 56509 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 34144927 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 181, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 34158419 2 [(.small 2, 1), (.small 7, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)],
  .step 34171883 2 [(.small 2, 1), (.small 23, 1), (.small 199, 1), (.step 3733 2 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 34185379 2 [(.small 2, 1), (.small 3, 1), (.step 5697563 2 [(.small 2, 1), (.small 13, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 34198891 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 34212419 2 [(.small 2, 1), (.step 17106209 3 [(.small 2, 5), (.small 7, 1), (.step 76367 5 [(.small 2, 1), (.step 38183 5 [(.small 2, 1), (.small 17, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 34225903 17 [(.small 2, 1), (.small 3, 4), (.step 211271 7 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 34239449 3 [(.small 2, 3), (.small 97, 1), (.step 44123 2 [(.small 2, 1), (.small 13, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 34252949 2 [(.small 2, 2), (.step 8563237 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 29, 1), (.step 2237 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1)], 1)], 1)],
  .step 34266451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 228443 2 [(.small 2, 1), (.step 114221 2 [(.small 2, 2), (.small 5, 1), (.step 5711 19 [(.small 2, 1), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 34279991 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.step 10613 2 [(.small 2, 2), (.small 7, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 34293557 3 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 19, 2), (.small 127, 1)],
  .step 34307113 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 53, 1), (.step 3853 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1)], 1)],
  .step 34320541 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 97, 1), (.step 5897 3 [(.small 2, 3), (.small 11, 1), (.small 67, 1)], 1)],
  .step 34334077 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 11047 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 34347613 6 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 220177 5 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.small 139, 1)], 1)],
  .step 34361161 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.small 71, 1), (.small 109, 1)],
  .step 34374749 2 [(.small 2, 2), (.small 17, 1), (.step 505511 13 [(.small 2, 1), (.small 5, 1), (.step 50551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 34388279 7 [(.small 2, 1), (.small 101, 1), (.step 170239 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)], 1)],
  .step 34401839 17 [(.small 2, 1), (.small 47, 1), (.small 59, 1), (.step 6203 2 [(.small 2, 1), (.small 7, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 34415357 2 [(.small 2, 2), (.step 8603839 3 [(.small 2, 1), (.small 3, 2), (.step 477991 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1), (.small 113, 1)], 1)], 1)]
]
private theorem block26_1 : Witnesses 10099 10163 := by
  exact certifyTable 10099 10163 data26_1 (by decide) (by decide) (by decide +kernel)

private def data26_2 : List PrimeTree := [
  .step 34428869 2 [(.small 2, 2), (.step 8607217 5 [(.small 2, 4), (.small 3, 1), (.step 179317 13 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 34442417 3 [(.small 2, 4), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 34455983 5 [(.small 2, 1), (.small 11, 1), (.small 47, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)],
  .step 34469543 5 [(.small 2, 1), (.step 2971 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1)], 1), (.step 5801 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1)], 1)],
  .step 34483087 5 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 174157 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 34496663 5 [(.small 2, 1), (.small 41, 1), (.step 420691 14 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 34510219 3 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 45289 14 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 37, 1)], 1)],
  .step 34523837 2 [(.small 2, 2), (.small 19, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)],
  .step 34537381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 575623 3 [(.small 2, 1), (.small 3, 2), (.small 113, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 34550927 5 [(.small 2, 1), (.small 31, 1), (.step 557273 3 [(.small 2, 3), (.small 41, 1), (.step 1699 3 [(.small 2, 1), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 34564499 2 [(.small 2, 1), (.step 17282249 3 [(.small 2, 3), (.small 19, 1), (.small 67, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 34578079 6 [(.small 2, 1), (.small 3, 1), (.step 5763013 26 [(.small 2, 2), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 34591681 7 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.step 12011 2 [(.small 2, 1), (.small 5, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 34605287 5 [(.small 2, 1), (.small 37, 1), (.small 193, 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)],
  .step 34618849 13 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.step 32783 7 [(.small 2, 1), (.small 37, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 34632419 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1), (.step 9109 10 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 34646021 2 [(.small 2, 2), (.small 5, 1), (.step 1732301 2 [(.small 2, 2), (.small 5, 2), (.small 17, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 34659671 7 [(.small 2, 1), (.small 5, 1), (.small 73, 1), (.small 79, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)],
  .step 34673257 5 [(.small 2, 3), (.small 3, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 34686811 14 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 43, 1), (.step 8963 2 [(.small 2, 1), (.step 4481 3 [(.small 2, 7), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 34700453 2 [(.small 2, 2), (.step 8675113 5 [(.small 2, 3), (.small 3, 1), (.step 361463 5 [(.small 2, 1), (.step 180731 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 34714021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 149, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)],
  .step 34727669 2 [(.small 2, 2), (.small 17, 1), (.small 19, 1), (.step 26879 13 [(.small 2, 1), (.small 89, 1), (.small 151, 1)], 1)],
  .step 34741241 3 [(.small 2, 3), (.small 5, 1), (.step 868531 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.small 131, 1)], 1)],
  .step 34754869 11 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 109, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 34768463 5 [(.small 2, 1), (.step 17384231 7 [(.small 2, 1), (.small 5, 1), (.step 1738423 5 [(.small 2, 1), (.small 3, 5), (.small 7, 2), (.small 73, 1)], 1)], 1)],
  .step 34782127 3 [(.small 2, 1), (.small 3, 1), (.step 5797021 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 79, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 34795723 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 59, 1), (.step 7561 13 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 34809329 3 [(.small 2, 4), (.small 41, 1), (.small 47, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)],
  .step 34822999 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 276373 2 [(.small 2, 2), (.small 3, 4), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 34836589 2 [(.small 2, 2), (.small 3, 3), (.small 47, 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)],
  .step 34850317 2 [(.small 2, 2), (.small 3, 1), (.step 2904193 11 [(.small 2, 7), (.small 3, 2), (.step 2521 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)]
]
private theorem block26_2 : Witnesses 10163 10227 := by
  exact certifyTable 10163 10227 data26_2 (by decide) (by decide) (by decide +kernel)

private def data26_3 : List PrimeTree := [
  .step 34863859 2 [(.small 2, 1), (.small 3, 4), (.small 29, 1), (.small 41, 1), (.small 181, 1)],
  .step 34877501 2 [(.small 2, 2), (.small 5, 4), (.small 7, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)],
  .step 34891141 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 79, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)],
  .step 34904773 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 138511 6 [(.small 2, 1), (.small 3, 6), (.small 5, 1), (.small 19, 1)], 1)],
  .step 34918483 3 [(.small 2, 1), (.small 3, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1), (.step 3733 2 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 34932097 5 [(.small 2, 7), (.small 3, 2), (.step 30323 2 [(.small 2, 1), (.step 15161 3 [(.small 2, 3), (.small 5, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 34945747 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)],
  .step 34959367 5 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 149399 17 [(.small 2, 1), (.step 74699 2 [(.small 2, 1), (.small 13, 3), (.small 17, 1)], 1)], 1)],
  .step 34973027 2 [(.small 2, 1), (.small 11, 1), (.step 1589683 2 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 4999 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1)], 1)],
  .step 34986691 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 149, 1), (.step 2609 3 [(.small 2, 4), (.small 163, 1)], 1)],
  .step 35000363 2 [(.small 2, 1), (.step 17500181 2 [(.small 2, 2), (.small 5, 1), (.small 229, 1), (.step 3821 3 [(.small 2, 2), (.small 5, 1), (.small 191, 1)], 1)], 1)],
  .step 35014037 2 [(.small 2, 2), (.small 19, 1), (.step 460711 11 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 5119 3 [(.small 2, 1), (.small 3, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 35027687 5 [(.small 2, 1), (.step 17513843 2 [(.small 2, 1), (.small 17, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 35041361 3 [(.small 2, 4), (.small 5, 1), (.step 438017 3 [(.small 2, 8), (.small 29, 1), (.small 59, 1)], 1)],
  .step 35055011 2 [(.small 2, 1), (.small 5, 1), (.step 3505501 2 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.small 19, 1), (.small 41, 1)], 1)],
  .step 35068687 3 [(.small 2, 1), (.small 3, 1), (.step 5844781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)], 1)],
  .step 35082409 7 [(.small 2, 3), (.small 3, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)],
  .step 35096051 2 [(.small 2, 1), (.small 5, 2), (.small 11, 2), (.step 5801 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1)], 1)],
  .step 35109727 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 344213 2 [(.small 2, 2), (.small 11, 1), (.step 7823 5 [(.small 2, 1), (.step 3911 13 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 35123443 2 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 70529 3 [(.small 2, 7), (.small 19, 1), (.small 29, 1)], 1)],
  .step 35137171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 390413 2 [(.small 2, 2), (.small 11, 1), (.small 19, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 35150803 3 [(.small 2, 1), (.small 3, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 8263 3 [(.small 2, 1), (.small 3, 5), (.small 17, 1)], 1)],
  .step 35164489 14 [(.small 2, 3), (.small 3, 1), (.step 1465187 2 [(.small 2, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 1283 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)], 1)],
  .step 35178181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 18913 7 [(.small 2, 5), (.small 3, 1), (.small 197, 1)], 1)],
  .step 35191901 2 [(.small 2, 2), (.small 5, 2), (.step 351919 7 [(.small 2, 1), (.small 3, 3), (.small 7, 3), (.small 19, 1)], 1)],
  .step 35205629 2 [(.small 2, 2), (.step 2473 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1)], 1), (.step 3559 3 [(.small 2, 1), (.small 3, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 35219323 3 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.step 45503 5 [(.small 2, 1), (.step 22751 21 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 35233043 2 [(.small 2, 1), (.small 13, 1), (.small 101, 1), (.step 13417 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 35246753 3 [(.small 2, 5), (.small 31, 1), (.step 35531 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 35260411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 109, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)],
  .step 35274221 2 [(.small 2, 2), (.small 5, 1), (.small 71, 1), (.step 24841 14 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 23, 1)], 1)],
  .step 35287843 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 255709 6 [(.small 2, 2), (.small 3, 2), (.step 7103 5 [(.small 2, 1), (.small 53, 1), (.small 67, 1)], 1)], 1)]
]
private theorem block26_3 : Witnesses 10227 10291 := by
  exact certifyTable 10227 10291 data26_3 (by decide) (by decide) (by decide +kernel)

theorem window26part0 : Witnesses 10035 10291 := (combine (combine (combine block26_0 block26_1) block26_2) block26_3)
end Yamamura.Research.AdaptiveBandTwoCore
