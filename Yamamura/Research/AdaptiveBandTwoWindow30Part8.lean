module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_32 : List PrimeTree := [
  .step 593078963 5 [(.small 2, 1), (.small 7, 1), (.small 43, 1), (.step 985181 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.small 227, 1)], 1)],
  .step 593135203 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.small 29, 1), (.step 18229 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 31, 1)], 1)],
  .step 593191447 3 [(.small 2, 1), (.small 3, 1), (.step 98865241 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 823877 2 [(.small 2, 2), (.small 59, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 593247799 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 13, 2), (.step 17729 3 [(.small 2, 6), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 593303939 2 [(.small 2, 1), (.small 43, 1), (.step 6898883 2 [(.small 2, 1), (.step 3449441 11 [(.small 2, 5), (.small 5, 1), (.step 21559 15 [(.small 2, 1), (.small 3, 1), (.step 3593 3 [(.small 2, 3), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 593360203 2 [(.small 2, 1), (.small 3, 1), (.step 98893367 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.step 18199 11 [(.small 2, 1), (.small 3, 3), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 593416427 2 [(.small 2, 1), (.small 43, 1), (.step 1913 3 [(.small 2, 3), (.small 239, 1)], 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 593472701 3 [(.small 2, 2), (.small 5, 2), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 4597 5 [(.small 2, 2), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 593528981 7 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 53, 1), (.small 109, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)],
  .step 593585299 2 [(.small 2, 1), (.small 3, 2), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 29209 7 [(.small 2, 3), (.small 3, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 593641487 5 [(.small 2, 1), (.step 296820743 5 [(.small 2, 1), (.small 29, 1), (.step 5117599 3 [(.small 2, 1), (.small 3, 2), (.step 284311 3 [(.small 2, 1), (.small 3, 7), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 593697757 2 [(.small 2, 2), (.small 3, 1), (.small 257, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)],
  .step 593754013 2 [(.small 2, 2), (.small 3, 2), (.step 16493167 3 [(.small 2, 1), (.small 3, 3), (.small 43, 1), (.step 7103 5 [(.small 2, 1), (.small 53, 1), (.small 67, 1)], 1)], 1)],
  .step 593810317 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 1499521 19 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 71, 1)], 1)],
  .step 593866579 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 71, 1), (.step 60611 10 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 593922877 2 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 593979181 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 199, 1), (.step 49747 3 [(.small 2, 1), (.small 3, 1), (.step 8291 2 [(.small 2, 1), (.small 5, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 594035413 6 [(.small 2, 2), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 74891 2 [(.small 2, 1), (.small 5, 1), (.step 7489 7 [(.small 2, 6), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 594091727 5 [(.small 2, 1), (.step 297045863 5 [(.small 2, 1), (.small 17, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 594148007 5 [(.small 2, 1), (.small 23, 1), (.step 12916261 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 67, 1)], 1)],
  .step 594204301 7 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 660227 2 [(.small 2, 1), (.small 7, 2), (.step 6737 3 [(.small 2, 4), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 594260609 3 [(.small 2, 7), (.step 4642661 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 47, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 594316907 5 [(.small 2, 1), (.small 17, 1), (.small 157, 1), (.step 111337 5 [(.small 2, 3), (.small 3, 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 594373229 2 [(.small 2, 2), (.small 41, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 11579 2 [(.small 2, 1), (.small 7, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 594429593 3 [(.small 2, 3), (.small 19, 1), (.small 43, 1), (.step 90947 2 [(.small 2, 1), (.small 37, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 594485833 11 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.small 229, 1), (.step 5693 2 [(.small 2, 2), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)],
  .step 594542099 2 [(.small 2, 1), (.step 297271049 3 [(.small 2, 3), (.step 5279 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 29, 1)], 1), (.step 7039 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 594598489 23 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 109, 1), (.step 20663 5 [(.small 2, 1), (.step 10331 2 [(.small 2, 1), (.small 5, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 594654829 2 [(.small 2, 2), (.small 3, 1), (.small 83, 1), (.small 149, 1), (.step 4007 5 [(.small 2, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 594711079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 5521 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 594767387 2 [(.small 2, 1), (.small 101, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 594823793 3 [(.small 2, 4), (.small 23, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)]
]
private theorem block30_32 : Witnesses 42181 42245 := by
  exact certifyTable 42181 42245 data30_32 (by decide) (by decide) (by decide +kernel)

private def data30_33 : List PrimeTree := [
  .step 594880021 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 472127 5 [(.small 2, 1), (.step 236063 5 [(.small 2, 1), (.small 17, 1), (.small 53, 1), (.small 131, 1)], 1)], 1)],
  .step 594936389 2 [(.small 2, 2), (.small 109, 1), (.step 1364533 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 8747 2 [(.small 2, 1), (.step 4373 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 594992743 3 [(.small 2, 1), (.small 3, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1), (.step 56569 11 [(.small 2, 3), (.small 3, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 595049023 5 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.small 61, 1), (.small 97, 1), (.small 151, 1)],
  .step 595105429 2 [(.small 2, 2), (.small 3, 1), (.step 49592119 3 [(.small 2, 1), (.small 3, 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1), (.step 6073 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 595161739 7 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 19, 1), (.step 102367 3 [(.small 2, 1), (.small 3, 2), (.small 11, 2), (.small 47, 1)], 1)],
  .step 595218089 3 [(.small 2, 3), (.step 74402261 2 [(.small 2, 2), (.small 5, 1), (.step 3720113 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 595274443 3 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.step 289249 34 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.small 131, 1)], 1)],
  .step 595330721 3 [(.small 2, 5), (.small 5, 1), (.small 61, 1), (.small 181, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 595387123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 101, 1), (.step 89317 2 [(.small 2, 2), (.small 3, 3), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 595443421 19 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 11, 2), (.small 13, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)],
  .step 595499771 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 4457 3 [(.small 2, 3), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 595556153 3 [(.small 2, 3), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1), (.step 22349 2 [(.small 2, 2), (.small 37, 1), (.small 151, 1)], 1)],
  .step 595612487 13 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.step 1372379 2 [(.small 2, 1), (.small 7, 1), (.small 61, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1)], 1)],
  .step 595668851 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 1701911 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 41, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 595725257 3 [(.small 2, 3), (.small 7, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 36307 2 [(.small 2, 1), (.small 3, 2), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 595781579 2 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 1283 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 595838029 2 [(.small 2, 2), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 131011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 595894333 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 4514351 7 [(.small 2, 1), (.small 5, 2), (.small 17, 1), (.small 47, 1), (.small 113, 1)], 1)],
  .step 595950767 5 [(.small 2, 1), (.step 14771 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 211, 1)], 1), (.step 20173 2 [(.small 2, 2), (.small 3, 1), (.small 41, 2)], 1)],
  .step 596007169 11 [(.small 2, 8), (.small 3, 1), (.small 157, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 596063467 22 [(.small 2, 1), (.small 3, 2), (.step 33114637 2 [(.small 2, 2), (.small 3, 3), (.small 29, 1), (.small 97, 1), (.small 109, 1)], 1)],
  .step 596119897 10 [(.small 2, 3), (.small 3, 2), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 17729 3 [(.small 2, 6), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 596176397 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 364411 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 596232677 2 [(.small 2, 2), (.small 13, 2), (.small 107, 1), (.step 8243 2 [(.small 2, 1), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 596289107 2 [(.small 2, 1), (.small 7, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1), (.step 28759 3 [(.small 2, 1), (.small 3, 1), (.step 4793 3 [(.small 2, 3), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 596345423 5 [(.small 2, 1), (.step 298172711 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 5659 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 41, 1)], 1)], 1)],
  .step 596401829 2 [(.small 2, 2), (.small 11, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 13789 7 [(.small 2, 2), (.small 3, 2), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 596458211 2 [(.small 2, 1), (.small 5, 1), (.step 59645821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 47, 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 596514673 7 [(.small 2, 4), (.small 3, 3), (.small 13, 1), (.step 106217 3 [(.small 2, 3), (.small 11, 1), (.small 17, 1), (.small 71, 1)], 1)],
  .step 596571043 2 [(.small 2, 1), (.small 3, 1), (.small 139, 1), (.step 715313 3 [(.small 2, 4), (.small 13, 1), (.small 19, 1), (.small 181, 1)], 1)],
  .step 596627443 2 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 2339 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1)], 1)]
]
private theorem block30_33 : Witnesses 42245 42309 := by
  exact certifyTable 42245 42309 data30_33 (by decide) (by decide) (by decide +kernel)

private def data30_34 : List PrimeTree := [
  .step 596683853 2 [(.small 2, 2), (.step 149170963 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 3011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 596740301 3 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 459031 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 107, 1)], 1)],
  .step 596796659 2 [(.small 2, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1), (.step 218287 5 [(.small 2, 1), (.small 3, 2), (.small 67, 1), (.small 181, 1)], 1)],
  .step 596853121 11 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.step 310861 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 157, 1)], 1)],
  .step 596909563 3 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 339539 2 [(.small 2, 1), (.step 169769 3 [(.small 2, 3), (.step 21221 2 [(.small 2, 2), (.small 5, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)], 1)],
  .step 596965937 3 [(.small 2, 4), (.small 7, 1), (.small 97, 1), (.step 54949 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 241, 1)], 1)],
  .step 597022411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 19900747 2 [(.small 2, 1), (.small 3, 2), (.small 37, 1), (.step 29881 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 83, 1)], 1)], 1)],
  .step 597078841 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 79, 1), (.step 62983 5 [(.small 2, 1), (.small 3, 2), (.step 3499 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 597135233 3 [(.small 2, 7), (.step 4665119 7 [(.small 2, 1), (.small 97, 1), (.small 139, 1), (.small 173, 1)], 1)],
  .step 597191701 14 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 284377 5 [(.small 2, 3), (.small 3, 1), (.small 17, 2), (.small 41, 1)], 1)],
  .step 597248087 5 [(.small 2, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 680237 2 [(.small 2, 2), (.small 173, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 597304649 3 [(.small 2, 3), (.small 29, 1), (.step 2574589 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 597361001 6 [(.small 2, 3), (.small 5, 3), (.step 597361 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 131, 1)], 1)],
  .step 597417529 13 [(.small 2, 3), (.small 3, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 87959 7 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.small 199, 1)], 1)],
  .step 597473869 2 [(.small 2, 2), (.small 3, 1), (.step 49789489 11 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.step 21169 13 [(.small 2, 4), (.small 3, 3), (.small 7, 2)], 1)], 1)],
  .step 597530359 3 [(.small 2, 1), (.small 3, 4), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1), (.step 1997 2 [(.small 2, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 597586831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 19919561 3 [(.small 2, 3), (.small 5, 1), (.step 497989 2 [(.small 2, 2), (.small 3, 4), (.small 29, 1), (.small 53, 1)], 1)], 1)],
  .step 597643229 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 96581 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 597699727 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 71, 1), (.step 107927 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 597756139 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.step 347129 3 [(.small 2, 3), (.step 43391 17 [(.small 2, 1), (.small 5, 1), (.step 4339 10 [(.small 2, 1), (.small 3, 2), (.small 241, 1)], 1)], 1)], 1)],
  .step 597812623 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 73, 1), (.small 127, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)],
  .step 597869071 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.step 223921 14 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 597925543 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)],
  .step 597982043 2 [(.small 2, 1), (.small 7, 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1), (.step 15583 5 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 53, 1)], 1)],
  .step 598038487 6 [(.small 2, 1), (.small 3, 1), (.small 257, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)],
  .step 598094993 3 [(.small 2, 4), (.small 11, 1), (.step 3398267 2 [(.small 2, 1), (.small 17, 1), (.small 127, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 598151537 3 [(.small 2, 4), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 38501 2 [(.small 2, 2), (.small 5, 3), (.small 7, 1), (.small 11, 1)], 1)],
  .step 598207933 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1), (.small 103, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)],
  .step 598264463 5 [(.small 2, 1), (.step 299132231 13 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 421313 3 [(.small 2, 6), (.small 29, 1), (.small 227, 1)], 1)], 1)],
  .step 598320911 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5439281 6 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 598377419 2 [(.small 2, 1), (.step 299188709 2 [(.small 2, 2), (.small 7, 2), (.small 13, 1), (.small 29, 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 598433897 3 [(.small 2, 3), (.step 74804237 2 [(.small 2, 2), (.small 13, 1), (.small 101, 1), (.step 14243 2 [(.small 2, 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)], 1)], 1)]
]
private theorem block30_34 : Witnesses 42309 42373 := by
  exact certifyTable 42309 42373 data30_34 (by decide) (by decide) (by decide +kernel)

private def data30_35 : List PrimeTree := [
  .step 598490441 6 [(.small 2, 3), (.small 5, 1), (.small 17, 1), (.step 880133 2 [(.small 2, 2), (.small 11, 1), (.small 83, 1), (.small 241, 1)], 1)],
  .step 598546901 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 855067 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 83, 1), (.small 101, 1)], 1)],
  .step 598603547 2 [(.small 2, 1), (.step 299301773 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 971759 17 [(.small 2, 1), (.small 131, 1), (.step 3709 2 [(.small 2, 2), (.small 3, 2), (.small 103, 1)], 1)], 1)], 1)],
  .step 598659883 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 126781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2113 5 [(.small 2, 6), (.small 3, 1), (.small 11, 1)], 1)], 1)],
  .step 598716413 2 [(.small 2, 2), (.small 7, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 46183 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 179, 1)], 1)],
  .step 598772899 2 [(.small 2, 1), (.small 3, 6), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 598829431 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 42743 7 [(.small 2, 1), (.small 7, 1), (.small 43, 1), (.small 71, 1)], 1)],
  .step 598885967 5 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.step 2251451 6 [(.small 2, 1), (.small 5, 2), (.small 37, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 598942459 2 [(.small 2, 1), (.small 3, 3), (.small 37, 1), (.step 299771 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 598999001 3 [(.small 2, 3), (.small 5, 3), (.step 598999 3 [(.small 2, 1), (.small 3, 1), (.step 99833 3 [(.small 2, 3), (.step 12479 23 [(.small 2, 1), (.small 17, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)], 1)],
  .step 599055491 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5445959 7 [(.small 2, 1), (.small 7, 2), (.small 61, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 599112083 2 [(.small 2, 1), (.step 13001 3 [(.small 2, 3), (.small 5, 3), (.small 13, 1)], 1), (.step 23041 11 [(.small 2, 9), (.small 3, 2), (.small 5, 1)], 1)],
  .step 599168539 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 67, 1), (.step 21601 7 [(.small 2, 5), (.small 3, 3), (.small 5, 2)], 1)],
  .step 599225087 5 [(.small 2, 1), (.small 29, 1), (.small 41, 1), (.small 67, 1), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)],
  .step 599281619 6 [(.small 2, 1), (.small 13, 1), (.small 179, 1), (.step 128767 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)], 1)],
  .step 599338189 2 [(.small 2, 2), (.small 3, 2), (.step 16648283 2 [(.small 2, 1), (.small 7, 1), (.step 1189163 2 [(.small 2, 1), (.small 13, 1), (.step 45737 3 [(.small 2, 3), (.step 5717 2 [(.small 2, 2), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 599394811 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 2854261 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 101, 1), (.small 157, 1)], 1)],
  .step 599451271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 61, 1), (.small 97, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)],
  .step 599507803 2 [(.small 2, 1), (.small 3, 2), (.small 229, 1), (.step 145441 11 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 101, 1)], 1)],
  .step 599564311 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1), (.small 181, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 599620921 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 4996841 6 [(.small 2, 3), (.small 5, 1), (.small 53, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 599677417 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1), (.small 59, 1), (.step 10859 2 [(.small 2, 1), (.small 61, 1), (.small 89, 1)], 1)],
  .step 599733977 3 [(.small 2, 3), (.small 89, 1), (.step 842323 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 10799 19 [(.small 2, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 599790551 31 [(.small 2, 1), (.small 5, 2), (.small 23, 1), (.step 521557 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 599847167 5 [(.small 2, 1), (.small 113, 1), (.small 131, 1), (.step 20261 2 [(.small 2, 2), (.small 5, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 599903659 2 [(.small 2, 1), (.small 3, 4), (.step 3703109 2 [(.small 2, 2), (.small 37, 1), (.small 131, 1), (.small 191, 1)], 1)],
  .step 599960213 2 [(.small 2, 2), (.small 53, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 8017 5 [(.small 2, 4), (.small 3, 1), (.small 167, 1)], 1)],
  .step 600016867 2 [(.small 2, 1), (.small 3, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 146417 3 [(.small 2, 4), (.step 9151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 61, 1)], 1)], 1)],
  .step 600073379 2 [(.small 2, 1), (.small 17, 1), (.step 17649217 5 [(.small 2, 6), (.small 3, 2), (.small 13, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 600129947 2 [(.small 2, 1), (.small 13, 1), (.small 59, 1), (.step 391219 2 [(.small 2, 1), (.small 3, 1), (.step 65203 2 [(.small 2, 1), (.small 3, 1), (.step 10867 2 [(.small 2, 1), (.small 3, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)], 1)], 1)],
  .step 600186563 2 [(.small 2, 1), (.small 103, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1), (.step 2467 2 [(.small 2, 1), (.small 3, 2), (.small 137, 1)], 1)],
  .step 600243139 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 3031531 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 101051 2 [(.small 2, 1), (.small 5, 2), (.small 43, 1), (.small 47, 1)], 1)], 1)]
]
private theorem block30_35 : Witnesses 42373 42437 := by
  exact certifyTable 42373 42437 data30_35 (by decide) (by decide) (by decide +kernel)

theorem window30part8 : Witnesses 42181 42437 := (combine (combine (combine block30_32 block30_33) block30_34) block30_35)
end Yamamura.Research.AdaptiveBandTwoCore
