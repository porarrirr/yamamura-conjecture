module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_64 : List PrimeTree := [
  .step 1234362581 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 53, 1), (.step 105863 5 [(.small 2, 1), (.small 41, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1234443689 3 [(.small 2, 3), (.step 154305461 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 406067 2 [(.small 2, 1), (.small 191, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)], 1)], 1)],
  .step 1234524923 2 [(.small 2, 1), (.step 617262461 2 [(.small 2, 2), (.small 5, 1), (.step 30863123 2 [(.small 2, 1), (.step 15431561 3 [(.small 2, 3), (.small 5, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1234605979 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.step 3609959 11 [(.small 2, 1), (.small 11, 1), (.step 164089 11 [(.small 2, 3), (.small 3, 2), (.small 43, 1), (.small 53, 1)], 1)], 1)],
  .step 1234687249 7 [(.small 2, 4), (.small 3, 2), (.step 2687 5 [(.small 2, 1), (.small 17, 1), (.small 79, 1)], 1), (.step 3191 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 1234768453 5 [(.small 2, 2), (.small 3, 1), (.small 193, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)],
  .step 1234849481 3 [(.small 2, 3), (.small 5, 1), (.small 41, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)],
  .step 1234930573 2 [(.small 2, 2), (.small 3, 2), (.small 193, 1), (.step 177739 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1235011727 5 [(.small 2, 1), (.small 13, 1), (.small 23, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)],
  .step 1235092933 2 [(.small 2, 2), (.small 3, 2), (.step 4999 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1), (.step 6863 5 [(.small 2, 1), (.small 47, 1), (.small 73, 1)], 1)],
  .step 1235174047 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1), (.small 181, 1), (.step 11261 2 [(.small 2, 2), (.small 5, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1235255243 2 [(.small 2, 1), (.small 13, 1), (.step 2657 3 [(.small 2, 5), (.small 83, 1)], 1), (.step 17881 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 149, 1)], 1)],
  .step 1235336423 5 [(.small 2, 1), (.small 31, 1), (.small 43, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)],
  .step 1235417621 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 3251099 2 [(.small 2, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 3557 2 [(.small 2, 2), (.small 7, 1), (.small 127, 1)], 1)], 1)],
  .step 1235498723 2 [(.small 2, 1), (.step 2687 5 [(.small 2, 1), (.small 17, 1), (.small 79, 1)], 1), (.step 229903 3 [(.small 2, 1), (.small 3, 1), (.step 38317 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 103, 1)], 1)], 1)],
  .step 1235579957 2 [(.small 2, 2), (.small 13, 2), (.small 19, 1), (.step 96199 3 [(.small 2, 1), (.small 3, 1), (.step 16033 5 [(.small 2, 5), (.small 3, 1), (.small 167, 1)], 1)], 1)],
  .step 1235661103 6 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 37, 1), (.small 113, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 1235742271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 61, 1), (.step 13781 7 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 53, 1)], 1)],
  .step 1235823443 5 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 67, 1), (.step 57283 2 [(.small 2, 1), (.small 3, 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)],
  .step 1235904689 3 [(.small 2, 4), (.step 77244043 2 [(.small 2, 1), (.small 3, 1), (.step 12874007 5 [(.small 2, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 9949 2 [(.small 2, 2), (.small 3, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1235985857 3 [(.small 2, 6), (.small 7, 1), (.step 2758897 5 [(.small 2, 4), (.small 3, 2), (.small 7, 2), (.small 17, 1), (.small 23, 1)], 1)],
  .step 1236067031 11 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.small 31, 2), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 1236148213 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 97, 1), (.small 151, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)],
  .step 1236229427 2 [(.small 2, 1), (.small 17, 1), (.step 36359689 13 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 199, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1236310613 2 [(.small 2, 2), (.small 211, 1), (.step 1464823 10 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 4787 2 [(.small 2, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1236391811 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 3631 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2)], 1)],
  .step 1236473047 17 [(.small 2, 1), (.small 3, 3), (.step 22897649 3 [(.small 2, 4), (.small 47, 1), (.step 30449 3 [(.small 2, 4), (.small 11, 1), (.small 173, 1)], 1)], 1)],
  .step 1236554237 2 [(.small 2, 2), (.small 53, 1), (.step 5832803 2 [(.small 2, 1), (.small 17, 1), (.step 171553 5 [(.small 2, 5), (.small 3, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 1236635447 5 [(.small 2, 1), (.small 31, 1), (.step 19945733 2 [(.small 2, 2), (.small 233, 1), (.step 21401 3 [(.small 2, 3), (.small 5, 2), (.small 107, 1)], 1)], 1)],
  .step 1236716659 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.small 251, 1), (.step 9439 22 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 13, 1)], 1)],
  .step 1236797867 2 [(.small 2, 1), (.step 618398933 2 [(.small 2, 2), (.step 154599733 6 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 19, 1), (.small 47, 1), (.small 229, 1)], 1)], 1)],
  .step 1236879079 3 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)]
]
private theorem block31_64 : Witnesses 60853 60917 := by
  exact certifyTable 60853 60917 data31_64 (by decide) (by decide) (by decide +kernel)

private def data31_65 : List PrimeTree := [
  .step 1236960323 2 [(.small 2, 1), (.small 13, 1), (.small 53, 1), (.step 897649 19 [(.small 2, 4), (.small 3, 1), (.step 18701 2 [(.small 2, 2), (.small 5, 2), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 1237041541 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 3733 2 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1237122823 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 61, 1), (.step 260009 3 [(.small 2, 3), (.small 7, 1), (.step 4643 5 [(.small 2, 1), (.small 11, 1), (.small 211, 1)], 1)], 1)],
  .step 1237203991 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 79, 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1237285219 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 15862631 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 226609 7 [(.small 2, 4), (.small 3, 1), (.step 4721 6 [(.small 2, 4), (.small 5, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 1237366447 3 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 343141 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 1237447709 2 [(.small 2, 2), (.small 7, 1), (.small 31, 1), (.small 61, 1), (.step 23371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 1237528979 6 [(.small 2, 1), (.small 7, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1), (.step 26633 3 [(.small 2, 3), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1)],
  .step 1237610173 5 [(.small 2, 2), (.small 3, 1), (.small 73, 1), (.step 1412797 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.small 139, 1)], 1)],
  .step 1237691459 2 [(.small 2, 1), (.step 618845729 3 [(.small 2, 5), (.small 23, 1), (.step 840823 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)], 1)], 1)],
  .step 1237772677 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1), (.step 7727 5 [(.small 2, 1), (.step 3863 5 [(.small 2, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 1237853921 3 [(.small 2, 5), (.small 5, 1), (.step 7736587 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 71, 1), (.small 127, 1)], 1)],
  .step 1237935169 17 [(.small 2, 6), (.small 3, 2), (.small 59, 1), (.small 73, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)],
  .step 1238016457 5 [(.small 2, 3), (.small 3, 2), (.step 17194673 3 [(.small 2, 4), (.small 11, 1), (.small 151, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 1238097683 2 [(.small 2, 1), (.small 23, 1), (.small 173, 1), (.step 155579 2 [(.small 2, 1), (.small 107, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1238178971 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 163, 1), (.step 108517 5 [(.small 2, 2), (.small 3, 1), (.step 9043 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 137, 1)], 1)], 1)],
  .step 1238260211 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.step 592469 2 [(.small 2, 2), (.small 73, 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)], 1)],
  .step 1238341471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 1423381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 3389 3 [(.small 2, 2), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 1238422763 2 [(.small 2, 1), (.step 619211381 2 [(.small 2, 2), (.small 5, 1), (.step 30960569 3 [(.small 2, 3), (.small 31, 1), (.small 127, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 1238504063 5 [(.small 2, 1), (.step 619252031 23 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 43, 1), (.step 84713 3 [(.small 2, 3), (.step 10589 2 [(.small 2, 2), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 1238585317 2 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.small 113, 1), (.step 13633 5 [(.small 2, 6), (.small 3, 1), (.small 71, 1)], 1)],
  .step 1238666579 2 [(.small 2, 1), (.small 89, 1), (.step 6958801 7 [(.small 2, 4), (.small 3, 2), (.small 5, 2), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 1238747849 3 [(.small 2, 3), (.small 13, 1), (.small 31, 1), (.step 384227 2 [(.small 2, 1), (.step 192113 3 [(.small 2, 4), (.step 12007 13 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1238829131 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 31, 1), (.step 51899 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1238910419 2 [(.small 2, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)],
  .step 1238991701 2 [(.small 2, 2), (.small 5, 2), (.step 12389917 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.small 23, 1), (.small 53, 1)], 1)],
  .step 1239073103 5 [(.small 2, 1), (.small 199, 1), (.step 3113249 3 [(.small 2, 5), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1239154321 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 151, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 1239235603 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 31, 1), (.step 605687 5 [(.small 2, 1), (.step 302843 2 [(.small 2, 1), (.small 53, 1), (.step 2857 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1239316913 3 [(.small 2, 4), (.small 23, 1), (.small 73, 1), (.step 46133 2 [(.small 2, 2), (.small 19, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1239398189 2 [(.small 2, 2), (.small 7, 1), (.step 44264221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 2), (.small 13, 1), (.small 67, 1)], 1)],
  .step 1239479509 2 [(.small 2, 2), (.small 3, 1), (.step 103289959 3 [(.small 2, 1), (.small 3, 3), (.small 61, 1), (.step 31357 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 67, 1)], 1)], 1)]
]
private theorem block31_65 : Witnesses 60917 60981 := by
  exact certifyTable 60917 60981 data31_65 (by decide) (by decide) (by decide +kernel)

private def data31_66 : List PrimeTree := [
  .step 1239560807 5 [(.small 2, 1), (.small 11, 1), (.step 56343673 20 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.step 10163 2 [(.small 2, 1), (.step 5081 3 [(.small 2, 3), (.small 5, 1), (.small 127, 1)], 1)], 1)], 1)],
  .step 1239642119 7 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.step 228127 5 [(.small 2, 1), (.small 3, 1), (.small 193, 1), (.small 197, 1)], 1)],
  .step 1239723427 2 [(.small 2, 1), (.small 3, 1), (.step 206620571 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 1589389 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 6971 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 1239804743 10 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 2450207 5 [(.small 2, 1), (.small 11, 1), (.step 111373 2 [(.small 2, 2), (.small 3, 1), (.step 9281 3 [(.small 2, 6), (.small 5, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1239886073 3 [(.small 2, 3), (.step 2011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1), (.step 77069 2 [(.small 2, 2), (.step 19267 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 19, 1)], 1)], 1)],
  .step 1239967411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 79, 1), (.step 47563 2 [(.small 2, 1), (.small 3, 1), (.step 7927 3 [(.small 2, 1), (.small 3, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1240048793 3 [(.small 2, 3), (.small 43, 1), (.step 3604793 3 [(.small 2, 3), (.step 450599 7 [(.small 2, 1), (.step 225299 2 [(.small 2, 1), (.small 127, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1240130011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 5905381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 67, 1), (.small 113, 1)], 1)],
  .step 1240211363 2 [(.small 2, 1), (.small 13, 1), (.small 37, 1), (.small 79, 1), (.step 16319 7 [(.small 2, 1), (.small 41, 1), (.small 199, 1)], 1)],
  .step 1240292723 2 [(.small 2, 1), (.small 41, 1), (.step 15125521 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 31, 1), (.small 107, 1)], 1)],
  .step 1240374041 3 [(.small 2, 3), (.small 5, 1), (.step 31009351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 61, 1), (.step 3389 3 [(.small 2, 2), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 1240455373 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 13781 7 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 53, 1)], 1)],
  .step 1240536749 2 [(.small 2, 2), (.small 11, 1), (.small 61, 2), (.step 7577 3 [(.small 2, 3), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 1240618037 3 [(.small 2, 2), (.small 7, 1), (.step 44307787 2 [(.small 2, 1), (.small 3, 1), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1), (.step 3389 3 [(.small 2, 2), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 1240699363 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 96223 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.small 79, 1)], 1)],
  .step 1240780759 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 1240862069 2 [(.small 2, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 937207 3 [(.small 2, 1), (.small 3, 2), (.step 52067 2 [(.small 2, 1), (.small 7, 1), (.step 3719 7 [(.small 2, 1), (.small 11, 1), (.small 13, 2)], 1)], 1)], 1)],
  .step 1240943471 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 9545719 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 17483 2 [(.small 2, 1), (.step 8741 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1241024783 5 [(.small 2, 1), (.small 29, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 69697 5 [(.small 2, 6), (.small 3, 2), (.small 11, 2)], 1)],
  .step 1241106149 2 [(.small 2, 2), (.small 17, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1), (.step 20123 2 [(.small 2, 1), (.step 10061 3 [(.small 2, 2), (.small 5, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 1241187491 2 [(.small 2, 1), (.small 5, 1), (.step 124118749 6 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 113, 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 1241268869 2 [(.small 2, 2), (.small 7, 1), (.small 199, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)],
  .step 1241350211 2 [(.small 2, 1), (.small 5, 1), (.step 124135021 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 113, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1241431589 2 [(.small 2, 2), (.small 179, 1), (.step 1733843 2 [(.small 2, 1), (.small 11, 1), (.small 53, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 1241512999 6 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 23, 1), (.small 149, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)],
  .step 1241594327 5 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1241675717 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1), (.step 629653 2 [(.small 2, 2), (.small 3, 1), (.small 137, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 1241757133 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1343893 7 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 10181 2 [(.small 2, 2), (.small 5, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1241838467 2 [(.small 2, 1), (.small 11, 1), (.small 181, 2), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 1241919863 5 [(.small 2, 1), (.small 61, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1), (.step 5807 5 [(.small 2, 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1242001231 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.step 465169 7 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1242082631 17 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 47, 1), (.step 139091 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)]
]
private theorem block31_66 : Witnesses 60981 61045 := by
  exact certifyTable 60981 61045 data31_66 (by decide) (by decide) (by decide +kernel)

private def data31_67 : List PrimeTree := [
  .step 1242164069 2 [(.small 2, 2), (.step 8837 2 [(.small 2, 2), (.small 47, 2)], 1), (.step 35141 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 251, 1)], 1)],
  .step 1242245443 3 [(.small 2, 1), (.small 3, 1), (.step 207040907 2 [(.small 2, 1), (.step 4657 15 [(.small 2, 4), (.small 3, 1), (.small 97, 1)], 1), (.step 22229 2 [(.small 2, 2), (.step 5557 2 [(.small 2, 2), (.small 3, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 1242326851 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 17, 1), (.step 487187 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 23, 1), (.small 89, 1)], 1)],
  .step 1242408217 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 7395287 5 [(.small 2, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 8783 5 [(.small 2, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 1242489701 2 [(.small 2, 2), (.small 5, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 20269 2 [(.small 2, 2), (.small 3, 2), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1242571049 3 [(.small 2, 3), (.small 127, 1), (.step 1223003 2 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 2417 3 [(.small 2, 4), (.small 151, 1)], 1)], 1)],
  .step 1242652427 2 [(.small 2, 1), (.small 173, 1), (.step 3591481 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 173, 2)], 1)],
  .step 1242733867 7 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 18829301 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 37, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1242815293 2 [(.small 2, 2), (.small 3, 3), (.step 3323 2 [(.small 2, 1), (.small 11, 1), (.small 151, 1)], 1), (.step 3463 3 [(.small 2, 1), (.small 3, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 1242896689 7 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.small 199, 1), (.step 3943 3 [(.small 2, 1), (.small 3, 3), (.small 73, 1)], 1)],
  .step 1242978109 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 229, 1), (.step 14591 11 [(.small 2, 1), (.small 5, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)],
  .step 1243059563 2 [(.small 2, 1), (.small 53, 1), (.step 11726977 5 [(.small 2, 7), (.small 3, 1), (.step 30539 2 [(.small 2, 1), (.step 15269 2 [(.small 2, 2), (.small 11, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)], 1)],
  .step 1243140923 2 [(.small 2, 1), (.small 43, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1), (.step 9721 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1)], 1)],
  .step 1243222361 6 [(.small 2, 3), (.small 5, 1), (.small 103, 1), (.step 301753 10 [(.small 2, 3), (.small 3, 3), (.small 11, 1), (.small 127, 1)], 1)],
  .step 1243303783 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 29602471 17 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 986749 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1243385239 3 [(.small 2, 1), (.small 3, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1), (.step 278911 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 1243466879 7 [(.small 2, 1), (.small 71, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1), (.step 5881 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 1243548109 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 3140273 3 [(.small 2, 4), (.small 41, 1), (.step 4787 2 [(.small 2, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1243629731 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 59, 1), (.step 17713 7 [(.small 2, 4), (.small 3, 3), (.small 41, 1)], 1)],
  .step 1243710971 22 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 37, 1), (.small 101, 1), (.step 1447 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1)], 1)],
  .step 1243792439 7 [(.small 2, 1), (.small 7, 1), (.step 6491 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 59, 1)], 1), (.step 13687 3 [(.small 2, 1), (.small 3, 1), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1243873859 2 [(.small 2, 1), (.small 29, 1), (.step 21446101 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.small 13, 2), (.small 47, 1)], 1)],
  .step 1243955347 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 10911889 11 [(.small 2, 4), (.small 3, 3), (.small 13, 1), (.small 29, 1), (.small 67, 1)], 1)],
  .step 1244036813 2 [(.small 2, 2), (.small 17, 1), (.step 18294659 2 [(.small 2, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 15271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1244118287 5 [(.small 2, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 4013 2 [(.small 2, 2), (.small 17, 1), (.small 59, 1)], 1)],
  .step 1244199767 5 [(.small 2, 1), (.small 23, 1), (.small 149, 1), (.small 167, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 1244281147 5 [(.small 2, 1), (.small 3, 1), (.step 207380191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 37, 1), (.step 8123 2 [(.small 2, 1), (.small 31, 1), (.small 131, 1)], 1)], 1)],
  .step 1244362627 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 17099 2 [(.small 2, 1), (.small 83, 1), (.small 103, 1)], 1)],
  .step 1244444111 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.step 1367521 17 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 1244525573 2 [(.small 2, 2), (.small 83, 1), (.step 3748571 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 53551 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 1244607011 2 [(.small 2, 1), (.small 5, 1), (.step 124460701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 47, 1), (.small 97, 1)], 1)],
  .step 1244688551 13 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 3556253 2 [(.small 2, 2), (.small 7, 1), (.small 107, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)]
]
private theorem block31_67 : Witnesses 61045 61109 := by
  exact certifyTable 61045 61109 data31_67 (by decide) (by decide) (by decide +kernel)

theorem window31part16 : Witnesses 60853 61109 := (combine (combine (combine block31_64 block31_65) block31_66) block31_67)
end Yamamura.Research.AdaptiveBandTwoCore
