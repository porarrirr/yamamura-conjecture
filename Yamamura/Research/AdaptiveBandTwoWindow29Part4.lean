module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_16 : List PrimeTree := [
  .step 288178879 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3694601 3 [(.small 2, 3), (.small 5, 2), (.small 7, 2), (.small 13, 1), (.small 29, 1)], 1)],
  .step 288218027 2 [(.small 2, 1), (.small 113, 1), (.small 229, 1), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1)],
  .step 288257267 2 [(.small 2, 1), (.small 11, 1), (.step 13102603 2 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 37013 2 [(.small 2, 2), (.small 19, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 288296473 10 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 288335669 2 [(.small 2, 2), (.step 72083917 2 [(.small 2, 2), (.small 3, 2), (.step 2002331 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 109, 1), (.small 167, 1)], 1)], 1)],
  .step 288374917 5 [(.small 2, 2), (.small 3, 1), (.step 24031243 2 [(.small 2, 1), (.small 3, 5), (.small 197, 1), (.small 251, 1)], 1)],
  .step 288414143 5 [(.small 2, 1), (.small 31, 1), (.step 4651841 3 [(.small 2, 6), (.small 5, 1), (.step 14537 3 [(.small 2, 3), (.small 23, 1), (.small 79, 1)], 1)], 1)],
  .step 288453311 11 [(.small 2, 1), (.small 5, 1), (.small 197, 1), (.step 146423 5 [(.small 2, 1), (.small 179, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 288492527 5 [(.small 2, 1), (.small 7, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 54371 6 [(.small 2, 1), (.small 5, 1), (.step 5437 5 [(.small 2, 2), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 288531773 2 [(.small 2, 2), (.small 37, 1), (.step 1949539 7 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.step 4451 2 [(.small 2, 1), (.small 5, 2), (.small 89, 1)], 1)], 1)],
  .step 288571001 3 [(.small 2, 3), (.small 5, 3), (.step 288571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9619 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 229, 1)], 1)], 1)],
  .step 288610213 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 37, 1), (.step 59093 3 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 79, 1)], 1)],
  .step 288649457 3 [(.small 2, 4), (.step 18040591 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 109, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 288688759 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 1023719 7 [(.small 2, 1), (.step 511859 2 [(.small 2, 1), (.small 37, 1), (.step 6917 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 288727927 3 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.step 540689 3 [(.small 2, 4), (.small 47, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 288767207 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.small 113, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)],
  .step 288806467 2 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.step 284819 2 [(.small 2, 1), (.small 17, 1), (.step 8377 5 [(.small 2, 3), (.small 3, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 288845701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1), (.step 6733 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 17, 1)], 1)],
  .step 288885193 5 [(.small 2, 3), (.small 3, 1), (.small 53, 1), (.step 227111 11 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)], 1)],
  .step 288924191 17 [(.small 2, 1), (.small 5, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 38167 3 [(.small 2, 1), (.small 3, 1), (.step 6361 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 288963439 7 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 2534767 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 32497 7 [(.small 2, 4), (.small 3, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)], 1)],
  .step 289002683 2 [(.small 2, 1), (.small 23, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1), (.step 7331 2 [(.small 2, 1), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 289041983 5 [(.small 2, 1), (.step 144520991 23 [(.small 2, 1), (.small 5, 1), (.step 2797 2 [(.small 2, 2), (.small 3, 1), (.small 233, 1)], 1), (.step 5167 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 289081339 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 29, 1), (.step 18257 5 [(.small 2, 4), (.small 7, 1), (.small 163, 1)], 1)],
  .step 289120483 2 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.step 109267 2 [(.small 2, 1), (.small 3, 1), (.step 18211 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 289159867 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1), (.small 191, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)],
  .step 289199011 14 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 2), (.step 18223 3 [(.small 2, 1), (.small 3, 1), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 289238293 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1), (.small 193, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)],
  .step 289277579 2 [(.small 2, 1), (.small 23, 1), (.step 6288643 3 [(.small 2, 1), (.small 3, 2), (.step 349369 7 [(.small 2, 3), (.small 3, 1), (.step 14557 2 [(.small 2, 2), (.small 3, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)], 1)],
  .step 289316849 3 [(.small 2, 4), (.step 18082303 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 289356143 5 [(.small 2, 1), (.small 29, 2), (.step 172031 19 [(.small 2, 1), (.small 5, 1), (.step 17203 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 61, 1)], 1)], 1)],
  .step 289395487 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1), (.small 113, 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1)]
]
private theorem block29_16 : Witnesses 29403 29467 := by
  exact certifyTable 29403 29467 data29_16 (by decide) (by decide) (by decide +kernel)

private def data29_17 : List PrimeTree := [
  .step 289434781 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 73, 1), (.step 22027 3 [(.small 2, 1), (.small 3, 1), (.step 3671 13 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 289473991 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 742241 3 [(.small 2, 5), (.small 5, 1), (.step 4639 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 289513297 5 [(.small 2, 4), (.small 3, 2), (.small 83, 1), (.step 24223 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 289552633 10 [(.small 2, 3), (.small 3, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 9133 6 [(.small 2, 2), (.small 3, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 289591909 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1), (.step 126349 2 [(.small 2, 2), (.small 3, 1), (.step 10529 3 [(.small 2, 5), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 289631179 10 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.step 554849 3 [(.small 2, 5), (.small 7, 1), (.step 2477 2 [(.small 2, 2), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 289670539 2 [(.small 2, 1), (.small 3, 1), (.step 48278423 5 [(.small 2, 1), (.small 43, 1), (.step 561377 3 [(.small 2, 5), (.small 53, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 289709807 5 [(.small 2, 1), (.step 144854903 5 [(.small 2, 1), (.step 8011 14 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 89, 1)], 1), (.step 9041 3 [(.small 2, 4), (.small 5, 1), (.small 113, 1)], 1)], 1)],
  .step 289749113 3 [(.small 2, 3), (.small 89, 1), (.step 406951 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 2713 5 [(.small 2, 3), (.small 3, 1), (.small 113, 1)], 1)], 1)],
  .step 289788487 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 6599 13 [(.small 2, 1), (.step 3299 2 [(.small 2, 1), (.small 17, 1), (.small 97, 1)], 1)], 1)],
  .step 289827757 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1), (.step 171293 5 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 229, 1)], 1)],
  .step 289867103 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 37, 1), (.step 32917 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 211, 1)], 1)],
  .step 289906363 2 [(.small 2, 1), (.small 3, 2), (.step 16105909 2 [(.small 2, 2), (.small 3, 1), (.small 7, 4), (.small 13, 1), (.small 43, 1)], 1)],
  .step 289945687 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1178641 11 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 289985083 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2842991 13 [(.small 2, 1), (.small 5, 1), (.small 107, 1), (.step 2657 3 [(.small 2, 5), (.small 83, 1)], 1)], 1)],
  .step 290024347 2 [(.small 2, 1), (.small 3, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1), (.step 37097 3 [(.small 2, 3), (.step 4637 2 [(.small 2, 2), (.small 19, 1), (.small 61, 1)], 1)], 1)],
  .step 290063689 7 [(.small 2, 3), (.small 3, 1), (.step 12085987 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 149, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 290103029 2 [(.small 2, 2), (.small 17, 1), (.step 4266221 14 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 290142367 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 4733 5 [(.small 2, 2), (.small 7, 1), (.small 13, 2)], 1)],
  .step 290181707 2 [(.small 2, 1), (.small 59, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)],
  .step 290221027 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 183917 2 [(.small 2, 2), (.step 45979 2 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.small 97, 1)], 1)], 1)],
  .step 290260381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)],
  .step 290299739 2 [(.small 2, 1), (.step 145149869 2 [(.small 2, 2), (.step 36287467 2 [(.small 2, 1), (.small 3, 1), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1), (.step 4663 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 290339083 2 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 290378437 2 [(.small 2, 2), (.small 3, 1), (.small 151, 1), (.step 160253 2 [(.small 2, 2), (.step 40063 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 290417819 2 [(.small 2, 1), (.step 145208909 3 [(.small 2, 2), (.small 13, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 6361 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 290457151 19 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 1936381 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 290496487 13 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 300721 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 179, 1)], 1)],
  .step 290535913 11 [(.small 2, 3), (.small 3, 2), (.small 73, 1), (.small 167, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 290575231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 880531 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 290614607 5 [(.small 2, 1), (.small 73, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 3989 2 [(.small 2, 2), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 290654033 3 [(.small 2, 4), (.small 17, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)]
]
private theorem block29_17 : Witnesses 29467 29531 := by
  exact certifyTable 29467 29531 data29_17 (by decide) (by decide) (by decide +kernel)

private def data29_18 : List PrimeTree := [
  .step 290693357 2 [(.small 2, 2), (.step 72673339 2 [(.small 2, 1), (.small 3, 1), (.small 101, 1), (.step 119923 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.small 79, 1)], 1)], 1)],
  .step 290732713 10 [(.small 2, 3), (.small 3, 1), (.step 12113863 5 [(.small 2, 1), (.small 3, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 3691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 290772203 2 [(.small 2, 1), (.small 7, 1), (.step 20769443 5 [(.small 2, 1), (.small 31, 1), (.step 334991 17 [(.small 2, 1), (.small 5, 1), (.small 139, 1), (.small 241, 1)], 1)], 1)],
  .step 290811467 2 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 281249 3 [(.small 2, 5), (.small 11, 1), (.small 17, 1), (.small 47, 1)], 1)],
  .step 290850877 13 [(.small 2, 2), (.small 3, 2), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1), (.step 3499 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)],
  .step 290890253 2 [(.small 2, 2), (.step 72722563 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 233, 1), (.step 4729 17 [(.small 2, 3), (.small 3, 1), (.small 197, 1)], 1)], 1)],
  .step 290929643 2 [(.small 2, 1), (.small 199, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)],
  .step 290969017 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 932593 10 [(.small 2, 4), (.small 3, 1), (.step 19429 6 [(.small 2, 2), (.small 3, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)], 1)],
  .step 291008453 2 [(.small 2, 2), (.small 7, 2), (.step 1484737 15 [(.small 2, 6), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 37, 1)], 1)],
  .step 291047843 2 [(.small 2, 1), (.small 23, 1), (.step 6327127 6 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.step 9013 5 [(.small 2, 2), (.small 3, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)], 1)],
  .step 291087257 3 [(.small 2, 3), (.step 36385907 2 [(.small 2, 1), (.step 18192953 3 [(.small 2, 3), (.small 193, 1), (.step 11783 5 [(.small 2, 1), (.small 43, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 291126653 2 [(.small 2, 2), (.small 199, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)],
  .step 291166019 6 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 291205423 5 [(.small 2, 1), (.small 3, 3), (.small 101, 1), (.small 107, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)],
  .step 291244847 5 [(.small 2, 1), (.small 67, 1), (.small 89, 1), (.step 24421 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 291284291 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 53, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)],
  .step 291323671 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 3187 2 [(.small 2, 1), (.small 3, 3), (.small 59, 1)], 1)],
  .step 291363091 21 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9712103 5 [(.small 2, 1), (.small 79, 1), (.step 61469 2 [(.small 2, 2), (.small 11, 2), (.small 127, 1)], 1)], 1)],
  .step 291402523 2 [(.small 2, 1), (.small 3, 4), (.step 1798781 2 [(.small 2, 2), (.small 5, 1), (.step 89939 2 [(.small 2, 1), (.small 193, 1), (.small 233, 1)], 1)], 1)],
  .step 291441961 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 43, 1), (.small 67, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 291481453 2 [(.small 2, 2), (.small 3, 2), (.small 179, 1), (.step 45233 3 [(.small 2, 4), (.small 11, 1), (.small 257, 1)], 1)],
  .step 291520909 10 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 43, 1), (.step 26903 5 [(.small 2, 1), (.step 13451 2 [(.small 2, 1), (.small 5, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 291560233 5 [(.small 2, 3), (.small 3, 1), (.step 12148343 5 [(.small 2, 1), (.small 31, 1), (.small 53, 1), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 291599677 5 [(.small 2, 2), (.small 3, 4), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)],
  .step 291639083 2 [(.small 2, 1), (.small 7, 2), (.step 2975909 2 [(.small 2, 2), (.small 13, 1), (.small 151, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 291678547 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 151, 1), (.step 7487 5 [(.small 2, 1), (.small 19, 1), (.small 197, 1)], 1)],
  .step 291717971 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 89, 1), (.step 14251 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 19, 1)], 1)],
  .step 291757439 14 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)],
  .step 291796861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)],
  .step 291836323 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.small 67, 1), (.step 3967 6 [(.small 2, 1), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 291875833 5 [(.small 2, 3), (.small 3, 3), (.small 37, 1), (.small 59, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)],
  .step 291915223 3 [(.small 2, 1), (.small 3, 1), (.small 71, 1), (.step 685247 5 [(.small 2, 1), (.small 79, 1), (.step 4337 3 [(.small 2, 4), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)]
]
private theorem block29_18 : Witnesses 29531 29595 := by
  exact certifyTable 29531 29595 data29_18 (by decide) (by decide) (by decide +kernel)

private def data29_19 : List PrimeTree := [
  .step 291954713 3 [(.small 2, 3), (.small 7, 1), (.small 127, 1), (.step 41051 2 [(.small 2, 1), (.small 5, 2), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 291994141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 4866569 3 [(.small 2, 3), (.small 7, 1), (.small 43, 2), (.small 47, 1)], 1)],
  .step 292033613 2 [(.small 2, 2), (.small 13, 1), (.small 79, 1), (.step 71089 11 [(.small 2, 4), (.small 3, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 292073077 2 [(.small 2, 2), (.small 3, 2), (.small 127, 1), (.small 193, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 292112543 5 [(.small 2, 1), (.step 146056271 11 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.step 247553 3 [(.small 2, 8), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 292152041 6 [(.small 2, 3), (.small 5, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 21673 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 43, 1)], 1)],
  .step 292191583 3 [(.small 2, 1), (.small 3, 1), (.small 197, 1), (.step 247201 7 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 103, 1)], 1)],
  .step 292230979 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3746551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 24977 3 [(.small 2, 4), (.small 7, 1), (.small 223, 1)], 1)], 1)],
  .step 292270481 3 [(.small 2, 4), (.small 5, 1), (.small 31, 1), (.step 117851 2 [(.small 2, 1), (.small 5, 2), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 292309949 2 [(.small 2, 2), (.small 7, 1), (.step 10439641 37 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 47, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 292349429 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 127, 1), (.step 4327 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 103, 1)], 1)],
  .step 292388953 7 [(.small 2, 3), (.small 3, 1), (.step 12182873 3 [(.small 2, 3), (.small 13, 2), (.step 9011 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 53, 1)], 1)], 1)],
  .step 292428439 6 [(.small 2, 1), (.small 3, 1), (.step 48738073 5 [(.small 2, 3), (.small 3, 1), (.small 107, 1), (.step 18979 2 [(.small 2, 1), (.small 3, 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 292467911 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 4178113 5 [(.small 2, 6), (.small 3, 1), (.small 47, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 292507381 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 97, 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 292546889 3 [(.small 2, 3), (.small 43, 1), (.step 850427 2 [(.small 2, 1), (.small 59, 1), (.step 7207 3 [(.small 2, 1), (.small 3, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)], 1)],
  .step 292586407 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 191, 1), (.step 36473 3 [(.small 2, 3), (.small 47, 1), (.small 97, 1)], 1)],
  .step 292625887 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 2), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)],
  .step 292665413 2 [(.small 2, 2), (.small 13, 2), (.small 37, 1), (.step 11701 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 292704941 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 292744433 3 [(.small 2, 4), (.step 18296527 5 [(.small 2, 1), (.small 3, 1), (.step 3049421 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 83, 1), (.small 167, 1)], 1)], 1)],
  .step 292783991 13 [(.small 2, 1), (.small 5, 1), (.small 43, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 292823561 3 [(.small 2, 3), (.small 5, 1), (.step 7320589 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 31, 1), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1)], 1)],
  .step 292862971 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3254033 3 [(.small 2, 4), (.small 29, 1), (.step 7013 2 [(.small 2, 2), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 292902509 3 [(.small 2, 2), (.small 31, 1), (.small 37, 1), (.step 63841 17 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)],
  .step 292942049 3 [(.small 2, 5), (.small 7, 1), (.small 41, 1), (.small 167, 1), (.small 191, 1)],
  .step 292981561 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 293021101 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 53, 1), (.step 6143 5 [(.small 2, 1), (.small 37, 1), (.small 83, 1)], 1)],
  .step 293060723 5 [(.small 2, 1), (.small 17, 1), (.step 8619433 15 [(.small 2, 3), (.small 3, 1), (.step 359143 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 293100161 3 [(.small 2, 7), (.small 5, 1), (.small 157, 1), (.step 2917 5 [(.small 2, 2), (.small 3, 6)], 1)],
  .step 293139703 21 [(.small 2, 1), (.small 3, 3), (.step 5428513 5 [(.small 2, 5), (.small 3, 3), (.small 61, 1), (.small 103, 1)], 1)],
  .step 293179247 5 [(.small 2, 1), (.small 17, 1), (.small 43, 1), (.small 127, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)]
]
private theorem block29_19 : Witnesses 29595 29659 := by
  exact certifyTable 29595 29659 data29_19 (by decide) (by decide) (by decide +kernel)

theorem window29part4 : Witnesses 29403 29659 := (combine (combine (combine block29_16 block29_17) block29_18) block29_19)
end Yamamura.Research.AdaptiveBandTwoCore
