module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_0 : List PrimeTree := [
  .step 134228167 5 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.step 306457 10 [(.small 2, 3), (.small 3, 1), (.small 113, 2)], 1)],
  .step 134255021 3 [(.small 2, 2), (.small 5, 1), (.step 6712751 11 [(.small 2, 1), (.small 5, 3), (.small 11, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 134281709 2 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 31, 1), (.step 5791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 193, 1)], 1)],
  .step 134308459 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.step 122321 6 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 139, 1)], 1)],
  .step 134335247 5 [(.small 2, 1), (.step 67167623 5 [(.small 2, 1), (.small 19, 1), (.step 1767569 3 [(.small 2, 4), (.small 11, 3), (.small 83, 1)], 1)], 1)],
  .step 134361991 7 [(.small 2, 1), (.small 3, 6), (.small 5, 1), (.small 7, 1), (.step 2633 3 [(.small 2, 3), (.small 7, 1), (.small 47, 1)], 1)],
  .step 134388781 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 137, 1), (.step 16349 2 [(.small 2, 2), (.small 61, 1), (.small 67, 1)], 1)],
  .step 134415529 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 430819 2 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 134442299 2 [(.small 2, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 104543 5 [(.small 2, 1), (.small 167, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 134469149 2 [(.small 2, 2), (.small 11, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 10799 19 [(.small 2, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 134495899 10 [(.small 2, 1), (.small 3, 1), (.step 22415983 3 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 11287 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 134522693 2 [(.small 2, 2), (.small 53, 1), (.step 634541 3 [(.small 2, 2), (.small 5, 1), (.step 31727 5 [(.small 2, 1), (.small 29, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 134549479 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 355951 7 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 113, 1)], 1)],
  .step 134576237 2 [(.small 2, 2), (.step 33644059 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 2377 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1)], 1)], 1)],
  .step 134603033 3 [(.small 2, 3), (.step 16825379 2 [(.small 2, 1), (.small 131, 1), (.small 149, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 134629837 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)],
  .step 134656619 2 [(.small 2, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 129229 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.small 89, 1)], 1)],
  .step 134683403 2 [(.small 2, 1), (.small 7, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 14869 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 59, 1)], 1)],
  .step 134710231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 134737021 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 11, 1), (.step 7561 13 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)],
  .step 134763821 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 217361 6 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 134790653 2 [(.small 2, 2), (.step 33697663 3 [(.small 2, 1), (.small 3, 1), (.step 5616277 5 [(.small 2, 2), (.small 3, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)], 1)],
  .step 134817509 3 [(.small 2, 2), (.small 7, 1), (.step 4814911 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 134844263 5 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 418771 11 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 134871097 5 [(.small 2, 3), (.small 3, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 4799 7 [(.small 2, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)],
  .step 134897909 2 [(.small 2, 2), (.small 29, 1), (.small 83, 1), (.step 14011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 134924723 2 [(.small 2, 1), (.step 67462361 13 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 134951573 2 [(.small 2, 2), (.small 7, 1), (.small 223, 1), (.step 21613 2 [(.small 2, 2), (.small 3, 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1)], 1)],
  .step 134978423 5 [(.small 2, 1), (.step 67489211 2 [(.small 2, 1), (.small 5, 1), (.small 101, 1), (.step 66821 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 257, 1)], 1)], 1)],
  .step 135005219 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1), (.step 35509 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 135032113 5 [(.small 2, 4), (.small 3, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 2833 5 [(.small 2, 4), (.small 3, 1), (.small 59, 1)], 1)],
  .step 135058919 7 [(.small 2, 1), (.small 47, 1), (.step 1436797 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)]
]
private theorem block28_0 : Witnesses 20067 20131 := by
  exact certifyTable 20067 20131 data28_0 (by decide) (by decide) (by decide +kernel)

private def data28_1 : List PrimeTree := [
  .step 135085729 17 [(.small 2, 5), (.small 3, 1), (.step 1407143 5 [(.small 2, 1), (.small 11, 1), (.small 167, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 135112643 2 [(.small 2, 1), (.small 7, 1), (.small 199, 1), (.step 48497 3 [(.small 2, 4), (.small 7, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 135139427 2 [(.small 2, 1), (.small 17, 1), (.step 3974689 7 [(.small 2, 5), (.small 3, 2), (.small 37, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 135166259 2 [(.small 2, 1), (.small 41, 1), (.small 89, 1), (.step 18521 3 [(.small 2, 3), (.small 5, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 135193111 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 346649 3 [(.small 2, 3), (.step 43331 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 135219977 3 [(.small 2, 3), (.small 59, 1), (.step 286483 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 135246829 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1), (.step 109423 3 [(.small 2, 1), (.small 3, 2), (.step 6079 17 [(.small 2, 1), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 135273683 2 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1), (.step 42727 3 [(.small 2, 1), (.small 3, 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)], 1)],
  .step 135300619 2 [(.small 2, 1), (.small 3, 4), (.small 43, 1), (.step 19423 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 83, 1)], 1)],
  .step 135327421 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 71, 1), (.step 10589 2 [(.small 2, 2), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1)], 1)],
  .step 135354293 2 [(.small 2, 2), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 51193 5 [(.small 2, 3), (.small 3, 4), (.small 79, 1)], 1)],
  .step 135381199 3 [(.small 2, 1), (.small 3, 1), (.step 22563533 2 [(.small 2, 2), (.step 5640883 2 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.step 5563 2 [(.small 2, 1), (.small 3, 3), (.small 103, 1)], 1)], 1)], 1)],
  .step 135408011 2 [(.small 2, 1), (.small 5, 1), (.step 13540801 17 [(.small 2, 6), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 31, 1)], 1)],
  .step 135434899 2 [(.small 2, 1), (.small 3, 2), (.small 109, 1), (.step 69029 2 [(.small 2, 2), (.step 17257 5 [(.small 2, 3), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)], 1)],
  .step 135461779 2 [(.small 2, 1), (.small 3, 1), (.step 22576963 2 [(.small 2, 1), (.small 3, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)], 1)],
  .step 135488819 2 [(.small 2, 1), (.step 67744409 3 [(.small 2, 3), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1), (.step 2917 5 [(.small 2, 2), (.small 3, 6)], 1)], 1)],
  .step 135515623 6 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 7307 2 [(.small 2, 1), (.small 13, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 135542417 3 [(.small 2, 4), (.small 31, 1), (.step 273271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9109 10 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 135569303 5 [(.small 2, 1), (.small 11, 1), (.step 6162241 13 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 131, 1)], 1)],
  .step 135596299 2 [(.small 2, 1), (.small 3, 1), (.small 137, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 135623143 3 [(.small 2, 1), (.small 3, 2), (.small 67, 1), (.small 107, 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1)],
  .step 135650051 2 [(.small 2, 1), (.small 5, 2), (.small 193, 1), (.step 14057 3 [(.small 2, 3), (.small 7, 1), (.small 251, 1)], 1)],
  .step 135676903 3 [(.small 2, 1), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 49481 3 [(.small 2, 3), (.small 5, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 135703787 2 [(.small 2, 1), (.small 43, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 2251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 3)], 1)],
  .step 135730687 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 13, 1), (.small 17, 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)],
  .step 135757591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4525253 2 [(.small 2, 2), (.small 41, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 135784543 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 163, 1), (.step 8167 3 [(.small 2, 1), (.small 3, 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 135811441 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.step 3559 3 [(.small 2, 1), (.small 3, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 135838363 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2058157 5 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 19, 1), (.small 59, 1)], 1)],
  .step 135865243 2 [(.small 2, 1), (.small 3, 3), (.small 229, 1), (.step 10987 2 [(.small 2, 1), (.small 3, 1), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 135892213 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.small 53, 1), (.step 4969 11 [(.small 2, 3), (.small 3, 3), (.small 23, 1)], 1)],
  .step 135919187 2 [(.small 2, 1), (.small 13, 1), (.step 5227661 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 13757 2 [(.small 2, 2), (.small 19, 1), (.small 181, 1)], 1)], 1)]
]
private theorem block28_1 : Witnesses 20131 20195 := by
  exact certifyTable 20131 20195 data28_1 (by decide) (by decide) (by decide +kernel)

private def data28_2 : List PrimeTree := [
  .step 135946021 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)],
  .step 135972943 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 462493 2 [(.small 2, 2), (.small 3, 2), (.small 29, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 135999887 5 [(.small 2, 1), (.small 11, 2), (.step 561983 5 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 136026829 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 61, 1), (.step 8849 3 [(.small 2, 4), (.small 7, 1), (.small 79, 1)], 1)],
  .step 136053739 2 [(.small 2, 1), (.small 3, 2), (.step 7558541 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 43, 1), (.small 47, 1)], 1)],
  .step 136080701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 31, 1), (.step 6271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 136107623 5 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 27541 19 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 17, 1)], 1)],
  .step 136134599 17 [(.small 2, 1), (.step 68067299 2 [(.small 2, 1), (.small 13, 1), (.small 41, 1), (.step 63853 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 136161589 2 [(.small 2, 2), (.small 3, 1), (.step 11346799 3 [(.small 2, 1), (.small 3, 1), (.step 1891133 2 [(.small 2, 2), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 136188571 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 179, 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 136215419 2 [(.small 2, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 135403 2 [(.small 2, 1), (.small 3, 1), (.step 22567 3 [(.small 2, 1), (.small 3, 1), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 136242391 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 137, 1), (.step 33149 2 [(.small 2, 2), (.step 8287 3 [(.small 2, 1), (.small 3, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 136269401 3 [(.small 2, 3), (.small 5, 2), (.small 83, 1), (.step 8209 7 [(.small 2, 4), (.small 3, 3), (.small 19, 1)], 1)],
  .step 136296299 2 [(.small 2, 1), (.small 23, 1), (.step 2962963 3 [(.small 2, 1), (.small 3, 2), (.small 97, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 136323259 10 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 89, 1), (.step 8803 2 [(.small 2, 1), (.small 3, 3), (.small 163, 1)], 1)],
  .step 136350299 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 136377229 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 874213 2 [(.small 2, 2), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 136404167 5 [(.small 2, 1), (.step 68202083 2 [(.small 2, 1), (.small 13, 1), (.step 2623157 2 [(.small 2, 2), (.small 157, 1), (.step 4177 5 [(.small 2, 4), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 136431181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 757951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 31, 1), (.small 163, 1)], 1)],
  .step 136458143 5 [(.small 2, 1), (.small 83, 1), (.step 822037 2 [(.small 2, 2), (.small 3, 1), (.small 61, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 136485079 6 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 29, 1), (.step 46141 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 136512097 13 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.step 6553 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 13, 1)], 1)],
  .step 136539071 7 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 803171 2 [(.small 2, 1), (.small 5, 1), (.step 80317 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1), (.small 97, 1)], 1)], 1)],
  .step 136566041 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.step 262627 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 2), (.small 37, 1)], 1)],
  .step 136593019 2 [(.small 2, 1), (.small 3, 2), (.step 7588501 6 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.step 5059 2 [(.small 2, 1), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 136620017 3 [(.small 2, 4), (.small 13, 1), (.small 233, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)],
  .step 136647023 5 [(.small 2, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1), (.step 46829 2 [(.small 2, 2), (.small 23, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 136674019 2 [(.small 2, 1), (.small 3, 2), (.small 13, 2), (.small 179, 1), (.small 251, 1)],
  .step 136701031 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4556701 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 61, 1), (.small 83, 1)], 1)],
  .step 136728017 5 [(.small 2, 4), (.small 59, 1), (.step 144839 7 [(.small 2, 1), (.small 139, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 136755013 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 367621 13 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 136782047 5 [(.small 2, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 246899 2 [(.small 2, 1), (.step 123449 3 [(.small 2, 3), (.small 13, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)], 1)]
]
private theorem block28_2 : Witnesses 20195 20259 := by
  exact certifyTable 20195 20259 data28_2 (by decide) (by decide) (by decide +kernel)

private def data28_3 : List PrimeTree := [
  .step 136809077 2 [(.small 2, 2), (.small 31, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 136836079 6 [(.small 2, 1), (.small 3, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 34607 10 [(.small 2, 1), (.small 11, 3), (.small 13, 1)], 1)],
  .step 136863121 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 97, 1), (.step 5879 11 [(.small 2, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)],
  .step 136890139 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 296299 2 [(.small 2, 1), (.small 3, 4), (.small 31, 1), (.small 59, 1)], 1)],
  .step 136917119 11 [(.small 2, 1), (.small 13, 1), (.step 5266043 2 [(.small 2, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 136944127 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 691637 2 [(.small 2, 2), (.small 11, 2), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 136971319 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2075323 3 [(.small 2, 1), (.small 3, 1), (.step 345887 5 [(.small 2, 1), (.small 163, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 136998217 7 [(.small 2, 3), (.small 3, 4), (.small 53, 1), (.step 3989 2 [(.small 2, 2), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 137025233 3 [(.small 2, 4), (.small 29, 1), (.step 295313 3 [(.small 2, 4), (.step 18457 5 [(.small 2, 3), (.small 3, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)], 1)],
  .step 137052287 7 [(.small 2, 1), (.small 7, 1), (.small 149, 1), (.step 65701 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 73, 1)], 1)],
  .step 137079367 3 [(.small 2, 1), (.small 3, 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1), (.step 10069 2 [(.small 2, 2), (.small 3, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 137106329 3 [(.small 2, 3), (.step 17138291 2 [(.small 2, 1), (.small 5, 1), (.small 13, 2), (.step 10141 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 2)], 1)], 1)],
  .step 137133497 3 [(.small 2, 3), (.step 2683 2 [(.small 2, 1), (.small 3, 2), (.small 149, 1)], 1), (.step 6389 2 [(.small 2, 2), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 137160451 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.step 43543 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1), (.small 59, 1)], 1)],
  .step 137187503 5 [(.small 2, 1), (.small 23, 1), (.small 181, 1), (.step 16477 2 [(.small 2, 2), (.small 3, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 137214569 3 [(.small 2, 3), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1), (.step 4787 2 [(.small 2, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 137241593 3 [(.small 2, 3), (.small 53, 1), (.small 173, 1), (.step 1871 14 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 137268701 2 [(.small 2, 2), (.small 5, 2), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)],
  .step 137295703 3 [(.small 2, 1), (.small 3, 3), (.step 2542513 10 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.small 23, 1), (.small 47, 1)], 1)],
  .step 137322749 2 [(.small 2, 2), (.step 34330687 17 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 233, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)],
  .step 137349853 2 [(.small 2, 2), (.small 3, 1), (.step 11445821 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 18461 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 137377081 22 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 131, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)],
  .step 137404021 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 176159 7 [(.small 2, 1), (.step 88079 31 [(.small 2, 1), (.small 47, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 137431081 11 [(.small 2, 3), (.small 3, 7), (.small 5, 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1)],
  .step 137458091 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.step 10501 2 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 7, 1)], 1)],
  .step 137485219 2 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 41, 1), (.step 3307 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 137512259 2 [(.small 2, 1), (.small 13, 2), (.small 29, 1), (.step 14029 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 167, 1)], 1)],
  .step 137539417 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 818687 5 [(.small 2, 1), (.small 11, 2), (.small 17, 1), (.small 199, 1)], 1)],
  .step 137566421 2 [(.small 2, 2), (.small 5, 1), (.step 6878321 3 [(.small 2, 4), (.small 5, 1), (.small 127, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 137593513 5 [(.small 2, 3), (.small 3, 3), (.small 7, 1), (.small 17, 1), (.small 53, 1), (.small 101, 1)],
  .step 137620603 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 29, 1), (.step 37663 3 [(.small 2, 1), (.small 3, 1), (.step 6277 2 [(.small 2, 2), (.small 3, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 137647739 2 [(.small 2, 1), (.step 68823869 2 [(.small 2, 2), (.small 137, 1), (.step 125591 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)]
]
private theorem block28_3 : Witnesses 20259 20323 := by
  exact certifyTable 20259 20323 data28_3 (by decide) (by decide) (by decide +kernel)

theorem window28part0 : Witnesses 20067 20323 := (combine (combine (combine block28_0 block28_1) block28_2) block28_3)
end Yamamura.Research.AdaptiveBandTwoCore
