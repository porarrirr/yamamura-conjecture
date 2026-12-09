module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_4 : List PrimeTree := [
  .step 1083494081 3 [(.small 2, 6), (.small 5, 1), (.small 71, 1), (.small 103, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1083570119 7 [(.small 2, 1), (.step 541785059 2 [(.small 2, 1), (.step 270892529 3 [(.small 2, 4), (.small 23, 1), (.step 736121 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 239, 1)], 1)], 1)], 1)],
  .step 1083646099 2 [(.small 2, 1), (.small 3, 2), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 119687 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1), (.small 103, 1)], 1)],
  .step 1083722327 5 [(.small 2, 1), (.small 23, 1), (.step 23559181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 1083798181 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 261787 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1083874193 3 [(.small 2, 4), (.step 5113 19 [(.small 2, 3), (.small 3, 2), (.small 71, 1)], 1), (.step 13249 7 [(.small 2, 6), (.small 3, 2), (.small 23, 1)], 1)],
  .step 1083950213 2 [(.small 2, 2), (.small 191, 1), (.step 1418783 5 [(.small 2, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1084026253 2 [(.small 2, 2), (.small 3, 1), (.step 90335521 35 [(.small 2, 5), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 1084102343 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1), (.small 83, 1), (.step 20219 2 [(.small 2, 1), (.small 11, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 1084178351 7 [(.small 2, 1), (.small 5, 2), (.small 43, 1), (.step 504269 2 [(.small 2, 2), (.step 126067 3 [(.small 2, 1), (.small 3, 1), (.step 21011 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1084254371 2 [(.small 2, 1), (.small 5, 1), (.step 108425437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 97, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 1084330411 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 36144347 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 19, 1), (.step 7993 5 [(.small 2, 3), (.small 3, 3), (.small 37, 1)], 1)], 1)],
  .step 1084406473 5 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 131, 1), (.step 6763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1)], 1)],
  .step 1084482527 5 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 1065307 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 16141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 1084558603 2 [(.small 2, 1), (.small 3, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 402583 3 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1084634633 3 [(.small 2, 3), (.step 135579329 3 [(.small 2, 6), (.small 71, 1), (.step 29837 2 [(.small 2, 2), (.step 7459 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1084710701 2 [(.small 2, 2), (.small 5, 2), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 38329 13 [(.small 2, 3), (.small 3, 1), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1)], 1)],
  .step 1084786811 2 [(.small 2, 1), (.small 5, 1), (.small 199, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 1084862809 11 [(.small 2, 3), (.small 3, 6), (.step 186019 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 43, 1), (.small 103, 1)], 1)],
  .step 1084938917 2 [(.small 2, 2), (.small 79, 1), (.step 3433351 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 47, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 1085015101 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.step 278209 22 [(.small 2, 6), (.small 3, 3), (.small 7, 1), (.small 23, 1)], 1)],
  .step 1085091013 7 [(.small 2, 2), (.small 3, 3), (.small 71, 1), (.step 141509 2 [(.small 2, 2), (.small 17, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 1085167141 18 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.step 41387 2 [(.small 2, 1), (.step 20693 2 [(.small 2, 2), (.small 7, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 1085243179 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 23, 1), (.small 97, 1), (.small 251, 1)],
  .step 1085319271 12 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 17, 2), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1085395327 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 2965561 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 1085471411 2 [(.small 2, 1), (.small 5, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 158927 5 [(.small 2, 1), (.small 229, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1085547509 2 [(.small 2, 2), (.step 271386877 2 [(.small 2, 2), (.small 3, 1), (.step 22615573 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 151, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)], 1)],
  .step 1085623639 6 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.small 139, 1), (.step 6961 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)],
  .step 1085699723 2 [(.small 2, 1), (.small 103, 1), (.step 5270387 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.step 5843 2 [(.small 2, 1), (.small 23, 1), (.small 127, 1)], 1)], 1)],
  .step 1085775781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 17417 3 [(.small 2, 3), (.small 7, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1085851889 3 [(.small 2, 4), (.small 11, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 11279 7 [(.small 2, 1), (.step 5639 7 [(.small 2, 1), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1)], 1)], 1)]
]
private theorem block31_4 : Witnesses 57013 57077 := by
  exact certifyTable 57013 57077 data31_4 (by decide) (by decide) (by decide +kernel)

private def data31_5 : List PrimeTree := [
  .step 1085928001 13 [(.small 2, 6), (.small 3, 1), (.small 5, 3), (.step 45247 5 [(.small 2, 1), (.small 3, 1), (.step 7541 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 29, 1)], 1)], 1)],
  .step 1086004099 2 [(.small 2, 1), (.small 3, 4), (.small 17, 1), (.small 179, 1), (.step 2203 5 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1086080209 23 [(.small 2, 4), (.small 3, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 23893 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 181, 1)], 1)],
  .step 1086156419 2 [(.small 2, 1), (.small 17, 1), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 8641 17 [(.small 2, 6), (.small 3, 3), (.small 5, 1)], 1)],
  .step 1086232453 2 [(.small 2, 2), (.small 3, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1), (.step 122489 3 [(.small 2, 3), (.small 61, 1), (.small 251, 1)], 1)],
  .step 1086308543 5 [(.small 2, 1), (.small 11, 1), (.step 49377661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 67, 1), (.small 71, 1), (.small 173, 1)], 1)],
  .step 1086384707 2 [(.small 2, 1), (.small 11, 2), (.step 4489193 3 [(.small 2, 3), (.small 59, 1), (.step 9511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 1086460847 5 [(.small 2, 1), (.step 543230423 5 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 31, 1), (.step 54421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 1086536917 2 [(.small 2, 2), (.small 3, 4), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 7243 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 71, 1)], 1)],
  .step 1086613223 5 [(.small 2, 1), (.small 167, 1), (.step 3253333 6 [(.small 2, 2), (.small 3, 1), (.small 19, 2), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 1086689141 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.small 103, 1), (.step 8941 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 149, 1)], 1)],
  .step 1086765331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)],
  .step 1086841529 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 338791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 1086917551 21 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 37, 2), (.small 67, 1), (.small 79, 1)],
  .step 1086993779 2 [(.small 2, 1), (.small 13, 1), (.step 41807453 2 [(.small 2, 2), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1), (.step 6653 2 [(.small 2, 2), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1087069871 31 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 229, 1), (.step 15313 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 1087145963 2 [(.small 2, 1), (.small 7, 1), (.small 223, 1), (.step 348221 3 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1087222159 7 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 19541 2 [(.small 2, 2), (.small 5, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)],
  .step 1087298299 2 [(.small 2, 1), (.small 3, 2), (.step 60405461 3 [(.small 2, 2), (.small 5, 1), (.small 37, 1), (.step 81629 2 [(.small 2, 2), (.step 20407 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 1087374413 2 [(.small 2, 2), (.step 271843603 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 109, 1), (.small 131, 1), (.small 167, 1)], 1)],
  .step 1087450621 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1), (.step 8513 5 [(.small 2, 6), (.small 7, 1), (.small 19, 1)], 1)],
  .step 1087526747 2 [(.small 2, 1), (.step 543763373 2 [(.small 2, 2), (.step 135940843 2 [(.small 2, 1), (.small 3, 4), (.small 103, 1), (.step 8147 2 [(.small 2, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1087602953 3 [(.small 2, 3), (.step 2927 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 46447 3 [(.small 2, 1), (.small 3, 1), (.step 7741 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1087679053 2 [(.small 2, 2), (.small 3, 2), (.step 30213307 3 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 23, 2), (.small 167, 1)], 1)],
  .step 1087755257 3 [(.small 2, 3), (.small 7, 1), (.small 41, 1), (.step 473761 19 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1087831379 2 [(.small 2, 1), (.step 6761 3 [(.small 2, 3), (.small 5, 1), (.small 13, 2)], 1), (.step 80449 7 [(.small 2, 6), (.small 3, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 1087907581 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1), (.step 3917 2 [(.small 2, 2), (.small 11, 1), (.small 89, 1)], 1)],
  .step 1087983803 2 [(.small 2, 1), (.step 543991901 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1), (.small 257, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1088059939 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1), (.step 9787 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 233, 1)], 1)],
  .step 1088136103 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 73, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1088212277 2 [(.small 2, 2), (.step 272053069 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3238727 5 [(.small 2, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 4079 11 [(.small 2, 1), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1088288501 2 [(.small 2, 2), (.small 5, 3), (.small 13, 1), (.step 167429 2 [(.small 2, 2), (.small 19, 1), (.step 2203 5 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)]
]
private theorem block31_5 : Witnesses 57077 57141 := by
  exact certifyTable 57077 57141 data31_5 (by decide) (by decide) (by decide +kernel)

private def data31_6 : List PrimeTree := [
  .step 1088364643 3 [(.small 2, 1), (.small 3, 1), (.step 181394107 3 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 132019 3 [(.small 2, 1), (.small 3, 1), (.step 22003 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 1088440831 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 12093787 3 [(.small 2, 1), (.small 3, 4), (.step 74653 2 [(.small 2, 2), (.small 3, 1), (.step 6221 3 [(.small 2, 2), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 1088517091 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 1577561 3 [(.small 2, 3), (.small 5, 1), (.step 39439 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1088593309 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 2748973 2 [(.small 2, 2), (.small 3, 1), (.step 229081 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 83, 1)], 1)], 1)],
  .step 1088669431 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 6709 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 1088745631 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)],
  .step 1088821861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 239, 1), (.step 10847 5 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.small 29, 1)], 1)],
  .step 1088898043 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 37991 7 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 131, 1)], 1)],
  .step 1088974319 11 [(.small 2, 1), (.small 61, 1), (.step 8926019 2 [(.small 2, 1), (.step 4463009 3 [(.small 2, 5), (.small 11, 1), (.small 31, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1089050453 2 [(.small 2, 2), (.small 7, 1), (.small 37, 2), (.step 28411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 1089126713 3 [(.small 2, 3), (.small 73, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)],
  .step 1089202859 2 [(.small 2, 1), (.small 23, 1), (.small 83, 1), (.step 285281 3 [(.small 2, 5), (.small 5, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 1089279133 2 [(.small 2, 2), (.small 3, 1), (.step 90773261 3 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 238877 2 [(.small 2, 2), (.small 11, 1), (.small 61, 1), (.small 89, 1)], 1)], 1)],
  .step 1089355301 2 [(.small 2, 2), (.small 5, 2), (.small 11, 1), (.step 990323 2 [(.small 2, 1), (.step 495161 6 [(.small 2, 3), (.small 5, 1), (.step 12379 2 [(.small 2, 1), (.small 3, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1089431561 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 73, 1), (.step 53299 2 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1089507787 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 6261539 2 [(.small 2, 1), (.small 131, 1), (.step 23899 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)], 1)],
  .step 1089583993 5 [(.small 2, 3), (.small 3, 2), (.small 7, 2), (.small 17, 1), (.small 37, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 1089660251 2 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.step 622663 3 [(.small 2, 1), (.small 3, 1), (.small 157, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1089736447 3 [(.small 2, 1), (.small 3, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 520409 3 [(.small 2, 3), (.small 7, 1), (.step 9293 2 [(.small 2, 2), (.small 23, 1), (.small 101, 1)], 1)], 1)],
  .step 1089812701 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 1210903 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 2621 2 [(.small 2, 2), (.small 5, 1), (.small 131, 1)], 1)], 1)],
  .step 1089888923 2 [(.small 2, 1), (.small 43, 1), (.small 47, 1), (.step 269641 13 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 107, 1)], 1)],
  .step 1089965171 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 1090041467 2 [(.small 2, 1), (.step 545020733 2 [(.small 2, 2), (.step 136255183 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 463453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 1090117663 3 [(.small 2, 1), (.small 3, 1), (.step 181686277 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 29, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 1090193953 5 [(.small 2, 5), (.small 3, 1), (.small 17, 1), (.small 47, 1), (.small 61, 1), (.small 233, 1)],
  .step 1090270193 3 [(.small 2, 4), (.small 11, 1), (.small 223, 1), (.step 27779 2 [(.small 2, 1), (.small 17, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 1090346429 2 [(.small 2, 2), (.step 7817 3 [(.small 2, 3), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1), (.step 34871 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 1090422703 3 [(.small 2, 1), (.small 3, 3), (.small 61, 1), (.small 109, 1), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1090498943 5 [(.small 2, 1), (.small 13, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1), (.step 32189 2 [(.small 2, 2), (.small 13, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 1090575209 3 [(.small 2, 3), (.step 5437 5 [(.small 2, 2), (.small 3, 2), (.small 151, 1)], 1), (.step 25073 3 [(.small 2, 4), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)],
  .step 1090651481 3 [(.small 2, 3), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 93059 2 [(.small 2, 1), (.small 7, 1), (.small 17, 2), (.small 23, 1)], 1)],
  .step 1090727741 2 [(.small 2, 2), (.small 5, 1), (.step 6163 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 79, 1)], 1), (.step 8849 3 [(.small 2, 4), (.small 7, 1), (.small 79, 1)], 1)]
]
private theorem block31_6 : Witnesses 57141 57205 := by
  exact certifyTable 57141 57205 data31_6 (by decide) (by decide) (by decide +kernel)

private def data31_7 : List PrimeTree := [
  .step 1090804051 15 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 7, 1), (.step 115429 2 [(.small 2, 2), (.small 3, 1), (.step 9619 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 229, 1)], 1)], 1)],
  .step 1090880353 5 [(.small 2, 5), (.small 3, 3), (.small 71, 1), (.step 17783 5 [(.small 2, 1), (.small 17, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)],
  .step 1090956593 5 [(.small 2, 4), (.small 11, 1), (.small 19, 1), (.small 107, 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)],
  .step 1091032979 2 [(.small 2, 1), (.small 7, 1), (.step 77930927 5 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1), (.step 14437 5 [(.small 2, 2), (.small 3, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 1091109157 2 [(.small 2, 2), (.small 3, 1), (.small 97, 1), (.step 937379 2 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 1091185411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 1091261719 3 [(.small 2, 1), (.small 3, 2), (.small 137, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)],
  .step 1091338013 2 [(.small 2, 2), (.small 31, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 6373 2 [(.small 2, 2), (.small 3, 3), (.small 59, 1)], 1)],
  .step 1091414287 3 [(.small 2, 1), (.small 3, 2), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 59387 2 [(.small 2, 1), (.small 23, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1091490601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.step 1819151 23 [(.small 2, 1), (.small 5, 2), (.step 36383 5 [(.small 2, 1), (.step 18191 29 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 1091566901 2 [(.small 2, 2), (.small 5, 2), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1), (.step 17299 2 [(.small 2, 1), (.small 3, 2), (.small 31, 2)], 1)],
  .step 1091643239 7 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 97, 1), (.step 25931 2 [(.small 2, 1), (.small 5, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)],
  .step 1091719487 10 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 79, 1), (.small 211, 1), (.small 229, 1)],
  .step 1091795821 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 67, 1), (.step 8761 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 73, 1)], 1)],
  .step 1091872121 3 [(.small 2, 3), (.small 5, 1), (.step 27296803 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 31, 1), (.small 53, 1), (.small 71, 1)], 1)],
  .step 1091948447 5 [(.small 2, 1), (.small 67, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 9187 3 [(.small 2, 1), (.small 3, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 1092024779 6 [(.small 2, 1), (.small 13, 1), (.step 42000953 3 [(.small 2, 3), (.small 7, 1), (.small 151, 1), (.step 4967 5 [(.small 2, 1), (.small 13, 1), (.small 191, 1)], 1)], 1)],
  .step 1092101047 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)],
  .step 1092177397 5 [(.small 2, 2), (.small 3, 2), (.small 37, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)],
  .step 1092253699 2 [(.small 2, 1), (.small 3, 2), (.small 67, 1), (.step 905683 2 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)],
  .step 1092330073 10 [(.small 2, 3), (.small 3, 2), (.step 15171251 2 [(.small 2, 1), (.small 5, 4), (.small 53, 1), (.small 229, 1)], 1)],
  .step 1092406429 2 [(.small 2, 2), (.small 3, 2), (.step 30344623 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 11, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 1092482731 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)],
  .step 1092559067 2 [(.small 2, 1), (.small 53, 1), (.step 2357 2 [(.small 2, 2), (.small 19, 1), (.small 31, 1)], 1), (.step 4373 2 [(.small 2, 2), (.step 1093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1092635347 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 16555081 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 53, 1), (.small 137, 1)], 1)],
  .step 1092711709 13 [(.small 2, 2), (.small 3, 5), (.small 11, 1), (.step 102199 11 [(.small 2, 1), (.small 3, 1), (.step 17033 3 [(.small 2, 3), (.step 2129 3 [(.small 2, 4), (.small 7, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1092788069 2 [(.small 2, 2), (.small 31, 1), (.small 43, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1092864407 5 [(.small 2, 1), (.step 546432203 2 [(.small 2, 1), (.step 273216101 3 [(.small 2, 2), (.small 5, 2), (.step 2732161 21 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 1092940733 2 [(.small 2, 2), (.small 13, 1), (.step 21018091 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 83, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1093017071 11 [(.small 2, 1), (.small 5, 1), (.small 197, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1093093481 3 [(.small 2, 3), (.small 5, 1), (.small 31, 1), (.step 881527 5 [(.small 2, 1), (.small 3, 1), (.step 146921 3 [(.small 2, 3), (.small 5, 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 1093169767 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 14014997 2 [(.small 2, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)]
]
private theorem block31_7 : Witnesses 57205 57269 := by
  exact certifyTable 57205 57269 data31_7 (by decide) (by decide) (by decide +kernel)

theorem window31part1 : Witnesses 57013 57269 := (combine (combine (combine block31_4 block31_5) block31_6) block31_7)
end Yamamura.Research.AdaptiveBandTwoCore
