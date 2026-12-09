module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_8 : List PrimeTree := [
  .step 550672021 6 [(.small 2, 2), (.small 3, 6), (.small 5, 1), (.small 179, 1), (.small 211, 1)],
  .step 550726223 5 [(.small 2, 1), (.small 31, 1), (.small 79, 1), (.small 229, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 550780403 2 [(.small 2, 1), (.small 23, 1), (.step 11973487 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 97, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)],
  .step 550834693 2 [(.small 2, 2), (.small 3, 1), (.step 45902891 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.step 24547 2 [(.small 2, 1), (.small 3, 1), (.step 4091 2 [(.small 2, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 550888853 2 [(.small 2, 2), (.step 8389 6 [(.small 2, 2), (.small 3, 2), (.small 233, 1)], 1), (.step 16417 10 [(.small 2, 5), (.small 3, 3), (.small 19, 1)], 1)],
  .step 550943027 2 [(.small 2, 1), (.small 113, 1), (.small 179, 1), (.step 13619 2 [(.small 2, 1), (.small 11, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 550997261 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)],
  .step 551051437 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 3532381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 113, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 551105651 2 [(.small 2, 1), (.small 5, 2), (.step 11022113 3 [(.small 2, 5), (.small 31, 1), (.small 41, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 551159867 2 [(.small 2, 1), (.small 19, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 39521 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 551214143 5 [(.small 2, 1), (.small 181, 1), (.step 1522691 10 [(.small 2, 1), (.small 5, 1), (.small 13, 2), (.small 17, 1), (.small 53, 1)], 1)],
  .step 551268313 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 3281359 3 [(.small 2, 1), (.small 3, 1), (.step 546893 2 [(.small 2, 2), (.small 47, 1), (.step 2909 2 [(.small 2, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)], 1)],
  .step 551322557 2 [(.small 2, 2), (.step 137830639 6 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 2088343 3 [(.small 2, 1), (.small 3, 5), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 551376829 2 [(.small 2, 2), (.small 3, 3), (.step 5105341 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 113, 1), (.small 251, 1)], 1)],
  .step 551430991 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 11, 1), (.small 199, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 551485309 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 67, 1), (.small 127, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 551539453 2 [(.small 2, 2), (.small 3, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1), (.step 42283 2 [(.small 2, 1), (.small 3, 6), (.small 29, 1)], 1)],
  .step 551593711 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 6128819 2 [(.small 2, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 5443 2 [(.small 2, 1), (.small 3, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)], 1)],
  .step 551647969 7 [(.small 2, 5), (.small 3, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1), (.step 3803 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 551702383 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1194161 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.small 59, 1)], 1)],
  .step 551756419 2 [(.small 2, 1), (.small 3, 1), (.small 181, 1), (.small 197, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 551810689 7 [(.small 2, 7), (.small 3, 1), (.small 11, 1), (.small 13, 2), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)],
  .step 551864917 5 [(.small 2, 2), (.small 3, 2), (.small 37, 1), (.step 414313 15 [(.small 2, 3), (.small 3, 1), (.small 61, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 551919187 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 2), (.step 25919 11 [(.small 2, 1), (.step 12959 7 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 551973449 3 [(.small 2, 3), (.small 13, 1), (.small 139, 1), (.step 38183 5 [(.small 2, 1), (.small 17, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 552027719 11 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.step 425291 2 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 552081967 3 [(.small 2, 1), (.small 3, 1), (.step 3001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3)], 1), (.step 30661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 552136253 2 [(.small 2, 2), (.small 23, 1), (.small 83, 1), (.step 72307 3 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 103, 1)], 1)],
  .step 552190489 13 [(.small 2, 3), (.small 3, 1), (.step 23007937 10 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 19, 1), (.small 53, 1)], 1)],
  .step 552244739 2 [(.small 2, 1), (.small 29, 1), (.step 9521461 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 2), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 552299039 13 [(.small 2, 1), (.small 31, 1), (.small 191, 1), (.step 46639 6 [(.small 2, 1), (.small 3, 2), (.step 2591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1)], 1)], 1)],
  .step 552353437 2 [(.small 2, 2), (.small 3, 2), (.step 15343151 13 [(.small 2, 1), (.small 5, 2), (.small 47, 1), (.step 6529 7 [(.small 2, 7), (.small 3, 1), (.small 17, 1)], 1)], 1)]
]
private theorem block30_8 : Witnesses 40645 40709 := by
  exact certifyTable 40645 40709 data30_8 (by decide) (by decide) (by decide +kernel)

private def data30_9 : List PrimeTree := [
  .step 552407593 5 [(.small 2, 3), (.small 3, 1), (.small 11, 3), (.step 17293 7 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 131, 1)], 1)],
  .step 552461843 2 [(.small 2, 1), (.step 276230921 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 59, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 552516169 11 [(.small 2, 3), (.small 3, 1), (.step 23021507 2 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 17467 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 71, 1)], 1)], 1)],
  .step 552570439 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13156439 7 [(.small 2, 1), (.small 127, 1), (.step 51797 3 [(.small 2, 2), (.small 23, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 552624727 6 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 4004527 3 [(.small 2, 1), (.small 3, 1), (.step 667421 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1), (.small 151, 1)], 1)], 1)],
  .step 552679003 2 [(.small 2, 1), (.small 3, 2), (.step 30704389 10 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 29, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 552733319 13 [(.small 2, 1), (.small 233, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 2377 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1)], 1)],
  .step 552787583 5 [(.small 2, 1), (.step 5927 5 [(.small 2, 1), (.step 2963 2 [(.small 2, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1), (.step 46633 5 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.small 67, 1)], 1)],
  .step 552841967 5 [(.small 2, 1), (.step 276420983 5 [(.small 2, 1), (.small 29, 1), (.step 4765879 6 [(.small 2, 1), (.small 3, 4), (.small 13, 1), (.small 31, 1), (.small 73, 1)], 1)], 1)],
  .step 552896189 2 [(.small 2, 2), (.small 13, 1), (.step 10632619 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.step 20369 3 [(.small 2, 4), (.small 19, 1), (.small 67, 1)], 1)], 1)],
  .step 552950491 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 251, 1), (.step 73433 3 [(.small 2, 3), (.small 67, 1), (.small 137, 1)], 1)],
  .step 553004797 2 [(.small 2, 2), (.small 3, 1), (.step 46083733 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 73, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)], 1)],
  .step 553059149 2 [(.small 2, 2), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 288653 2 [(.small 2, 2), (.small 7, 1), (.small 13, 2), (.small 61, 1)], 1)],
  .step 553113461 2 [(.small 2, 2), (.small 5, 1), (.step 27655673 3 [(.small 2, 3), (.small 11, 1), (.small 131, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)],
  .step 553167737 3 [(.small 2, 3), (.small 11, 1), (.small 41, 1), (.small 139, 1), (.step 1103 5 [(.small 2, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 553222097 3 [(.small 2, 4), (.small 7, 1), (.small 29, 1), (.step 170327 5 [(.small 2, 1), (.small 13, 1), (.step 6551 17 [(.small 2, 1), (.small 5, 2), (.small 131, 1)], 1)], 1)],
  .step 553276369 11 [(.small 2, 4), (.small 3, 2), (.step 3842197 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 13921 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)],
  .step 553330703 5 [(.small 2, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 341141 2 [(.small 2, 2), (.small 5, 1), (.small 37, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 553385033 3 [(.small 2, 3), (.small 19, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 8689 13 [(.small 2, 4), (.small 3, 1), (.small 181, 1)], 1)],
  .step 553439357 2 [(.small 2, 2), (.small 53, 1), (.small 181, 1), (.step 14423 5 [(.small 2, 1), (.step 7211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 103, 1)], 1)], 1)],
  .step 553493749 2 [(.small 2, 2), (.small 3, 1), (.small 61, 1), (.step 756139 3 [(.small 2, 1), (.small 3, 1), (.step 126023 7 [(.small 2, 1), (.small 13, 1), (.small 37, 1), (.small 131, 1)], 1)], 1)],
  .step 553548007 3 [(.small 2, 1), (.small 3, 4), (.small 11, 1), (.small 53, 1), (.step 5861 3 [(.small 2, 2), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 553602383 5 [(.small 2, 1), (.small 17, 1), (.small 43, 1), (.step 378661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 6311 7 [(.small 2, 1), (.small 5, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 553656739 2 [(.small 2, 1), (.small 3, 1), (.small 139, 1), (.step 663857 3 [(.small 2, 4), (.step 41491 13 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 553711049 3 [(.small 2, 3), (.small 11, 1), (.small 67, 1), (.step 93913 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 43, 1)], 1)],
  .step 553765363 2 [(.small 2, 1), (.small 3, 1), (.step 92294227 2 [(.small 2, 1), (.small 3, 2), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 16487 5 [(.small 2, 1), (.step 8243 2 [(.small 2, 1), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)], 1)],
  .step 553819729 31 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.step 5167 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)],
  .step 553874131 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.step 323903 5 [(.small 2, 1), (.small 71, 1), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 553928611 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 18464287 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 59, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 553982771 10 [(.small 2, 1), (.small 5, 1), (.small 11, 2), (.step 457837 2 [(.small 2, 2), (.small 3, 1), (.step 38153 3 [(.small 2, 3), (.small 19, 1), (.small 251, 1)], 1)], 1)],
  .step 554037173 3 [(.small 2, 2), (.small 13, 1), (.step 10654561 39 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 7, 2), (.small 151, 1)], 1)],
  .step 554091497 3 [(.small 2, 3), (.small 7, 1), (.step 9894491 2 [(.small 2, 1), (.small 5, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)]
]
private theorem block30_9 : Witnesses 40709 40773 := by
  exact certifyTable 40709 40773 data30_9 (by decide) (by decide) (by decide +kernel)

private def data30_10 : List PrimeTree := [
  .step 554145937 10 [(.small 2, 4), (.small 3, 1), (.small 59, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)],
  .step 554200223 5 [(.small 2, 1), (.step 277100111 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)], 1)],
  .step 554254579 3 [(.small 2, 1), (.small 3, 2), (.small 83, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 554308991 11 [(.small 2, 1), (.small 5, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1), (.step 37277 2 [(.small 2, 2), (.step 9319 3 [(.small 2, 1), (.small 3, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)], 1)],
  .step 554363363 6 [(.small 2, 1), (.small 7, 2), (.small 29, 1), (.small 107, 1), (.step 1823 5 [(.small 2, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 554417713 5 [(.small 2, 4), (.small 3, 2), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 8933 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 554472091 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 13907 2 [(.small 2, 1), (.small 17, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 554526499 2 [(.small 2, 1), (.small 3, 1), (.step 92421083 2 [(.small 2, 1), (.small 13, 1), (.small 47, 1), (.small 53, 1), (.step 1427 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1)], 1)], 1)],
  .step 554580857 3 [(.small 2, 3), (.step 69322607 5 [(.small 2, 1), (.step 34661303 5 [(.small 2, 1), (.small 13, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 2549 2 [(.small 2, 2), (.small 7, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 554635247 5 [(.small 2, 1), (.small 11, 1), (.small 67, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 554690063 5 [(.small 2, 1), (.small 73, 1), (.step 3799247 5 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.step 2927 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 554744011 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 18491467 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 554798483 2 [(.small 2, 1), (.small 7, 2), (.step 5661209 6 [(.small 2, 3), (.small 7, 1), (.small 43, 1), (.step 2351 13 [(.small 2, 1), (.small 5, 2), (.small 47, 1)], 1)], 1)],
  .step 554852803 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 229, 1), (.step 57689 3 [(.small 2, 3), (.step 7211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 103, 1)], 1)], 1)],
  .step 554907209 3 [(.small 2, 3), (.small 233, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)],
  .step 554961763 2 [(.small 2, 1), (.small 3, 2), (.step 30831209 3 [(.small 2, 3), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 13913 3 [(.small 2, 3), (.small 37, 1), (.small 47, 1)], 1)], 1)],
  .step 555016031 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 2921137 5 [(.small 2, 4), (.small 3, 1), (.small 19, 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)], 1)],
  .step 555070441 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 159503 5 [(.small 2, 1), (.small 7, 1), (.step 11393 3 [(.small 2, 7), (.small 89, 1)], 1)], 1)],
  .step 555124837 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 5119 3 [(.small 2, 1), (.small 3, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 555179263 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 59, 1), (.step 142573 2 [(.small 2, 2), (.small 3, 1), (.small 109, 2)], 1)],
  .step 555233699 2 [(.small 2, 1), (.step 2341 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 118589 2 [(.small 2, 2), (.small 23, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 555288101 2 [(.small 2, 2), (.small 5, 2), (.small 241, 1), (.step 23041 11 [(.small 2, 9), (.small 3, 2), (.small 5, 1)], 1)],
  .step 555342511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1), (.step 20143 5 [(.small 2, 1), (.small 3, 3), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 555396937 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 37, 1), (.step 36791 17 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 555451361 3 [(.small 2, 5), (.small 5, 1), (.small 61, 1), (.step 56911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 555505781 2 [(.small 2, 2), (.small 5, 1), (.small 103, 1), (.step 269663 5 [(.small 2, 1), (.small 73, 1), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 555560233 5 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.small 79, 1), (.step 4127 5 [(.small 2, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 555614711 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)],
  .step 555669161 3 [(.small 2, 3), (.small 5, 1), (.step 13891729 7 [(.small 2, 4), (.small 3, 1), (.small 167, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 555723551 13 [(.small 2, 1), (.small 5, 2), (.small 53, 1), (.step 209707 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 4993 5 [(.small 2, 7), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 555777973 5 [(.small 2, 2), (.small 3, 2), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1), (.step 7723 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 13, 1)], 1)],
  .step 555832477 2 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 131, 1), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)]
]
private theorem block30_10 : Witnesses 40773 40837 := by
  exact certifyTable 40773 40837 data30_10 (by decide) (by decide) (by decide +kernel)

private def data30_11 : List PrimeTree := [
  .step 555886867 5 [(.small 2, 1), (.small 3, 1), (.step 92647811 2 [(.small 2, 1), (.small 5, 1), (.small 47, 1), (.step 197123 2 [(.small 2, 1), (.step 98561 3 [(.small 2, 8), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 555941363 2 [(.small 2, 1), (.step 277970681 15 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.small 71, 1), (.step 7529 3 [(.small 2, 3), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 555995777 3 [(.small 2, 7), (.small 7, 1), (.step 620531 6 [(.small 2, 1), (.small 5, 1), (.step 62053 2 [(.small 2, 2), (.small 3, 1), (.step 5171 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 556050223 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 2), (.step 26113 7 [(.small 2, 9), (.small 3, 1), (.small 17, 1)], 1)],
  .step 556104683 2 [(.small 2, 1), (.small 7, 1), (.step 39721763 2 [(.small 2, 1), (.step 19860881 3 [(.small 2, 4), (.small 5, 1), (.small 13, 3), (.small 113, 1)], 1)], 1)],
  .step 556159151 11 [(.small 2, 1), (.small 5, 2), (.step 11123183 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 27397 2 [(.small 2, 2), (.small 3, 2), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 556213631 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 7945909 2 [(.small 2, 2), (.small 3, 1), (.small 227, 1), (.step 2917 5 [(.small 2, 2), (.small 3, 6)], 1)], 1)],
  .step 556268071 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 18542269 2 [(.small 2, 2), (.small 3, 2), (.small 227, 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1)], 1)],
  .step 556322549 2 [(.small 2, 2), (.small 97, 1), (.step 1433821 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 556377047 5 [(.small 2, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 571229 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 556431517 2 [(.small 2, 2), (.small 3, 2), (.small 67, 1), (.step 230693 2 [(.small 2, 2), (.small 7, 2), (.small 11, 1), (.small 107, 1)], 1)],
  .step 556485967 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 1344169 22 [(.small 2, 3), (.small 3, 3), (.small 7, 2), (.small 127, 1)], 1)],
  .step 556540447 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1204633 5 [(.small 2, 3), (.small 3, 4), (.small 11, 1), (.small 13, 2)], 1)],
  .step 556594931 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 6673 5 [(.small 2, 4), (.small 3, 1), (.small 139, 1)], 1)],
  .step 556649453 2 [(.small 2, 2), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 379189 2 [(.small 2, 2), (.small 3, 3), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 556703909 2 [(.small 2, 2), (.small 47, 1), (.small 83, 1), (.step 35677 2 [(.small 2, 2), (.small 3, 2), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 556758437 2 [(.small 2, 2), (.small 13, 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 7753 10 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 556812929 3 [(.small 2, 7), (.small 7, 1), (.step 621443 2 [(.small 2, 1), (.step 310721 6 [(.small 2, 6), (.small 5, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 556867379 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 547021 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 556921903 5 [(.small 2, 1), (.small 3, 1), (.step 92820317 2 [(.small 2, 2), (.small 43, 1), (.step 539653 5 [(.small 2, 2), (.small 3, 1), (.step 44971 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)], 1)], 1)],
  .step 556976443 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 31, 1), (.step 272227 2 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1)], 1)],
  .step 557030911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 40277 2 [(.small 2, 2), (.step 10069 2 [(.small 2, 2), (.small 3, 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 557085449 3 [(.small 2, 3), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 189743 5 [(.small 2, 1), (.small 7, 1), (.step 13553 3 [(.small 2, 4), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 557139899 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1), (.step 138661 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 557194457 5 [(.small 2, 3), (.small 7, 1), (.small 13, 1), (.small 19, 1), (.step 40283 2 [(.small 2, 1), (.small 11, 1), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 557248927 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 7144217 3 [(.small 2, 3), (.small 17, 1), (.small 131, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 557303449 11 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 1786229 2 [(.small 2, 2), (.small 19, 2), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 557358019 11 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.small 41, 1), (.step 11161 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)],
  .step 557412529 13 [(.small 2, 4), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 23087 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 97, 1)], 1)],
  .step 557467063 3 [(.small 2, 1), (.small 3, 1), (.step 92911177 5 [(.small 2, 3), (.small 3, 2), (.step 1290433 5 [(.small 2, 6), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 557521583 5 [(.small 2, 1), (.step 6101 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1)], 1), (.step 45691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 557576161 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.step 1161617 3 [(.small 2, 4), (.small 79, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)]
]
private theorem block30_11 : Witnesses 40837 40901 := by
  exact certifyTable 40837 40901 data30_11 (by decide) (by decide) (by decide +kernel)

theorem window30part2 : Witnesses 40645 40901 := (combine (combine (combine block30_8 block30_9) block30_10) block30_11)
end Yamamura.Research.AdaptiveBandTwoCore
