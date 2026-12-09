module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_12 : List PrimeTree := [
  .step 557630641 11 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 110641 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 557685143 7 [(.small 2, 1), (.small 7, 1), (.step 39834653 2 [(.small 2, 2), (.small 11, 2), (.small 13, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 557739703 5 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 37, 1), (.small 109, 1), (.small 197, 1)],
  .step 557794243 14 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.step 607619 2 [(.small 2, 1), (.small 11, 1), (.small 71, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 557848849 7 [(.small 2, 4), (.small 3, 1), (.small 149, 1), (.step 77999 11 [(.small 2, 1), (.small 59, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 557903317 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.small 61, 1), (.step 20599 3 [(.small 2, 1), (.small 3, 1), (.step 3433 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 557957893 2 [(.small 2, 2), (.small 3, 1), (.step 4363 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1), (.step 10657 7 [(.small 2, 5), (.small 3, 2), (.small 37, 1)], 1)],
  .step 558012439 3 [(.small 2, 1), (.small 3, 2), (.small 73, 1), (.step 424667 2 [(.small 2, 1), (.small 11, 1), (.small 97, 1), (.small 199, 1)], 1)],
  .step 558067001 3 [(.small 2, 3), (.small 5, 3), (.step 558067 2 [(.small 2, 1), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 558121549 2 [(.small 2, 2), (.small 3, 1), (.small 83, 1), (.small 229, 1), (.step 2447 5 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 558176107 3 [(.small 2, 1), (.small 3, 1), (.step 93029351 21 [(.small 2, 1), (.small 5, 2), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 4783 6 [(.small 2, 1), (.small 3, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)], 1)],
  .step 558230707 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 2819347 2 [(.small 2, 1), (.small 3, 1), (.step 469891 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.small 227, 1)], 1)], 1)],
  .step 558285251 2 [(.small 2, 1), (.small 5, 3), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1)],
  .step 558339779 2 [(.small 2, 1), (.small 43, 1), (.step 6492323 2 [(.small 2, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 3779 2 [(.small 2, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)], 1)],
  .step 558394367 5 [(.small 2, 1), (.small 61, 1), (.small 89, 1), (.step 51427 2 [(.small 2, 1), (.small 3, 2), (.step 2857 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 558448927 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1), (.step 9151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 61, 1)], 1)],
  .step 558503527 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 163, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)],
  .step 558558101 3 [(.small 2, 2), (.small 5, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 20611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 229, 1)], 1)],
  .step 558612667 2 [(.small 2, 1), (.small 3, 3), (.step 1759 6 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 5881 31 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)],
  .step 558667253 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 29, 1), (.step 33679 3 [(.small 2, 1), (.small 3, 2), (.step 1871 14 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 558721871 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 11551 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1)], 1)],
  .step 558776423 5 [(.small 2, 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1), (.step 177841 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 19, 1)], 1)],
  .step 558831103 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 3211673 3 [(.small 2, 3), (.small 233, 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 558885623 5 [(.small 2, 1), (.small 29, 1), (.small 103, 1), (.step 93553 5 [(.small 2, 4), (.small 3, 1), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 558940211 2 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 206251 2 [(.small 2, 1), (.small 3, 1), (.small 5, 5), (.small 11, 1)], 1)],
  .step 558994859 2 [(.small 2, 1), (.small 19, 1), (.step 14710391 11 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 35879 7 [(.small 2, 1), (.step 17939 2 [(.small 2, 1), (.step 8969 3 [(.small 2, 3), (.small 19, 1), (.small 59, 1)], 1)], 1)], 1)], 1)],
  .step 559049453 2 [(.small 2, 2), (.small 13, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 9181 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)],
  .step 559104061 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 43, 1), (.small 59, 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)],
  .step 559158629 3 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 29, 1), (.step 40507 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 157, 1)], 1)],
  .step 559213231 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 305581 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 559267843 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.step 459169 11 [(.small 2, 5), (.small 3, 1), (.step 4783 6 [(.small 2, 1), (.small 3, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)], 1)],
  .step 559322461 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.step 100237 5 [(.small 2, 2), (.small 3, 1), (.step 8353 5 [(.small 2, 5), (.small 3, 2), (.small 29, 1)], 1)], 1)]
]
private theorem block30_12 : Witnesses 40901 40965 := by
  exact certifyTable 40901 40965 data30_12 (by decide) (by decide) (by decide +kernel)

private def data30_13 : List PrimeTree := [
  .step 559377079 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 97, 1), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 559431871 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 34469 10 [(.small 2, 2), (.small 7, 1), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 559486393 5 [(.small 2, 3), (.small 3, 1), (.step 4421 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 559541029 2 [(.small 2, 2), (.small 3, 1), (.step 46628419 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 165349 2 [(.small 2, 2), (.small 3, 3), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 559595611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 888247 3 [(.small 2, 1), (.small 3, 4), (.step 5483 2 [(.small 2, 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 559650277 2 [(.small 2, 2), (.small 3, 3), (.step 5181947 5 [(.small 2, 1), (.small 7, 2), (.small 11, 2), (.small 19, 1), (.small 23, 1)], 1)],
  .step 559704853 2 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.small 181, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)],
  .step 559759489 19 [(.small 2, 7), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 559814137 20 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1), (.step 2011 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1)],
  .step 559868767 3 [(.small 2, 1), (.small 3, 1), (.step 93311461 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 559923439 3 [(.small 2, 1), (.small 3, 1), (.step 93320573 2 [(.small 2, 2), (.small 73, 1), (.step 319591 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.small 67, 1)], 1)], 1)],
  .step 559978063 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 784283 2 [(.small 2, 1), (.small 19, 1), (.step 20639 11 [(.small 2, 1), (.small 17, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 560032721 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.small 59, 1), (.step 9127 3 [(.small 2, 1), (.small 3, 3), (.small 13, 2)], 1)],
  .step 560087369 3 [(.small 2, 3), (.step 70010921 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 61, 1), (.step 4099 2 [(.small 2, 1), (.small 3, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 560142031 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)],
  .step 560196743 5 [(.small 2, 1), (.small 7, 1), (.small 79, 1), (.step 506507 2 [(.small 2, 1), (.small 7, 1), (.small 11, 2), (.small 13, 1), (.small 23, 1)], 1)],
  .step 560251357 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 127, 1), (.step 52517 2 [(.small 2, 2), (.small 19, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 560306017 5 [(.small 2, 5), (.small 3, 2), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)],
  .step 560360699 2 [(.small 2, 1), (.small 17, 1), (.small 151, 1), (.step 109147 3 [(.small 2, 1), (.small 3, 1), (.step 18191 29 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 107, 1)], 1)], 1)],
  .step 560415607 5 [(.small 2, 1), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)],
  .step 560470103 5 [(.small 2, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 793867 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 43, 1), (.small 181, 1)], 1)],
  .step 560524687 6 [(.small 2, 1), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 277213 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 560579381 2 [(.small 2, 2), (.small 5, 1), (.step 28028969 3 [(.small 2, 3), (.small 11, 1), (.small 233, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 560634073 5 [(.small 2, 3), (.small 3, 1), (.step 23359753 5 [(.small 2, 3), (.small 3, 4), (.small 13, 1), (.small 47, 1), (.small 59, 1)], 1)],
  .step 560688811 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 4483 2 [(.small 2, 1), (.small 3, 3), (.small 83, 1)], 1)],
  .step 560743411 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 18307 11 [(.small 2, 1), (.small 3, 4), (.small 113, 1)], 1)],
  .step 560798111 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 2951569 7 [(.small 2, 4), (.small 3, 2), (.small 103, 1), (.small 199, 1)], 1)],
  .step 560852891 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 53, 1), (.step 81401 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.small 37, 1)], 1)],
  .step 560907527 5 [(.small 2, 1), (.small 71, 1), (.small 83, 1), (.step 47591 11 [(.small 2, 1), (.small 5, 1), (.step 4759 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 61, 1)], 1)], 1)],
  .step 560962187 2 [(.small 2, 1), (.step 280481093 2 [(.small 2, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 198641 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.small 191, 1)], 1)], 1)],
  .step 561016931 2 [(.small 2, 1), (.small 5, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 98597 2 [(.small 2, 2), (.small 157, 2)], 1)],
  .step 561071657 3 [(.small 2, 3), (.small 61, 1), (.step 1149737 3 [(.small 2, 3), (.small 7, 3), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)]
]
private theorem block30_13 : Witnesses 40965 41029 := by
  exact certifyTable 40965 41029 data30_13 (by decide) (by decide) (by decide +kernel)

private def data30_14 : List PrimeTree := [
  .step 561126299 2 [(.small 2, 1), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1), (.step 216317 2 [(.small 2, 2), (.small 41, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 561181021 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 9353017 15 [(.small 2, 3), (.small 3, 3), (.small 19, 1), (.small 43, 1), (.small 53, 1)], 1)],
  .step 561235799 11 [(.small 2, 1), (.small 41, 1), (.step 6844339 2 [(.small 2, 1), (.small 3, 5), (.step 14083 3 [(.small 2, 1), (.small 3, 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 561290417 3 [(.small 2, 4), (.step 35080651 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 11, 1), (.small 19, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 561345163 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 67, 1), (.step 199483 3 [(.small 2, 1), (.small 3, 1), (.step 33247 5 [(.small 2, 1), (.small 3, 2), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 561399851 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 53, 1), (.step 19259 2 [(.small 2, 1), (.step 9629 2 [(.small 2, 2), (.small 29, 1), (.small 83, 1)], 1)], 1)],
  .step 561454571 2 [(.small 2, 1), (.small 5, 1), (.step 2131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1), (.step 26347 3 [(.small 2, 1), (.small 3, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 561509287 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 423461 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 561564079 3 [(.small 2, 1), (.small 3, 1), (.step 3389 3 [(.small 2, 2), (.small 7, 1), (.small 11, 2)], 1), (.step 27617 3 [(.small 2, 5), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 561618751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 5), (.small 7, 1), (.small 11, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)],
  .step 561673507 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 113, 1), (.step 48731 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 561728213 2 [(.small 2, 2), (.small 17, 1), (.small 149, 1), (.step 55441 38 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 561782971 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 199, 1), (.step 4481 3 [(.small 2, 7), (.small 5, 1), (.small 7, 1)], 1)],
  .step 561837791 7 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.small 83, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)],
  .step 561892423 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 31, 1), (.small 89, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 561947203 2 [(.small 2, 1), (.small 3, 2), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1), (.step 29761 17 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 562001939 2 [(.small 2, 1), (.step 281000969 3 [(.small 2, 3), (.small 47, 1), (.step 747343 3 [(.small 2, 1), (.small 3, 2), (.step 41519 7 [(.small 2, 1), (.step 20759 7 [(.small 2, 1), (.small 97, 1), (.small 107, 1)], 1)], 1)], 1)], 1)],
  .step 562056673 5 [(.small 2, 5), (.small 3, 1), (.step 5854757 2 [(.small 2, 2), (.small 113, 1), (.step 12953 3 [(.small 2, 3), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)], 1)],
  .step 562111453 11 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 8231 11 [(.small 2, 1), (.small 5, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 562166191 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 2082097 5 [(.small 2, 4), (.small 3, 2), (.small 19, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 562221013 2 [(.small 2, 2), (.small 3, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 68597 2 [(.small 2, 2), (.small 11, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 562275713 3 [(.small 2, 7), (.step 4392779 6 [(.small 2, 1), (.small 13, 1), (.small 107, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 562330459 2 [(.small 2, 1), (.small 3, 3), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 17327 5 [(.small 2, 1), (.step 8663 5 [(.small 2, 1), (.small 61, 1), (.small 71, 1)], 1)], 1)],
  .step 562385267 2 [(.small 2, 1), (.step 281192633 3 [(.small 2, 3), (.small 7, 1), (.step 2213 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1)], 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1)], 1)],
  .step 562439981 2 [(.small 2, 2), (.small 5, 1), (.step 28121999 11 [(.small 2, 1), (.small 37, 2), (.step 10271 7 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 79, 1)], 1)], 1)],
  .step 562494769 17 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 1065331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 89, 1)], 1)],
  .step 562549531 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 986929 7 [(.small 2, 4), (.small 3, 1), (.small 29, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 562604347 2 [(.small 2, 1), (.small 3, 3), (.small 43, 1), (.small 79, 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 562659091 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 47, 1), (.small 109, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)],
  .step 562713901 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 267959 17 [(.small 2, 1), (.step 133979 2 [(.small 2, 1), (.small 13, 1), (.step 5153 5 [(.small 2, 5), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 562768651 7 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 211, 1), (.step 5927 5 [(.small 2, 1), (.step 2963 2 [(.small 2, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 562823519 11 [(.small 2, 1), (.small 103, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)]
]
private theorem block30_14 : Witnesses 41029 41093 := by
  exact certifyTable 41029 41093 data30_14 (by decide) (by decide) (by decide +kernel)

private def data30_15 : List PrimeTree := [
  .step 562878269 2 [(.small 2, 2), (.small 19, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 20981 2 [(.small 2, 2), (.small 5, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 562933031 17 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.step 165083 2 [(.small 2, 1), (.small 59, 1), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1)], 1)],
  .step 562987823 5 [(.small 2, 1), (.small 19, 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1), (.step 9151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 61, 1)], 1)],
  .step 563042617 29 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)],
  .step 563097461 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.step 1656169 19 [(.small 2, 3), (.small 3, 1), (.small 151, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 563152207 3 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 861089 3 [(.small 2, 5), (.small 71, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 563207107 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)],
  .step 563261857 10 [(.small 2, 5), (.small 3, 1), (.step 5867311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 257, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 563316643 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 229, 1), (.step 2789 2 [(.small 2, 2), (.small 17, 1), (.small 41, 1)], 1)],
  .step 563371493 2 [(.small 2, 2), (.small 127, 1), (.step 1108999 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 563426267 2 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.step 1140539 6 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 563481169 14 [(.small 2, 4), (.small 3, 1), (.small 109, 1), (.step 107699 2 [(.small 2, 1), (.step 53849 3 [(.small 2, 3), (.small 53, 1), (.small 127, 1)], 1)], 1)],
  .step 563535923 2 [(.small 2, 1), (.small 47, 1), (.step 5995063 5 [(.small 2, 1), (.small 3, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 563590751 11 [(.small 2, 1), (.small 5, 3), (.small 83, 1), (.small 157, 1), (.small 173, 1)],
  .step 563645609 3 [(.small 2, 3), (.small 17, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 563700407 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 574033 5 [(.small 2, 4), (.small 3, 1), (.step 11959 3 [(.small 2, 1), (.small 3, 1), (.step 1993 5 [(.small 2, 3), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 563755211 2 [(.small 2, 1), (.small 5, 1), (.step 56375521 13 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 257, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 563810173 5 [(.small 2, 2), (.small 3, 1), (.small 97, 1), (.step 484373 3 [(.small 2, 2), (.small 7, 1), (.step 17299 2 [(.small 2, 1), (.small 3, 2), (.small 31, 2)], 1)], 1)],
  .step 563864927 5 [(.small 2, 1), (.step 281932463 5 [(.small 2, 1), (.small 7, 1), (.step 20138033 3 [(.small 2, 4), (.step 1258627 2 [(.small 2, 1), (.small 3, 1), (.step 209771 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)], 1)], 1)], 1)],
  .step 563919743 5 [(.small 2, 1), (.step 281959871 7 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 687707 2 [(.small 2, 1), (.small 29, 1), (.small 71, 1), (.small 167, 1)], 1)], 1)],
  .step 563974591 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 354701 2 [(.small 2, 2), (.small 5, 2), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)], 1)],
  .step 564029423 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 545483 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 564084281 3 [(.small 2, 3), (.small 5, 1), (.step 14102107 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 139, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 564139139 2 [(.small 2, 1), (.small 89, 1), (.step 3169321 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 4), (.small 11, 1)], 1)],
  .step 564194023 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13433191 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 23567 5 [(.small 2, 1), (.step 11783 5 [(.small 2, 1), (.small 43, 1), (.small 137, 1)], 1)], 1)], 1)],
  .step 564248821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 9404147 2 [(.small 2, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 10289 3 [(.small 2, 4), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 564303739 2 [(.small 2, 1), (.small 3, 1), (.step 94050623 5 [(.small 2, 1), (.step 47025311 7 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.small 83, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)], 1)], 1)],
  .step 564358579 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 4787 2 [(.small 2, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 564413513 3 [(.small 2, 3), (.small 13, 1), (.small 97, 1), (.step 55949 2 [(.small 2, 2), (.small 71, 1), (.small 197, 1)], 1)],
  .step 564468287 5 [(.small 2, 1), (.step 282234143 5 [(.small 2, 1), (.step 141117071 7 [(.small 2, 1), (.small 5, 1), (.step 14111707 2 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.step 6857 3 [(.small 2, 3), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 564523181 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 2171243 2 [(.small 2, 1), (.small 43, 1), (.step 25247 5 [(.small 2, 1), (.small 13, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 564578029 6 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 2240389 2 [(.small 2, 2), (.small 3, 2), (.step 62233 7 [(.small 2, 3), (.small 3, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)], 1)], 1)]
]
private theorem block30_15 : Witnesses 41093 41157 := by
  exact certifyTable 41093 41157 data30_15 (by decide) (by decide) (by decide +kernel)

theorem window30part3 : Witnesses 40901 41157 := (combine (combine (combine block30_12 block30_13) block30_14) block30_15)
end Yamamura.Research.AdaptiveBandTwoCore
