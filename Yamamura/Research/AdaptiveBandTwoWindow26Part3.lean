module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data26_12 : List PrimeTree := [
  .step 38901647 5 [(.small 2, 1), (.small 7, 1), (.step 2778689 3 [(.small 2, 6), (.small 11, 1), (.step 3947 2 [(.small 2, 1), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 38916037 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.step 34871 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 38930447 5 [(.small 2, 1), (.step 19465223 7 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 61, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 38944847 5 [(.small 2, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1), (.step 9277 5 [(.small 2, 2), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 38959321 26 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 324661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 38973659 2 [(.small 2, 1), (.step 19486829 2 [(.small 2, 2), (.small 17, 1), (.small 53, 1), (.step 5407 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 53, 1)], 1)], 1)],
  .step 38988119 7 [(.small 2, 1), (.small 13, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 4177 5 [(.small 2, 4), (.small 3, 2), (.small 29, 1)], 1)],
  .step 39002543 5 [(.small 2, 1), (.step 19501271 11 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.step 33053 2 [(.small 2, 2), (.step 8263 3 [(.small 2, 1), (.small 3, 5), (.small 17, 1)], 1)], 1)], 1)],
  .step 39016933 6 [(.small 2, 2), (.small 3, 1), (.step 3251411 2 [(.small 2, 1), (.small 5, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 39031403 2 [(.small 2, 1), (.step 2371 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 79, 1)], 1), (.step 8231 11 [(.small 2, 1), (.small 5, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 39045823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1), (.step 47501 3 [(.small 2, 2), (.small 5, 4), (.small 19, 1)], 1)],
  .step 39060283 2 [(.small 2, 1), (.small 3, 1), (.step 6510047 5 [(.small 2, 1), (.small 19, 1), (.step 171317 2 [(.small 2, 2), (.step 42829 2 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 39074713 5 [(.small 2, 3), (.small 3, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)],
  .step 39089153 3 [(.small 2, 10), (.small 59, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 39103523 2 [(.small 2, 1), (.step 19551761 3 [(.small 2, 4), (.small 5, 1), (.small 19, 2), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 39117989 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 107467 2 [(.small 2, 1), (.small 3, 1), (.step 17911 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 199, 1)], 1)], 1)],
  .step 39132433 5 [(.small 2, 4), (.small 3, 2), (.step 271753 5 [(.small 2, 3), (.small 3, 1), (.small 13, 2), (.small 67, 1)], 1)]
]
private theorem block26_12 : Witnesses 10803 10837 := by
  exact certifyTable 10803 10837 data26_12 (by decide) (by decide) (by decide +kernel)

theorem window26part3 : Witnesses 10803 10837 := block26_12
end Yamamura.Research.AdaptiveBandTwoCore
