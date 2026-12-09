module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_16 : List PrimeTree := [
  .step 1112881331 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1), (.step 4721 6 [(.small 2, 4), (.small 5, 1), (.small 59, 1)], 1)],
  .step 1112958377 3 [(.small 2, 3), (.step 139119797 2 [(.small 2, 2), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1), (.step 19441 13 [(.small 2, 4), (.small 3, 5), (.small 5, 1)], 1)], 1)],
  .step 1113035437 2 [(.small 2, 2), (.small 3, 2), (.step 2731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 11321 3 [(.small 2, 3), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1113112459 3 [(.small 2, 1), (.small 3, 2), (.step 61839581 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 37, 1), (.small 71, 1), (.small 107, 1)], 1)],
  .step 1113189559 12 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 23, 1), (.step 620507 2 [(.small 2, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1113266579 2 [(.small 2, 1), (.small 79, 1), (.step 7045991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 31, 1), (.small 191, 1)], 1)],
  .step 1113343697 3 [(.small 2, 4), (.small 61, 1), (.step 1140721 22 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 97, 1)], 1)],
  .step 1113420727 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 163, 1), (.step 34499 2 [(.small 2, 1), (.small 47, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1113497753 3 [(.small 2, 3), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 146977 5 [(.small 2, 5), (.small 3, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 1113574823 5 [(.small 2, 1), (.step 5087 5 [(.small 2, 1), (.step 2543 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1)], 1)], 1), (.step 109453 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 1303 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 31, 1)], 1)], 1)],
  .step 1113651871 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 37121729 6 [(.small 2, 6), (.small 7, 1), (.small 41, 1), (.small 43, 1), (.small 47, 1)], 1)],
  .step 1113729011 2 [(.small 2, 1), (.small 5, 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1), (.step 26261 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 101, 1)], 1)],
  .step 1113806093 2 [(.small 2, 2), (.small 7, 1), (.step 39778789 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 67651 11 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 41, 1)], 1)], 1)],
  .step 1113883109 2 [(.small 2, 2), (.small 13, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 28297 5 [(.small 2, 3), (.small 3, 3), (.small 131, 1)], 1)],
  .step 1113960163 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.small 109, 1), (.step 3989 2 [(.small 2, 2), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 1114037257 5 [(.small 2, 3), (.small 3, 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 8803 2 [(.small 2, 1), (.small 3, 3), (.small 163, 1)], 1)],
  .step 1114114399 6 [(.small 2, 1), (.small 3, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1), (.step 199877 2 [(.small 2, 2), (.small 107, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1114191437 2 [(.small 2, 2), (.step 278547859 2 [(.small 2, 1), (.small 3, 2), (.step 15474881 3 [(.small 2, 6), (.small 5, 1), (.small 37, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)], 1)],
  .step 1114268549 2 [(.small 2, 2), (.step 8923 2 [(.small 2, 1), (.small 3, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1), (.step 31219 10 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 43, 1)], 1)],
  .step 1114345703 5 [(.small 2, 1), (.step 557172851 2 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 97, 1), (.step 8837 2 [(.small 2, 2), (.small 47, 2)], 1)], 1)],
  .step 1114422707 2 [(.small 2, 1), (.step 557211353 3 [(.small 2, 3), (.step 69651419 2 [(.small 2, 1), (.small 101, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1114499779 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 26535709 2 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 97, 1), (.small 149, 1)], 1)],
  .step 1114576907 2 [(.small 2, 1), (.small 59, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 1114654027 7 [(.small 2, 1), (.small 3, 1), (.step 185775671 7 [(.small 2, 1), (.small 5, 1), (.step 18577567 3 [(.small 2, 1), (.small 3, 3), (.small 7, 3), (.small 17, 1), (.small 59, 1)], 1)], 1)],
  .step 1114731131 2 [(.small 2, 1), (.small 5, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 163211 6 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1114808213 2 [(.small 2, 2), (.small 7, 2), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1), (.step 6271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 1114885411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 609227 2 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1114962413 2 [(.small 2, 2), (.small 59, 1), (.small 113, 1), (.step 41809 21 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.small 67, 1)], 1)],
  .step 1115039623 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 37, 1), (.small 43, 1), (.step 6871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 229, 1)], 1)],
  .step 1115116663 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 16895707 2 [(.small 2, 1), (.small 3, 1), (.small 149, 1), (.step 18899 2 [(.small 2, 1), (.small 11, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1115193797 2 [(.small 2, 2), (.small 227, 1), (.step 1228187 2 [(.small 2, 1), (.step 614093 2 [(.small 2, 2), (.step 153523 3 [(.small 2, 1), (.small 3, 3), (.step 2843 2 [(.small 2, 1), (.small 7, 2), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1115270921 6 [(.small 2, 3), (.small 5, 1), (.small 23, 1), (.step 1212251 2 [(.small 2, 1), (.small 5, 3), (.small 13, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)]
]
private theorem block31_16 : Witnesses 57781 57845 := by
  exact certifyTable 57781 57845 data31_16 (by decide) (by decide) (by decide +kernel)

private def data31_17 : List PrimeTree := [
  .step 1115348011 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 41, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1115425141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 18590419 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 1115502317 2 [(.small 2, 2), (.step 16417 10 [(.small 2, 5), (.small 3, 3), (.small 19, 1)], 1), (.step 16987 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 149, 1)], 1)],
  .step 1115579411 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 10141631 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 53377 5 [(.small 2, 7), (.small 3, 1), (.small 139, 1)], 1)], 1)],
  .step 1115656567 3 [(.small 2, 1), (.small 3, 1), (.step 3191 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1), (.step 58271 11 [(.small 2, 1), (.small 5, 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 1115733739 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.small 239, 1), (.step 2711 7 [(.small 2, 1), (.small 5, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1115810819 2 [(.small 2, 1), (.small 41, 2), (.step 331889 3 [(.small 2, 4), (.step 20743 5 [(.small 2, 1), (.small 3, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)], 1)],
  .step 1115887991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 937721 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 197, 1)], 1)],
  .step 1115965163 2 [(.small 2, 1), (.small 13, 1), (.small 73, 1), (.step 587969 3 [(.small 2, 6), (.step 9187 3 [(.small 2, 1), (.small 3, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1116042269 2 [(.small 2, 2), (.small 11, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1), (.step 7151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1116119447 5 [(.small 2, 1), (.small 13, 1), (.step 42927671 13 [(.small 2, 1), (.small 5, 1), (.step 4292767 13 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 10369 13 [(.small 2, 7), (.small 3, 4)], 1)], 1)], 1)],
  .step 1116196597 7 [(.small 2, 2), (.small 3, 2), (.step 31005461 2 [(.small 2, 2), (.small 5, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 2411 6 [(.small 2, 1), (.small 5, 1), (.small 241, 1)], 1)], 1)],
  .step 1116273779 2 [(.small 2, 1), (.small 89, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1), (.step 5153 5 [(.small 2, 5), (.small 7, 1), (.small 23, 1)], 1)],
  .step 1116350933 2 [(.small 2, 2), (.small 197, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)],
  .step 1116428059 2 [(.small 2, 1), (.small 3, 2), (.step 62023781 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 53, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 1116505309 2 [(.small 2, 2), (.small 3, 1), (.small 97, 1), (.small 101, 1), (.step 9497 3 [(.small 2, 3), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 1116582451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 73, 1), (.small 107, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1116659573 2 [(.small 2, 2), (.small 7, 1), (.step 39880699 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 53, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 1116736801 7 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 17, 1), (.small 101, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)],
  .step 1116813947 2 [(.small 2, 1), (.small 17, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 16993 10 [(.small 2, 5), (.small 3, 2), (.small 59, 1)], 1)],
  .step 1116891133 13 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.small 139, 1), (.step 4159 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1116968299 2 [(.small 2, 1), (.small 3, 1), (.step 186161383 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 29, 1), (.small 101, 1), (.small 107, 1)], 1)],
  .step 1117045459 2 [(.small 2, 1), (.small 3, 3), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 35851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 239, 1)], 1)],
  .step 1117122641 6 [(.small 2, 4), (.small 5, 1), (.step 13964033 3 [(.small 2, 8), (.step 54547 3 [(.small 2, 1), (.small 3, 1), (.step 9091 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 1117199819 2 [(.small 2, 1), (.small 7, 1), (.step 79799987 2 [(.small 2, 1), (.small 7, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 21673 10 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 1117277023 5 [(.small 2, 1), (.small 3, 1), (.step 186212837 2 [(.small 2, 2), (.small 71, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)],
  .step 1117354229 2 [(.small 2, 2), (.step 279338557 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.step 114671 13 [(.small 2, 1), (.small 5, 1), (.step 11467 5 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 1117431449 3 [(.small 2, 3), (.small 7, 1), (.small 23, 1), (.step 867571 17 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 239, 1)], 1)],
  .step 1117508627 2 [(.small 2, 1), (.small 13, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 59779 10 [(.small 2, 1), (.small 3, 6), (.small 41, 1)], 1)],
  .step 1117585811 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 8999 7 [(.small 2, 1), (.small 11, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1117663037 2 [(.small 2, 2), (.small 7, 1), (.step 39916537 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 47, 1), (.step 3217 5 [(.small 2, 4), (.small 3, 1), (.small 67, 1)], 1)], 1)],
  .step 1117740233 3 [(.small 2, 3), (.small 7, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 13037 2 [(.small 2, 2), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)], 1)]
]
private theorem block31_17 : Witnesses 57845 57909 := by
  exact certifyTable 57845 57909 data31_17 (by decide) (by decide) (by decide +kernel)

private def data31_18 : List PrimeTree := [
  .step 1117817461 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 6210097 5 [(.small 2, 4), (.small 3, 1), (.small 67, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)],
  .step 1117894681 11 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 443609 3 [(.small 2, 3), (.small 11, 1), (.small 71, 2)], 1)],
  .step 1117971889 7 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 61, 1), (.small 103, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 1118049143 5 [(.small 2, 1), (.small 7, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1), (.step 38047 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1118126369 3 [(.small 2, 5), (.small 157, 1), (.step 222557 2 [(.small 2, 2), (.step 55639 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1118203549 10 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1210177 5 [(.small 2, 6), (.small 3, 2), (.small 11, 1), (.small 191, 1)], 1)],
  .step 1118280773 3 [(.small 2, 2), (.small 7, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1), (.step 22783 3 [(.small 2, 1), (.small 3, 1), (.step 3797 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1)], 1)], 1)],
  .step 1118357983 6 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 53, 1), (.step 55823 5 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.small 113, 1)], 1)],
  .step 1118435231 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 10167593 3 [(.small 2, 3), (.small 137, 1), (.step 9277 5 [(.small 2, 2), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 1118512459 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 8877083 2 [(.small 2, 1), (.step 4438541 3 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.step 9649 7 [(.small 2, 4), (.small 3, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 1118589683 2 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.small 29, 1), (.small 103, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)],
  .step 1118666951 17 [(.small 2, 1), (.small 5, 2), (.step 4243 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1)], 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1118744233 5 [(.small 2, 3), (.small 3, 1), (.step 46614343 3 [(.small 2, 1), (.small 3, 1), (.step 7769057 3 [(.small 2, 5), (.small 107, 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1)], 1)], 1)],
  .step 1118821423 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 9814223 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.small 53, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1118898659 2 [(.small 2, 1), (.step 559449329 3 [(.small 2, 4), (.small 17, 1), (.small 59, 1), (.small 71, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 1118975927 5 [(.small 2, 1), (.step 559487963 2 [(.small 2, 1), (.small 11, 1), (.step 25431271 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 1119053239 13 [(.small 2, 1), (.small 3, 1), (.small 113, 1), (.step 1650521 6 [(.small 2, 3), (.small 5, 1), (.step 41263 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 23, 2)], 1)], 1)],
  .step 1119130447 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1), (.step 18517 6 [(.small 2, 2), (.small 3, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)],
  .step 1119207679 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 3519521 3 [(.small 2, 5), (.small 5, 1), (.step 21997 7 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 1119285007 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 26649643 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 261271 12 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 1119362207 5 [(.small 2, 1), (.small 23, 1), (.step 24333961 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 59, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 1119439493 2 [(.small 2, 2), (.small 19, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 47059 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 1119516817 7 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 2120297 3 [(.small 2, 3), (.step 265037 2 [(.small 2, 2), (.small 173, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1119594017 3 [(.small 2, 5), (.small 31, 1), (.step 1128623 5 [(.small 2, 1), (.small 11, 1), (.small 29, 2), (.small 61, 1)], 1)],
  .step 1119671321 3 [(.small 2, 3), (.small 5, 1), (.small 59, 1), (.step 474437 2 [(.small 2, 2), (.small 17, 1), (.step 6977 3 [(.small 2, 6), (.small 109, 1)], 1)], 1)],
  .step 1119748573 5 [(.small 2, 2), (.small 3, 2), (.step 31104127 6 [(.small 2, 1), (.small 3, 2), (.small 181, 1), (.step 9547 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 43, 1)], 1)], 1)],
  .step 1119825851 2 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1), (.step 156619 11 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 113, 1)], 1)],
  .step 1119903139 2 [(.small 2, 1), (.small 3, 3), (.small 103, 1), (.small 227, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 1119980447 5 [(.small 2, 1), (.small 13, 1), (.small 23, 1), (.small 179, 1), (.step 10463 5 [(.small 2, 1), (.step 5231 7 [(.small 2, 1), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1120057709 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 3636551 7 [(.small 2, 1), (.small 5, 2), (.small 257, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1120135007 5 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.small 41, 1), (.step 31259 2 [(.small 2, 1), (.step 15629 2 [(.small 2, 2), (.step 3907 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1120212299 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1), (.step 415201 11 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 173, 1)], 1)]
]
private theorem block31_18 : Witnesses 57909 57973 := by
  exact certifyTable 57909 57973 data31_18 (by decide) (by decide) (by decide +kernel)

private def data31_19 : List PrimeTree := [
  .step 1120289591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 842323 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 10799 19 [(.small 2, 1), (.step 5399 7 [(.small 2, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)], 1)],
  .step 1120366883 2 [(.small 2, 1), (.small 19, 1), (.small 37, 1), (.step 796847 5 [(.small 2, 1), (.step 398423 5 [(.small 2, 1), (.step 199211 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)], 1)], 1)],
  .step 1120444217 3 [(.small 2, 3), (.small 67, 1), (.step 2090381 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 5501 2 [(.small 2, 2), (.small 5, 3), (.small 11, 1)], 1)], 1)],
  .step 1120521541 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 18675359 23 [(.small 2, 1), (.small 13, 1), (.small 223, 1), (.step 3221 10 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 1120598827 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1), (.step 4591 11 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)],
  .step 1120676113 5 [(.small 2, 4), (.small 3, 2), (.step 7782473 3 [(.small 2, 3), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)],
  .step 1120753411 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 127, 1), (.step 42023 5 [(.small 2, 1), (.step 21011 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 191, 1)], 1)], 1)],
  .step 1120830727 3 [(.small 2, 1), (.small 3, 1), (.step 12161 3 [(.small 2, 7), (.small 5, 1), (.small 19, 1)], 1), (.step 15361 7 [(.small 2, 10), (.small 3, 1), (.small 5, 1)], 1)],
  .step 1120908227 2 [(.small 2, 1), (.small 17, 1), (.small 149, 1), (.step 221261 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 23, 1), (.small 37, 1)], 1)],
  .step 1120985413 5 [(.small 2, 2), (.small 3, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 89909 2 [(.small 2, 2), (.small 7, 1), (.small 13, 2), (.small 19, 1)], 1)],
  .step 1121062763 2 [(.small 2, 1), (.step 2341 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 239441 3 [(.small 2, 4), (.small 5, 1), (.small 41, 1), (.small 73, 1)], 1)],
  .step 1121140019 2 [(.small 2, 1), (.step 560570009 3 [(.small 2, 3), (.step 70071251 2 [(.small 2, 1), (.small 5, 4), (.small 29, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1121217359 11 [(.small 2, 1), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1), (.step 400721 3 [(.small 2, 4), (.small 5, 1), (.step 5009 3 [(.small 2, 4), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1121294717 2 [(.small 2, 2), (.small 79, 1), (.step 3548401 7 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.step 2957 2 [(.small 2, 2), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 1121372023 3 [(.small 2, 1), (.small 3, 1), (.step 186895337 3 [(.small 2, 3), (.step 23361917 2 [(.small 2, 2), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 8627 2 [(.small 2, 1), (.small 19, 1), (.small 227, 1)], 1)], 1)], 1)],
  .step 1121449349 2 [(.small 2, 2), (.step 4483 2 [(.small 2, 1), (.small 3, 3), (.small 83, 1)], 1), (.step 62539 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 1121526689 3 [(.small 2, 5), (.small 43, 1), (.step 815063 5 [(.small 2, 1), (.small 19, 1), (.small 89, 1), (.small 241, 1)], 1)],
  .step 1121604041 6 [(.small 2, 3), (.small 5, 1), (.small 71, 1), (.step 394931 2 [(.small 2, 1), (.small 5, 1), (.small 73, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1121681419 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 37, 1), (.small 89, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)],
  .step 1121758723 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 101, 1), (.small 181, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)],
  .step 1121836061 2 [(.small 2, 2), (.small 5, 1), (.small 31, 1), (.step 1809413 2 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 41, 1), (.small 59, 1)], 1)],
  .step 1121913431 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.small 43, 1), (.step 8179 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 47, 1)], 1)],
  .step 1121990783 7 [(.small 2, 1), (.small 11, 1), (.small 89, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 1122068201 3 [(.small 2, 3), (.small 5, 2), (.small 11, 1), (.step 510031 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)],
  .step 1122145499 2 [(.small 2, 1), (.step 561072749 2 [(.small 2, 2), (.step 140268187 2 [(.small 2, 1), (.small 3, 4), (.small 29, 1), (.small 73, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1122223027 2 [(.small 2, 1), (.small 3, 1), (.step 187037171 2 [(.small 2, 1), (.small 5, 1), (.step 18703717 2 [(.small 2, 2), (.small 3, 1), (.step 1558643 2 [(.small 2, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 1122300217 7 [(.small 2, 3), (.small 3, 2), (.small 41, 1), (.small 47, 1), (.step 8089 17 [(.small 2, 3), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1122377593 15 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 8779 11 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 1122454951 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 41, 1), (.small 229, 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 1122532363 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 8908987 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 4597 5 [(.small 2, 2), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)], 1)],
  .step 1122609721 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 322589 2 [(.small 2, 2), (.small 7, 1), (.small 41, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1122687149 2 [(.small 2, 2), (.small 11, 1), (.small 73, 1), (.step 349529 3 [(.small 2, 3), (.step 43691 6 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 257, 1)], 1)], 1)]
]
private theorem block31_19 : Witnesses 57973 58037 := by
  exact certifyTable 57973 58037 data31_19 (by decide) (by decide) (by decide +kernel)

theorem window31part4 : Witnesses 57781 58037 := (combine (combine (combine block31_16 block31_17) block31_18) block31_19)
end Yamamura.Research.AdaptiveBandTwoCore
