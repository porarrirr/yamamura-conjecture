module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_4 : List PrimeTree := [
  .step 543757141 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 3020873 3 [(.small 2, 3), (.small 29, 2), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 543811007 5 [(.small 2, 1), (.step 271905503 5 [(.small 2, 1), (.small 11, 1), (.small 89, 1), (.step 138869 2 [(.small 2, 2), (.small 149, 1), (.small 233, 1)], 1)], 1)],
  .step 543864917 2 [(.small 2, 2), (.small 7, 4), (.step 56629 2 [(.small 2, 2), (.small 3, 2), (.small 11, 2), (.small 13, 1)], 1)],
  .step 543918707 2 [(.small 2, 1), (.small 17, 1), (.step 15997609 7 [(.small 2, 3), (.small 3, 3), (.small 11, 1), (.step 6733 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 543972551 11 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 173, 1), (.step 5717 2 [(.small 2, 2), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 544026403 2 [(.small 2, 1), (.small 3, 3), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 16763 2 [(.small 2, 1), (.small 17, 2), (.small 29, 1)], 1)],
  .step 544080283 3 [(.small 2, 1), (.small 3, 1), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1), (.step 28669 6 [(.small 2, 2), (.small 3, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)], 1)],
  .step 544134233 3 [(.small 2, 3), (.small 17, 1), (.step 4000987 3 [(.small 2, 1), (.small 3, 2), (.small 11, 3), (.small 167, 1)], 1)],
  .step 544188019 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 8245273 15 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)], 1)],
  .step 544241897 3 [(.small 2, 3), (.small 11, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 19759 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.small 89, 1)], 1)],
  .step 544295819 2 [(.small 2, 1), (.small 11, 1), (.step 24740719 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 77801 7 [(.small 2, 3), (.small 5, 2), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)], 1)],
  .step 544349653 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 589123 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)],
  .step 544403549 2 [(.small 2, 2), (.small 13, 1), (.step 10469299 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 37, 1), (.step 6737 3 [(.small 2, 4), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 544457413 2 [(.small 2, 2), (.small 3, 2), (.small 181, 1), (.step 83557 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 211, 1)], 1)],
  .step 544511327 5 [(.small 2, 1), (.small 17, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1), (.step 9371 2 [(.small 2, 1), (.small 5, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 544565191 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 29, 1), (.small 89, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)],
  .step 544619167 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 43, 1), (.step 23197 2 [(.small 2, 2), (.small 3, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 544672993 10 [(.small 2, 5), (.small 3, 1), (.step 5673677 2 [(.small 2, 2), (.small 29, 1), (.small 59, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 544726891 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 7129 7 [(.small 2, 3), (.small 3, 4), (.small 11, 1)], 1)],
  .step 544780853 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 23, 1), (.small 53, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)],
  .step 544834711 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 864817 5 [(.small 2, 4), (.small 3, 1), (.small 43, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 544888649 3 [(.small 2, 3), (.small 71, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 544942511 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1), (.step 8273 3 [(.small 2, 4), (.small 11, 1), (.small 47, 1)], 1)],
  .step 544996429 6 [(.small 2, 2), (.small 3, 1), (.step 45416369 3 [(.small 2, 4), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 545050369 13 [(.small 2, 8), (.small 3, 2), (.small 181, 1), (.step 1307 2 [(.small 2, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 545104289 3 [(.small 2, 5), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 55487 5 [(.small 2, 1), (.step 27743 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 97, 1)], 1)], 1)],
  .step 545158189 6 [(.small 2, 2), (.small 3, 4), (.small 31, 1), (.step 54277 5 [(.small 2, 2), (.small 3, 1), (.step 4523 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)],
  .step 545212121 3 [(.small 2, 3), (.small 5, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1), (.step 10657 7 [(.small 2, 5), (.small 3, 2), (.small 37, 1)], 1)],
  .step 545266081 14 [(.small 2, 5), (.small 3, 4), (.small 5, 1), (.step 42073 5 [(.small 2, 3), (.small 3, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 545319953 3 [(.small 2, 4), (.step 34082497 5 [(.small 2, 6), (.small 3, 2), (.small 7, 1), (.small 79, 1), (.small 107, 1)], 1)],
  .step 545373901 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 47, 1), (.step 12893 3 [(.small 2, 2), (.small 11, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 545427821 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.step 556559 11 [(.small 2, 1), (.step 278279 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 139, 1)], 1)], 1)]
]
private theorem block30_4 : Witnesses 40389 40453 := by
  exact certifyTable 40389 40453 data30_4 (by decide) (by decide) (by decide +kernel)

private def data30_5 : List PrimeTree := [
  .step 545481743 5 [(.small 2, 1), (.small 13, 1), (.small 157, 1), (.step 133631 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 83, 1)], 1)],
  .step 545535691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1)],
  .step 545589691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1), (.step 166847 5 [(.small 2, 1), (.step 83423 5 [(.small 2, 1), (.small 53, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 545643583 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.step 359449 7 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 545697587 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 23, 1), (.step 99689 3 [(.small 2, 3), (.small 17, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 545751487 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 1443787 3 [(.small 2, 1), (.small 3, 1), (.step 240631 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 545805461 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 462547 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 3671 13 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 545859371 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 7797991 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 259933 6 [(.small 2, 2), (.small 3, 1), (.step 21661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 19, 2)], 1)], 1)], 1)],
  .step 545913421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 109, 1), (.step 6421 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 107, 1)], 1)],
  .step 545967293 2 [(.small 2, 2), (.small 13, 1), (.small 73, 1), (.step 143827 2 [(.small 2, 1), (.small 3, 1), (.step 23971 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 47, 1)], 1)], 1)],
  .step 546021253 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 181, 1), (.step 11971 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)],
  .step 546075217 5 [(.small 2, 4), (.small 3, 3), (.step 1264063 3 [(.small 2, 1), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 546129211 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 83, 1), (.small 127, 1), (.small 157, 1)],
  .step 546183217 10 [(.small 2, 4), (.small 3, 3), (.small 29, 1), (.step 43597 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 173, 1)], 1)],
  .step 546237191 11 [(.small 2, 1), (.small 5, 1), (.step 54623719 3 [(.small 2, 1), (.small 3, 2), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 4591 11 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 546291131 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 709469 2 [(.small 2, 2), (.small 193, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 546345091 12 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 41, 1), (.step 148061 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 546399067 2 [(.small 2, 1), (.small 3, 1), (.step 3463 3 [(.small 2, 1), (.small 3, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1), (.step 26297 3 [(.small 2, 3), (.small 19, 1), (.small 173, 1)], 1)],
  .step 546453077 2 [(.small 2, 2), (.small 13, 1), (.small 83, 1), (.step 126611 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 546507037 2 [(.small 2, 2), (.small 3, 2), (.step 15180751 19 [(.small 2, 1), (.small 3, 3), (.small 5, 3), (.small 13, 1), (.small 173, 1)], 1)],
  .step 546561109 2 [(.small 2, 2), (.small 3, 4), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 546615031 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 101, 1), (.step 13877 2 [(.small 2, 2), (.step 3469 2 [(.small 2, 2), (.small 3, 1), (.small 17, 2)], 1)], 1)],
  .step 546669127 5 [(.small 2, 1), (.small 3, 2), (.small 47, 1), (.step 646181 2 [(.small 2, 2), (.small 5, 1), (.step 32309 2 [(.small 2, 2), (.small 41, 1), (.small 197, 1)], 1)], 1)],
  .step 546723007 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 2939371 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 13997 2 [(.small 2, 2), (.step 3499 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 546777029 2 [(.small 2, 2), (.small 7, 1), (.step 4327 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 103, 1)], 1), (.step 4513 7 [(.small 2, 5), (.small 3, 1), (.small 47, 1)], 1)],
  .step 546831007 3 [(.small 2, 1), (.small 3, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 216481 7 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 546885013 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 37, 1), (.step 39733 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 43, 1)], 1)],
  .step 546939049 7 [(.small 2, 3), (.small 3, 1), (.step 22789127 5 [(.small 2, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 16931 2 [(.small 2, 1), (.small 5, 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)], 1)],
  .step 546993113 3 [(.small 2, 3), (.step 68374139 6 [(.small 2, 1), (.small 7, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 6967 5 [(.small 2, 1), (.small 3, 4), (.small 43, 1)], 1)], 1)],
  .step 547047143 5 [(.small 2, 1), (.small 31, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 13033 5 [(.small 2, 3), (.small 3, 2), (.small 181, 1)], 1)],
  .step 547101073 10 [(.small 2, 4), (.small 3, 2), (.small 7, 2), (.small 17, 1), (.step 4561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)],
  .step 547155109 2 [(.small 2, 2), (.small 3, 3), (.step 5066251 2 [(.small 2, 1), (.small 3, 1), (.small 5, 4), (.small 7, 1), (.small 193, 1)], 1)]
]
private theorem block30_5 : Witnesses 40453 40517 := by
  exact certifyTable 40453 40517 data30_5 (by decide) (by decide) (by decide +kernel)

private def data30_6 : List PrimeTree := [
  .step 547209127 3 [(.small 2, 1), (.small 3, 2), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1), (.step 14983 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 227, 1)], 1)],
  .step 547263131 2 [(.small 2, 1), (.small 5, 1), (.step 54726313 5 [(.small 2, 3), (.small 3, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1), (.step 2251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 3)], 1)], 1)],
  .step 547317181 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 4229 2 [(.small 2, 2), (.small 7, 1), (.small 151, 1)], 1)],
  .step 547371199 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 197, 1), (.step 14033 3 [(.small 2, 4), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 547425233 3 [(.small 2, 4), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 83653 5 [(.small 2, 2), (.small 3, 1), (.step 6971 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 41, 1)], 1)], 1)],
  .step 547479293 2 [(.small 2, 2), (.step 136869823 5 [(.small 2, 1), (.small 3, 2), (.small 17, 2), (.small 83, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 547533403 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1), (.step 4933 2 [(.small 2, 2), (.small 3, 2), (.small 137, 1)], 1)],
  .step 547587371 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 43, 1), (.step 115769 3 [(.small 2, 3), (.small 29, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 547641461 3 [(.small 2, 2), (.small 5, 1), (.small 71, 1), (.step 385663 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 199, 1)], 1)],
  .step 547695413 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1), (.step 541201 14 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 41, 1)], 1)],
  .step 547749467 6 [(.small 2, 1), (.small 11, 1), (.step 24897703 3 [(.small 2, 1), (.small 3, 1), (.step 4149617 3 [(.small 2, 4), (.small 167, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)], 1)],
  .step 547803593 3 [(.small 2, 3), (.small 7, 1), (.small 19, 1), (.step 514853 2 [(.small 2, 2), (.small 13, 1), (.step 9901 2 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 11, 1)], 1)], 1)],
  .step 547857581 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)],
  .step 547911641 3 [(.small 2, 3), (.small 5, 1), (.step 13697791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 547965787 3 [(.small 2, 1), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 118147 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.small 97, 1)], 1)],
  .step 548019809 3 [(.small 2, 5), (.small 7, 1), (.step 2446517 2 [(.small 2, 2), (.small 19, 1), (.step 32191 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 37, 1)], 1)], 1)],
  .step 548073857 3 [(.small 2, 7), (.small 11, 3), (.step 3217 5 [(.small 2, 4), (.small 3, 1), (.small 67, 1)], 1)],
  .step 548127907 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 5373803 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 67, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 548181961 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 4568183 5 [(.small 2, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 4057 5 [(.small 2, 3), (.small 3, 1), (.small 13, 2)], 1)], 1)],
  .step 548236049 3 [(.small 2, 4), (.small 131, 1), (.step 261563 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1), (.small 157, 1)], 1)],
  .step 548290133 2 [(.small 2, 2), (.small 13, 1), (.step 10544041 22 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 548344193 3 [(.small 2, 7), (.small 11, 1), (.small 191, 1), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 548398297 5 [(.small 2, 3), (.small 3, 3), (.small 61, 1), (.step 41621 3 [(.small 2, 2), (.small 5, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 548452381 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 83, 1), (.step 15733 6 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.small 23, 1)], 1)],
  .step 548506429 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 2688757 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 32009 3 [(.small 2, 3), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)], 1)], 1)],
  .step 548560561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 2285669 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 41, 1), (.small 181, 1)], 1)],
  .step 548614609 17 [(.small 2, 4), (.small 3, 1), (.step 11429471 7 [(.small 2, 1), (.small 5, 1), (.small 13, 2), (.step 6763 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 23, 1)], 1)], 1)],
  .step 548668717 2 [(.small 2, 2), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 100049 6 [(.small 2, 4), (.small 13, 2), (.small 37, 1)], 1)],
  .step 548722807 3 [(.small 2, 1), (.small 3, 1), (.step 91453801 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.step 152423 5 [(.small 2, 1), (.small 17, 1), (.step 4483 2 [(.small 2, 1), (.small 3, 3), (.small 83, 1)], 1)], 1)], 1)],
  .step 548776901 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 67, 1), (.step 11701 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 548831033 3 [(.small 2, 3), (.small 29, 1), (.small 47, 1), (.step 50333 2 [(.small 2, 2), (.step 12583 5 [(.small 2, 1), (.small 3, 3), (.small 233, 1)], 1)], 1)],
  .step 548885147 2 [(.small 2, 1), (.small 29, 1), (.small 103, 1), (.small 139, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)]
]
private theorem block30_6 : Witnesses 40517 40581 := by
  exact certifyTable 40517 40581 data30_6 (by decide) (by decide) (by decide +kernel)

private def data30_7 : List PrimeTree := [
  .step 548939191 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 18297973 2 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.small 11, 1), (.small 23, 1), (.small 41, 1)], 1)],
  .step 548993299 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 43, 1), (.step 303983 5 [(.small 2, 1), (.small 7, 1), (.step 21713 3 [(.small 2, 4), (.small 23, 1), (.small 59, 1)], 1)], 1)],
  .step 549047449 7 [(.small 2, 3), (.small 3, 2), (.small 31, 1), (.step 245989 2 [(.small 2, 2), (.small 3, 2), (.step 6833 3 [(.small 2, 4), (.small 7, 1), (.small 61, 1)], 1)], 1)],
  .step 549101591 11 [(.small 2, 1), (.small 5, 1), (.step 54910159 3 [(.small 2, 1), (.small 3, 1), (.step 1907 2 [(.small 2, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1)], 1), (.step 4799 7 [(.small 2, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)], 1)],
  .step 549155653 2 [(.small 2, 2), (.small 3, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1), (.step 30529 13 [(.small 2, 6), (.small 3, 2), (.small 53, 1)], 1)],
  .step 549209777 3 [(.small 2, 4), (.step 34325611 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 41, 1), (.small 43, 1), (.small 59, 1)], 1)],
  .step 549263903 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 531203 2 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.step 1997 2 [(.small 2, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 549318103 3 [(.small 2, 1), (.small 3, 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1), (.step 29851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 199, 1)], 1)],
  .step 549372139 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 13080289 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1), (.small 47, 1), (.small 223, 1)], 1)],
  .step 549426391 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 300233 3 [(.small 2, 3), (.step 37529 3 [(.small 2, 3), (.step 4691 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 67, 1)], 1)], 1)], 1)],
  .step 549480403 2 [(.small 2, 1), (.small 3, 3), (.small 43, 1), (.step 236641 13 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 29, 1)], 1)],
  .step 549534553 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 3271039 7 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 32069 2 [(.small 2, 2), (.step 8017 5 [(.small 2, 4), (.small 3, 1), (.small 167, 1)], 1)], 1)], 1)],
  .step 549588707 2 [(.small 2, 1), (.small 71, 1), (.small 89, 1), (.step 43487 5 [(.small 2, 1), (.small 17, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 549642833 3 [(.small 2, 4), (.step 34352677 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1), (.small 79, 1), (.small 257, 1)], 1)],
  .step 549696971 2 [(.small 2, 1), (.small 5, 1), (.step 54969697 7 [(.small 2, 5), (.small 3, 2), (.small 31, 1), (.small 47, 1), (.small 131, 1)], 1)],
  .step 549751121 3 [(.small 2, 4), (.small 5, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1), (.step 4021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1)],
  .step 549805369 17 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 3272651 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.small 37, 1), (.small 61, 1)], 1)],
  .step 549859417 5 [(.small 2, 3), (.small 3, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 42349 2 [(.small 2, 2), (.small 3, 1), (.step 3529 17 [(.small 2, 3), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 549913643 2 [(.small 2, 1), (.step 4099 2 [(.small 2, 1), (.small 3, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1), (.step 67079 11 [(.small 2, 1), (.small 11, 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)], 1)],
  .step 549967771 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 555523 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 550021939 2 [(.small 2, 1), (.small 3, 1), (.step 91670323 5 [(.small 2, 1), (.small 3, 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1), (.step 14537 3 [(.small 2, 3), (.small 23, 1), (.small 79, 1)], 1)], 1)],
  .step 550076113 10 [(.small 2, 4), (.small 3, 2), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 4447 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 19, 1)], 1)],
  .step 550130221 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 550184407 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 4826179 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 38303 5 [(.small 2, 1), (.small 11, 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 550238599 7 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 550292723 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1), (.step 235369 11 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 550346939 2 [(.small 2, 1), (.small 43, 1), (.small 83, 1), (.step 77101 7 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 257, 1)], 1)],
  .step 550401091 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 181, 1), (.step 101363 2 [(.small 2, 1), (.small 59, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 550455263 5 [(.small 2, 1), (.small 7, 1), (.step 39318233 3 [(.small 2, 3), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 550509451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 3670063 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.step 3271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)],
  .step 550563631 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 25037 2 [(.small 2, 2), (.small 11, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 550617841 13 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 157, 1), (.step 4871 11 [(.small 2, 1), (.small 5, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)]
]
private theorem block30_7 : Witnesses 40581 40645 := by
  exact certifyTable 40581 40645 data30_7 (by decide) (by decide) (by decide +kernel)

theorem window30part1 : Witnesses 40389 40645 := (combine (combine (combine block30_4 block30_5) block30_6) block30_7)
end Yamamura.Research.AdaptiveBandTwoCore
