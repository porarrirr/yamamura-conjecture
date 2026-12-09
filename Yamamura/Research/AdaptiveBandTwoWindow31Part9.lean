module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_36 : List PrimeTree := [
  .step 1162733959 3 [(.small 2, 1), (.small 3, 2), (.step 64596331 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1), (.step 15271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 1162812659 2 [(.small 2, 1), (.small 7, 1), (.step 83058047 5 [(.small 2, 1), (.small 41, 1), (.step 1012903 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 103, 1), (.small 149, 1)], 1)], 1)],
  .step 1162891417 10 [(.small 2, 3), (.small 3, 1), (.small 29, 1), (.small 59, 1), (.step 28319 7 [(.small 2, 1), (.step 14159 13 [(.small 2, 1), (.step 7079 7 [(.small 2, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)], 1)], 1)],
  .step 1162970173 11 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 354997 13 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.small 173, 1)], 1)],
  .step 1163048977 10 [(.small 2, 4), (.small 3, 3), (.small 19, 1), (.step 141697 10 [(.small 2, 7), (.small 3, 3), (.small 41, 1)], 1)],
  .step 1163127701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 2), (.step 237373 2 [(.small 2, 2), (.small 3, 1), (.small 131, 1), (.small 151, 1)], 1)],
  .step 1163206477 2 [(.small 2, 2), (.small 3, 2), (.small 53, 1), (.small 59, 1), (.step 10333 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1)],
  .step 1163285213 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 597169 14 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 1163364131 2 [(.small 2, 1), (.small 5, 1), (.step 116336413 2 [(.small 2, 2), (.small 3, 4), (.step 359063 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1163442857 3 [(.small 2, 3), (.small 23, 1), (.small 53, 2), (.step 2251 7 [(.small 2, 1), (.small 3, 2), (.small 5, 3)], 1)],
  .step 1163521529 3 [(.small 2, 3), (.small 13, 1), (.small 29, 1), (.step 385783 5 [(.small 2, 1), (.small 3, 1), (.small 113, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 1163600351 11 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 29, 1), (.step 72953 3 [(.small 2, 3), (.small 11, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 1163679091 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 83, 1), (.step 66763 3 [(.small 2, 1), (.small 3, 2), (.step 3709 2 [(.small 2, 2), (.small 3, 2), (.small 103, 1)], 1)], 1)],
  .step 1163757869 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 3197137 5 [(.small 2, 4), (.small 3, 1), (.small 43, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1)], 1)],
  .step 1163836657 5 [(.small 2, 4), (.small 3, 2), (.step 8082199 3 [(.small 2, 1), (.small 3, 2), (.step 449011 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1163915531 10 [(.small 2, 1), (.small 5, 1), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1), (.step 132113 3 [(.small 2, 4), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1163994263 5 [(.small 2, 1), (.small 31, 1), (.small 43, 1), (.step 436607 5 [(.small 2, 1), (.small 199, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)],
  .step 1164073069 2 [(.small 2, 2), (.small 3, 2), (.small 59, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)],
  .step 1164151811 6 [(.small 2, 1), (.small 5, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1), (.step 80231 7 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.small 113, 1)], 1)],
  .step 1164230609 3 [(.small 2, 4), (.small 47, 1), (.step 1548179 2 [(.small 2, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 2297 5 [(.small 2, 3), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 1164309467 2 [(.small 2, 1), (.step 582154733 2 [(.small 2, 2), (.small 17, 1), (.step 8561099 2 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1164388237 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1), (.step 3677 2 [(.small 2, 2), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 1164467053 6 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 4620901 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 73, 1), (.small 211, 1)], 1)],
  .step 1164545861 2 [(.small 2, 2), (.small 5, 1), (.step 58227293 2 [(.small 2, 2), (.step 14556823 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 67, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 1164624673 10 [(.small 2, 5), (.small 3, 1), (.step 12131507 2 [(.small 2, 1), (.small 17, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)], 1)],
  .step 1164703699 2 [(.small 2, 1), (.small 3, 4), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 17929 11 [(.small 2, 3), (.small 3, 3), (.small 83, 1)], 1)],
  .step 1164782263 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 27732911 13 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 137, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1164861133 11 [(.small 2, 2), (.small 3, 1), (.small 137, 1), (.small 233, 1), (.step 3041 3 [(.small 2, 5), (.small 5, 1), (.small 19, 1)], 1)],
  .step 1164940019 2 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 2302253 2 [(.small 2, 2), (.small 29, 1), (.small 89, 1), (.small 223, 1)], 1)],
  .step 1165018867 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 43, 1), (.step 410507 2 [(.small 2, 1), (.step 205253 2 [(.small 2, 2), (.small 23, 2), (.small 97, 1)], 1)], 1)],
  .step 1165097629 7 [(.small 2, 2), (.small 3, 3), (.small 157, 1), (.step 68713 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1165176457 5 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.step 683789 2 [(.small 2, 2), (.small 7, 1), (.step 24421 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 37, 1)], 1)], 1)]
]
private theorem block31_36 : Witnesses 59061 59125 := by
  exact certifyTable 59061 59125 data31_36 (by decide) (by decide) (by decide +kernel)

private def data31_37 : List PrimeTree := [
  .step 1165255211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.step 723761 3 [(.small 2, 4), (.small 5, 1), (.small 83, 1), (.small 109, 1)], 1)],
  .step 1165334059 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 9248683 2 [(.small 2, 1), (.small 3, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 5021 3 [(.small 2, 2), (.small 5, 1), (.small 251, 1)], 1)], 1)],
  .step 1165412933 2 [(.small 2, 2), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 930841 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 7757 2 [(.small 2, 2), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1165491799 15 [(.small 2, 1), (.small 3, 1), (.step 194248633 5 [(.small 2, 3), (.small 3, 1), (.step 2287 19 [(.small 2, 1), (.small 3, 2), (.small 127, 1)], 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)],
  .step 1165570583 7 [(.small 2, 1), (.small 11, 1), (.small 79, 1), (.step 670639 6 [(.small 2, 1), (.small 3, 1), (.step 111773 2 [(.small 2, 2), (.step 27943 5 [(.small 2, 1), (.small 3, 1), (.step 4657 15 [(.small 2, 4), (.small 3, 1), (.small 97, 1)], 1)], 1)], 1)], 1)],
  .step 1165649437 2 [(.small 2, 2), (.small 3, 2), (.small 7, 2), (.step 660799 3 [(.small 2, 1), (.small 3, 4), (.step 4079 11 [(.small 2, 1), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1165728307 2 [(.small 2, 1), (.small 3, 1), (.step 6221 3 [(.small 2, 2), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1), (.step 31231 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1165807157 2 [(.small 2, 2), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 880519 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 1165886039 13 [(.small 2, 1), (.step 4451 2 [(.small 2, 1), (.small 5, 2), (.small 89, 1)], 1), (.step 130969 13 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 107, 1)], 1)],
  .step 1165964819 2 [(.small 2, 1), (.step 582982409 3 [(.small 2, 3), (.step 7393 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 9857 5 [(.small 2, 7), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 1166043691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 2), (.small 41, 1), (.step 6449 3 [(.small 2, 4), (.small 13, 1), (.small 31, 1)], 1)],
  .step 1166122553 3 [(.small 2, 3), (.small 7, 1), (.step 4027 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 61, 1)], 1), (.step 5171 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 1166201419 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1), (.step 352753 10 [(.small 2, 4), (.small 3, 1), (.step 7349 2 [(.small 2, 2), (.small 11, 1), (.small 167, 1)], 1)], 1)],
  .step 1166280391 12 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1), (.small 67, 1), (.step 5861 3 [(.small 2, 2), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 1166359297 10 [(.small 2, 8), (.small 3, 1), (.small 109, 1), (.step 13933 2 [(.small 2, 2), (.small 3, 4), (.small 43, 1)], 1)],
  .step 1166438011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 83, 1), (.step 9967 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 151, 1)], 1)],
  .step 1166516891 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1), (.step 1381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1166595791 11 [(.small 2, 1), (.small 5, 1), (.small 59, 1), (.small 211, 1), (.step 9371 2 [(.small 2, 1), (.small 5, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)],
  .step 1166674679 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1), (.small 97, 1), (.step 20113 10 [(.small 2, 4), (.small 3, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 1166753543 5 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 1991047 5 [(.small 2, 1), (.small 3, 1), (.step 331841 6 [(.small 2, 6), (.small 5, 1), (.small 17, 1), (.small 61, 1)], 1)], 1)],
  .step 1166832413 2 [(.small 2, 2), (.small 23, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1), (.step 10253 2 [(.small 2, 2), (.small 11, 1), (.small 233, 1)], 1)],
  .step 1166911349 3 [(.small 2, 2), (.small 17, 1), (.small 23, 1), (.step 746107 3 [(.small 2, 1), (.small 3, 1), (.step 124351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 1166990243 2 [(.small 2, 1), (.small 11, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 72367 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 1167069097 5 [(.small 2, 3), (.small 3, 2), (.small 37, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 1427 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 1167148013 2 [(.small 2, 2), (.step 3251 6 [(.small 2, 1), (.small 5, 3), (.small 13, 1)], 1), (.step 89753 3 [(.small 2, 3), (.small 13, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1167226927 3 [(.small 2, 1), (.small 3, 1), (.step 194537821 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 5821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)],
  .step 1167305779 2 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.step 1508147 2 [(.small 2, 1), (.step 754073 3 [(.small 2, 3), (.small 11, 2), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 1167384709 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 83, 1), (.step 55813 2 [(.small 2, 2), (.small 3, 1), (.step 4651 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 31, 1)], 1)], 1)],
  .step 1167463771 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 3537769 37 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 23, 1), (.small 29, 1)], 1)],
  .step 1167542513 3 [(.small 2, 4), (.small 53, 1), (.step 1376819 2 [(.small 2, 1), (.small 47, 1), (.small 97, 1), (.small 151, 1)], 1)],
  .step 1167621437 2 [(.small 2, 2), (.small 193, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)],
  .step 1167700367 5 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.step 4389851 6 [(.small 2, 1), (.small 5, 2), (.step 87797 2 [(.small 2, 2), (.small 47, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)]
]
private theorem block31_37 : Witnesses 59125 59189 := by
  exact certifyTable 59125 59189 data31_37 (by decide) (by decide) (by decide +kernel)

private def data31_38 : List PrimeTree := [
  .step 1167779281 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 4865747 2 [(.small 2, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1)], 1)],
  .step 1167858179 2 [(.small 2, 1), (.small 89, 1), (.step 6561001 11 [(.small 2, 3), (.small 3, 8), (.small 5, 3)], 1)],
  .step 1167937093 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 241, 1), (.step 19231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 1168016021 2 [(.small 2, 2), (.small 5, 1), (.small 223, 1), (.step 261887 5 [(.small 2, 1), (.small 37, 1), (.step 3539 2 [(.small 2, 1), (.small 29, 1), (.small 61, 1)], 1)], 1)],
  .step 1168094969 3 [(.small 2, 3), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 148537 10 [(.small 2, 3), (.small 3, 2), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1168173971 2 [(.small 2, 1), (.small 5, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 234103 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 3547 2 [(.small 2, 1), (.small 3, 2), (.small 197, 1)], 1)], 1)],
  .step 1168252847 5 [(.small 2, 1), (.small 23, 1), (.small 61, 1), (.small 223, 1), (.step 1867 2 [(.small 2, 1), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1168331743 3 [(.small 2, 1), (.small 3, 3), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1), (.step 10357 2 [(.small 2, 2), (.small 3, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 1168410703 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 4749637 6 [(.small 2, 2), (.small 3, 1), (.step 395803 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)], 1)], 1)],
  .step 1168489649 3 [(.small 2, 4), (.small 61, 1), (.small 67, 1), (.small 107, 1), (.small 167, 1)],
  .step 1168568563 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 3974723 2 [(.small 2, 1), (.small 23, 1), (.small 71, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 1168647563 2 [(.small 2, 1), (.small 53, 1), (.step 11024977 10 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.small 59, 1), (.small 229, 1)], 1)],
  .step 1168726459 3 [(.small 2, 1), (.small 3, 1), (.step 194787743 5 [(.small 2, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 362059 2 [(.small 2, 1), (.small 3, 1), (.step 60343 3 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1168805503 13 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.small 53, 1), (.small 83, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)],
  .step 1168884443 2 [(.small 2, 1), (.small 11, 2), (.small 131, 1), (.step 36871 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1168963331 6 [(.small 2, 1), (.small 5, 1), (.small 233, 1), (.step 501701 2 [(.small 2, 2), (.small 5, 2), (.small 29, 1), (.small 173, 1)], 1)],
  .step 1169042293 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 2952127 3 [(.small 2, 1), (.small 3, 4), (.step 18223 3 [(.small 2, 1), (.small 3, 1), (.step 3037 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1169121271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 257, 1), (.step 151637 2 [(.small 2, 2), (.small 167, 1), (.small 227, 1)], 1)],
  .step 1169200217 3 [(.small 2, 3), (.small 23, 1), (.small 31, 1), (.step 204979 3 [(.small 2, 1), (.small 3, 1), (.small 127, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 1169279197 2 [(.small 2, 2), (.small 3, 1), (.small 163, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)],
  .step 1169358181 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 847361 6 [(.small 2, 9), (.small 5, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 1169437183 3 [(.small 2, 1), (.small 3, 1), (.step 4801 7 [(.small 2, 6), (.small 3, 1), (.small 5, 2)], 1), (.step 40597 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 199, 1)], 1)],
  .step 1169516123 2 [(.small 2, 1), (.small 17, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 110603 2 [(.small 2, 1), (.small 17, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1169595101 2 [(.small 2, 2), (.small 5, 2), (.step 11695951 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 47, 1), (.small 79, 1)], 1)],
  .step 1169674061 2 [(.small 2, 2), (.small 5, 1), (.step 58483703 5 [(.small 2, 1), (.step 4937 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1), (.step 5923 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1169753063 5 [(.small 2, 1), (.step 584876531 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 8355379 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 29629 7 [(.small 2, 2), (.small 3, 2), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)], 1)], 1)],
  .step 1169832031 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 51241 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)],
  .step 1169911063 3 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.small 83, 1), (.step 18211 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1169990021 2 [(.small 2, 2), (.small 5, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 199657 7 [(.small 2, 3), (.small 3, 2), (.small 47, 1), (.small 59, 1)], 1)],
  .step 1170069007 3 [(.small 2, 1), (.small 3, 1), (.step 195011501 2 [(.small 2, 2), (.small 5, 3), (.small 79, 1), (.step 4937 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1170148019 2 [(.small 2, 1), (.small 13, 1), (.small 71, 1), (.step 633883 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 1170227017 10 [(.small 2, 3), (.small 3, 2), (.small 7, 2), (.step 331697 3 [(.small 2, 4), (.step 20731 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)]
]
private theorem block31_38 : Witnesses 59189 59253 := by
  exact certifyTable 59189 59253 data31_38 (by decide) (by decide) (by decide +kernel)

private def data31_39 : List PrimeTree := [
  .step 1170306023 5 [(.small 2, 1), (.step 6101 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1)], 1), (.step 95911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 139, 1)], 1)],
  .step 1170385019 2 [(.small 2, 1), (.small 11, 1), (.step 953 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1)], 1), (.step 55823 5 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.small 113, 1)], 1)],
  .step 1170464081 3 [(.small 2, 4), (.small 5, 1), (.small 97, 1), (.step 150833 3 [(.small 2, 4), (.small 11, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 1170543053 2 [(.small 2, 2), (.small 7, 1), (.step 41805109 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 83, 1), (.step 823 3 [(.small 2, 1), (.small 3, 1), (.small 137, 1)], 1)], 1)],
  .step 1170622043 2 [(.small 2, 1), (.step 18049 13 [(.small 2, 7), (.small 3, 1), (.small 47, 1)], 1), (.step 32429 3 [(.small 2, 2), (.small 11, 2), (.small 67, 1)], 1)],
  .step 1170701123 2 [(.small 2, 1), (.small 181, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 5381 3 [(.small 2, 2), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 1170780101 11 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 31, 1), (.small 163, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 1170859121 3 [(.small 2, 4), (.small 5, 1), (.step 14635739 2 [(.small 2, 1), (.small 13, 2), (.small 19, 1), (.small 43, 1), (.small 53, 1)], 1)],
  .step 1170938161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 43, 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1)],
  .step 1171017229 6 [(.small 2, 2), (.small 3, 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1), (.step 16747 2 [(.small 2, 1), (.small 3, 1), (.step 2791 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1171096181 7 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.step 1245847 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 29663 5 [(.small 2, 1), (.step 14831 11 [(.small 2, 1), (.small 5, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1171175231 17 [(.small 2, 1), (.small 5, 1), (.step 117117523 5 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.step 127579 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 1171254247 3 [(.small 2, 1), (.small 3, 1), (.step 195209041 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.small 37, 1), (.small 89, 1)], 1)],
  .step 1171333291 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 5483 2 [(.small 2, 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)], 1), (.step 7121 3 [(.small 2, 4), (.small 5, 1), (.small 89, 1)], 1)],
  .step 1171412351 7 [(.small 2, 1), (.small 5, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 38219 2 [(.small 2, 1), (.small 97, 1), (.small 197, 1)], 1)],
  .step 1171491443 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.step 1298771 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 11807 5 [(.small 2, 1), (.step 5903 5 [(.small 2, 1), (.small 13, 1), (.small 227, 1)], 1)], 1)], 1)],
  .step 1171570427 2 [(.small 2, 1), (.small 13, 1), (.small 197, 1), (.step 228733 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 1171649467 2 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 43, 1), (.step 116443 2 [(.small 2, 1), (.small 3, 2), (.step 6469 2 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 11, 1)], 1)], 1)],
  .step 1171728533 2 [(.small 2, 2), (.small 13, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1), (.step 20173 2 [(.small 2, 2), (.small 3, 1), (.small 41, 2)], 1)],
  .step 1171807579 13 [(.small 2, 1), (.small 3, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 242009 3 [(.small 2, 3), (.small 13, 2), (.small 179, 1)], 1)],
  .step 1171886647 5 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 3986009 3 [(.small 2, 3), (.small 13, 1), (.step 38327 5 [(.small 2, 1), (.step 19163 2 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 67, 1)], 1)], 1)], 1)],
  .step 1171965749 2 [(.small 2, 2), (.small 29, 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1), (.step 5009 3 [(.small 2, 4), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1172044739 2 [(.small 2, 1), (.small 89, 1), (.small 223, 1), (.step 29527 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 37, 1)], 1)],
  .step 1172123819 2 [(.small 2, 1), (.step 586061909 2 [(.small 2, 2), (.small 251, 1), (.step 583727 5 [(.small 2, 1), (.small 11, 1), (.small 13, 2), (.small 157, 1)], 1)], 1)],
  .step 1172202931 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 30937 15 [(.small 2, 3), (.small 3, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 1172281991 17 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 47, 1), (.small 197, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)],
  .step 1172361019 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 6737707 2 [(.small 2, 1), (.small 3, 2), (.step 374317 2 [(.small 2, 2), (.small 3, 1), (.step 31193 5 [(.small 2, 3), (.small 7, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)], 1)],
  .step 1172440121 3 [(.small 2, 3), (.small 5, 1), (.step 4621 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 6343 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 151, 1)], 1)],
  .step 1172519167 33 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 4219 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 37, 1)], 1)],
  .step 1172598257 3 [(.small 2, 4), (.small 17, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 10859 2 [(.small 2, 1), (.small 61, 1), (.small 89, 1)], 1)],
  .step 1172677339 3 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.small 43, 1), (.step 24049 19 [(.small 2, 4), (.small 3, 2), (.small 167, 1)], 1)],
  .step 1172756411 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 15107 2 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 83, 1)], 1)]
]
private theorem block31_39 : Witnesses 59253 59317 := by
  exact certifyTable 59253 59317 data31_39 (by decide) (by decide) (by decide +kernel)

theorem window31part9 : Witnesses 59061 59317 := (combine (combine (combine block31_36 block31_37) block31_38) block31_39)
end Yamamura.Research.AdaptiveBandTwoCore
