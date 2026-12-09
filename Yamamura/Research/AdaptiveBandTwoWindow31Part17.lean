module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_68 : List PrimeTree := [
  .step 1244769973 2 [(.small 2, 2), (.small 3, 1), (.small 109, 1), (.step 951659 2 [(.small 2, 1), (.small 107, 1), (.step 4447 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 1244851451 2 [(.small 2, 1), (.small 5, 2), (.step 24897029 2 [(.small 2, 2), (.small 13, 1), (.small 47, 1), (.small 61, 1), (.small 167, 1)], 1)],
  .step 1244932973 2 [(.small 2, 2), (.small 19, 1), (.step 16380697 5 [(.small 2, 3), (.small 3, 1), (.small 61, 1), (.small 67, 1), (.small 167, 1)], 1)],
  .step 1245014413 2 [(.small 2, 2), (.small 3, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1), (.step 81119 11 [(.small 2, 1), (.step 40559 7 [(.small 2, 1), (.small 7, 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)], 1)], 1)],
  .step 1245095911 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1), (.step 13711 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 1245177431 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 17788249 13 [(.small 2, 3), (.small 3, 4), (.small 97, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)],
  .step 1245258901 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.step 461207 5 [(.small 2, 1), (.small 19, 1), (.small 53, 1), (.small 229, 1)], 1)],
  .step 1245340379 2 [(.small 2, 1), (.small 223, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 6827 2 [(.small 2, 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 1245421883 2 [(.small 2, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 767831 7 [(.small 2, 1), (.small 5, 1), (.small 7, 2), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)],
  .step 1245503381 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 89, 1), (.step 63611 2 [(.small 2, 1), (.small 5, 1), (.step 6361 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 1245584971 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 1977119 7 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 31, 1), (.small 223, 1)], 1)],
  .step 1245666481 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 5190277 5 [(.small 2, 2), (.small 3, 1), (.small 7, 3), (.small 13, 1), (.small 97, 1)], 1)],
  .step 1245747911 7 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 11324981 3 [(.small 2, 2), (.small 5, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 1245829433 3 [(.small 2, 3), (.step 155728679 7 [(.small 2, 1), (.small 7, 1), (.step 11123477 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 30559 7 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 1245910961 6 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 130873 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 1245992549 2 [(.small 2, 2), (.small 31, 1), (.small 97, 1), (.step 103591 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 1246073963 2 [(.small 2, 1), (.small 7, 1), (.small 61, 1), (.small 127, 1), (.step 11489 3 [(.small 2, 5), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 1246155511 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2521 17 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1), (.step 16477 2 [(.small 2, 2), (.small 3, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 1246237103 5 [(.small 2, 1), (.small 11, 1), (.small 199, 1), (.step 284659 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 227, 1)], 1)],
  .step 1246318573 6 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 61, 1), (.step 74027 2 [(.small 2, 1), (.step 37013 2 [(.small 2, 2), (.small 19, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1246400173 2 [(.small 2, 2), (.small 3, 2), (.small 71, 1), (.step 487637 2 [(.small 2, 2), (.step 121909 6 [(.small 2, 2), (.small 3, 1), (.step 10159 3 [(.small 2, 1), (.small 3, 1), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)], 1)], 1)],
  .step 1246481623 3 [(.small 2, 1), (.small 3, 5), (.small 97, 1), (.small 137, 1), (.small 193, 1)],
  .step 1246563169 7 [(.small 2, 5), (.small 3, 1), (.step 12985033 7 [(.small 2, 3), (.small 3, 1), (.small 31, 2), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1246644709 2 [(.small 2, 2), (.small 3, 1), (.step 6659 2 [(.small 2, 1), (.step 3329 3 [(.small 2, 8), (.small 13, 1)], 1)], 1), (.step 15601 23 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 1246726223 5 [(.small 2, 1), (.small 7, 1), (.small 227, 1), (.step 392299 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 1246807787 2 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 41, 2), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 1246889341 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 301181 3 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 37, 2)], 1)],
  .step 1246970861 2 [(.small 2, 2), (.small 5, 1), (.step 62348543 5 [(.small 2, 1), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1), (.step 15289 11 [(.small 2, 3), (.small 3, 1), (.small 7, 2), (.small 13, 1)], 1)], 1)],
  .step 1247052451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 2), (.step 169667 2 [(.small 2, 1), (.small 7, 1), (.step 12119 7 [(.small 2, 1), (.small 73, 1), (.small 83, 1)], 1)], 1)],
  .step 1247133973 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 14846833 20 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 103, 1)], 1)],
  .step 1247215579 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 113, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)],
  .step 1247297083 2 [(.small 2, 1), (.small 3, 1), (.step 207882847 3 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.small 101, 1), (.step 3943 3 [(.small 2, 1), (.small 3, 3), (.small 73, 1)], 1)], 1)]
]
private theorem block31_68 : Witnesses 61109 61173 := by
  exact certifyTable 61109 61173 data31_68 (by decide) (by decide) (by decide +kernel)

private def data31_69 : List PrimeTree := [
  .step 1247378773 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1), (.step 747829 6 [(.small 2, 2), (.small 3, 2), (.step 20773 2 [(.small 2, 2), (.small 3, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)],
  .step 1247460239 7 [(.small 2, 1), (.small 17, 1), (.small 19, 1), (.step 1931053 5 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.small 31, 1), (.small 179, 1)], 1)],
  .step 1247541803 2 [(.small 2, 1), (.small 13, 1), (.small 37, 1), (.small 241, 1), (.step 5381 3 [(.small 2, 2), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 1247623367 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 3361 22 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 1247704933 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 3585359 7 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)], 1)],
  .step 1247786521 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 37, 1), (.step 281033 3 [(.small 2, 3), (.step 35129 3 [(.small 2, 3), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 1247868107 2 [(.small 2, 1), (.small 199, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1)],
  .step 1247949763 3 [(.small 2, 1), (.small 3, 1), (.step 6311 7 [(.small 2, 1), (.small 5, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 32957 12 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 107, 1)], 1)],
  .step 1248031249 7 [(.small 2, 4), (.small 3, 1), (.small 59, 1), (.small 197, 1), (.step 2237 2 [(.small 2, 2), (.small 13, 1), (.small 43, 1)], 1)],
  .step 1248112837 6 [(.small 2, 2), (.small 3, 2), (.step 34669801 14 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.small 11, 1), (.small 17, 1), (.small 103, 1)], 1)],
  .step 1248194419 3 [(.small 2, 1), (.small 3, 1), (.step 208032403 2 [(.small 2, 1), (.small 3, 1), (.step 34672067 2 [(.small 2, 1), (.small 11, 2), (.small 13, 1), (.small 103, 1), (.small 107, 1)], 1)], 1)],
  .step 1248276013 5 [(.small 2, 2), (.small 3, 1), (.step 9277 5 [(.small 2, 2), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1), (.step 11213 2 [(.small 2, 2), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 1248357629 2 [(.small 2, 2), (.small 7, 1), (.step 44584201 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.small 17, 1), (.small 31, 1), (.small 47, 1)], 1)],
  .step 1248439229 2 [(.small 2, 2), (.small 167, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 2777 3 [(.small 2, 3), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 1248520961 3 [(.small 2, 8), (.small 5, 1), (.small 23, 1), (.step 42409 14 [(.small 2, 3), (.small 3, 2), (.small 19, 1), (.small 31, 1)], 1)],
  .step 1248602413 2 [(.small 2, 2), (.small 3, 1), (.small 61, 1), (.small 109, 1), (.step 15649 11 [(.small 2, 5), (.small 3, 1), (.small 163, 1)], 1)],
  .step 1248684023 5 [(.small 2, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1), (.step 289987 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 2843 2 [(.small 2, 1), (.small 7, 2), (.small 29, 1)], 1)], 1)],
  .step 1248765647 5 [(.small 2, 1), (.step 624382823 5 [(.small 2, 1), (.small 7, 1), (.step 2693 2 [(.small 2, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1), (.step 16561 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1248847241 3 [(.small 2, 3), (.small 5, 1), (.step 31221181 10 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.small 179, 1)], 1)],
  .step 1248928847 5 [(.small 2, 1), (.small 11, 2), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 13267 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 67, 1)], 1)],
  .step 1249010527 3 [(.small 2, 1), (.small 3, 1), (.step 208168421 2 [(.small 2, 2), (.small 5, 1), (.step 10408421 2 [(.small 2, 2), (.small 5, 1), (.small 11, 3), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 1249092133 2 [(.small 2, 2), (.small 3, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 217309 14 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 199, 1)], 1)],
  .step 1249173701 2 [(.small 2, 2), (.small 5, 2), (.small 23, 1), (.small 103, 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)],
  .step 1249255367 5 [(.small 2, 1), (.small 71, 1), (.small 223, 1), (.step 39451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 1249336951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 8328913 11 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.small 59, 1), (.small 173, 1)], 1)],
  .step 1249418771 2 [(.small 2, 1), (.small 5, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 326219 2 [(.small 2, 1), (.step 163109 2 [(.small 2, 2), (.small 11, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 1249500247 3 [(.small 2, 1), (.small 3, 1), (.small 233, 1), (.step 893777 3 [(.small 2, 4), (.small 13, 1), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)], 1)],
  .step 1249581857 3 [(.small 2, 5), (.small 47, 1), (.step 830839 3 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 1249663603 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 227, 1), (.small 239, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)],
  .step 1249745153 3 [(.small 2, 8), (.small 37, 1), (.step 131941 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1249826807 5 [(.small 2, 1), (.step 14221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 79, 1)], 1), (.step 43943 5 [(.small 2, 1), (.small 127, 1), (.small 173, 1)], 1)],
  .step 1249908467 2 [(.small 2, 1), (.small 131, 1), (.step 4770643 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 46771 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)], 1)]
]
private theorem block31_69 : Witnesses 61173 61237 := by
  exact certifyTable 61173 61237 data31_69 (by decide) (by decide) (by decide +kernel)

private def data31_70 : List PrimeTree := [
  .step 1249990109 2 [(.small 2, 2), (.small 23, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1), (.step 6529 7 [(.small 2, 7), (.small 3, 1), (.small 17, 1)], 1)],
  .step 1250071733 2 [(.small 2, 2), (.small 7, 3), (.small 13, 1), (.small 109, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)],
  .step 1250153563 7 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 5849 3 [(.small 2, 3), (.small 17, 1), (.small 43, 1)], 1)],
  .step 1250235031 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 5749 2 [(.small 2, 2), (.small 3, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)],
  .step 1250316703 3 [(.small 2, 1), (.small 3, 3), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 1250398343 5 [(.small 2, 1), (.step 625199171 2 [(.small 2, 1), (.small 5, 1), (.small 47, 1), (.step 1330211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 31, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1250480047 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 37, 1), (.small 109, 1), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1)],
  .step 1250561833 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 73, 1), (.step 54907 2 [(.small 2, 1), (.small 3, 1), (.step 9151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 61, 1)], 1)], 1)],
  .step 1250643451 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 1191089 3 [(.small 2, 4), (.small 17, 1), (.small 29, 1), (.small 151, 1)], 1)],
  .step 1250725067 2 [(.small 2, 1), (.small 71, 1), (.step 2153 3 [(.small 2, 3), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1), (.step 4091 2 [(.small 2, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 1250806703 5 [(.small 2, 1), (.small 229, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 6221 3 [(.small 2, 2), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1250888377 10 [(.small 2, 3), (.small 3, 1), (.small 149, 1), (.step 349801 29 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 11, 1), (.small 53, 1)], 1)],
  .step 1250970079 3 [(.small 2, 1), (.small 3, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 307969 11 [(.small 2, 8), (.small 3, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 1251051757 2 [(.small 2, 2), (.small 3, 1), (.step 104254313 3 [(.small 2, 3), (.step 13031789 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 29, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)], 1)],
  .step 1251133417 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 2887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 37, 1)], 1)],
  .step 1251215099 2 [(.small 2, 1), (.small 7, 2), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 16223 5 [(.small 2, 1), (.step 8111 11 [(.small 2, 1), (.small 5, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 1251296791 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 41709893 2 [(.small 2, 2), (.small 7, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)],
  .step 1251378637 5 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 139, 1), (.step 44131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1471 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 1251460183 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1), (.step 20507 2 [(.small 2, 1), (.step 10253 2 [(.small 2, 2), (.small 11, 1), (.small 233, 1)], 1)], 1)],
  .step 1251541939 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1), (.step 10337 3 [(.small 2, 5), (.small 17, 1), (.small 19, 1)], 1)],
  .step 1251623579 2 [(.small 2, 1), (.step 625811789 3 [(.small 2, 2), (.small 7, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1), (.step 15319 3 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 37, 1)], 1)], 1)],
  .step 1251705311 17 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 5442197 2 [(.small 2, 2), (.small 167, 1), (.step 8147 2 [(.small 2, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)],
  .step 1251787079 7 [(.small 2, 1), (.small 17, 1), (.step 36817267 2 [(.small 2, 1), (.small 3, 1), (.step 6136211 7 [(.small 2, 1), (.small 5, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 1251868727 5 [(.small 2, 1), (.small 59, 1), (.step 10609057 10 [(.small 2, 5), (.small 3, 4), (.step 4093 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 1251950411 2 [(.small 2, 1), (.small 5, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1), (.step 60161 3 [(.small 2, 8), (.small 5, 1), (.small 47, 1)], 1)],
  .step 1252032179 2 [(.small 2, 1), (.step 626016089 3 [(.small 2, 3), (.small 71, 1), (.small 251, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1252113853 6 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)],
  .step 1252195579 2 [(.small 2, 1), (.small 3, 3), (.small 23, 1), (.step 1008209 3 [(.small 2, 4), (.small 61, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 1252277401 29 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 11, 2), (.small 47, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)],
  .step 1252359041 3 [(.small 2, 7), (.small 5, 1), (.step 1956811 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 3433 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 1252440767 5 [(.small 2, 1), (.small 173, 1), (.step 3619771 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)],
  .step 1252522471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 1439681 3 [(.small 2, 6), (.small 5, 1), (.small 11, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)]
]
private theorem block31_70 : Witnesses 61237 61301 := by
  exact certifyTable 61237 61301 data31_70 (by decide) (by decide) (by decide +kernel)

private def data31_71 : List PrimeTree := [
  .step 1252604237 2 [(.small 2, 2), (.small 13, 1), (.step 24088543 5 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 131, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)],
  .step 1252685957 2 [(.small 2, 2), (.small 41, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 5791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 193, 1)], 1)]
]
private theorem block31_71 : Witnesses 61301 61305 := by
  exact certifyTable 61301 61305 data31_71 (by decide) (by decide) (by decide +kernel)

theorem window31part17 : Witnesses 61109 61305 := (combine (combine (combine block31_68 block31_69) block31_70) block31_71)
end Yamamura.Research.AdaptiveBandTwoCore
