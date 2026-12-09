module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_36 : List PrimeTree := [
  .step 600299761 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 2501249 3 [(.small 2, 7), (.step 19541 2 [(.small 2, 2), (.small 5, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)], 1)],
  .step 600356257 5 [(.small 2, 5), (.small 3, 1), (.step 6253711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 208457 3 [(.small 2, 3), (.small 71, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 600412847 5 [(.small 2, 1), (.small 11, 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 16411 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 600469451 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.step 1715627 2 [(.small 2, 1), (.small 11, 1), (.step 77983 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 600526019 2 [(.small 2, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 907139 2 [(.small 2, 1), (.step 453569 3 [(.small 2, 6), (.small 19, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 600582659 2 [(.small 2, 1), (.small 13, 1), (.step 23099333 2 [(.small 2, 2), (.step 5774833 55 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 600639233 3 [(.small 2, 8), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)],
  .step 600695813 2 [(.small 2, 2), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1), (.step 95107 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 131, 1)], 1)],
  .step 600752533 2 [(.small 2, 2), (.small 3, 1), (.step 2647 3 [(.small 2, 1), (.small 3, 3), (.small 7, 2)], 1), (.step 18913 7 [(.small 2, 5), (.small 3, 1), (.small 197, 1)], 1)],
  .step 600809093 2 [(.small 2, 2), (.small 13, 1), (.step 11554021 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 64189 2 [(.small 2, 2), (.small 3, 2), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)], 1)],
  .step 600865679 7 [(.small 2, 1), (.small 7, 1), (.step 4007 5 [(.small 2, 1), (.step 2003 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)], 1), (.step 10711 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)],
  .step 600922237 5 [(.small 2, 2), (.small 3, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1), (.step 23173 5 [(.small 2, 2), (.small 3, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)],
  .step 600978857 3 [(.small 2, 3), (.step 75122357 2 [(.small 2, 2), (.small 47, 1), (.step 399587 2 [(.small 2, 1), (.small 11, 1), (.small 41, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 601035551 7 [(.small 2, 1), (.small 5, 2), (.small 19, 1), (.step 632669 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 601092101 3 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 601148711 7 [(.small 2, 1), (.small 5, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 83609 3 [(.small 2, 3), (.small 7, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 601205387 2 [(.small 2, 1), (.small 41, 1), (.small 61, 1), (.step 120193 5 [(.small 2, 7), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 601261987 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 16649 3 [(.small 2, 3), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 601318591 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 173, 1), (.step 115861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1931 2 [(.small 2, 1), (.small 5, 1), (.small 193, 1)], 1)], 1)],
  .step 601375219 2 [(.small 2, 1), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)],
  .step 601431931 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.step 19597 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 71, 1)], 1)],
  .step 601488497 3 [(.small 2, 4), (.small 7, 1), (.step 5370433 5 [(.small 2, 6), (.small 3, 1), (.small 83, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 601545127 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 89, 1), (.step 12379 2 [(.small 2, 1), (.small 3, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 601601809 19 [(.small 2, 4), (.small 3, 1), (.step 12533371 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 59, 1), (.small 73, 1), (.small 97, 1)], 1)],
  .step 601658411 2 [(.small 2, 1), (.small 5, 1), (.step 60165841 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 59, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 601715069 2 [(.small 2, 2), (.small 17, 1), (.small 151, 1), (.step 58601 3 [(.small 2, 3), (.small 5, 2), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)],
  .step 601771711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1), (.step 328837 2 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)],
  .step 601828427 2 [(.small 2, 1), (.small 193, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 601885027 2 [(.small 2, 1), (.small 3, 3), (.small 31, 1), (.step 359549 2 [(.small 2, 2), (.small 7, 1), (.step 12841 21 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 107, 1)], 1)], 1)],
  .step 601941707 2 [(.small 2, 1), (.step 4019 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1)], 1), (.step 74887 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 601998349 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 7166647 6 [(.small 2, 1), (.small 3, 2), (.small 61, 2), (.small 107, 1)], 1)],
  .step 602055011 2 [(.small 2, 1), (.small 5, 1), (.step 60205501 2 [(.small 2, 2), (.small 3, 2), (.small 5, 3), (.small 17, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)]
]
private theorem block30_36 : Witnesses 42437 42501 := by
  exact certifyTable 42437 42501 data30_36 (by decide) (by decide) (by decide +kernel)

private def data30_37 : List PrimeTree := [
  .step 602111707 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)],
  .step 602168381 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 2737129 7 [(.small 2, 3), (.small 3, 1), (.small 59, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 602225021 2 [(.small 2, 2), (.small 5, 1), (.small 29, 1), (.step 1038319 3 [(.small 2, 1), (.small 3, 1), (.step 173053 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 602281709 2 [(.small 2, 2), (.small 7, 1), (.small 37, 1), (.step 581353 5 [(.small 2, 3), (.small 3, 1), (.step 24223 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 602338379 2 [(.small 2, 1), (.small 97, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 5381 3 [(.small 2, 2), (.small 5, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 602395049 3 [(.small 2, 3), (.step 75299381 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 109, 1), (.step 2657 3 [(.small 2, 5), (.small 83, 1)], 1)], 1)],
  .step 602451767 5 [(.small 2, 1), (.small 7, 2), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1), (.step 4363 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 602508443 2 [(.small 2, 1), (.step 301254221 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1), (.step 140773 5 [(.small 2, 2), (.small 3, 1), (.step 11731 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 602565101 2 [(.small 2, 2), (.small 5, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 12373 2 [(.small 2, 2), (.small 3, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 602621857 5 [(.small 2, 5), (.small 3, 4), (.small 29, 1), (.step 8017 5 [(.small 2, 4), (.small 3, 1), (.small 167, 1)], 1)],
  .step 602678491 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20089283 2 [(.small 2, 1), (.small 97, 1), (.step 103553 3 [(.small 2, 7), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)],
  .step 602735179 7 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 2450143 3 [(.small 2, 1), (.small 3, 3), (.small 17, 2), (.small 157, 1)], 1)],
  .step 602791907 2 [(.small 2, 1), (.step 301395953 3 [(.small 2, 4), (.small 11, 1), (.small 13, 2), (.step 10133 2 [(.small 2, 2), (.small 17, 1), (.small 149, 1)], 1)], 1)],
  .step 602848583 5 [(.small 2, 1), (.small 7, 1), (.step 43060613 3 [(.small 2, 2), (.small 7, 2), (.small 19, 1), (.small 31, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 602905297 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 1794361 33 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 602962067 2 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 1872553 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 41, 1), (.small 173, 1)], 1)],
  .step 603018707 2 [(.small 2, 1), (.small 191, 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 603075439 12 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 683759 13 [(.small 2, 1), (.step 341879 13 [(.small 2, 1), (.small 47, 1), (.step 3637 2 [(.small 2, 2), (.small 3, 2), (.small 101, 1)], 1)], 1)], 1)],
  .step 603132221 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.small 59, 1), (.small 71, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)],
  .step 603188987 2 [(.small 2, 1), (.step 301594493 2 [(.small 2, 2), (.small 23, 1), (.small 61, 2), (.step 881 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 603245597 2 [(.small 2, 2), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1), (.step 99809 3 [(.small 2, 5), (.step 3119 7 [(.small 2, 1), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 603302299 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 2338381 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 603359011 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 6089 3 [(.small 2, 3), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 603415763 2 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1), (.step 207931 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 239, 1)], 1)],
  .step 603472483 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.step 1457663 5 [(.small 2, 1), (.step 728831 11 [(.small 2, 1), (.small 5, 1), (.step 72883 3 [(.small 2, 1), (.small 3, 2), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 603529259 2 [(.small 2, 1), (.step 301764629 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 603585953 3 [(.small 2, 5), (.small 17, 1), (.step 1109533 5 [(.small 2, 2), (.small 3, 1), (.step 92461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 67, 1)], 1)], 1)],
  .step 603642707 2 [(.small 2, 1), (.small 157, 1), (.step 1922429 2 [(.small 2, 2), (.small 17, 2), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 603699553 5 [(.small 2, 5), (.small 3, 2), (.small 109, 1), (.step 19231 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 603756301 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.step 287503 3 [(.small 2, 1), (.small 3, 1), (.step 47917 5 [(.small 2, 2), (.small 3, 2), (.small 11, 3)], 1)], 1)],
  .step 603812971 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.step 20771 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 67, 1)], 1)],
  .step 603869671 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 6709663 6 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.step 7309 6 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 29, 1)], 1)], 1)]
]
private theorem block30_37 : Witnesses 42501 42565 := by
  exact certifyTable 42501 42565 data30_37 (by decide) (by decide) (by decide +kernel)

private def data30_38 : List PrimeTree := [
  .step 603926441 7 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.step 1161397 6 [(.small 2, 2), (.small 3, 2), (.step 32261 2 [(.small 2, 2), (.small 5, 1), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 603983209 13 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)],
  .step 604039939 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 4377101 10 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 13, 2), (.small 37, 1)], 1)],
  .step 604096763 2 [(.small 2, 1), (.step 302048381 2 [(.small 2, 2), (.small 5, 1), (.small 251, 1), (.step 60169 11 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 109, 1)], 1)], 1)],
  .step 604153471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20138449 13 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.small 43, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 604210303 6 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.step 1157491 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 604267309 2 [(.small 2, 2), (.small 3, 2), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1), (.step 5021 3 [(.small 2, 2), (.small 5, 1), (.small 251, 1)], 1)],
  .step 604323757 2 [(.small 2, 2), (.small 3, 2), (.small 223, 1), (.step 75277 2 [(.small 2, 2), (.small 3, 3), (.small 17, 1), (.small 41, 1)], 1)],
  .step 604380529 17 [(.small 2, 4), (.small 3, 4), (.small 163, 1), (.step 2861 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 604437307 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 1663 3 [(.small 2, 1), (.small 3, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 5507 2 [(.small 2, 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)], 1)],
  .step 604494199 7 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.step 145381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1)], 1)],
  .step 604550941 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 227, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 604607659 2 [(.small 2, 1), (.small 3, 1), (.step 100767943 3 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 17, 2), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 604664527 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 127, 1), (.step 34501 7 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 23, 1)], 1)],
  .step 604721231 11 [(.small 2, 1), (.small 5, 1), (.small 67, 1), (.step 902569 7 [(.small 2, 3), (.small 3, 1), (.step 37607 5 [(.small 2, 1), (.step 18803 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 604778011 10 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20159267 2 [(.small 2, 1), (.small 19, 1), (.step 530507 5 [(.small 2, 1), (.small 37, 1), (.small 67, 1), (.small 107, 1)], 1)], 1)],
  .step 604834843 2 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.step 1708573 2 [(.small 2, 2), (.small 3, 1), (.step 142381 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)],
  .step 604891613 2 [(.small 2, 2), (.small 13, 1), (.small 97, 1), (.step 119923 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 23, 1), (.small 79, 1)], 1)],
  .step 604948457 3 [(.small 2, 3), (.small 7, 1), (.step 10802651 2 [(.small 2, 1), (.small 5, 2), (.small 17, 1), (.small 71, 1), (.small 179, 1)], 1)],
  .step 605005213 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 23011 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 605062037 2 [(.small 2, 2), (.small 37, 1), (.small 127, 1), (.step 32191 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 37, 1)], 1)],
  .step 605118863 5 [(.small 2, 1), (.small 137, 1), (.step 2208463 3 [(.small 2, 1), (.small 3, 1), (.step 368077 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)],
  .step 605175661 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 9161 3 [(.small 2, 3), (.small 5, 1), (.small 229, 1)], 1)],
  .step 605232451 10 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)],
  .step 605289313 5 [(.small 2, 5), (.small 3, 2), (.small 47, 1), (.small 97, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 605346097 5 [(.small 2, 4), (.small 3, 1), (.step 12611377 5 [(.small 2, 4), (.small 3, 4), (.small 37, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 605402951 17 [(.small 2, 1), (.small 5, 2), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 27581 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 197, 1)], 1)],
  .step 605459759 7 [(.small 2, 1), (.step 302729879 7 [(.small 2, 1), (.small 11, 1), (.step 13760449 11 [(.small 2, 6), (.small 3, 1), (.small 13, 1), (.small 37, 1), (.small 149, 1)], 1)], 1)],
  .step 605516627 2 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 43, 1), (.small 53, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)],
  .step 605573383 3 [(.small 2, 1), (.small 3, 1), (.step 100928897 3 [(.small 2, 7), (.small 37, 1), (.small 101, 1), (.small 211, 1)], 1)],
  .step 605630299 2 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 13, 1), (.step 22637 2 [(.small 2, 2), (.step 5659 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 41, 1)], 1)], 1)],
  .step 605687087 5 [(.small 2, 1), (.small 149, 1), (.step 2032507 5 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 19, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)], 1)]
]
private theorem block30_38 : Witnesses 42565 42629 := by
  exact certifyTable 42565 42629 data30_38 (by decide) (by decide) (by decide +kernel)

private def data30_39 : List PrimeTree := [
  .step 605743987 2 [(.small 2, 1), (.small 3, 1), (.step 3079 6 [(.small 2, 1), (.small 3, 4), (.small 19, 1)], 1), (.step 32789 2 [(.small 2, 2), (.small 7, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 605800739 2 [(.small 2, 1), (.step 13597 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 103, 1)], 1), (.step 22277 2 [(.small 2, 2), (.step 5569 13 [(.small 2, 6), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 605857657 5 [(.small 2, 3), (.small 3, 1), (.small 41, 1), (.step 615709 2 [(.small 2, 2), (.small 3, 3), (.step 5701 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 19, 1)], 1)], 1)],
  .step 605914451 2 [(.small 2, 1), (.small 5, 2), (.step 2089 7 [(.small 2, 3), (.small 3, 2), (.small 29, 1)], 1), (.step 5801 3 [(.small 2, 3), (.small 5, 2), (.small 29, 1)], 1)],
  .step 605971339 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 2061127 3 [(.small 2, 1), (.small 3, 5), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 606028151 11 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 23, 1), (.step 5791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 193, 1)], 1)],
  .step 606085079 13 [(.small 2, 1), (.small 197, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 5849 3 [(.small 2, 3), (.small 17, 1), (.small 43, 1)], 1)],
  .step 606141821 2 [(.small 2, 2), (.small 5, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 58171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 606198797 2 [(.small 2, 2), (.small 7, 2), (.step 3092851 3 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 29, 1), (.small 79, 1)], 1)],
  .step 606255613 2 [(.small 2, 2), (.small 3, 1), (.step 50521301 3 [(.small 2, 2), (.small 5, 2), (.step 505213 2 [(.small 2, 2), (.small 3, 1), (.step 42101 2 [(.small 2, 2), (.small 5, 2), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 606312419 2 [(.small 2, 1), (.step 14503 3 [(.small 2, 1), (.small 3, 1), (.step 2417 3 [(.small 2, 4), (.small 151, 1)], 1)], 1), (.step 20903 5 [(.small 2, 1), (.small 7, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 606369299 2 [(.small 2, 1), (.step 303184649 3 [(.small 2, 3), (.small 13, 2), (.small 67, 1), (.step 3347 2 [(.small 2, 1), (.small 7, 1), (.small 239, 1)], 1)], 1)],
  .step 606426269 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 151, 1), (.step 7549 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 606483013 5 [(.small 2, 2), (.small 3, 1), (.step 50540251 2 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 79, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 606539929 11 [(.small 2, 3), (.small 3, 1), (.step 25272497 3 [(.small 2, 4), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 606596789 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.step 1274363 2 [(.small 2, 1), (.small 41, 1), (.step 15541 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1)], 1)], 1)],
  .step 606653647 3 [(.small 2, 1), (.small 3, 1), (.step 101108941 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 79, 1), (.small 83, 1), (.small 257, 1)], 1)],
  .step 606710551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 1657 11 [(.small 2, 3), (.small 3, 2), (.small 23, 1)], 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)],
  .step 606767443 2 [(.small 2, 1), (.small 3, 1), (.step 101127907 2 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.step 170249 3 [(.small 2, 3), (.small 13, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 606824353 5 [(.small 2, 5), (.small 3, 3), (.small 229, 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 606881207 5 [(.small 2, 1), (.step 303440603 2 [(.small 2, 1), (.small 19, 1), (.step 7985279 7 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 24799 6 [(.small 2, 1), (.small 3, 1), (.step 4133 2 [(.small 2, 2), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 606938113 5 [(.small 2, 10), (.small 3, 2), (.small 11, 1), (.step 5987 2 [(.small 2, 1), (.small 41, 1), (.small 73, 1)], 1)],
  .step 606994991 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1), (.step 234361 11 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 31, 1)], 1)],
  .step 607051897 15 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 29, 1), (.small 37, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)],
  .step 607108819 2 [(.small 2, 1), (.small 3, 1), (.step 101184803 2 [(.small 2, 1), (.small 41, 1), (.small 83, 1), (.step 14867 2 [(.small 2, 1), (.step 7433 3 [(.small 2, 3), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)], 1)], 1)],
  .step 607165717 6 [(.small 2, 2), (.small 3, 1), (.small 199, 1), (.step 254257 5 [(.small 2, 4), (.small 3, 1), (.step 5297 3 [(.small 2, 4), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 607222633 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 1100041 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.small 103, 1)], 1)],
  .step 607279529 3 [(.small 2, 3), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1), (.step 68449 7 [(.small 2, 5), (.small 3, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 607336547 2 [(.small 2, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1)],
  .step 607393327 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 254993 3 [(.small 2, 4), (.step 15937 7 [(.small 2, 6), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 607450247 5 [(.small 2, 1), (.small 13, 1), (.step 23363471 17 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 179719 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)], 1)],
  .step 607507171 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20250239 11 [(.small 2, 1), (.small 19, 1), (.small 109, 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)]
]
private theorem block30_39 : Witnesses 42629 42693 := by
  exact certifyTable 42629 42693 data30_39 (by decide) (by decide) (by decide +kernel)

theorem window30part9 : Witnesses 42437 42693 := (combine (combine (combine block30_36 block30_37) block30_38) block30_39)
end Yamamura.Research.AdaptiveBandTwoCore
