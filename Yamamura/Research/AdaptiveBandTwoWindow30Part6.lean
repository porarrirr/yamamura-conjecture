module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_24 : List PrimeTree := [
  .step 578768551 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 23, 1), (.step 167759 7 [(.small 2, 1), (.small 37, 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)], 1)],
  .step 578824139 2 [(.small 2, 1), (.small 89, 1), (.small 257, 1), (.step 12653 2 [(.small 2, 2), (.step 3163 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)],
  .step 578879659 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 4594283 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 29833 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 113, 1)], 1)], 1)],
  .step 578935223 5 [(.small 2, 1), (.step 289467611 2 [(.small 2, 1), (.small 5, 1), (.step 28946761 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 578990821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 9649847 5 [(.small 2, 1), (.small 17, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 579046387 14 [(.small 2, 1), (.small 3, 1), (.step 96507731 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 877343 5 [(.small 2, 1), (.step 438671 7 [(.small 2, 1), (.small 5, 1), (.step 43867 3 [(.small 2, 1), (.small 3, 2), (.step 2437 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 29, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 579101951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 19, 1), (.step 87083 2 [(.small 2, 1), (.step 43541 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 579157541 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 43, 1), (.step 51803 2 [(.small 2, 1), (.small 59, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 579213211 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 19307107 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 13, 1), (.step 3929 3 [(.small 2, 3), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)],
  .step 579268663 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1), (.step 599657 3 [(.small 2, 3), (.small 23, 1), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)], 1)],
  .step 579324247 3 [(.small 2, 1), (.small 3, 1), (.step 96554041 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 193, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 579379921 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 19, 1), (.step 2593 7 [(.small 2, 5), (.small 3, 4)], 1)],
  .step 579435421 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 18973 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 31, 1)], 1)],
  .step 579491071 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.small 79, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)],
  .step 579546619 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 6421 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 107, 1)], 1)],
  .step 579602213 2 [(.small 2, 2), (.small 7, 1), (.step 20700079 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 579657817 5 [(.small 2, 3), (.small 3, 3), (.small 157, 1), (.step 17093 2 [(.small 2, 2), (.step 4273 5 [(.small 2, 4), (.small 3, 1), (.small 89, 1)], 1)], 1)],
  .step 579713429 2 [(.small 2, 2), (.small 7, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 19477 6 [(.small 2, 2), (.small 3, 2), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 579769013 2 [(.small 2, 2), (.step 144942253 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 579824657 3 [(.small 2, 4), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 63689 3 [(.small 2, 3), (.small 19, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 579880283 2 [(.small 2, 1), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1), (.step 181553 6 [(.small 2, 4), (.small 7, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 579935861 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.step 218021 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 579991469 2 [(.small 2, 2), (.small 7, 1), (.small 47, 1), (.step 440723 2 [(.small 2, 1), (.step 220361 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 580047133 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 6905323 2 [(.small 2, 1), (.small 3, 2), (.small 19, 1), (.small 61, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 580102763 2 [(.small 2, 1), (.step 290051381 2 [(.small 2, 2), (.small 5, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1), (.step 8273 3 [(.small 2, 4), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 580158329 3 [(.small 2, 3), (.small 59, 1), (.step 1229149 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 580213951 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 3868093 2 [(.small 2, 2), (.small 3, 2), (.small 139, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 580269659 2 [(.small 2, 1), (.small 103, 1), (.small 227, 1), (.step 12409 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 47, 1)], 1)],
  .step 580325329 7 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.small 17, 1), (.small 23, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)],
  .step 580380851 6 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 23, 1), (.step 4241 3 [(.small 2, 4), (.small 5, 1), (.small 53, 1)], 1)],
  .step 580436497 10 [(.small 2, 4), (.small 3, 3), (.small 53, 1), (.small 101, 1), (.small 251, 1)],
  .step 580492151 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 59, 1), (.step 28111 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)]
]
private theorem block30_24 : Witnesses 41669 41733 := by
  exact certifyTable 41669 41733 data30_24 (by decide) (by decide) (by decide +kernel)

private def data30_25 : List PrimeTree := [
  .step 580547791 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1), (.step 126481 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 31, 1)], 1)],
  .step 580603453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.step 338347 2 [(.small 2, 1), (.small 3, 2), (.step 18797 3 [(.small 2, 2), (.small 37, 1), (.small 127, 1)], 1)], 1)],
  .step 580659059 2 [(.small 2, 1), (.small 7, 1), (.small 23, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)],
  .step 580714733 2 [(.small 2, 2), (.small 13, 1), (.step 11167591 13 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 71, 1), (.small 107, 1)], 1)],
  .step 580770373 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 531841 13 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)],
  .step 580826093 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 580881701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.step 829831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 139, 1), (.small 199, 1)], 1)],
  .step 580937363 2 [(.small 2, 1), (.small 17, 1), (.step 2617 5 [(.small 2, 3), (.small 3, 1), (.small 109, 1)], 1), (.step 6529 7 [(.small 2, 7), (.small 3, 1), (.small 17, 1)], 1)],
  .step 580993031 11 [(.small 2, 1), (.small 5, 1), (.step 58099303 3 [(.small 2, 1), (.small 3, 3), (.small 17, 1), (.small 19, 1), (.step 3331 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 581048687 5 [(.small 2, 1), (.small 31, 1), (.small 47, 1), (.step 199399 7 [(.small 2, 1), (.small 3, 1), (.small 167, 1), (.small 199, 1)], 1)],
  .step 581104343 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.step 3192881 3 [(.small 2, 4), (.small 5, 1), (.small 107, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 581160061 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 101, 1), (.step 2459 2 [(.small 2, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 581215751 7 [(.small 2, 1), (.small 5, 3), (.small 23, 1), (.step 101081 6 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 19, 2)], 1)],
  .step 581271367 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 131, 1), (.small 163, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)],
  .step 581327063 5 [(.small 2, 1), (.small 43, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 6359 13 [(.small 2, 1), (.small 11, 1), (.small 17, 2)], 1)],
  .step 581382743 5 [(.small 2, 1), (.small 31, 1), (.step 9377141 2 [(.small 2, 2), (.small 5, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1)], 1)],
  .step 581438443 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 1801 11 [(.small 2, 3), (.small 3, 2), (.small 5, 2)], 1), (.step 4139 2 [(.small 2, 1), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 581494229 2 [(.small 2, 2), (.small 7, 1), (.step 20767651 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 138451 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 581549807 5 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 571267 3 [(.small 2, 1), (.small 3, 3), (.small 71, 1), (.small 149, 1)], 1)],
  .step 581605483 5 [(.small 2, 1), (.small 3, 1), (.step 4021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1), (.step 24107 2 [(.small 2, 1), (.small 17, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)],
  .step 581661203 2 [(.small 2, 1), (.small 107, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 4969 11 [(.small 2, 3), (.small 3, 3), (.small 23, 1)], 1)],
  .step 581716879 6 [(.small 2, 1), (.small 3, 1), (.step 96952813 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 59, 2), (.small 211, 1)], 1)],
  .step 581772599 11 [(.small 2, 1), (.small 11, 2), (.small 31, 1), (.step 77549 2 [(.small 2, 2), (.step 19387 2 [(.small 2, 1), (.small 3, 3), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 581828321 3 [(.small 2, 5), (.small 5, 1), (.step 3636427 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 20899 2 [(.small 2, 1), (.small 3, 5), (.small 43, 1)], 1)], 1)],
  .step 581883997 5 [(.small 2, 2), (.small 3, 1), (.step 48490333 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 211, 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)],
  .step 581939707 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 293021 3 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 13, 1), (.small 23, 1)], 1)],
  .step 581995487 5 [(.small 2, 1), (.step 16087 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1), (.step 18089 3 [(.small 2, 3), (.small 7, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 582051143 5 [(.small 2, 1), (.small 61, 1), (.step 4770911 13 [(.small 2, 1), (.small 5, 1), (.step 477091 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 19, 1), (.small 31, 1)], 1)], 1)],
  .step 582106853 2 [(.small 2, 2), (.step 145526713 5 [(.small 2, 3), (.small 3, 1), (.small 41, 1), (.small 71, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 582162599 7 [(.small 2, 1), (.small 67, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 16519 3 [(.small 2, 1), (.small 3, 1), (.step 2753 3 [(.small 2, 6), (.small 43, 1)], 1)], 1)],
  .step 582218309 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1), (.step 263209 13 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 582274013 2 [(.small 2, 2), (.step 11807 5 [(.small 2, 1), (.step 5903 5 [(.small 2, 1), (.small 13, 1), (.small 227, 1)], 1)], 1), (.step 12329 3 [(.small 2, 3), (.small 23, 1), (.small 67, 1)], 1)]
]
private theorem block30_25 : Witnesses 41733 41797 := by
  exact certifyTable 41733 41797 data30_25 (by decide) (by decide) (by decide +kernel)

private def data30_26 : List PrimeTree := [
  .step 582329861 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 29, 1), (.step 7549 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 582385481 3 [(.small 2, 3), (.small 5, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1), (.step 19387 2 [(.small 2, 1), (.small 3, 3), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 582441263 5 [(.small 2, 1), (.small 13, 2), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)],
  .step 582496961 3 [(.small 2, 6), (.small 5, 1), (.step 1820303 5 [(.small 2, 1), (.small 11, 1), (.small 97, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 582552697 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 29, 1), (.step 76091 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 582608431 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 3779 2 [(.small 2, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)],
  .step 582664177 5 [(.small 2, 4), (.small 3, 2), (.small 59, 1), (.step 68581 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 127, 1)], 1)],
  .step 582719957 2 [(.small 2, 2), (.small 7, 3), (.small 13, 1), (.small 37, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)],
  .step 582775673 3 [(.small 2, 3), (.step 72846959 11 [(.small 2, 1), (.step 36423479 7 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 29, 1), (.small 67, 1), (.small 103, 1)], 1)], 1)],
  .step 582831419 2 [(.small 2, 1), (.small 13, 1), (.step 2027 2 [(.small 2, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1), (.step 11059 10 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 97, 1)], 1)],
  .step 582887243 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1), (.step 145069 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 157, 1)], 1)],
  .step 582942929 3 [(.small 2, 4), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 78691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1), (.small 61, 1)], 1)],
  .step 582998701 19 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 1943329 13 [(.small 2, 5), (.small 3, 1), (.small 31, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 583054489 7 [(.small 2, 3), (.small 3, 2), (.small 151, 1), (.step 53629 6 [(.small 2, 2), (.small 3, 1), (.small 41, 1), (.small 109, 1)], 1)],
  .step 583110317 2 [(.small 2, 2), (.small 211, 1), (.step 690889 21 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 2617 5 [(.small 2, 3), (.small 3, 1), (.small 109, 1)], 1)], 1)],
  .step 583165987 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 31, 1), (.step 241177 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)],
  .step 583221803 2 [(.small 2, 1), (.small 41, 1), (.step 7112461 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 19, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 583277579 2 [(.small 2, 1), (.small 13, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 66569 3 [(.small 2, 3), (.small 53, 1), (.small 157, 1)], 1)],
  .step 583333319 7 [(.small 2, 1), (.small 29, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1), (.step 6791 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 97, 1)], 1)],
  .step 583389113 3 [(.small 2, 3), (.small 23, 1), (.small 131, 1), (.step 24203 2 [(.small 2, 1), (.step 12101 3 [(.small 2, 2), (.small 5, 2), (.small 11, 2)], 1)], 1)],
  .step 583444859 2 [(.small 2, 1), (.small 127, 1), (.step 2297027 2 [(.small 2, 1), (.step 1148513 3 [(.small 2, 5), (.small 19, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)], 1)],
  .step 583500703 3 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 1283 2 [(.small 2, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 583556509 2 [(.small 2, 2), (.small 3, 3), (.step 5403301 14 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 31, 1), (.small 83, 1)], 1)],
  .step 583612223 5 [(.small 2, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 1031117 2 [(.small 2, 2), (.small 37, 1), (.step 6967 5 [(.small 2, 1), (.small 3, 4), (.small 43, 1)], 1)], 1)],
  .step 583668023 5 [(.small 2, 1), (.small 7, 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1), (.step 59473 10 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 59, 1)], 1)],
  .step 583723837 2 [(.small 2, 2), (.small 3, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 37447 3 [(.small 2, 1), (.small 3, 1), (.small 79, 2)], 1)],
  .step 583779611 2 [(.small 2, 1), (.small 5, 1), (.small 43, 1), (.small 163, 1), (.step 8329 7 [(.small 2, 3), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 583835407 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 2), (.step 114883 2 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 583891219 2 [(.small 2, 1), (.small 3, 2), (.step 32438401 11 [(.small 2, 7), (.small 3, 1), (.small 5, 2), (.small 31, 1), (.small 109, 1)], 1)],
  .step 583947107 2 [(.small 2, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1), (.step 130171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4339 10 [(.small 2, 1), (.small 3, 2), (.small 241, 1)], 1)], 1)],
  .step 584002849 7 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 19, 1), (.step 2239 3 [(.small 2, 1), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 584058691 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 37, 1), (.step 175393 15 [(.small 2, 5), (.small 3, 3), (.small 7, 1), (.small 29, 1)], 1)]
]
private theorem block30_26 : Witnesses 41797 41861 := by
  exact certifyTable 41797 41861 data30_26 (by decide) (by decide) (by decide +kernel)

private def data30_27 : List PrimeTree := [
  .step 584114477 2 [(.small 2, 2), (.small 11, 1), (.small 89, 1), (.step 149161 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 113, 1)], 1)],
  .step 584170273 10 [(.small 2, 5), (.small 3, 3), (.small 7, 1), (.step 96589 6 [(.small 2, 2), (.small 3, 2), (.step 2683 2 [(.small 2, 1), (.small 3, 2), (.small 149, 1)], 1)], 1)],
  .step 584226089 3 [(.small 2, 3), (.small 137, 1), (.step 533053 6 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 17, 1), (.small 67, 1)], 1)],
  .step 584281961 3 [(.small 2, 3), (.small 5, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 21139 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 584337779 2 [(.small 2, 1), (.step 292168889 3 [(.small 2, 3), (.small 11, 1), (.step 3320101 6 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)],
  .step 584393597 2 [(.small 2, 2), (.step 146098399 6 [(.small 2, 1), (.small 3, 1), (.step 24349733 2 [(.small 2, 2), (.small 11, 1), (.small 23, 1), (.step 24061 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)], 1)],
  .step 584449387 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 31, 1), (.step 165379 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)],
  .step 584505263 5 [(.small 2, 1), (.small 11, 2), (.small 107, 1), (.step 22573 6 [(.small 2, 2), (.small 3, 3), (.small 11, 1), (.small 19, 1)], 1)],
  .step 584561057 3 [(.small 2, 5), (.step 18267533 2 [(.small 2, 2), (.step 4566883 3 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 6983 5 [(.small 2, 1), (.step 3491 2 [(.small 2, 1), (.small 5, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 584616917 3 [(.small 2, 2), (.small 13, 1), (.small 29, 1), (.step 387677 2 [(.small 2, 2), (.small 19, 1), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)], 1)],
  .step 584672747 2 [(.small 2, 1), (.small 7, 1), (.small 199, 1), (.step 209861 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)],
  .step 584728621 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1), (.step 32377 5 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.small 71, 1)], 1)],
  .step 584784443 2 [(.small 2, 1), (.small 11, 1), (.small 67, 1), (.step 396733 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 584840323 5 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 181, 1), (.step 16319 7 [(.small 2, 1), (.small 41, 1), (.small 199, 1)], 1)],
  .step 584896139 2 [(.small 2, 1), (.step 10037 2 [(.small 2, 2), (.small 13, 1), (.small 193, 1)], 1), (.step 29137 5 [(.small 2, 4), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 584951971 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1), (.step 8693 2 [(.small 2, 2), (.small 41, 1), (.small 53, 1)], 1)],
  .step 585007901 2 [(.small 2, 2), (.small 5, 2), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1), (.step 5741 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 585063701 3 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1)],
  .step 585119597 2 [(.small 2, 2), (.step 2039 7 [(.small 2, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1), (.step 71741 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.small 211, 1)], 1)],
  .step 585175447 6 [(.small 2, 1), (.small 3, 2), (.small 73, 1), (.step 445339 2 [(.small 2, 1), (.small 3, 4), (.step 2749 6 [(.small 2, 2), (.small 3, 1), (.small 229, 1)], 1)], 1)],
  .step 585231347 2 [(.small 2, 1), (.small 7, 1), (.step 41802239 13 [(.small 2, 1), (.small 67, 1), (.step 311957 2 [(.small 2, 2), (.small 167, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 585287167 3 [(.small 2, 1), (.small 3, 1), (.step 97547861 2 [(.small 2, 2), (.small 5, 1), (.step 4877393 3 [(.small 2, 4), (.small 13, 1), (.small 131, 1), (.small 179, 1)], 1)], 1)],
  .step 585343027 2 [(.small 2, 1), (.small 3, 2), (.small 103, 1), (.small 239, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 585398953 5 [(.small 2, 3), (.small 3, 2), (.small 239, 1), (.step 34019 2 [(.small 2, 1), (.small 73, 1), (.small 233, 1)], 1)],
  .step 585454769 3 [(.small 2, 4), (.step 1181 7 [(.small 2, 2), (.small 5, 1), (.small 59, 1)], 1), (.step 30983 5 [(.small 2, 1), (.small 7, 1), (.step 2213 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1)], 1)], 1)],
  .step 585510697 10 [(.small 2, 3), (.small 3, 2), (.small 29, 1), (.small 61, 1), (.step 4597 5 [(.small 2, 2), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 585566539 3 [(.small 2, 1), (.small 3, 1), (.step 97594423 3 [(.small 2, 1), (.small 3, 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1), (.step 24169 11 [(.small 2, 3), (.small 3, 1), (.small 19, 1), (.small 53, 1)], 1)], 1)],
  .step 585622439 23 [(.small 2, 1), (.step 16339 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1), (.step 17921 3 [(.small 2, 9), (.small 5, 1), (.small 7, 1)], 1)],
  .step 585678299 2 [(.small 2, 1), (.step 5347 3 [(.small 2, 1), (.small 3, 5), (.small 11, 1)], 1), (.step 54767 5 [(.small 2, 1), (.small 139, 1), (.small 197, 1)], 1)],
  .step 585734311 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 929737 11 [(.small 2, 3), (.small 3, 2), (.small 37, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 585790099 2 [(.small 2, 1), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 147703 5 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.small 239, 1)], 1)],
  .step 585846043 2 [(.small 2, 1), (.small 3, 1), (.step 97641007 3 [(.small 2, 1), (.small 3, 1), (.step 16273501 7 [(.small 2, 2), (.small 3, 1), (.small 5, 3), (.small 19, 1), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)]
]
private theorem block30_27 : Witnesses 41861 41925 := by
  exact certifyTable 41861 41925 data30_27 (by decide) (by decide) (by decide +kernel)

theorem window30part6 : Witnesses 41669 41925 := (combine (combine (combine block30_24 block30_25) block30_26) block30_27)
end Yamamura.Research.AdaptiveBandTwoCore
