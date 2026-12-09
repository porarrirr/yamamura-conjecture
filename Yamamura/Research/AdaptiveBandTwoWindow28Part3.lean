module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data28_12 : List PrimeTree := [
  .step 144699089 3 [(.small 2, 4), (.small 47, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)],
  .step 144726859 2 [(.small 2, 1), (.small 3, 3), (.step 2680127 5 [(.small 2, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 1571 2 [(.small 2, 1), (.small 5, 1), (.small 157, 1)], 1)], 1)],
  .step 144754667 5 [(.small 2, 1), (.small 7, 1), (.step 1291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 8009 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 144782483 2 [(.small 2, 1), (.small 13, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1), (.step 4423 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 67, 1)], 1)],
  .step 144810247 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 2), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 144838049 3 [(.small 2, 5), (.step 4526189 2 [(.small 2, 2), (.step 1131547 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 89, 1), (.small 163, 1)], 1)], 1)],
  .step 144865913 3 [(.small 2, 3), (.step 18108239 7 [(.small 2, 1), (.small 29, 1), (.step 312211 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 3469 2 [(.small 2, 2), (.small 3, 1), (.small 17, 2)], 1)], 1)], 1)],
  .step 144893603 2 [(.small 2, 1), (.small 7, 1), (.small 89, 1), (.small 103, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)],
  .step 144921409 7 [(.small 2, 6), (.small 3, 1), (.small 173, 1), (.step 4363 2 [(.small 2, 1), (.small 3, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)],
  .step 144949247 5 [(.small 2, 1), (.small 13, 1), (.step 5574971 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 24239 13 [(.small 2, 1), (.step 12119 7 [(.small 2, 1), (.small 73, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 144977017 7 [(.small 2, 3), (.small 3, 1), (.small 101, 1), (.step 59809 17 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 89, 1)], 1)],
  .step 145004837 2 [(.small 2, 2), (.step 36251209 13 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.step 4231 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 145032743 5 [(.small 2, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1), (.step 46997 2 [(.small 2, 2), (.small 31, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 145060463 5 [(.small 2, 1), (.small 103, 1), (.step 704177 3 [(.small 2, 4), (.small 11, 1), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)], 1)],
  .step 145088261 2 [(.small 2, 2), (.small 5, 1), (.small 223, 1), (.step 32531 2 [(.small 2, 1), (.small 5, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 145116079 6 [(.small 2, 1), (.small 3, 1), (.small 257, 1), (.step 94109 2 [(.small 2, 2), (.small 7, 1), (.step 3361 22 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 145143899 2 [(.small 2, 1), (.small 29, 1), (.step 2502481 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.step 10427 2 [(.small 2, 1), (.small 13, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)], 1)],
  .step 145171751 7 [(.small 2, 1), (.small 5, 3), (.step 580687 6 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 5693 2 [(.small 2, 2), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 145199611 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1613329 17 [(.small 2, 4), (.small 3, 1), (.small 19, 1), (.small 29, 1), (.small 61, 1)], 1)],
  .step 145227419 2 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 357703 6 [(.small 2, 1), (.small 3, 1), (.step 59617 7 [(.small 2, 5), (.small 3, 4), (.small 23, 1)], 1)], 1)],
  .step 145255223 5 [(.small 2, 1), (.small 7, 1), (.step 10375373 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 71, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)],
  .step 145283057 3 [(.small 2, 4), (.step 2131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1), (.step 4261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)],
  .step 145310911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4843697 3 [(.small 2, 4), (.small 11, 1), (.small 13, 1), (.small 29, 1), (.small 73, 1)], 1)],
  .step 145338731 2 [(.small 2, 1), (.small 5, 1), (.step 14533873 10 [(.small 2, 4), (.small 3, 1), (.small 29, 1), (.small 53, 1), (.small 197, 1)], 1)],
  .step 145366633 5 [(.small 2, 3), (.small 3, 2), (.step 2018981 17 [(.small 2, 2), (.small 5, 1), (.small 29, 1), (.small 59, 2)], 1)],
  .step 145394437 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 1101473 3 [(.small 2, 5), (.step 34421 2 [(.small 2, 2), (.small 5, 1), (.step 1721 3 [(.small 2, 3), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 145422379 2 [(.small 2, 1), (.small 3, 7), (.step 33247 5 [(.small 2, 1), (.small 3, 2), (.step 1847 5 [(.small 2, 1), (.small 13, 1), (.small 71, 1)], 1)], 1)],
  .step 145450127 5 [(.small 2, 1), (.small 53, 1), (.step 1372171 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 145478017 7 [(.small 2, 7), (.small 3, 2), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 145505821 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 97, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 145533679 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 397633 7 [(.small 2, 6), (.small 3, 1), (.small 19, 1), (.small 109, 1)], 1)],
  .step 145561583 5 [(.small 2, 1), (.small 17, 1), (.small 83, 1), (.step 51581 2 [(.small 2, 2), (.small 5, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)]
]
private theorem block28_12 : Witnesses 20835 20899 := by
  exact certifyTable 20835 20899 data28_12 (by decide) (by decide) (by decide +kernel)

private def data28_13 : List PrimeTree := [
  .step 145589429 2 [(.small 2, 2), (.small 17, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 5393 3 [(.small 2, 4), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 145617271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 4853909 2 [(.small 2, 2), (.small 17, 1), (.small 41, 1), (.step 1741 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1)], 1)],
  .step 145645139 2 [(.small 2, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 121169 3 [(.small 2, 4), (.step 7573 2 [(.small 2, 2), (.small 3, 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 145673027 2 [(.small 2, 1), (.small 191, 1), (.step 381343 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 145700909 2 [(.small 2, 2), (.step 36425227 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 18341 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 131, 1)], 1)], 1)],
  .step 145728859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 47, 1), (.small 109, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 145756643 2 [(.small 2, 1), (.step 2663 5 [(.small 2, 1), (.small 11, 3)], 1), (.step 27367 3 [(.small 2, 1), (.small 3, 1), (.step 4561 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 145784533 6 [(.small 2, 2), (.small 3, 1), (.step 12148711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 41, 1), (.small 83, 1)], 1)],
  .step 145812427 2 [(.small 2, 1), (.small 3, 1), (.small 251, 1), (.step 96821 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.small 103, 1)], 1)],
  .step 145840301 2 [(.small 2, 2), (.small 5, 2), (.step 1458403 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)], 1)],
  .step 145868221 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 810379 2 [(.small 2, 1), (.small 3, 3), (.small 43, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 145896103 6 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)],
  .step 145923989 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.step 306563 2 [(.small 2, 1), (.step 153281 3 [(.small 2, 6), (.small 5, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1)], 1)], 1)],
  .step 145951879 21 [(.small 2, 1), (.small 3, 1), (.step 24325313 5 [(.small 2, 6), (.small 11, 1), (.small 109, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 145979789 2 [(.small 2, 2), (.step 36494947 5 [(.small 2, 1), (.small 3, 2), (.step 2027497 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 146007733 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 197, 1), (.step 4751 19 [(.small 2, 1), (.small 5, 3), (.small 19, 1)], 1)],
  .step 146035609 7 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.step 77023 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 146063569 13 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 31, 1), (.small 37, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)],
  .step 146091419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)],
  .step 146119333 5 [(.small 2, 2), (.small 3, 1), (.small 43, 1), (.small 199, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)],
  .step 146147263 6 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 658321 14 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 211, 1)], 1)],
  .step 146175229 2 [(.small 2, 2), (.small 3, 2), (.step 4060423 6 [(.small 2, 1), (.small 3, 3), (.step 75193 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 241, 1)], 1)], 1)],
  .step 146203087 3 [(.small 2, 1), (.small 3, 1), (.small 73, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)],
  .step 146231017 5 [(.small 2, 3), (.small 3, 1), (.step 6092959 3 [(.small 2, 1), (.small 3, 1), (.small 19, 2), (.small 29, 1), (.small 97, 1)], 1)],
  .step 146258947 2 [(.small 2, 1), (.small 3, 4), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 2903 5 [(.small 2, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)],
  .step 146286949 2 [(.small 2, 2), (.small 3, 1), (.small 157, 1), (.step 77647 3 [(.small 2, 1), (.small 3, 1), (.step 12941 2 [(.small 2, 2), (.small 5, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 146314813 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 71, 1), (.step 24533 2 [(.small 2, 2), (.step 6133 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)], 1)],
  .step 146342773 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1), (.step 86491 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 31, 2)], 1)],
  .step 146370751 13 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 195161 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 41, 1)], 1)],
  .step 146398633 7 [(.small 2, 3), (.small 3, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 14153 3 [(.small 2, 3), (.small 29, 1), (.small 61, 1)], 1)],
  .step 146426587 3 [(.small 2, 1), (.small 3, 1), (.step 24404431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.step 19841 3 [(.small 2, 7), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 146454557 2 [(.small 2, 2), (.step 4567 3 [(.small 2, 1), (.small 3, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1), (.step 8017 5 [(.small 2, 4), (.small 3, 1), (.small 167, 1)], 1)]
]
private theorem block28_13 : Witnesses 20899 20963 := by
  exact certifyTable 20899 20963 data28_13 (by decide) (by decide) (by decide +kernel)

private def data28_14 : List PrimeTree := [
  .step 146482481 3 [(.small 2, 4), (.small 5, 1), (.small 29, 1), (.small 103, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)],
  .step 146510423 5 [(.small 2, 1), (.step 73255211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 61559 7 [(.small 2, 1), (.small 7, 1), (.step 4397 2 [(.small 2, 2), (.small 7, 1), (.small 157, 1)], 1)], 1)], 1)],
  .step 146538377 3 [(.small 2, 3), (.step 2309 2 [(.small 2, 2), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1), (.step 7933 2 [(.small 2, 2), (.small 3, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 146566393 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 872419 3 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)],
  .step 146594321 3 [(.small 2, 4), (.small 5, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 146622247 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 113, 1), (.step 12721 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)],
  .step 146650213 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)],
  .step 146678179 2 [(.small 2, 1), (.small 3, 1), (.step 24446363 2 [(.small 2, 1), (.small 29, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 146706179 2 [(.small 2, 1), (.step 73353089 3 [(.small 2, 7), (.small 47, 1), (.small 89, 1), (.small 137, 1)], 1)],
  .step 146734153 10 [(.small 2, 3), (.small 3, 1), (.step 6113923 2 [(.small 2, 1), (.small 3, 1), (.step 1018987 7 [(.small 2, 1), (.small 3, 1), (.step 169831 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 146762167 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 61613 2 [(.small 2, 2), (.small 73, 1), (.small 211, 1)], 1)],
  .step 146790169 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 41, 1), (.small 101, 1), (.small 211, 1)],
  .step 146818093 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)],
  .step 146846057 3 [(.small 2, 3), (.small 7, 1), (.small 149, 1), (.step 17599 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 146874037 5 [(.small 2, 2), (.small 3, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 36319 6 [(.small 2, 1), (.small 3, 1), (.step 6053 2 [(.small 2, 2), (.small 17, 1), (.small 89, 1)], 1)], 1)],
  .step 146902031 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 61, 1), (.step 21893 2 [(.small 2, 2), (.small 13, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 146930023 3 [(.small 2, 1), (.small 3, 2), (.step 8162779 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 104651 6 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 146958067 3 [(.small 2, 1), (.small 3, 2), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 10067 2 [(.small 2, 1), (.small 7, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 146986003 3 [(.small 2, 1), (.small 3, 4), (.step 907321 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 7561 13 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 147014123 2 [(.small 2, 1), (.step 73507061 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 47, 1), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 147042017 3 [(.small 2, 5), (.small 11, 1), (.step 417733 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 4973 2 [(.small 2, 2), (.small 11, 1), (.small 113, 1)], 1)], 1)],
  .step 147070031 11 [(.small 2, 1), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 24229 2 [(.small 2, 2), (.small 3, 2), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 147098099 2 [(.small 2, 1), (.small 7, 2), (.small 43, 1), (.small 67, 1), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)],
  .step 147126131 2 [(.small 2, 1), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 24001 14 [(.small 2, 6), (.small 3, 1), (.small 5, 3)], 1)],
  .step 147154067 2 [(.small 2, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1), (.step 57527 5 [(.small 2, 1), (.small 7, 2), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 147182069 2 [(.small 2, 2), (.small 11, 1), (.step 3345047 5 [(.small 2, 1), (.step 1672523 2 [(.small 2, 1), (.small 239, 1), (.step 3499 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 147210127 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 101, 1), (.step 34703 5 [(.small 2, 1), (.step 17351 11 [(.small 2, 1), (.small 5, 2), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 147238151 7 [(.small 2, 1), (.small 5, 2), (.step 2944763 2 [(.small 2, 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1), (.step 1277 2 [(.small 2, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 147266149 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 533573 2 [(.small 2, 2), (.small 13, 1), (.small 31, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 147294229 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1), (.step 61681 29 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 257, 1)], 1)],
  .step 147322183 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 3507671 13 [(.small 2, 1), (.small 5, 1), (.step 350767 3 [(.small 2, 1), (.small 3, 2), (.small 13, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 147350387 2 [(.small 2, 1), (.step 73675193 3 [(.small 2, 3), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 29423 5 [(.small 2, 1), (.small 47, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)]
]
private theorem block28_14 : Witnesses 20963 21027 := by
  exact certifyTable 20963 21027 data28_14 (by decide) (by decide) (by decide +kernel)

private def data28_15 : List PrimeTree := [
  .step 147378263 5 [(.small 2, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 140897 5 [(.small 2, 5), (.small 7, 1), (.small 17, 1), (.small 37, 1)], 1)],
  .step 147406289 3 [(.small 2, 4), (.small 47, 1), (.small 211, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)],
  .step 147434341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.small 71, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 147462373 2 [(.small 2, 2), (.small 3, 2), (.small 151, 1), (.step 27127 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 137, 1)], 1)],
  .step 147490463 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.step 363277 5 [(.small 2, 2), (.small 3, 2), (.step 10091 2 [(.small 2, 1), (.small 5, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)], 1)],
  .step 147518521 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 72313 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 131, 1)], 1)],
  .step 147546517 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 945811 11 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 31, 1), (.small 113, 1)], 1)],
  .step 147574579 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 53, 1), (.step 20177 3 [(.small 2, 4), (.small 13, 1), (.small 97, 1)], 1)],
  .step 147602627 2 [(.small 2, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1), (.step 41299 2 [(.small 2, 1), (.small 3, 1), (.step 6883 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 37, 1)], 1)], 1)],
  .step 147630731 10 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 163, 1), (.step 6967 5 [(.small 2, 1), (.small 3, 4), (.small 43, 1)], 1)],
  .step 147658739 2 [(.small 2, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 55889 3 [(.small 2, 4), (.small 7, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 147686843 2 [(.small 2, 1), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 69467 2 [(.small 2, 1), (.small 47, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 147714881 6 [(.small 2, 6), (.small 5, 1), (.step 461609 3 [(.small 2, 3), (.small 7, 1), (.step 8243 2 [(.small 2, 1), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 147742943 5 [(.small 2, 1), (.step 73871471 7 [(.small 2, 1), (.small 5, 1), (.step 7387147 3 [(.small 2, 1), (.small 3, 3), (.small 13, 1), (.small 17, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 147771047 5 [(.small 2, 1), (.small 59, 1), (.small 67, 1), (.step 18691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 89, 1)], 1)],
  .step 147799087 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 464777 3 [(.small 2, 3), (.small 13, 1), (.small 41, 1), (.small 109, 1)], 1)],
  .step 147827179 10 [(.small 2, 1), (.small 3, 2), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1), (.step 7829 2 [(.small 2, 2), (.small 19, 1), (.small 103, 1)], 1)],
  .step 147855329 3 [(.small 2, 5), (.small 43, 1), (.step 107453 2 [(.small 2, 2), (.step 26863 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 37, 1)], 1)], 1)],
  .step 147883331 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 31, 1), (.step 2963 2 [(.small 2, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 147911417 3 [(.small 2, 3), (.small 31, 1), (.small 163, 1), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1)],
  .step 147939541 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 352237 2 [(.small 2, 2), (.small 3, 1), (.small 149, 1), (.small 197, 1)], 1)],
  .step 147967733 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1), (.small 107, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)],
  .step 147995717 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1), (.step 63463 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 148023803 2 [(.small 2, 1), (.small 43, 1), (.small 59, 1), (.step 29173 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 148051987 2 [(.small 2, 1), (.small 3, 1), (.step 24675331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 48383 5 [(.small 2, 1), (.small 17, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 148080007 5 [(.small 2, 1), (.small 3, 2), (.small 97, 1), (.step 84811 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 257, 1)], 1)],
  .step 148108189 6 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.small 83, 1), (.step 4019 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1)], 1)],
  .step 148136201 3 [(.small 2, 3), (.small 5, 2), (.step 740681 3 [(.small 2, 3), (.small 5, 1), (.step 18517 6 [(.small 2, 2), (.small 3, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1)], 1)], 1)],
  .step 148164329 3 [(.small 2, 3), (.small 13, 2), (.step 109589 2 [(.small 2, 2), (.step 27397 2 [(.small 2, 2), (.small 3, 2), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 148192423 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 2671 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 89, 1)], 1)],
  .step 148220591 14 [(.small 2, 1), (.small 5, 1), (.small 7, 3), (.small 79, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 148248679 6 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 3343 5 [(.small 2, 1), (.small 3, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)]
]
private theorem block28_15 : Witnesses 21027 21091 := by
  exact certifyTable 21027 21091 data28_15 (by decide) (by decide) (by decide +kernel)

theorem window28part3 : Witnesses 20835 21091 := (combine (combine (combine block28_12 block28_13) block28_14) block28_15)
end Yamamura.Research.AdaptiveBandTwoCore
