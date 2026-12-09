module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_28 : List PrimeTree := [
  .step 303429761 3 [(.small 2, 7), (.small 5, 1), (.small 103, 1), (.step 4603 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 59, 1)], 1)],
  .step 303470017 5 [(.small 2, 6), (.small 3, 1), (.step 1580573 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.step 2971 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 303510239 7 [(.small 2, 1), (.small 163, 1), (.step 931013 2 [(.small 2, 2), (.step 232753 7 [(.small 2, 4), (.small 3, 1), (.small 13, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 303550463 5 [(.small 2, 1), (.step 151775231 11 [(.small 2, 1), (.small 5, 1), (.small 19, 2), (.step 42043 5 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 303590713 5 [(.small 2, 3), (.small 3, 1), (.step 12649613 2 [(.small 2, 2), (.small 31, 1), (.step 102013 5 [(.small 2, 2), (.small 3, 1), (.step 8501 7 [(.small 2, 2), (.small 5, 3), (.small 17, 1)], 1)], 1)], 1)],
  .step 303630949 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)],
  .step 303671191 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3)], 1), (.step 3373 5 [(.small 2, 2), (.small 3, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 303711427 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 992521 7 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 303751661 2 [(.small 2, 2), (.small 5, 1), (.small 89, 1), (.step 170647 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 239, 1)], 1)],
  .step 303791963 2 [(.small 2, 1), (.step 6961 13 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 29, 1)], 1), (.step 21821 2 [(.small 2, 2), (.small 5, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)],
  .step 303832169 3 [(.small 2, 3), (.step 3853 2 [(.small 2, 2), (.small 3, 2), (.small 107, 1)], 1), (.step 9857 5 [(.small 2, 7), (.small 7, 1), (.small 11, 1)], 1)],
  .step 303872441 3 [(.small 2, 3), (.small 5, 1), (.small 29, 1), (.step 261959 11 [(.small 2, 1), (.small 227, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)],
  .step 303912683 2 [(.small 2, 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1), (.step 52453 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1), (.small 47, 1)], 1)],
  .step 303953009 3 [(.small 2, 4), (.small 41, 1), (.step 463343 5 [(.small 2, 1), (.small 11, 1), (.step 21061 7 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 303993203 2 [(.small 2, 1), (.step 151996601 6 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.small 151, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 304033519 15 [(.small 2, 1), (.small 3, 2), (.step 571 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1), (.step 29581 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 29, 1)], 1)],
  .step 304073779 3 [(.small 2, 1), (.small 3, 1), (.step 50678963 2 [(.small 2, 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1), (.step 21977 3 [(.small 2, 3), (.small 41, 1), (.small 67, 1)], 1)], 1)],
  .step 304114141 10 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 2), (.step 13963 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 179, 1)], 1)],
  .step 304154309 2 [(.small 2, 2), (.small 43, 1), (.step 1768339 2 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 13, 1), (.small 229, 1)], 1)],
  .step 304194589 2 [(.small 2, 2), (.small 3, 1), (.step 25349549 2 [(.small 2, 2), (.small 7, 1), (.small 131, 1), (.step 6911 7 [(.small 2, 1), (.small 5, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 304234871 13 [(.small 2, 1), (.small 5, 1), (.step 1933 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 15739 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.small 61, 1)], 1)],
  .step 304275193 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 29, 1), (.step 33629 2 [(.small 2, 2), (.small 7, 1), (.step 1201 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 304315523 5 [(.small 2, 1), (.small 7, 1), (.step 21736823 5 [(.small 2, 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 12253 2 [(.small 2, 2), (.small 3, 1), (.step 1021 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 304355713 5 [(.small 2, 7), (.small 3, 1), (.step 792593 3 [(.small 2, 4), (.step 49537 10 [(.small 2, 7), (.small 3, 2), (.small 43, 1)], 1)], 1)],
  .step 304395997 2 [(.small 2, 2), (.small 3, 1), (.small 157, 1), (.step 161569 13 [(.small 2, 5), (.small 3, 3), (.small 11, 1), (.small 17, 1)], 1)],
  .step 304436309 2 [(.small 2, 2), (.small 11, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 19273 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 73, 1)], 1)],
  .step 304476611 6 [(.small 2, 1), (.small 5, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 55663 3 [(.small 2, 1), (.small 3, 1), (.step 9277 5 [(.small 2, 2), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)],
  .step 304516909 6 [(.small 2, 2), (.small 3, 5), (.step 313289 3 [(.small 2, 3), (.step 39161 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 89, 1)], 1)], 1)],
  .step 304557181 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 107999 13 [(.small 2, 1), (.small 11, 1), (.step 4909 6 [(.small 2, 2), (.small 3, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 304597541 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 1171529 3 [(.small 2, 3), (.small 23, 1), (.step 6367 3 [(.small 2, 1), (.small 3, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 304637863 3 [(.small 2, 1), (.small 3, 1), (.step 6449 3 [(.small 2, 4), (.small 13, 1), (.small 31, 1)], 1), (.step 7873 5 [(.small 2, 6), (.small 3, 1), (.small 41, 1)], 1)],
  .step 304678109 3 [(.small 2, 2), (.small 7, 1), (.small 109, 1), (.step 99829 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1), (.small 59, 1)], 1)]
]
private theorem block29_28 : Witnesses 30171 30235 := by
  exact certifyTable 30171 30235 data29_28 (by decide) (by decide) (by decide +kernel)

private def data29_29 : List PrimeTree := [
  .step 304718413 5 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.small 67, 1), (.step 7151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 304758757 2 [(.small 2, 2), (.small 3, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 17383 5 [(.small 2, 1), (.small 3, 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)], 1)],
  .step 304799071 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 24841 14 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.small 23, 1)], 1)],
  .step 304839373 5 [(.small 2, 2), (.small 3, 1), (.step 25403281 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 15121 11 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 304879733 2 [(.small 2, 2), (.step 76219933 2 [(.small 2, 2), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 16759 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 19, 1)], 1)], 1)],
  .step 304920047 5 [(.small 2, 1), (.step 152460023 5 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.step 533077 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)], 1)],
  .step 304960339 2 [(.small 2, 1), (.small 3, 2), (.step 16942241 3 [(.small 2, 5), (.small 5, 1), (.small 7, 2), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 305000701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 23, 1), (.step 44203 5 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 139, 1)], 1)],
  .step 305041027 2 [(.small 2, 1), (.small 3, 1), (.step 50840171 6 [(.small 2, 1), (.small 5, 1), (.step 5084017 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 15131 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 89, 1)], 1)], 1)], 1)],
  .step 305081339 2 [(.small 2, 1), (.small 23, 1), (.step 6632203 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 181, 1), (.small 197, 1)], 1)],
  .step 305121701 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.small 79, 1), (.step 2971 10 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 1)], 1)],
  .step 305162027 2 [(.small 2, 1), (.small 13, 1), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1), (.step 5717 2 [(.small 2, 2), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 305202367 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 2422241 3 [(.small 2, 5), (.small 5, 1), (.step 15139 2 [(.small 2, 1), (.small 3, 2), (.small 29, 2)], 1)], 1)],
  .step 305242727 5 [(.small 2, 1), (.step 152621363 2 [(.small 2, 1), (.small 43, 1), (.step 1774667 2 [(.small 2, 1), (.step 887333 2 [(.small 2, 2), (.small 17, 1), (.step 13049 3 [(.small 2, 3), (.small 7, 1), (.small 233, 1)], 1)], 1)], 1)], 1)],
  .step 305283061 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 113, 1), (.step 5003 2 [(.small 2, 1), (.small 41, 1), (.small 61, 1)], 1)],
  .step 305323411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 229, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)],
  .step 305363783 5 [(.small 2, 1), (.small 19, 1), (.step 8035889 3 [(.small 2, 4), (.small 7, 1), (.small 157, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1)], 1)],
  .step 305404147 2 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.step 394579 2 [(.small 2, 1), (.small 3, 3), (.step 7307 2 [(.small 2, 1), (.small 13, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 305444527 5 [(.small 2, 1), (.small 3, 1), (.small 179, 1), (.small 191, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)],
  .step 305484859 2 [(.small 2, 1), (.small 3, 4), (.small 7, 1), (.step 269387 2 [(.small 2, 1), (.small 13, 2), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 305525323 3 [(.small 2, 1), (.small 3, 2), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 20981 2 [(.small 2, 2), (.small 5, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)],
  .step 305565593 3 [(.small 2, 3), (.small 61, 1), (.step 626159 7 [(.small 2, 1), (.small 13, 1), (.step 24083 2 [(.small 2, 1), (.step 12041 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 305605997 2 [(.small 2, 2), (.small 229, 1), (.step 333631 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 305646337 5 [(.small 2, 8), (.small 3, 2), (.small 53, 1), (.step 2503 3 [(.small 2, 1), (.small 3, 2), (.small 139, 1)], 1)],
  .step 305686747 2 [(.small 2, 1), (.small 3, 2), (.step 16982597 2 [(.small 2, 2), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1), (.step 5521 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 305727113 3 [(.small 2, 3), (.step 3697 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 10337 3 [(.small 2, 5), (.small 17, 1), (.small 19, 1)], 1)],
  .step 305767459 2 [(.small 2, 1), (.small 3, 2), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 63149 2 [(.small 2, 2), (.step 15787 2 [(.small 2, 1), (.small 3, 2), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 305807857 7 [(.small 2, 4), (.small 3, 1), (.small 59, 1), (.small 83, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1)],
  .step 305848243 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1), (.step 2749 6 [(.small 2, 2), (.small 3, 1), (.small 229, 1)], 1)],
  .step 305888621 2 [(.small 2, 2), (.small 5, 1), (.small 37, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)],
  .step 305929021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 151, 1), (.step 33767 5 [(.small 2, 1), (.step 16883 2 [(.small 2, 1), (.small 23, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 305969413 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 61, 1), (.small 211, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)]
]
private theorem block29_29 : Witnesses 30235 30299 := by
  exact certifyTable 30235 30299 data29_29 (by decide) (by decide) (by decide +kernel)

private def data29_30 : List PrimeTree := [
  .step 306009883 2 [(.small 2, 1), (.small 3, 2), (.step 17000549 2 [(.small 2, 2), (.small 239, 1), (.step 17783 5 [(.small 2, 1), (.small 17, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 306050203 2 [(.small 2, 1), (.small 3, 2), (.step 2087 5 [(.small 2, 1), (.small 7, 1), (.small 149, 1)], 1), (.step 8147 2 [(.small 2, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 306090613 5 [(.small 2, 2), (.small 3, 2), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1), (.step 6907 2 [(.small 2, 1), (.small 3, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 306131027 2 [(.small 2, 1), (.step 153065513 3 [(.small 2, 3), (.step 19133189 2 [(.small 2, 2), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 5051 2 [(.small 2, 1), (.small 5, 2), (.small 101, 1)], 1)], 1)], 1)],
  .step 306171427 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 4638961 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 306211879 3 [(.small 2, 1), (.small 3, 2), (.small 7, 3), (.step 49597 5 [(.small 2, 2), (.small 3, 1), (.step 4133 2 [(.small 2, 2), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 306252277 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 5011 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 167, 1)], 1)],
  .step 306292667 2 [(.small 2, 1), (.step 153146333 2 [(.small 2, 2), (.small 29, 1), (.small 211, 1), (.step 6257 3 [(.small 2, 4), (.small 17, 1), (.small 23, 1)], 1)], 1)],
  .step 306333089 3 [(.small 2, 5), (.small 181, 1), (.step 52889 3 [(.small 2, 3), (.small 11, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 306373583 5 [(.small 2, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 330857 3 [(.small 2, 3), (.step 41357 2 [(.small 2, 2), (.small 7, 2), (.small 211, 1)], 1)], 1)],
  .step 306413957 2 [(.small 2, 2), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1), (.step 42299 2 [(.small 2, 1), (.step 21149 3 [(.small 2, 2), (.small 17, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 306454381 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1), (.step 4129 13 [(.small 2, 5), (.small 3, 1), (.small 43, 1)], 1)],
  .step 306494843 2 [(.small 2, 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1), (.step 179657 3 [(.small 2, 3), (.small 17, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 306535217 3 [(.small 2, 4), (.small 13, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1), (.step 1669 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1)], 1)],
  .step 306575729 6 [(.small 2, 4), (.small 71, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)],
  .step 306616147 3 [(.small 2, 1), (.small 3, 1), (.step 51102691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 4909 6 [(.small 2, 2), (.small 3, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 306656533 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.step 93607 3 [(.small 2, 1), (.small 3, 1), (.step 15601 23 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)], 1)],
  .step 306697057 5 [(.small 2, 5), (.small 3, 1), (.small 41, 1), (.small 67, 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)],
  .step 306737411 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 4381963 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 56179 3 [(.small 2, 1), (.small 3, 2), (.step 3121 7 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 306777893 2 [(.small 2, 2), (.small 29, 1), (.step 2644637 2 [(.small 2, 2), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 306818339 2 [(.small 2, 1), (.step 153409169 3 [(.small 2, 4), (.small 11, 1), (.step 871643 2 [(.small 2, 1), (.small 97, 1), (.step 4493 2 [(.small 2, 2), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 306858787 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 3934087 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 31, 1), (.step 1627 3 [(.small 2, 1), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 306899221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 7489 7 [(.small 2, 6), (.small 3, 2), (.small 13, 1)], 1)],
  .step 306939701 7 [(.small 2, 2), (.small 5, 2), (.step 3069397 13 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 23, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 306980213 3 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 996689 3 [(.small 2, 4), (.small 7, 1), (.small 11, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 307020607 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 163, 1), (.step 13649 3 [(.small 2, 4), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 307061081 3 [(.small 2, 3), (.small 5, 1), (.step 7676527 17 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 23, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 307101539 2 [(.small 2, 1), (.step 153550769 6 [(.small 2, 4), (.small 7, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 5059 2 [(.small 2, 1), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 307142021 2 [(.small 2, 2), (.small 5, 1), (.step 15357101 2 [(.small 2, 2), (.small 5, 2), (.small 11, 1), (.small 23, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 307182487 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 231661 6 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 307222987 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 7314833 3 [(.small 2, 4), (.small 7, 1), (.small 241, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 307263529 7 [(.small 2, 3), (.small 3, 2), (.small 11, 2), (.small 13, 1), (.step 2713 5 [(.small 2, 3), (.small 3, 1), (.small 113, 1)], 1)]
]
private theorem block29_30 : Witnesses 30299 30363 := by
  exact certifyTable 30299 30363 data29_30 (by decide) (by decide) (by decide +kernel)

private def data29_31 : List PrimeTree := [
  .step 307304021 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1), (.step 374761 47 [(.small 2, 3), (.small 3, 3), (.small 5, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 307344431 7 [(.small 2, 1), (.small 5, 1), (.small 137, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)],
  .step 307384963 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1), (.small 157, 1), (.step 2161 23 [(.small 2, 4), (.small 3, 3), (.small 5, 1)], 1)],
  .step 307425473 3 [(.small 2, 6), (.small 19, 1), (.step 252817 5 [(.small 2, 4), (.small 3, 1), (.small 23, 1), (.small 229, 1)], 1)],
  .step 307465883 2 [(.small 2, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 239087 5 [(.small 2, 1), (.small 173, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 307506491 2 [(.small 2, 1), (.small 5, 1), (.small 61, 1), (.small 97, 1), (.step 5197 7 [(.small 2, 2), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 307546909 2 [(.small 2, 2), (.small 3, 1), (.small 31, 2), (.step 26669 2 [(.small 2, 2), (.small 59, 1), (.small 113, 1)], 1)],
  .step 307587391 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.step 49057 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)],
  .step 307627897 5 [(.small 2, 3), (.small 3, 1), (.small 79, 1), (.step 162251 2 [(.small 2, 1), (.small 5, 3), (.small 11, 1), (.small 59, 1)], 1)],
  .step 307668407 7 [(.small 2, 1), (.small 19, 1), (.step 479 13 [(.small 2, 1), (.small 239, 1)], 1), (.step 16903 3 [(.small 2, 1), (.small 3, 3), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 307708939 2 [(.small 2, 1), (.small 3, 2), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 28163 2 [(.small 2, 1), (.step 14081 3 [(.small 2, 8), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 307749433 7 [(.small 2, 3), (.small 3, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 19819 3 [(.small 2, 1), (.small 3, 3), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 307789927 3 [(.small 2, 1), (.small 3, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 75773 2 [(.small 2, 2), (.small 19, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 307830443 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 547741 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 179, 1)], 1)],
  .step 307870999 3 [(.small 2, 1), (.small 3, 1), (.step 5171 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 47, 1)], 1), (.step 9923 2 [(.small 2, 1), (.small 11, 2), (.small 41, 1)], 1)],
  .step 307911661 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 733123 3 [(.small 2, 1), (.small 3, 2), (.small 13, 2), (.small 241, 1)], 1)],
  .step 307952039 13 [(.small 2, 1), (.small 19, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 18049 13 [(.small 2, 7), (.small 3, 1), (.small 47, 1)], 1)],
  .step 307992583 3 [(.small 2, 1), (.small 3, 2), (.small 83, 1), (.step 206153 3 [(.small 2, 3), (.small 73, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 308033161 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1), (.step 3931 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 131, 1)], 1)],
  .step 308073659 2 [(.small 2, 1), (.step 154036829 2 [(.small 2, 2), (.small 11, 1), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1), (.step 3389 3 [(.small 2, 2), (.small 7, 1), (.small 11, 2)], 1)], 1)],
  .step 308114167 3 [(.small 2, 1), (.small 3, 1), (.small 59, 1), (.small 73, 1), (.step 11923 5 [(.small 2, 1), (.small 3, 1), (.step 1987 2 [(.small 2, 1), (.small 3, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 308154683 5 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 1523 2 [(.small 2, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 308195221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 13553 3 [(.small 2, 4), (.small 7, 1), (.small 11, 2)], 1)],
  .step 308235797 2 [(.small 2, 2), (.small 11, 1), (.step 7005359 7 [(.small 2, 1), (.small 37, 1), (.small 137, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 308276327 5 [(.small 2, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 406697 3 [(.small 2, 3), (.small 29, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 308317021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 467147 2 [(.small 2, 1), (.small 131, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 308357411 2 [(.small 2, 1), (.small 5, 1), (.small 89, 1), (.step 346469 2 [(.small 2, 2), (.small 37, 1), (.step 2341 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 308397979 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 43, 1), (.step 56921 3 [(.small 2, 3), (.small 5, 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)], 1)],
  .step 308438551 6 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 7, 1), (.small 127, 1), (.small 257, 1)],
  .step 308479139 2 [(.small 2, 1), (.small 11, 1), (.small 37, 1), (.step 378967 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 308519737 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1836427 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 89, 1), (.small 181, 1)], 1)],
  .step 308560237 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 829463 5 [(.small 2, 1), (.step 414731 2 [(.small 2, 1), (.small 5, 1), (.small 67, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)], 1)]
]
private theorem block29_31 : Witnesses 30363 30427 := by
  exact certifyTable 30363 30427 data29_31 (by decide) (by decide) (by decide +kernel)

theorem window29part7 : Witnesses 30171 30427 := (combine (combine (combine block29_28 block29_29) block29_30) block29_31)
end Yamamura.Research.AdaptiveBandTwoCore
