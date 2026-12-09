module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data27_0 : List PrimeTree := [
  .step 67109281 11 [(.small 2, 5), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 19973 2 [(.small 2, 2), (.step 4993 5 [(.small 2, 7), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 67128181 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)],
  .step 67147141 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.step 58901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1), (.small 31, 1)], 1)],
  .step 67166101 10 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.small 37, 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 67184977 7 [(.small 2, 4), (.small 3, 1), (.step 1399687 5 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 887 5 [(.small 2, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 67203887 5 [(.small 2, 1), (.step 33601943 5 [(.small 2, 1), (.small 11, 2), (.small 23, 1), (.step 6037 5 [(.small 2, 2), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 67222823 5 [(.small 2, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 55373 2 [(.small 2, 2), (.small 109, 1), (.small 127, 1)], 1)],
  .step 67241753 3 [(.small 2, 3), (.step 8405219 2 [(.small 2, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 3167 5 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 67260719 7 [(.small 2, 1), (.small 7, 1), (.step 4804337 3 [(.small 2, 4), (.small 17, 2), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1)], 1)],
  .step 67279633 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 200237 2 [(.small 2, 2), (.small 113, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 67298593 5 [(.small 2, 5), (.small 3, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)],
  .step 67317517 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 267133 5 [(.small 2, 2), (.small 3, 1), (.small 113, 1), (.small 197, 1)], 1)],
  .step 67336561 7 [(.small 2, 4), (.small 3, 2), (.small 5, 1), (.step 93523 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 109, 1)], 1)],
  .step 67355441 3 [(.small 2, 4), (.small 5, 1), (.small 227, 1), (.step 3709 2 [(.small 2, 2), (.small 3, 2), (.small 103, 1)], 1)],
  .step 67374403 2 [(.small 2, 1), (.small 3, 1), (.step 1153 5 [(.small 2, 7), (.small 3, 2)], 1), (.step 9739 3 [(.small 2, 1), (.small 3, 2), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 67393327 5 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 11, 1), (.small 13, 1), (.small 229, 1)],
  .step 67412291 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 31, 1), (.small 53, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 67431257 3 [(.small 2, 3), (.small 71, 1), (.step 118717 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 67450267 5 [(.small 2, 1), (.small 3, 3), (.small 13, 2), (.small 19, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)],
  .step 67469179 2 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 229487 5 [(.small 2, 1), (.step 114743 5 [(.small 2, 1), (.small 103, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1)], 1)], 1)],
  .step 67488241 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 47, 1), (.small 193, 1)],
  .step 67507163 2 [(.small 2, 1), (.small 23, 1), (.small 43, 1), (.step 34129 11 [(.small 2, 4), (.small 3, 3), (.small 79, 1)], 1)],
  .step 67526101 7 [(.small 2, 2), (.small 3, 2), (.small 5, 2), (.step 75029 2 [(.small 2, 2), (.step 18757 2 [(.small 2, 2), (.small 3, 2), (.step 521 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 67545241 19 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 191, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 67564093 5 [(.small 2, 2), (.small 3, 1), (.step 1039 3 [(.small 2, 1), (.small 3, 1), (.small 173, 1)], 1), (.step 5419 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 43, 1)], 1)],
  .step 67583107 2 [(.small 2, 1), (.small 3, 3), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)],
  .step 67602061 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 23, 1), (.step 5443 2 [(.small 2, 1), (.small 3, 1), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)],
  .step 67621049 3 [(.small 2, 3), (.small 11, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 2503 3 [(.small 2, 1), (.small 3, 2), (.small 139, 1)], 1)],
  .step 67640029 6 [(.small 2, 2), (.small 3, 1), (.step 5636669 2 [(.small 2, 2), (.small 31, 1), (.small 131, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)],
  .step 67659037 2 [(.small 2, 2), (.small 3, 1), (.step 5638253 2 [(.small 2, 2), (.small 71, 1), (.step 19853 2 [(.small 2, 2), (.small 7, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 67678067 2 [(.small 2, 1), (.step 33839033 3 [(.small 2, 3), (.small 97, 1), (.step 43607 5 [(.small 2, 1), (.step 21803 2 [(.small 2, 1), (.small 11, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 67697033 3 [(.small 2, 3), (.small 13, 1), (.step 650933 2 [(.small 2, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)]
]
private theorem block27_0 : Witnesses 14189 14253 := by
  exact certifyTable 14189 14253 data27_0 (by decide) (by decide) (by decide +kernel)

private def data27_1 : List PrimeTree := [
  .step 67716007 3 [(.small 2, 1), (.small 3, 1), (.small 89, 1), (.small 173, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1)],
  .step 67735027 2 [(.small 2, 1), (.small 3, 2), (.step 3763057 5 [(.small 2, 4), (.small 3, 1), (.small 11, 1), (.step 7127 5 [(.small 2, 1), (.small 7, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 67754023 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 71, 1), (.step 22721 3 [(.small 2, 6), (.small 5, 1), (.small 71, 1)], 1)],
  .step 67773047 5 [(.small 2, 1), (.small 11, 1), (.small 67, 1), (.step 45979 2 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.small 97, 1)], 1)],
  .step 67792079 11 [(.small 2, 1), (.small 71, 1), (.step 477409 19 [(.small 2, 5), (.small 3, 1), (.step 4973 2 [(.small 2, 2), (.small 11, 1), (.small 113, 1)], 1)], 1)],
  .step 67811063 10 [(.small 2, 1), (.small 11, 2), (.small 17, 1), (.small 53, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 67830107 2 [(.small 2, 1), (.small 151, 1), (.step 224603 2 [(.small 2, 1), (.small 7, 1), (.small 61, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 67849099 3 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 262981 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 67868153 3 [(.small 2, 3), (.small 11, 1), (.small 19, 1), (.step 40591 13 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)],
  .step 67887163 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 109, 1), (.step 4943 7 [(.small 2, 1), (.small 7, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1)], 1)],
  .step 67906193 3 [(.small 2, 4), (.step 4244137 5 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 61, 1), (.small 223, 1)], 1)],
  .step 67925237 2 [(.small 2, 2), (.small 151, 1), (.step 112459 2 [(.small 2, 1), (.small 3, 1), (.step 18743 5 [(.small 2, 1), (.step 9371 2 [(.small 2, 1), (.small 5, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 67944263 7 [(.small 2, 1), (.small 151, 1), (.small 157, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)],
  .step 67963369 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 257437 2 [(.small 2, 2), (.small 3, 2), (.step 7151 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 67982329 22 [(.small 2, 3), (.small 3, 4), (.step 104911 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 68001379 10 [(.small 2, 1), (.small 3, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1), (.step 4643 5 [(.small 2, 1), (.small 11, 1), (.small 211, 1)], 1)],
  .step 68020507 3 [(.small 2, 1), (.small 3, 3), (.step 1259639 17 [(.small 2, 1), (.step 629819 2 [(.small 2, 1), (.small 7, 1), (.step 44987 2 [(.small 2, 1), (.small 83, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 68039483 5 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 211, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)],
  .step 68058511 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 109, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)],
  .step 68077567 3 [(.small 2, 1), (.small 3, 2), (.step 3782087 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 41, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 68096671 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2269889 3 [(.small 2, 6), (.small 29, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 68115709 10 [(.small 2, 2), (.small 3, 3), (.step 630701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 53, 1)], 1)],
  .step 68134757 2 [(.small 2, 2), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1), (.step 17987 5 [(.small 2, 1), (.small 17, 1), (.small 23, 2)], 1)],
  .step 68153819 2 [(.small 2, 1), (.step 34076909 2 [(.small 2, 2), (.small 17, 1), (.step 501131 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 7159 3 [(.small 2, 1), (.small 3, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)], 1)], 1)],
  .step 68172877 2 [(.small 2, 2), (.small 3, 2), (.small 151, 1), (.step 12541 14 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 68191951 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1), (.small 71, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)],
  .step 68211019 2 [(.small 2, 1), (.small 3, 3), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)],
  .step 68230087 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)],
  .step 68249189 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 105977 5 [(.small 2, 3), (.small 13, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 68268257 3 [(.small 2, 5), (.small 7, 1), (.small 37, 1), (.step 8237 2 [(.small 2, 2), (.small 29, 1), (.small 71, 1)], 1)],
  .step 68287333 2 [(.small 2, 2), (.small 3, 1), (.step 5690611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)],
  .step 68306411 2 [(.small 2, 1), (.small 5, 1), (.small 41, 1), (.step 166601 6 [(.small 2, 3), (.small 5, 2), (.small 7, 2), (.small 17, 1)], 1)]
]
private theorem block27_1 : Witnesses 14253 14317 := by
  exact certifyTable 14253 14317 data27_1 (by decide) (by decide) (by decide +kernel)

private def data27_2 : List PrimeTree := [
  .step 68325527 5 [(.small 2, 1), (.step 34162763 2 [(.small 2, 1), (.step 17081381 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 79, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)], 1)],
  .step 68344603 3 [(.small 2, 1), (.small 3, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1), (.step 7027 2 [(.small 2, 1), (.small 3, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 68363689 23 [(.small 2, 3), (.small 3, 1), (.small 193, 1), (.step 14759 17 [(.small 2, 1), (.small 47, 1), (.small 157, 1)], 1)],
  .step 68382781 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1139713 15 [(.small 2, 10), (.small 3, 1), (.small 7, 1), (.small 53, 1)], 1)],
  .step 68401933 2 [(.small 2, 2), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 12473 3 [(.small 2, 3), (.step 1559 19 [(.small 2, 1), (.small 19, 1), (.small 41, 1)], 1)], 1)],
  .step 68420983 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1629071 11 [(.small 2, 1), (.small 5, 1), (.step 162907 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 68440139 2 [(.small 2, 1), (.small 13, 1), (.step 2632313 3 [(.small 2, 3), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 68459239 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)],
  .step 68478313 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 23977 5 [(.small 2, 3), (.small 3, 4), (.small 37, 1)], 1)],
  .step 68497469 3 [(.small 2, 2), (.small 13, 1), (.step 1317259 2 [(.small 2, 1), (.small 3, 2), (.step 73181 2 [(.small 2, 2), (.small 5, 1), (.step 3659 2 [(.small 2, 1), (.small 31, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 68516573 2 [(.small 2, 2), (.small 31, 1), (.step 552553 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 23, 1)], 1)],
  .step 68535667 2 [(.small 2, 1), (.small 3, 3), (.step 1269179 6 [(.small 2, 1), (.small 73, 1), (.step 8693 2 [(.small 2, 2), (.small 41, 1), (.small 53, 1)], 1)], 1)],
  .step 68554781 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 489677 2 [(.small 2, 2), (.small 11, 1), (.small 31, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 68573909 2 [(.small 2, 2), (.small 13, 1), (.step 1318729 14 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)], 1)],
  .step 68593051 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 152429 2 [(.small 2, 2), (.small 53, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 68612177 3 [(.small 2, 4), (.small 31, 1), (.small 43, 1), (.step 3217 5 [(.small 2, 4), (.small 3, 1), (.small 67, 1)], 1)],
  .step 68631323 2 [(.small 2, 1), (.small 167, 1), (.step 205483 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1)], 1)],
  .step 68650433 3 [(.small 2, 6), (.small 139, 1), (.step 7717 2 [(.small 2, 2), (.small 3, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 68669561 3 [(.small 2, 3), (.small 5, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 3413 2 [(.small 2, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)],
  .step 68688799 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)],
  .step 68707871 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.step 89231 14 [(.small 2, 1), (.small 5, 1), (.step 8923 2 [(.small 2, 1), (.small 3, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)], 1)],
  .step 68726963 2 [(.small 2, 1), (.step 34363481 3 [(.small 2, 3), (.small 5, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 68746157 2 [(.small 2, 2), (.step 17186539 2 [(.small 2, 1), (.small 3, 1), (.step 2864423 5 [(.small 2, 1), (.small 11, 1), (.step 130201 13 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 68765269 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.small 13, 1), (.step 3643 2 [(.small 2, 1), (.small 3, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 68784473 3 [(.small 2, 3), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1), (.step 7393 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)],
  .step 68803589 2 [(.small 2, 2), (.small 7, 1), (.small 103, 1), (.step 23857 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 71, 1)], 1)],
  .step 68822857 5 [(.small 2, 3), (.small 3, 2), (.small 71, 1), (.step 13463 5 [(.small 2, 1), (.small 53, 1), (.small 127, 1)], 1)],
  .step 68841889 11 [(.small 2, 5), (.small 3, 1), (.step 717103 3 [(.small 2, 1), (.small 3, 2), (.step 39839 7 [(.small 2, 1), (.step 19919 7 [(.small 2, 1), (.small 23, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 68861071 47 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 37, 1), (.small 61, 1), (.small 113, 1)],
  .step 68880247 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 280001 3 [(.small 2, 6), (.small 5, 4), (.small 7, 1)], 1)],
  .step 68899409 3 [(.small 2, 4), (.step 1063 3 [(.small 2, 1), (.small 3, 2), (.small 59, 1)], 1), (.step 4051 10 [(.small 2, 1), (.small 3, 4), (.small 5, 2)], 1)],
  .step 68918569 13 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.step 77611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 199, 1)], 1)]
]
private theorem block27_2 : Witnesses 14317 14381 := by
  exact certifyTable 14317 14381 data27_2 (by decide) (by decide) (by decide +kernel)

private def data27_3 : List PrimeTree := [
  .step 68937751 12 [(.small 2, 1), (.small 3, 3), (.small 5, 3), (.small 7, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)],
  .step 68956919 11 [(.small 2, 1), (.step 34478459 2 [(.small 2, 1), (.small 7, 2), (.small 41, 1), (.step 8581 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1)], 1)], 1)],
  .step 68976179 2 [(.small 2, 1), (.small 31, 1), (.step 1112519 7 [(.small 2, 1), (.small 11, 1), (.small 61, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 68995273 5 [(.small 2, 3), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 10687 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 137, 1)], 1)],
  .step 69014453 2 [(.small 2, 2), (.small 13, 1), (.step 1327201 19 [(.small 2, 5), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 79, 1)], 1)],
  .step 69033689 3 [(.small 2, 3), (.small 19, 1), (.small 29, 1), (.step 15661 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 29, 1)], 1)],
  .step 69052829 2 [(.small 2, 2), (.small 13, 1), (.small 29, 2), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 69072077 2 [(.small 2, 2), (.step 17268019 2 [(.small 2, 1), (.small 3, 1), (.step 2878003 2 [(.small 2, 1), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)], 1)],
  .step 69091207 5 [(.small 2, 1), (.small 3, 1), (.step 11515201 14 [(.small 2, 6), (.small 3, 1), (.small 5, 2), (.step 2399 11 [(.small 2, 1), (.small 11, 1), (.small 109, 1)], 1)], 1)],
  .step 69110407 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 71, 1), (.step 3181 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)],
  .step 69129607 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 126611 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1151 17 [(.small 2, 1), (.small 5, 2), (.small 23, 1)], 1)], 1)],
  .step 69148853 2 [(.small 2, 2), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 28201 11 [(.small 2, 3), (.small 3, 1), (.small 5, 2), (.small 47, 1)], 1)],
  .step 69168013 2 [(.small 2, 2), (.small 3, 1), (.small 137, 1), (.step 42073 5 [(.small 2, 3), (.small 3, 1), (.step 1753 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 69187249 7 [(.small 2, 4), (.small 3, 2), (.small 13, 2), (.step 2843 2 [(.small 2, 1), (.small 7, 2), (.small 29, 1)], 1)],
  .step 69206447 5 [(.small 2, 1), (.small 31, 1), (.small 53, 1), (.step 21061 7 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 13, 1)], 1)],
  .step 69225679 3 [(.small 2, 1), (.small 3, 4), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)],
  .step 69244913 3 [(.small 2, 4), (.small 11, 2), (.small 47, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)],
  .step 69264089 3 [(.small 2, 3), (.small 41, 1), (.small 47, 1), (.step 4493 2 [(.small 2, 2), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 69283307 2 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 52567 3 [(.small 2, 1), (.small 3, 1), (.step 8761 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 73, 1)], 1)], 1)],
  .step 69302533 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 71, 1), (.step 6257 3 [(.small 2, 4), (.small 17, 1), (.small 23, 1)], 1)],
  .step 69321853 6 [(.small 2, 2), (.small 3, 3), (.small 17, 2), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)],
  .step 69340993 5 [(.small 2, 6), (.small 3, 1), (.small 7, 1), (.step 51593 3 [(.small 2, 3), (.step 6449 3 [(.small 2, 4), (.small 13, 1), (.small 31, 1)], 1)], 1)],
  .step 69360211 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 770669 2 [(.small 2, 2), (.step 192667 2 [(.small 2, 1), (.small 3, 1), (.small 163, 1), (.small 197, 1)], 1)], 1)],
  .step 69379553 3 [(.small 2, 5), (.small 11, 1), (.step 197101 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.small 73, 1)], 1)],
  .step 69398683 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.step 17341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 2)], 1)],
  .step 69417949 6 [(.small 2, 2), (.small 3, 1), (.small 131, 1), (.step 44159 11 [(.small 2, 1), (.step 22079 7 [(.small 2, 1), (.small 7, 1), (.small 19, 1), (.small 83, 1)], 1)], 1)],
  .step 69437201 3 [(.small 2, 4), (.small 5, 2), (.small 7, 1), (.step 24799 6 [(.small 2, 1), (.small 3, 1), (.step 4133 2 [(.small 2, 2), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 69456449 3 [(.small 2, 6), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 3023 5 [(.small 2, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 69475673 3 [(.small 2, 3), (.small 7, 1), (.step 1240637 2 [(.small 2, 2), (.small 43, 1), (.step 7213 5 [(.small 2, 2), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)], 1)],
  .step 69494927 5 [(.small 2, 1), (.step 2341 7 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 14843 2 [(.small 2, 1), (.small 41, 1), (.small 181, 1)], 1)],
  .step 69514267 2 [(.small 2, 1), (.small 3, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1), (.step 26881 11 [(.small 2, 8), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 69533419 2 [(.small 2, 1), (.small 3, 1), (.step 11588903 5 [(.small 2, 1), (.small 13, 1), (.small 61, 1), (.step 7307 2 [(.small 2, 1), (.small 13, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)]
]
private theorem block27_3 : Witnesses 14381 14445 := by
  exact certifyTable 14381 14445 data27_3 (by decide) (by decide) (by decide +kernel)

theorem window27part0 : Witnesses 14189 14445 := (combine (combine (combine block27_0 block27_1) block27_2) block27_3)
end Yamamura.Research.AdaptiveBandTwoCore
