module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_44 : List PrimeTree := [
  .step 614872229 2 [(.small 2, 2), (.small 31, 1), (.step 4958647 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 10733 2 [(.small 2, 2), (.step 2683 2 [(.small 2, 1), (.small 3, 2), (.small 149, 1)], 1)], 1)], 1)],
  .step 614929477 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 7320589 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 31, 1), (.step 1789 6 [(.small 2, 2), (.small 3, 1), (.small 149, 1)], 1)], 1)],
  .step 614986763 2 [(.small 2, 1), (.small 13, 1), (.step 4637 2 [(.small 2, 2), (.small 19, 1), (.small 61, 1)], 1), (.step 5101 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 1)], 1)],
  .step 615044051 2 [(.small 2, 1), (.small 5, 2), (.small 43, 1), (.small 241, 1), (.step 1187 2 [(.small 2, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 615101309 2 [(.small 2, 2), (.small 61, 1), (.step 2520907 2 [(.small 2, 1), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)], 1)],
  .step 615158591 11 [(.small 2, 1), (.small 5, 1), (.small 73, 1), (.small 173, 1), (.step 4871 11 [(.small 2, 1), (.small 5, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 615215849 3 [(.small 2, 3), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 18661 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 615273203 2 [(.small 2, 1), (.small 131, 1), (.step 2348371 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 97, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 615330427 2 [(.small 2, 1), (.small 3, 1), (.small 113, 1), (.step 907567 5 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 13751 11 [(.small 2, 1), (.small 5, 4), (.small 11, 1)], 1)], 1)],
  .step 615387739 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1747 2 [(.small 2, 1), (.small 3, 2), (.small 97, 1)], 1), (.step 8387 2 [(.small 2, 1), (.small 7, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 615445007 5 [(.small 2, 1), (.small 11, 1), (.step 27974773 13 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 31, 1), (.step 3581 2 [(.small 2, 2), (.small 5, 1), (.small 179, 1)], 1)], 1)],
  .step 615502313 3 [(.small 2, 3), (.small 149, 1), (.step 516361 22 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 615559667 2 [(.small 2, 1), (.step 15583 5 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 53, 1)], 1), (.step 19751 7 [(.small 2, 1), (.small 5, 3), (.small 79, 1)], 1)],
  .step 615616973 2 [(.small 2, 2), (.small 31, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 8179 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 47, 1)], 1)],
  .step 615674179 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 4886303 5 [(.small 2, 1), (.step 2443151 7 [(.small 2, 1), (.small 5, 2), (.small 131, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 615731521 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 641387 2 [(.small 2, 1), (.step 320693 2 [(.small 2, 2), (.step 80173 6 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.small 131, 1)], 1)], 1)], 1)],
  .step 615788791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 1207429 2 [(.small 2, 2), (.small 3, 1), (.small 239, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 615846151 6 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.step 1368547 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 47, 1), (.small 211, 1)], 1)],
  .step 615903413 2 [(.small 2, 2), (.small 31, 1), (.step 4966963 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1)], 1)],
  .step 615960749 2 [(.small 2, 2), (.small 13, 1), (.small 67, 1), (.step 176797 2 [(.small 2, 2), (.small 3, 3), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 616018061 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 4400129 3 [(.small 2, 10), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)], 1)],
  .step 616075381 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 19, 3), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)],
  .step 616132691 2 [(.small 2, 1), (.small 5, 1), (.step 61613269 6 [(.small 2, 2), (.small 3, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)], 1)],
  .step 616190011 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 893029 2 [(.small 2, 2), (.small 3, 1), (.step 74419 2 [(.small 2, 1), (.small 3, 1), (.small 79, 1), (.small 157, 1)], 1)], 1)],
  .step 616247371 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1), (.step 11393 3 [(.small 2, 7), (.small 89, 1)], 1)],
  .step 616304719 3 [(.small 2, 1), (.small 3, 2), (.step 1613 3 [(.small 2, 2), (.small 13, 1), (.small 31, 1)], 1), (.step 21227 2 [(.small 2, 1), (.step 10613 2 [(.small 2, 2), (.small 7, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 616362023 5 [(.small 2, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 499483 5 [(.small 2, 1), (.small 3, 2), (.step 27749 3 [(.small 2, 2), (.small 7, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 616419421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 41, 1), (.small 83, 1), (.step 3019 2 [(.small 2, 1), (.small 3, 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)],
  .step 616476689 3 [(.small 2, 4), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 131501 2 [(.small 2, 2), (.small 5, 3), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)],
  .step 616534063 5 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 2186291 2 [(.small 2, 1), (.small 5, 1), (.step 218629 2 [(.small 2, 2), (.small 3, 2), (.step 6073 10 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 616591369 29 [(.small 2, 3), (.small 3, 2), (.step 8563769 3 [(.small 2, 3), (.step 1070471 19 [(.small 2, 1), (.small 5, 1), (.small 167, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)], 1)], 1)],
  .step 616648727 5 [(.small 2, 1), (.step 308324363 2 [(.small 2, 1), (.small 19, 1), (.small 43, 1), (.step 188693 2 [(.small 2, 2), (.small 7, 1), (.small 23, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)]
]
private theorem block30_44 : Witnesses 42949 43013 := by
  exact certifyTable 42949 43013 data30_44 (by decide) (by decide) (by decide +kernel)

private def data30_45 : List PrimeTree := [
  .step 616706063 5 [(.small 2, 1), (.small 7, 2), (.step 6292919 17 [(.small 2, 1), (.step 3146459 2 [(.small 2, 1), (.small 7, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)], 1)],
  .step 616763419 3 [(.small 2, 1), (.small 3, 1), (.step 102793903 3 [(.small 2, 1), (.small 3, 1), (.step 17132317 2 [(.small 2, 2), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 3767 5 [(.small 2, 1), (.small 7, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)], 1)],
  .step 616820777 3 [(.small 2, 3), (.small 11, 1), (.small 13, 1), (.small 61, 1), (.step 8839 3 [(.small 2, 1), (.small 3, 2), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 616878307 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 101, 1), (.small 109, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1)],
  .step 616935541 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 89, 1), (.step 8887 3 [(.small 2, 1), (.small 3, 1), (.step 1481 3 [(.small 2, 3), (.small 5, 1), (.small 37, 1)], 1)], 1)],
  .step 616992851 2 [(.small 2, 1), (.small 5, 2), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1), (.step 16301 2 [(.small 2, 2), (.small 5, 2), (.small 163, 1)], 1)],
  .step 617050219 3 [(.small 2, 1), (.small 3, 1), (.step 102841703 5 [(.small 2, 1), (.step 51420851 2 [(.small 2, 1), (.small 5, 2), (.small 13, 1), (.small 239, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 617107583 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 17, 1), (.step 199453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 617164967 10 [(.small 2, 1), (.small 11, 1), (.small 53, 1), (.step 529301 2 [(.small 2, 2), (.small 5, 2), (.small 67, 1), (.small 79, 1)], 1)],
  .step 617222327 5 [(.small 2, 1), (.small 7, 3), (.small 229, 1), (.step 3929 3 [(.small 2, 3), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)],
  .step 617279731 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20575991 7 [(.small 2, 1), (.small 5, 1), (.step 2057599 3 [(.small 2, 1), (.small 3, 2), (.step 114311 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 617337101 2 [(.small 2, 2), (.small 5, 2), (.small 31, 1), (.small 97, 1), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1)],
  .step 617394461 2 [(.small 2, 2), (.small 5, 1), (.step 30869723 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.small 211, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 617451869 3 [(.small 2, 2), (.small 11, 2), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)],
  .step 617509231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 1583357 2 [(.small 2, 2), (.small 31, 1), (.small 113, 2)], 1)],
  .step 617566673 3 [(.small 2, 4), (.step 38597917 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 617624057 3 [(.small 2, 3), (.small 7, 1), (.step 11029001 3 [(.small 2, 3), (.small 5, 3), (.small 41, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 617681429 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 3919 3 [(.small 2, 1), (.small 3, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 617738857 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 3677017 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 43, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 617796211 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 31, 1), (.step 34963 2 [(.small 2, 1), (.small 3, 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 617853721 29 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 468071 7 [(.small 2, 1), (.small 5, 1), (.step 46807 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)], 1)],
  .step 617911067 2 [(.small 2, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 319499 2 [(.small 2, 1), (.small 17, 1), (.step 9397 2 [(.small 2, 2), (.small 3, 4), (.small 29, 1)], 1)], 1)],
  .step 617968427 2 [(.small 2, 1), (.small 19, 1), (.step 16262327 5 [(.small 2, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1), (.step 5189 2 [(.small 2, 2), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)], 1)],
  .step 618025861 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 3433477 2 [(.small 2, 2), (.small 3, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)], 1)],
  .step 618083369 3 [(.small 2, 3), (.small 7, 1), (.step 11037203 2 [(.small 2, 1), (.small 11, 1), (.step 501691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 2389 2 [(.small 2, 2), (.small 3, 1), (.small 199, 1)], 1)], 1)], 1)],
  .step 618140693 2 [(.small 2, 2), (.small 13, 1), (.step 11887321 14 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 59, 1), (.small 73, 1)], 1)],
  .step 618198101 10 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.small 43, 1), (.step 11059 10 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 97, 1)], 1)],
  .step 618255563 2 [(.small 2, 1), (.step 309127781 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 3823 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 13, 1)], 1)], 1)],
  .step 618312971 6 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5621027 2 [(.small 2, 1), (.step 2810513 3 [(.small 2, 4), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)], 1)],
  .step 618370483 3 [(.small 2, 1), (.small 3, 1), (.step 3701 2 [(.small 2, 2), (.small 5, 2), (.small 37, 1)], 1), (.step 27847 6 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 13, 1), (.small 17, 1)], 1)],
  .step 618427781 2 [(.small 2, 2), (.small 5, 1), (.step 30921389 2 [(.small 2, 2), (.small 61, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)],
  .step 618485227 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 23, 1), (.small 139, 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)]
]
private theorem block30_45 : Witnesses 43013 43077 := by
  exact certifyTable 43013 43077 data30_45 (by decide) (by decide) (by decide +kernel)

private def data30_46 : List PrimeTree := [
  .step 618542681 3 [(.small 2, 3), (.small 5, 1), (.small 7, 2), (.small 23, 1), (.step 13721 3 [(.small 2, 3), (.small 5, 1), (.small 7, 3)], 1)],
  .step 618600089 3 [(.small 2, 3), (.small 23, 1), (.small 47, 1), (.small 233, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)],
  .step 618657581 2 [(.small 2, 2), (.small 5, 1), (.small 29, 1), (.step 1066651 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 618714977 3 [(.small 2, 5), (.small 11, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 6211 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 23, 1)], 1)],
  .step 618772457 3 [(.small 2, 3), (.small 53, 1), (.step 1459369 13 [(.small 2, 3), (.small 3, 2), (.step 20269 2 [(.small 2, 2), (.small 3, 2), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)], 1)],
  .step 618829901 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1), (.step 476023 3 [(.small 2, 1), (.small 3, 1), (.step 79337 3 [(.small 2, 3), (.small 47, 1), (.small 211, 1)], 1)], 1)],
  .step 618887351 11 [(.small 2, 1), (.small 5, 2), (.step 12377747 2 [(.small 2, 1), (.step 6188873 3 [(.small 2, 3), (.step 773609 3 [(.small 2, 3), (.small 11, 1), (.small 59, 1), (.small 149, 1)], 1)], 1)], 1)],
  .step 618944797 14 [(.small 2, 2), (.small 3, 2), (.small 29, 1), (.small 61, 1), (.step 9719 17 [(.small 2, 1), (.small 43, 1), (.small 113, 1)], 1)],
  .step 619002239 7 [(.small 2, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1), (.step 381629 3 [(.small 2, 2), (.small 13, 1), (.small 41, 1), (.small 179, 1)], 1)],
  .step 619059761 3 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.step 41381 3 [(.small 2, 2), (.small 5, 1), (.step 2069 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 619117171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 2948177 3 [(.small 2, 4), (.small 7, 1), (.small 11, 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 619174643 2 [(.small 2, 1), (.small 101, 1), (.step 3065221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.step 17029 10 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 619232077 2 [(.small 2, 2), (.small 3, 2), (.step 4003 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1)], 1), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)],
  .step 619289581 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 101, 1), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1)],
  .step 619347133 2 [(.small 2, 2), (.small 3, 2), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1), (.step 25189 2 [(.small 2, 2), (.small 3, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)],
  .step 619404509 2 [(.small 2, 2), (.small 43, 1), (.small 103, 1), (.step 34963 2 [(.small 2, 1), (.small 3, 1), (.step 5827 2 [(.small 2, 1), (.small 3, 1), (.step 971 6 [(.small 2, 1), (.small 5, 1), (.small 97, 1)], 1)], 1)], 1)],
  .step 619461991 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.step 42751 6 [(.small 2, 1), (.small 3, 2), (.small 5, 3), (.small 19, 1)], 1)],
  .step 619519451 6 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.step 1126399 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 619576957 5 [(.small 2, 2), (.small 3, 2), (.small 71, 1), (.small 223, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 619634437 2 [(.small 2, 2), (.small 3, 1), (.step 51636203 2 [(.small 2, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 65033 3 [(.small 2, 3), (.small 11, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)], 1)],
  .step 619691951 7 [(.small 2, 1), (.small 5, 2), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 18307 11 [(.small 2, 1), (.small 3, 4), (.small 113, 1)], 1)],
  .step 619749407 5 [(.small 2, 1), (.step 309874703 5 [(.small 2, 1), (.small 113, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 619806917 2 [(.small 2, 2), (.small 107, 1), (.small 197, 1), (.step 7351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 2)], 1)],
  .step 619864459 3 [(.small 2, 1), (.small 3, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1), (.step 65929 7 [(.small 2, 3), (.small 3, 1), (.small 41, 1), (.small 67, 1)], 1)],
  .step 619921961 15 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.step 2214007 5 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 9973 11 [(.small 2, 2), (.small 3, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 619979413 6 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 3974227 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 47, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 620036917 2 [(.small 2, 2), (.small 3, 1), (.step 51669743 5 [(.small 2, 1), (.step 25834871 23 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 227, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 620094401 3 [(.small 2, 6), (.small 5, 2), (.small 43, 1), (.step 9013 5 [(.small 2, 2), (.small 3, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 620151901 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 31, 1), (.step 66683 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 620209417 23 [(.small 2, 3), (.small 3, 1), (.small 59, 1), (.step 438001 19 [(.small 2, 4), (.small 3, 1), (.small 5, 3), (.small 73, 1)], 1)],
  .step 620266973 2 [(.small 2, 2), (.small 13, 1), (.small 31, 1), (.small 67, 1), (.step 5743 10 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 29, 1)], 1)],
  .step 620324443 3 [(.small 2, 1), (.small 3, 2), (.small 29, 1), (.step 1188361 14 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 3301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1)], 1)], 1)]
]
private theorem block30_46 : Witnesses 43077 43141 := by
  exact certifyTable 43077 43141 data30_46 (by decide) (by decide) (by decide +kernel)

private def data30_47 : List PrimeTree := [
  .step 620381981 2 [(.small 2, 2), (.small 5, 1), (.step 31019099 2 [(.small 2, 1), (.small 11, 1), (.small 37, 1), (.small 53, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 620439493 2 [(.small 2, 2), (.small 3, 1), (.step 51703291 14 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1), (.small 47, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 620497037 2 [(.small 2, 2), (.small 23, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 18787 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 101, 1)], 1)],
  .step 620554577 3 [(.small 2, 4), (.step 38784661 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 646411 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 620612099 2 [(.small 2, 1), (.small 17, 1), (.small 191, 1), (.small 227, 1), (.step 421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)],
  .step 620669641 37 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 607 3 [(.small 2, 1), (.small 3, 1), (.small 101, 1)], 1), (.step 8521 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)],
  .step 620727139 7 [(.small 2, 1), (.small 3, 4), (.step 3831649 11 [(.small 2, 5), (.small 3, 1), (.small 167, 1), (.small 239, 1)], 1)],
  .step 620784761 3 [(.small 2, 3), (.small 5, 1), (.small 53, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 620842283 2 [(.small 2, 1), (.step 5003 2 [(.small 2, 1), (.small 41, 1), (.small 61, 1)], 1), (.step 62047 3 [(.small 2, 1), (.small 3, 4), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)], 1)],
  .step 620899781 2 [(.small 2, 2), (.small 5, 1), (.step 1237 2 [(.small 2, 2), (.small 3, 1), (.small 103, 1)], 1), (.step 25097 3 [(.small 2, 3), (.step 3137 3 [(.small 2, 6), (.small 7, 2)], 1)], 1)],
  .step 620957357 2 [(.small 2, 2), (.small 127, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 1423 3 [(.small 2, 1), (.small 3, 2), (.small 79, 1)], 1)],
  .step 621014861 2 [(.small 2, 2), (.small 5, 1), (.small 223, 1), (.step 139241 3 [(.small 2, 3), (.small 5, 1), (.small 59, 2)], 1)],
  .step 621072449 3 [(.small 2, 6), (.step 9704257 5 [(.small 2, 6), (.small 3, 1), (.step 50543 5 [(.small 2, 1), (.small 37, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 621129983 5 [(.small 2, 1), (.small 11, 1), (.small 229, 1), (.step 123289 14 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 621187571 2 [(.small 2, 1), (.small 5, 1), (.step 62118757 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 53, 1), (.step 4651 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 31, 1)], 1)], 1)],
  .step 621245087 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 4034059 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 139, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 621302663 5 [(.small 2, 1), (.step 310651331 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 19, 2), (.step 7823 5 [(.small 2, 1), (.step 3911 13 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 621360323 5 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 973919 7 [(.small 2, 1), (.small 11, 1), (.step 44269 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 31, 1)], 1)], 1)],
  .step 621417791 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 12211 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 621475363 2 [(.small 2, 1), (.small 3, 3), (.step 11508803 2 [(.small 2, 1), (.small 233, 1), (.step 24697 5 [(.small 2, 3), (.small 3, 2), (.small 7, 3)], 1)], 1)],
  .step 621532931 13 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.step 2143217 5 [(.small 2, 4), (.small 29, 1), (.small 31, 1), (.small 149, 1)], 1)],
  .step 621590581 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 103, 1), (.step 2579 2 [(.small 2, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)],
  .step 621648091 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 89, 1), (.step 11087 5 [(.small 2, 1), (.small 23, 1), (.small 241, 1)], 1)],
  .step 621705677 2 [(.small 2, 2), (.step 2293 2 [(.small 2, 2), (.small 3, 1), (.small 191, 1)], 1), (.step 67783 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 79, 1)], 1)],
  .step 621763243 2 [(.small 2, 1), (.small 3, 1), (.step 103627207 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 181, 1), (.step 1871 14 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1)], 1)], 1)],
  .step 621820889 3 [(.small 2, 3), (.small 13, 1), (.small 103, 1), (.step 58049 3 [(.small 2, 6), (.step 907 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1)], 1)], 1)],
  .step 621878431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20729281 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 151, 1)], 1)],
  .step 621936013 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 3433 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 621993661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 10366561 29 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 622051211 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 211, 1), (.step 26801 3 [(.small 2, 4), (.small 5, 2), (.small 67, 1)], 1)],
  .step 622108933 2 [(.small 2, 2), (.small 3, 1), (.small 89, 1), (.step 582499 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 23, 1), (.small 67, 1)], 1)],
  .step 622166411 2 [(.small 2, 1), (.small 5, 1), (.small 179, 1), (.step 347579 2 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 37, 1), (.small 61, 1)], 1)]
]
private theorem block30_47 : Witnesses 43141 43205 := by
  exact certifyTable 43141 43205 data30_47 (by decide) (by decide) (by decide +kernel)

theorem window30part11 : Witnesses 42949 43205 := (combine (combine (combine block30_44 block30_45) block30_46) block30_47)
end Yamamura.Research.AdaptiveBandTwoCore
