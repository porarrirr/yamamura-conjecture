module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_28 : List PrimeTree := [
  .step 585901913 3 [(.small 2, 3), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 67129 7 [(.small 2, 3), (.small 3, 1), (.step 2797 2 [(.small 2, 2), (.small 3, 1), (.small 233, 1)], 1)], 1)],
  .step 585957791 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5326889 3 [(.small 2, 3), (.small 7, 2), (.small 107, 1), (.small 127, 1)], 1)],
  .step 586013683 2 [(.small 2, 1), (.small 3, 1), (.step 97668947 2 [(.small 2, 1), (.small 211, 1), (.step 231443 2 [(.small 2, 1), (.small 97, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)], 1)], 1)],
  .step 586069607 5 [(.small 2, 1), (.step 293034803 2 [(.small 2, 1), (.step 146517401 3 [(.small 2, 3), (.small 5, 2), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 2311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 586125539 2 [(.small 2, 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1), (.step 215329 17 [(.small 2, 5), (.small 3, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1)], 1)],
  .step 586181411 2 [(.small 2, 1), (.small 5, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 88681 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 586237331 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 101, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)],
  .step 586293271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 859 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1), (.step 22751 21 [(.small 2, 1), (.small 5, 3), (.small 7, 1), (.small 13, 1)], 1)],
  .step 586349207 5 [(.small 2, 1), (.step 293174603 2 [(.small 2, 1), (.small 7, 1), (.small 43, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 586405093 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 537001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.small 179, 1)], 1)],
  .step 586461017 3 [(.small 2, 3), (.small 139, 1), (.step 527393 3 [(.small 2, 5), (.step 16481 6 [(.small 2, 5), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 586516939 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 29, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)],
  .step 586572893 2 [(.small 2, 2), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 228061 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 181, 1)], 1)],
  .step 586628851 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 163, 1), (.step 23993 3 [(.small 2, 3), (.step 2999 17 [(.small 2, 1), (.step 1499 2 [(.small 2, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 586684817 3 [(.small 2, 4), (.step 36667801 23 [(.small 2, 3), (.small 3, 2), (.small 5, 2), (.small 13, 1), (.step 1567 3 [(.small 2, 1), (.small 3, 3), (.small 29, 1)], 1)], 1)],
  .step 586740701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 2), (.small 13, 1), (.small 61, 1), (.small 151, 1)],
  .step 586796657 3 [(.small 2, 4), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 57037 5 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 97, 1)], 1)],
  .step 586852571 2 [(.small 2, 1), (.small 5, 1), (.small 53, 1), (.step 1107269 2 [(.small 2, 2), (.step 276817 5 [(.small 2, 4), (.small 3, 1), (.small 73, 1), (.small 79, 1)], 1)], 1)],
  .step 586908533 2 [(.small 2, 2), (.small 7, 1), (.step 20961019 2 [(.small 2, 1), (.small 3, 4), (.small 13, 1), (.small 37, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1)], 1)],
  .step 586964461 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 97, 1), (.step 100853 3 [(.small 2, 2), (.small 19, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)],
  .step 587020439 11 [(.small 2, 1), (.small 17, 1), (.step 17265307 2 [(.small 2, 1), (.small 3, 1), (.small 107, 1), (.step 26893 5 [(.small 2, 2), (.small 3, 4), (.small 83, 1)], 1)], 1)],
  .step 587076437 2 [(.small 2, 2), (.small 17, 1), (.small 47, 1), (.step 183691 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 157, 1)], 1)],
  .step 587132333 2 [(.small 2, 2), (.small 17, 1), (.step 8634299 2 [(.small 2, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 6997 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 587188291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 1505611 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 16729 13 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 41, 1)], 1)], 1)],
  .step 587244269 2 [(.small 2, 2), (.small 13, 1), (.step 11293159 3 [(.small 2, 1), (.small 3, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 6997 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 587300249 3 [(.small 2, 3), (.small 131, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)],
  .step 587356199 17 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 23, 1), (.small 29, 1), (.step 3079 6 [(.small 2, 1), (.small 3, 4), (.small 19, 1)], 1)],
  .step 587412167 5 [(.small 2, 1), (.small 11, 2), (.small 41, 1), (.small 73, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)],
  .step 587468179 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 2967011 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 31, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)], 1)],
  .step 587524141 14 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 239, 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 587580173 2 [(.small 2, 2), (.small 23, 1), (.small 241, 1), (.step 26501 2 [(.small 2, 2), (.small 5, 3), (.small 53, 1)], 1)],
  .step 587636111 38 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 12479 23 [(.small 2, 1), (.small 17, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)]
]
private theorem block30_28 : Witnesses 41925 41989 := by
  exact certifyTable 41925 41989 data30_28 (by decide) (by decide) (by decide +kernel)

private def data30_29 : List PrimeTree := [
  .step 587692109 2 [(.small 2, 2), (.small 17, 1), (.small 67, 1), (.step 128993 3 [(.small 2, 5), (.small 29, 1), (.small 139, 1)], 1)],
  .step 587748047 5 [(.small 2, 1), (.small 29, 1), (.step 10133587 5 [(.small 2, 1), (.small 3, 5), (.small 29, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 587804039 7 [(.small 2, 1), (.step 293902019 2 [(.small 2, 1), (.small 17, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 587860103 5 [(.small 2, 1), (.small 17, 3), (.small 29, 1), (.step 2063 5 [(.small 2, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1)], 1)],
  .step 587916053 2 [(.small 2, 2), (.small 211, 1), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1)],
  .step 587972113 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.step 134609 3 [(.small 2, 4), (.small 47, 1), (.small 179, 1)], 1)],
  .step 588028009 11 [(.small 2, 3), (.small 3, 1), (.step 24501167 5 [(.small 2, 1), (.small 59, 1), (.small 89, 1), (.step 2333 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1)], 1)], 1)],
  .step 588084047 5 [(.small 2, 1), (.small 11, 1), (.step 1549 2 [(.small 2, 2), (.small 3, 2), (.small 43, 1)], 1), (.step 17257 5 [(.small 2, 3), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 588140011 7 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 29, 1), (.step 225341 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 588196027 2 [(.small 2, 1), (.small 3, 3), (.small 11, 1), (.small 131, 1), (.step 7559 13 [(.small 2, 1), (.step 3779 2 [(.small 2, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)], 1)],
  .step 588252043 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 83, 1), (.step 56249 3 [(.small 2, 3), (.small 79, 1), (.small 89, 1)], 1)],
  .step 588308113 10 [(.small 2, 4), (.small 3, 2), (.small 7, 3), (.small 43, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)],
  .step 588364109 2 [(.small 2, 2), (.small 19, 1), (.step 7741633 23 [(.small 2, 6), (.small 3, 1), (.small 61, 1), (.step 661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 588420149 2 [(.small 2, 2), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 200689 7 [(.small 2, 4), (.small 3, 1), (.small 37, 1), (.small 113, 1)], 1)],
  .step 588476111 11 [(.small 2, 1), (.small 5, 1), (.step 58847611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.step 63277 2 [(.small 2, 2), (.small 3, 1), (.step 5273 3 [(.small 2, 3), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)], 1)],
  .step 588532171 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 19617739 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 53, 1), (.step 1259 2 [(.small 2, 1), (.small 17, 1), (.small 37, 1)], 1)], 1)],
  .step 588588163 3 [(.small 2, 1), (.small 3, 1), (.step 8147 2 [(.small 2, 1), (.step 4073 3 [(.small 2, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1), (.step 12041 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)],
  .step 588644179 2 [(.small 2, 1), (.small 3, 1), (.small 67, 1), (.step 1464289 13 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.step 2179 7 [(.small 2, 1), (.small 3, 2), (.small 11, 2)], 1)], 1)],
  .step 588700219 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 14629 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 53, 1)], 1)],
  .step 588756293 2 [(.small 2, 2), (.step 7351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 2)], 1), (.step 20023 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 71, 1)], 1)],
  .step 588812293 2 [(.small 2, 2), (.small 3, 2), (.small 83, 1), (.step 197059 2 [(.small 2, 1), (.small 3, 1), (.step 32843 2 [(.small 2, 1), (.step 16421 2 [(.small 2, 2), (.small 5, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)], 1)],
  .step 588868331 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 3099307 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 109, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 588924383 5 [(.small 2, 1), (.small 47, 1), (.step 6265153 5 [(.small 2, 6), (.small 3, 2), (.small 73, 1), (.small 149, 1)], 1)],
  .step 588980473 5 [(.small 2, 3), (.small 3, 1), (.step 24540853 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1), (.step 631 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 589036493 2 [(.small 2, 2), (.small 11, 1), (.step 13387193 3 [(.small 2, 3), (.small 7, 2), (.small 13, 1), (.small 37, 1), (.small 71, 1)], 1)],
  .step 589092529 23 [(.small 2, 4), (.small 3, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 21569 3 [(.small 2, 6), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 589148569 17 [(.small 2, 3), (.small 3, 2), (.step 8182619 2 [(.small 2, 1), (.small 23, 1), (.step 177883 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 589204661 2 [(.small 2, 2), (.small 5, 1), (.small 11, 2), (.step 243473 3 [(.small 2, 4), (.step 15217 10 [(.small 2, 4), (.small 3, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)], 1)],
  .step 589260689 3 [(.small 2, 4), (.step 36828793 5 [(.small 2, 3), (.small 3, 2), (.small 7, 2), (.small 11, 1), (.small 13, 1), (.small 73, 1)], 1)],
  .step 589316753 5 [(.small 2, 4), (.small 53, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 1427 2 [(.small 2, 1), (.small 23, 1), (.small 31, 1)], 1)],
  .step 589372811 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 109, 1), (.step 41593 5 [(.small 2, 3), (.small 3, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)],
  .step 589428877 2 [(.small 2, 2), (.small 3, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 32083 2 [(.small 2, 1), (.small 3, 1), (.step 5347 3 [(.small 2, 1), (.small 3, 5), (.small 11, 1)], 1)], 1)]
]
private theorem block30_29 : Witnesses 41989 42053 := by
  exact certifyTable 41989 42053 data30_29 (by decide) (by decide) (by decide +kernel)

private def data30_30 : List PrimeTree := [
  .step 589484939 2 [(.small 2, 1), (.small 7, 1), (.step 42106067 2 [(.small 2, 1), (.small 83, 1), (.step 253651 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 19, 1), (.small 89, 1)], 1)], 1)],
  .step 589541023 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 47, 1), (.step 99551 7 [(.small 2, 1), (.small 5, 2), (.small 11, 1), (.small 181, 1)], 1)],
  .step 589597103 5 [(.small 2, 1), (.step 294798551 11 [(.small 2, 1), (.small 5, 2), (.step 5895971 7 [(.small 2, 1), (.small 5, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 589653209 3 [(.small 2, 3), (.small 23, 1), (.small 179, 1), (.step 17903 5 [(.small 2, 1), (.step 8951 13 [(.small 2, 1), (.small 5, 2), (.small 179, 1)], 1)], 1)],
  .step 589709261 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 127, 1), (.step 1951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1)], 1)],
  .step 589765327 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 5782013 2 [(.small 2, 2), (.step 1445503 29 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.step 2339 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1)], 1)], 1)], 1)],
  .step 589821461 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.step 1734769 19 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.step 1721 3 [(.small 2, 3), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 589877501 2 [(.small 2, 2), (.small 5, 4), (.step 235951 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 11, 2), (.small 13, 1)], 1)],
  .step 589933607 5 [(.small 2, 1), (.small 79, 1), (.step 3733757 2 [(.small 2, 2), (.small 13, 1), (.small 59, 1), (.step 1217 3 [(.small 2, 6), (.small 19, 1)], 1)], 1)],
  .step 589989683 2 [(.small 2, 1), (.small 61, 1), (.small 101, 1), (.step 47881 29 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)],
  .step 590045783 5 [(.small 2, 1), (.step 295022891 6 [(.small 2, 1), (.small 5, 1), (.small 251, 1), (.step 117539 2 [(.small 2, 1), (.small 17, 1), (.step 3457 7 [(.small 2, 7), (.small 3, 3)], 1)], 1)], 1)],
  .step 590101969 13 [(.small 2, 4), (.small 3, 1), (.step 12293791 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 8719 3 [(.small 2, 1), (.small 3, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1)], 1)],
  .step 590158027 3 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 1928621 2 [(.small 2, 2), (.small 5, 1), (.step 96431 11 [(.small 2, 1), (.small 5, 1), (.step 9643 2 [(.small 2, 1), (.small 3, 1), (.step 1607 5 [(.small 2, 1), (.small 11, 1), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 590214137 3 [(.small 2, 3), (.step 73776767 5 [(.small 2, 1), (.small 7, 1), (.step 5269769 3 [(.small 2, 3), (.small 7, 1), (.small 139, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)], 1)],
  .step 590270257 5 [(.small 2, 4), (.small 3, 2), (.small 31, 1), (.step 132229 2 [(.small 2, 2), (.small 3, 2), (.step 3673 5 [(.small 2, 3), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 590326337 3 [(.small 2, 6), (.small 199, 1), (.step 46351 3 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 103, 1)], 1)],
  .step 590382503 5 [(.small 2, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 721739 2 [(.small 2, 1), (.step 360869 2 [(.small 2, 2), (.step 90217 22 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.small 179, 1)], 1)], 1)], 1)],
  .step 590438683 2 [(.small 2, 1), (.small 3, 2), (.small 191, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)],
  .step 590494679 11 [(.small 2, 1), (.small 97, 1), (.step 3043787 2 [(.small 2, 1), (.step 1521893 2 [(.small 2, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1)], 1)], 1)],
  .step 590550781 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 29, 1), (.step 17863 6 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 229, 1)], 1)],
  .step 590606959 3 [(.small 2, 1), (.small 3, 1), (.step 98434493 2 [(.small 2, 2), (.small 13, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1), (.step 3719 7 [(.small 2, 1), (.small 11, 1), (.small 13, 2)], 1)], 1)],
  .step 590663077 2 [(.small 2, 2), (.small 3, 1), (.small 151, 1), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1), (.step 797 2 [(.small 2, 2), (.small 199, 1)], 1)],
  .step 590719169 3 [(.small 2, 6), (.small 13, 1), (.small 67, 1), (.step 10597 5 [(.small 2, 2), (.small 3, 1), (.step 883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2)], 1)], 1)],
  .step 590775307 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 8951141 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 23, 1), (.small 29, 1), (.small 61, 1)], 1)],
  .step 590831419 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.step 3176513 3 [(.small 2, 6), (.step 49633 5 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.small 47, 1)], 1)], 1)],
  .step 590887579 3 [(.small 2, 1), (.small 3, 1), (.step 98481263 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.small 41, 1), (.small 47, 1), (.small 101, 1)], 1)],
  .step 590943679 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 17497 5 [(.small 2, 3), (.small 3, 7)], 1)],
  .step 590999821 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 185849 3 [(.small 2, 3), (.small 13, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1)], 1)],
  .step 591055981 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 20063 5 [(.small 2, 1), (.small 7, 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)], 1)],
  .step 591112199 13 [(.small 2, 1), (.small 167, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)],
  .step 591168301 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 43, 1), (.step 45827 2 [(.small 2, 1), (.small 11, 1), (.step 2083 2 [(.small 2, 1), (.small 3, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 591224489 3 [(.small 2, 3), (.step 73903061 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 37, 1), (.step 1297 10 [(.small 2, 4), (.small 3, 4)], 1)], 1)]
]
private theorem block30_30 : Witnesses 42053 42117 := by
  exact certifyTable 42053 42117 data30_30 (by decide) (by decide) (by decide +kernel)

private def data30_31 : List PrimeTree := [
  .step 591280579 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 89, 1), (.step 52727 5 [(.small 2, 1), (.small 41, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1)], 1)],
  .step 591336743 5 [(.small 2, 1), (.step 1051 7 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1)], 1), (.step 281321 3 [(.small 2, 3), (.small 5, 1), (.small 13, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 591392887 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1), (.step 18503 5 [(.small 2, 1), (.small 11, 1), (.small 29, 2)], 1)],
  .step 591449147 2 [(.small 2, 1), (.step 1439 7 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1)], 1), (.step 205507 23 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 233, 1)], 1)],
  .step 591505223 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 11069 2 [(.small 2, 2), (.step 2767 3 [(.small 2, 1), (.small 3, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 591561391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 173, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)],
  .step 591617581 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 103, 1), (.step 95731 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 3191 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 591673769 3 [(.small 2, 3), (.small 7, 1), (.small 53, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)],
  .step 591729899 2 [(.small 2, 1), (.step 295864949 2 [(.small 2, 2), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1), (.step 21067 2 [(.small 2, 1), (.small 3, 1), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 591786289 11 [(.small 2, 4), (.small 3, 2), (.small 37, 1), (.small 109, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 591842309 2 [(.small 2, 2), (.small 53, 1), (.step 2791709 2 [(.small 2, 2), (.small 19, 1), (.small 109, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 591898453 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 2901463 3 [(.small 2, 1), (.small 3, 1), (.step 483577 5 [(.small 2, 3), (.small 3, 1), (.step 20149 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 591954653 2 [(.small 2, 2), (.small 19, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1), (.step 12583 5 [(.small 2, 1), (.small 3, 3), (.small 233, 1)], 1)],
  .step 592010833 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 79, 1), (.step 22303 6 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.small 59, 1)], 1)],
  .step 592067017 5 [(.small 2, 3), (.small 3, 3), (.small 29, 1), (.small 31, 1), (.step 3049 11 [(.small 2, 3), (.small 3, 1), (.small 127, 1)], 1)],
  .step 592123327 5 [(.small 2, 1), (.small 3, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 264577 7 [(.small 2, 7), (.small 3, 1), (.small 13, 1), (.small 53, 1)], 1)],
  .step 592179499 3 [(.small 2, 1), (.small 3, 4), (.small 19, 1), (.step 192391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 53, 1)], 1)],
  .step 592235729 3 [(.small 2, 4), (.small 7, 1), (.step 5287819 10 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 23819 2 [(.small 2, 1), (.step 11909 2 [(.small 2, 2), (.small 13, 1), (.small 229, 1)], 1)], 1)], 1)],
  .step 592291811 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 5384471 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1), (.small 61, 1), (.small 97, 1)], 1)],
  .step 592348037 2 [(.small 2, 2), (.small 7, 1), (.step 21155287 3 [(.small 2, 1), (.small 3, 1), (.step 1171 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1)], 1), (.step 3011 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 43, 1)], 1)], 1)],
  .step 592404223 3 [(.small 2, 1), (.small 3, 1), (.small 229, 1), (.step 431153 3 [(.small 2, 4), (.step 26947 2 [(.small 2, 1), (.small 3, 3), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1)], 1)], 1)],
  .step 592460467 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 227, 1), (.step 33461 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 239, 1)], 1)],
  .step 592516681 17 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 53, 1), (.step 13309 6 [(.small 2, 2), (.small 3, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 592573013 2 [(.small 2, 2), (.small 17, 1), (.small 23, 1), (.step 378883 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 31, 1), (.small 97, 1)], 1)],
  .step 592629151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 257, 1), (.step 15373 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 592685309 2 [(.small 2, 2), (.step 148171327 5 [(.small 2, 1), (.small 3, 1), (.step 24695221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 17, 1), (.small 31, 1), (.small 71, 1)], 1)], 1)],
  .step 592741543 3 [(.small 2, 1), (.small 3, 1), (.step 98790257 3 [(.small 2, 4), (.step 6174391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 47, 1), (.small 151, 1)], 1)], 1)],
  .step 592797941 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 4234271 13 [(.small 2, 1), (.small 5, 1), (.step 423427 5 [(.small 2, 1), (.small 3, 1), (.step 70571 2 [(.small 2, 1), (.small 5, 1), (.step 7057 5 [(.small 2, 4), (.small 3, 2), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 592854019 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 3407207 5 [(.small 2, 1), (.small 11, 1), (.step 154873 7 [(.small 2, 3), (.small 3, 4), (.small 239, 1)], 1)], 1)],
  .step 592910221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 48679 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 61, 1)], 1)],
  .step 592966447 3 [(.small 2, 1), (.small 3, 1), (.step 98827741 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 19, 1), (.small 37, 1), (.small 71, 1)], 1)],
  .step 593022701 2 [(.small 2, 2), (.small 5, 2), (.step 5930227 2 [(.small 2, 1), (.small 3, 3), (.step 109819 3 [(.small 2, 1), (.small 3, 2), (.step 6101 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1)], 1)], 1)], 1)]
]
private theorem block30_31 : Witnesses 42117 42181 := by
  exact certifyTable 42117 42181 data30_31 (by decide) (by decide) (by decide +kernel)

theorem window30part7 : Witnesses 41925 42181 := (combine (combine (combine block30_28 block30_29) block30_30) block30_31)
end Yamamura.Research.AdaptiveBandTwoCore
