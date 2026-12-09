module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_24 : List PrimeTree := [
  .step 1132691359 3 [(.small 2, 1), (.small 3, 1), (.step 188781893 2 [(.small 2, 2), (.small 13, 1), (.small 47, 1), (.step 77243 2 [(.small 2, 1), (.small 11, 1), (.step 3511 7 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 13, 1)], 1)], 1)], 1)],
  .step 1132769039 23 [(.small 2, 1), (.small 43, 1), (.small 89, 1), (.step 147997 2 [(.small 2, 2), (.small 3, 2), (.step 4111 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 137, 1)], 1)], 1)],
  .step 1132846763 2 [(.small 2, 1), (.small 211, 1), (.step 2684471 22 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 15791 29 [(.small 2, 1), (.small 5, 1), (.step 1579 3 [(.small 2, 1), (.small 3, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 1132924567 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 4017463 3 [(.small 2, 1), (.small 3, 1), (.step 669577 5 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)], 1)],
  .step 1133002219 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 29, 1), (.small 89, 1), (.step 3181 7 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 53, 1)], 1)],
  .step 1133079949 17 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 47, 1), (.small 223, 1)],
  .step 1133157709 2 [(.small 2, 2), (.small 3, 3), (.small 37, 1), (.step 283573 2 [(.small 2, 2), (.small 3, 2), (.step 7877 2 [(.small 2, 2), (.small 11, 1), (.small 179, 1)], 1)], 1)],
  .step 1133235431 11 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.small 61, 1), (.step 97777 17 [(.small 2, 4), (.small 3, 2), (.small 7, 1), (.small 97, 1)], 1)],
  .step 1133313179 2 [(.small 2, 1), (.small 19, 1), (.small 23, 1), (.step 1069 6 [(.small 2, 2), (.small 3, 1), (.small 89, 1)], 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)],
  .step 1133390911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 37779697 5 [(.small 2, 4), (.small 3, 6), (.small 41, 1), (.small 79, 1)], 1)],
  .step 1133468671 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1), (.step 101293 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 1133546411 2 [(.small 2, 1), (.small 5, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 117223 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2791 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 1133624197 6 [(.small 2, 2), (.small 3, 2), (.small 199, 1), (.small 229, 1), (.step 691 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1)], 1)],
  .step 1133701939 3 [(.small 2, 1), (.small 3, 2), (.step 62983441 7 [(.small 2, 4), (.small 3, 3), (.small 5, 1), (.small 13, 1), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1)], 1)],
  .step 1133779711 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.small 43, 1), (.small 53, 1), (.small 103, 1)],
  .step 1133857477 2 [(.small 2, 2), (.small 3, 2), (.step 31496041 14 [(.small 2, 3), (.small 3, 4), (.small 5, 1), (.step 9721 7 [(.small 2, 3), (.small 3, 5), (.small 5, 1)], 1)], 1)],
  .step 1133935211 2 [(.small 2, 1), (.small 5, 1), (.small 83, 1), (.step 1366187 2 [(.small 2, 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 1134013019 2 [(.small 2, 1), (.step 5309 2 [(.small 2, 2), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1)], 1), (.step 106801 11 [(.small 2, 4), (.small 3, 1), (.small 5, 2), (.small 89, 1)], 1)],
  .step 1134090817 10 [(.small 2, 6), (.small 3, 1), (.step 5906723 2 [(.small 2, 1), (.small 23, 1), (.small 73, 1), (.step 1759 6 [(.small 2, 1), (.small 3, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)],
  .step 1134168551 23 [(.small 2, 1), (.small 5, 2), (.small 151, 1), (.step 150221 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.small 37, 1)], 1)],
  .step 1134246353 3 [(.small 2, 4), (.small 31, 1), (.step 2286787 14 [(.small 2, 1), (.small 3, 1), (.small 257, 1), (.step 1483 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 19, 1)], 1)], 1)],
  .step 1134324101 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 31, 1), (.step 4021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 67, 1)], 1)],
  .step 1134401881 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 229, 1), (.step 41281 17 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.small 43, 1)], 1)],
  .step 1134479653 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.step 3259999 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 25873 10 [(.small 2, 4), (.small 3, 1), (.small 7, 2), (.small 11, 1)], 1)], 1)],
  .step 1134557497 5 [(.small 2, 3), (.small 3, 3), (.step 5252581 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 71, 1), (.small 137, 1)], 1)],
  .step 1134635261 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 113, 1), (.step 45641 11 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 163, 1)], 1)],
  .step 1134713137 5 [(.small 2, 4), (.small 3, 1), (.small 19, 1), (.step 1244203 2 [(.small 2, 1), (.small 3, 1), (.step 207367 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 107, 1)], 1)], 1)],
  .step 1134790843 2 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1), (.step 8263 3 [(.small 2, 1), (.small 3, 5), (.small 17, 1)], 1)],
  .step 1134868607 5 [(.small 2, 1), (.step 567434303 5 [(.small 2, 1), (.step 283717151 7 [(.small 2, 1), (.small 5, 2), (.small 29, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1)], 1)], 1)],
  .step 1134946409 3 [(.small 2, 3), (.small 23, 1), (.step 6168187 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 47, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)],
  .step 1135024271 23 [(.small 2, 1), (.small 5, 1), (.step 113502427 2 [(.small 2, 1), (.small 3, 1), (.step 18917071 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 1135102013 2 [(.small 2, 2), (.small 11, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 82421 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)], 1)]
]
private theorem block31_24 : Witnesses 58293 58357 := by
  exact certifyTable 58293 58357 data31_24 (by decide) (by decide) (by decide +kernel)

private def data31_25 : List PrimeTree := [
  .step 1135179841 7 [(.small 2, 6), (.small 3, 1), (.small 5, 1), (.step 1182479 7 [(.small 2, 1), (.small 11, 1), (.small 59, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1135257677 2 [(.small 2, 2), (.small 7, 2), (.small 19, 1), (.step 304849 7 [(.small 2, 4), (.small 3, 2), (.small 29, 1), (.small 73, 1)], 1)],
  .step 1135335457 5 [(.small 2, 5), (.small 3, 2), (.step 3942137 3 [(.small 2, 3), (.small 11, 1), (.step 44797 2 [(.small 2, 2), (.small 3, 1), (.step 3733 2 [(.small 2, 2), (.small 3, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)], 1)], 1)],
  .step 1135413259 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 643 11 [(.small 2, 1), (.small 3, 1), (.small 107, 1)], 1), (.step 42043 5 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1135491079 3 [(.small 2, 1), (.small 3, 1), (.step 189248513 3 [(.small 2, 10), (.small 19, 1), (.small 71, 1), (.small 137, 1)], 1)],
  .step 1135568939 2 [(.small 2, 1), (.small 7, 1), (.small 167, 1), (.step 485701 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1)], 1)],
  .step 1135646773 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 37, 1), (.step 196751 7 [(.small 2, 1), (.small 5, 3), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 1135724573 2 [(.small 2, 2), (.step 4339 10 [(.small 2, 1), (.small 3, 2), (.small 241, 1)], 1), (.step 65437 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1), (.small 41, 1)], 1)],
  .step 1135802417 3 [(.small 2, 4), (.small 7, 1), (.step 3061 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1), (.step 3313 10 [(.small 2, 4), (.small 3, 2), (.small 23, 1)], 1)],
  .step 1135880267 2 [(.small 2, 1), (.step 567940133 2 [(.small 2, 2), (.step 5231 7 [(.small 2, 1), (.small 5, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1), (.step 27143 5 [(.small 2, 1), (.small 41, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 1135958107 5 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.step 1736939 2 [(.small 2, 1), (.small 7, 1), (.step 124067 2 [(.small 2, 1), (.small 17, 1), (.small 41, 1), (.small 89, 1)], 1)], 1)],
  .step 1136035903 3 [(.small 2, 1), (.small 3, 1), (.step 189339317 2 [(.small 2, 2), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 134093 2 [(.small 2, 2), (.small 7, 1), (.step 4789 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1136113739 2 [(.small 2, 1), (.step 568056869 2 [(.small 2, 2), (.step 142014217 5 [(.small 2, 3), (.small 3, 1), (.step 5917259 2 [(.small 2, 1), (.small 17, 1), (.small 79, 1), (.step 2203 5 [(.small 2, 1), (.small 3, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 1136191601 6 [(.small 2, 4), (.small 5, 2), (.small 17, 1), (.step 167087 5 [(.small 2, 1), (.small 19, 1), (.step 4397 2 [(.small 2, 2), (.small 7, 1), (.small 157, 1)], 1)], 1)],
  .step 1136269411 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 43, 1), (.small 109, 1), (.step 8081 3 [(.small 2, 4), (.small 5, 1), (.small 101, 1)], 1)],
  .step 1136347271 11 [(.small 2, 1), (.small 5, 1), (.step 8719 3 [(.small 2, 1), (.small 3, 1), (.step 1453 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2)], 1)], 1), (.step 13033 5 [(.small 2, 3), (.small 3, 2), (.small 181, 1)], 1)],
  .step 1136425133 2 [(.small 2, 2), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 227467 5 [(.small 2, 1), (.small 3, 2), (.step 12637 2 [(.small 2, 2), (.small 3, 5), (.small 13, 1)], 1)], 1)],
  .step 1136502971 7 [(.small 2, 1), (.small 5, 1), (.small 211, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)],
  .step 1136580833 3 [(.small 2, 5), (.small 17, 1), (.step 2089303 5 [(.small 2, 1), (.small 3, 1), (.step 348217 5 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1)], 1)], 1)],
  .step 1136658779 2 [(.small 2, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 1461001 14 [(.small 2, 3), (.small 3, 1), (.small 5, 3), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 1136736697 5 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1), (.step 863 5 [(.small 2, 1), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)],
  .step 1136814409 7 [(.small 2, 3), (.small 3, 2), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1), (.step 7109 2 [(.small 2, 2), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 1136892271 11 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1873 10 [(.small 2, 4), (.small 3, 2), (.small 13, 1)], 1), (.step 20233 5 [(.small 2, 3), (.small 3, 2), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 1136970187 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 173, 1), (.step 99577 5 [(.small 2, 3), (.small 3, 3), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)], 1)],
  .step 1137048047 5 [(.small 2, 1), (.small 19, 1), (.step 29922317 2 [(.small 2, 2), (.small 29, 1), (.small 31, 1), (.small 53, 1), (.small 157, 1)], 1)],
  .step 1137125887 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 173, 1), (.step 4957 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 59, 1)], 1)],
  .step 1137203777 3 [(.small 2, 6), (.small 197, 1), (.step 90197 2 [(.small 2, 2), (.step 22549 2 [(.small 2, 2), (.small 3, 1), (.step 1879 6 [(.small 2, 1), (.small 3, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 1137281669 2 [(.small 2, 2), (.step 284320417 5 [(.small 2, 5), (.small 3, 1), (.step 2961671 11 [(.small 2, 1), (.small 5, 1), (.step 353 3 [(.small 2, 5), (.small 11, 1)], 1), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1137359599 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 4623413 2 [(.small 2, 2), (.small 29, 1), (.step 39857 3 [(.small 2, 4), (.small 47, 1), (.small 53, 1)], 1)], 1)],
  .step 1137437443 2 [(.small 2, 1), (.small 3, 2), (.step 1667 2 [(.small 2, 1), (.small 7, 2), (.small 17, 1)], 1), (.step 37907 2 [(.small 2, 1), (.small 11, 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)], 1)],
  .step 1137515359 12 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 27083699 2 [(.small 2, 1), (.small 41, 1), (.step 330289 13 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.step 983 5 [(.small 2, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1)], 1)], 1)], 1)],
  .step 1137593243 2 [(.small 2, 1), (.step 568796621 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 71, 1), (.step 57223 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 17, 2)], 1)], 1)]
]
private theorem block31_25 : Witnesses 58357 58421 := by
  exact certifyTable 58357 58421 data31_25 (by decide) (by decide) (by decide +kernel)

private def data31_26 : List PrimeTree := [
  .step 1137671111 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.step 6692183 5 [(.small 2, 1), (.small 7, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)], 1)],
  .step 1137748993 7 [(.small 2, 10), (.small 3, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)],
  .step 1137826933 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 17, 1), (.small 19, 1), (.step 26687 5 [(.small 2, 1), (.small 11, 1), (.step 1213 2 [(.small 2, 2), (.small 3, 1), (.small 101, 1)], 1)], 1)],
  .step 1137904787 2 [(.small 2, 1), (.small 31, 1), (.small 43, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 1163 5 [(.small 2, 1), (.small 7, 1), (.small 83, 1)], 1)],
  .step 1137982717 2 [(.small 2, 2), (.small 3, 3), (.small 13, 1), (.small 41, 1), (.small 53, 1), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)],
  .step 1138060663 5 [(.small 2, 1), (.small 3, 1), (.step 5153 5 [(.small 2, 5), (.small 7, 1), (.small 23, 1)], 1), (.step 36809 3 [(.small 2, 3), (.small 43, 1), (.small 107, 1)], 1)],
  .step 1138138517 2 [(.small 2, 2), (.small 41, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 18311 13 [(.small 2, 1), (.small 5, 1), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1)], 1)],
  .step 1138216411 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 23, 1), (.step 549863 5 [(.small 2, 1), (.step 274931 2 [(.small 2, 1), (.small 5, 1), (.small 19, 1), (.step 1447 3 [(.small 2, 1), (.small 3, 1), (.small 241, 1)], 1)], 1)], 1)],
  .step 1138294337 3 [(.small 2, 6), (.small 89, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)],
  .step 1138372243 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 47, 1), (.step 576683 2 [(.small 2, 1), (.small 37, 1), (.step 7793 3 [(.small 2, 4), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1138450199 29 [(.small 2, 1), (.small 41, 1), (.small 43, 1), (.small 61, 1), (.small 67, 1), (.small 79, 1)],
  .step 1138528087 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1), (.step 3821 3 [(.small 2, 2), (.small 5, 1), (.small 191, 1)], 1)],
  .step 1138606031 17 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 43, 1), (.step 115127 5 [(.small 2, 1), (.small 11, 1), (.step 5233 10 [(.small 2, 4), (.small 3, 1), (.small 109, 1)], 1)], 1)],
  .step 1138683943 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 71, 1), (.small 107, 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)],
  .step 1138761989 3 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.small 223, 1), (.step 14029 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 167, 1)], 1)],
  .step 1138839847 5 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 2286827 2 [(.small 2, 1), (.small 43, 1), (.step 26591 22 [(.small 2, 1), (.small 5, 1), (.step 2659 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)], 1)],
  .step 1138917809 3 [(.small 2, 4), (.small 7, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 13873 5 [(.small 2, 4), (.small 3, 1), (.small 17, 2)], 1)],
  .step 1138995691 7 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 127, 1), (.step 6101 2 [(.small 2, 2), (.small 5, 2), (.small 61, 1)], 1)],
  .step 1139073631 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 37969121 3 [(.small 2, 5), (.small 5, 1), (.small 7, 2), (.small 29, 1), (.small 167, 1)], 1)],
  .step 1139151599 11 [(.small 2, 1), (.small 13, 2), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1), (.step 1861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1)], 1)],
  .step 1139229613 2 [(.small 2, 2), (.small 3, 2), (.small 79, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)],
  .step 1139307511 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 10891 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 2)], 1)],
  .step 1139385473 3 [(.small 2, 7), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1), (.step 19309 6 [(.small 2, 2), (.small 3, 1), (.step 1609 7 [(.small 2, 3), (.small 3, 1), (.small 67, 1)], 1)], 1)],
  .step 1139463371 2 [(.small 2, 1), (.small 5, 1), (.step 113946337 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1), (.small 29, 1), (.step 1949 2 [(.small 2, 2), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)], 1)],
  .step 1139541383 7 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 10477 2 [(.small 2, 2), (.small 3, 3), (.small 97, 1)], 1)],
  .step 1139619329 3 [(.small 2, 9), (.step 2225819 2 [(.small 2, 1), (.small 7, 1), (.small 173, 1), (.step 919 7 [(.small 2, 1), (.small 3, 3), (.small 17, 1)], 1)], 1)],
  .step 1139697263 5 [(.small 2, 1), (.small 11, 1), (.step 2113 5 [(.small 2, 6), (.small 3, 1), (.small 11, 1)], 1), (.step 24517 5 [(.small 2, 2), (.small 3, 3), (.small 227, 1)], 1)],
  .step 1139775227 2 [(.small 2, 1), (.small 29, 1), (.small 239, 1), (.step 82223 5 [(.small 2, 1), (.small 7, 2), (.step 839 11 [(.small 2, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)], 1)],
  .step 1139853227 2 [(.small 2, 1), (.step 569926613 2 [(.small 2, 2), (.step 142481653 2 [(.small 2, 2), (.small 3, 1), (.step 11873471 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 29, 1), (.step 5849 3 [(.small 2, 3), (.small 17, 1), (.small 43, 1)], 1)], 1)], 1)], 1)],
  .step 1139931151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 37, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1)], 1)],
  .step 1140009131 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 8769301 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 29231 13 [(.small 2, 1), (.small 5, 1), (.small 37, 1), (.small 79, 1)], 1)], 1)],
  .step 1140087203 2 [(.small 2, 1), (.step 16451 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 47, 1)], 1), (.step 34651 2 [(.small 2, 1), (.small 3, 2), (.small 5, 2), (.small 7, 1), (.small 11, 1)], 1)]
]
private theorem block31_26 : Witnesses 58421 58485 := by
  exact certifyTable 58421 58485 data31_26 (by decide) (by decide) (by decide +kernel)

private def data31_27 : List PrimeTree := [
  .step 1140165079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 859853 2 [(.small 2, 2), (.small 7, 2), (.small 41, 1), (.small 107, 1)], 1)],
  .step 1140243079 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 23, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1), (.step 1361 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1)], 1)],
  .step 1140321059 2 [(.small 2, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 792991 6 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 11, 1), (.small 89, 1)], 1)],
  .step 1140399059 2 [(.small 2, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 1833439 6 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 41, 1), (.small 257, 1)], 1)],
  .step 1140477049 7 [(.small 2, 3), (.small 3, 2), (.small 37, 1), (.small 107, 1), (.step 4001 3 [(.small 2, 5), (.small 5, 3)], 1)],
  .step 1140555023 5 [(.small 2, 1), (.step 570277511 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 13679 7 [(.small 2, 1), (.small 7, 1), (.step 977 3 [(.small 2, 4), (.small 61, 1)], 1)], 1)], 1)],
  .step 1140633031 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 73, 1), (.step 520837 13 [(.small 2, 2), (.small 3, 1), (.step 43403 2 [(.small 2, 1), (.step 21701 2 [(.small 2, 2), (.small 5, 2), (.small 7, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1140711007 5 [(.small 2, 1), (.small 3, 1), (.small 139, 1), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 2741 2 [(.small 2, 2), (.small 5, 1), (.small 137, 1)], 1)],
  .step 1140789019 3 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 2029 2 [(.small 2, 2), (.small 3, 1), (.small 13, 2)], 1)],
  .step 1140867031 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1), (.step 348889 11 [(.small 2, 3), (.small 3, 1), (.step 14537 3 [(.small 2, 3), (.small 23, 1), (.small 79, 1)], 1)], 1)],
  .step 1140945017 3 [(.small 2, 3), (.step 142618127 7 [(.small 2, 1), (.small 7, 2), (.small 71, 1), (.small 103, 1), (.small 199, 1)], 1)],
  .step 1141023041 3 [(.small 2, 6), (.small 5, 1), (.step 3565697 3 [(.small 2, 7), (.small 89, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)],
  .step 1141101061 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 163, 1), (.step 10607 5 [(.small 2, 1), (.step 5303 5 [(.small 2, 1), (.small 11, 1), (.small 241, 1)], 1)], 1)],
  .step 1141179071 7 [(.small 2, 1), (.small 5, 1), (.small 73, 1), (.step 1563259 2 [(.small 2, 1), (.small 3, 1), (.step 260543 5 [(.small 2, 1), (.small 17, 1), (.small 79, 1), (.small 97, 1)], 1)], 1)],
  .step 1141257077 2 [(.small 2, 2), (.step 285314269 2 [(.small 2, 2), (.small 3, 1), (.step 911 17 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 13, 1)], 1), (.step 26099 2 [(.small 2, 1), (.step 13049 3 [(.small 2, 3), (.small 7, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 1141335079 6 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 29, 1), (.small 37, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)],
  .step 1141413101 2 [(.small 2, 2), (.small 5, 2), (.step 2819 2 [(.small 2, 1), (.step 1409 3 [(.small 2, 7), (.small 11, 1)], 1)], 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1141491133 5 [(.small 2, 2), (.small 3, 2), (.step 31708087 5 [(.small 2, 1), (.small 3, 1), (.step 5284681 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)], 1)], 1)],
  .step 1141569199 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 11, 1), (.step 823643 2 [(.small 2, 1), (.step 411821 2 [(.small 2, 2), (.small 5, 1), (.small 59, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)], 1)],
  .step 1141647193 13 [(.small 2, 3), (.small 3, 2), (.small 7, 1), (.step 2265173 2 [(.small 2, 2), (.small 7, 3), (.small 13, 1), (.small 127, 1)], 1)],
  .step 1141725271 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.step 319811 2 [(.small 2, 1), (.small 5, 1), (.step 31981 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 41, 1)], 1)], 1)],
  .step 1141803263 5 [(.small 2, 1), (.small 223, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 5779 2 [(.small 2, 1), (.small 3, 3), (.small 107, 1)], 1)],
  .step 1141881289 7 [(.small 2, 3), (.small 3, 1), (.step 719 11 [(.small 2, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1)], 1), (.step 66173 2 [(.small 2, 2), (.small 71, 1), (.small 233, 1)], 1)],
  .step 1141959373 5 [(.small 2, 2), (.small 3, 1), (.step 95163281 3 [(.small 2, 4), (.small 5, 1), (.small 17, 1), (.small 167, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 1142037383 5 [(.small 2, 1), (.step 571018691 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 827 2 [(.small 2, 1), (.small 7, 1), (.small 59, 1)], 1), (.step 6277 2 [(.small 2, 2), (.small 3, 1), (.step 523 2 [(.small 2, 1), (.small 3, 2), (.small 29, 1)], 1)], 1)], 1)],
  .step 1142115493 5 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 13596613 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.small 113, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1142193487 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 163, 1), (.step 166841 3 [(.small 2, 3), (.small 5, 1), (.small 43, 1), (.small 97, 1)], 1)],
  .step 1142271523 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 43, 2), (.step 4903 3 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 43, 1)], 1)],
  .step 1142349683 2 [(.small 2, 1), (.step 571174841 3 [(.small 2, 3), (.small 5, 1), (.small 17, 1), (.step 839963 2 [(.small 2, 1), (.small 43, 1), (.step 9767 5 [(.small 2, 1), (.small 19, 1), (.small 257, 1)], 1)], 1)], 1)],
  .step 1142427623 5 [(.small 2, 1), (.small 7, 1), (.step 81601973 3 [(.small 2, 2), (.small 17, 1), (.small 41, 1), (.step 29269 6 [(.small 2, 2), (.small 3, 3), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1142505731 2 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 1609163 2 [(.small 2, 1), (.step 804581 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 1142583749 2 [(.small 2, 2), (.step 10091 2 [(.small 2, 1), (.small 5, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1), (.step 28307 2 [(.small 2, 1), (.step 14153 3 [(.small 2, 3), (.small 29, 1), (.small 61, 1)], 1)], 1)]
]
private theorem block31_27 : Witnesses 58485 58549 := by
  exact certifyTable 58485 58549 data31_27 (by decide) (by decide) (by decide +kernel)

theorem window31part6 : Witnesses 58293 58549 := (combine (combine (combine block31_24 block31_25) block31_26) block31_27)
end Yamamura.Research.AdaptiveBandTwoCore
