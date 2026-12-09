module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data29_20 : List PrimeTree := [
  .step 293218769 3 [(.small 2, 4), (.small 29, 1), (.step 631937 3 [(.small 2, 7), (.step 4937 3 [(.small 2, 3), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 293258341 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 199, 1), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)],
  .step 293297911 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1), (.step 30841 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 257, 1)], 1)],
  .step 293337437 2 [(.small 2, 2), (.small 7, 1), (.small 29, 2), (.step 12457 10 [(.small 2, 3), (.small 3, 2), (.small 173, 1)], 1)],
  .step 293376971 2 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 413207 5 [(.small 2, 1), (.step 206603 2 [(.small 2, 1), (.small 11, 1), (.step 9391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1)], 1)], 1)], 1)],
  .step 293416597 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 740951 7 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 73, 1)], 1)],
  .step 293456087 7 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 79, 1), (.step 24121 13 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 67, 1)], 1)],
  .step 293495651 2 [(.small 2, 1), (.small 5, 2), (.small 7, 1), (.small 17, 1), (.small 107, 1), (.step 461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1)], 1)],
  .step 293535283 2 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1)],
  .step 293574797 2 [(.small 2, 2), (.small 59, 1), (.step 1243961 3 [(.small 2, 3), (.small 5, 1), (.small 137, 1), (.small 227, 1)], 1)],
  .step 293614369 14 [(.small 2, 5), (.small 3, 1), (.small 67, 1), (.small 191, 1), (.small 239, 1)],
  .step 293653963 2 [(.small 2, 1), (.small 3, 2), (.small 7, 3), (.step 47563 2 [(.small 2, 1), (.small 3, 1), (.step 7927 3 [(.small 2, 1), (.small 3, 1), (.step 1321 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)], 1)],
  .step 293693579 2 [(.small 2, 1), (.small 23, 1), (.small 41, 1), (.step 155723 2 [(.small 2, 1), (.small 7, 3), (.small 227, 1)], 1)],
  .step 293733119 7 [(.small 2, 1), (.small 7, 1), (.step 4513 7 [(.small 2, 5), (.small 3, 1), (.small 47, 1)], 1), (.step 4649 3 [(.small 2, 3), (.small 7, 1), (.small 83, 1)], 1)],
  .step 293772719 7 [(.small 2, 1), (.small 19, 1), (.small 79, 1), (.step 97859 2 [(.small 2, 1), (.small 113, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)],
  .step 293812243 2 [(.small 2, 1), (.small 3, 1), (.step 48968707 2 [(.small 2, 1), (.small 3, 1), (.step 8161451 2 [(.small 2, 1), (.small 5, 2), (.small 11, 2), (.small 19, 1), (.small 71, 1)], 1)], 1)],
  .step 293851837 2 [(.small 2, 2), (.small 3, 2), (.small 163, 1), (.step 50077 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 107, 1)], 1)],
  .step 293891471 11 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 31, 1), (.small 47, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)],
  .step 293931041 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1), (.small 251, 1), (.step 563 2 [(.small 2, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1)], 1)],
  .step 293970673 5 [(.small 2, 4), (.small 3, 2), (.small 71, 1), (.step 28753 10 [(.small 2, 4), (.small 3, 1), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 294010253 2 [(.small 2, 2), (.step 73502563 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1750061 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 53, 1), (.small 127, 1)], 1)], 1)],
  .step 294049927 3 [(.small 2, 1), (.small 3, 5), (.small 167, 1), (.step 3623 5 [(.small 2, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 294089407 3 [(.small 2, 1), (.small 3, 1), (.small 13, 2), (.small 29, 1), (.small 73, 1), (.small 137, 1)],
  .step 294129013 5 [(.small 2, 2), (.small 3, 1), (.small 53, 1), (.step 462467 2 [(.small 2, 1), (.small 79, 1), (.step 2927 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 294168647 5 [(.small 2, 1), (.small 17, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1), (.step 11251 13 [(.small 2, 1), (.small 3, 2), (.small 5, 4)], 1)],
  .step 294208289 3 [(.small 2, 5), (.small 11, 1), (.step 835819 2 [(.small 2, 1), (.small 3, 1), (.step 139303 6 [(.small 2, 1), (.small 3, 2), (.small 71, 1), (.small 109, 1)], 1)], 1)],
  .step 294247879 3 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 2132231 17 [(.small 2, 1), (.small 5, 1), (.step 213223 5 [(.small 2, 1), (.small 3, 1), (.step 35537 3 [(.small 2, 4), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)], 1)],
  .step 294287531 6 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 1279511 7 [(.small 2, 1), (.small 5, 1), (.step 127951 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 853 2 [(.small 2, 2), (.small 3, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 294327107 2 [(.small 2, 1), (.step 5303 5 [(.small 2, 1), (.small 11, 1), (.small 241, 1)], 1), (.step 27751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.small 37, 1)], 1)],
  .step 294366727 3 [(.small 2, 1), (.small 3, 2), (.step 16353707 2 [(.small 2, 1), (.small 109, 1), (.step 75017 3 [(.small 2, 3), (.step 9377 3 [(.small 2, 5), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1)], 1)], 1)],
  .step 294406369 7 [(.small 2, 5), (.small 3, 1), (.small 19, 1), (.step 161407 6 [(.small 2, 1), (.small 3, 3), (.small 7, 2), (.small 61, 1)], 1)],
  .step 294445979 2 [(.small 2, 1), (.step 147222989 2 [(.small 2, 2), (.small 11, 1), (.small 47, 1), (.step 71191 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)]
]
private theorem block29_20 : Witnesses 29659 29723 := by
  exact certifyTable 29659 29723 data29_20 (by decide) (by decide) (by decide +kernel)

private def data29_21 : List PrimeTree := [
  .step 294485593 5 [(.small 2, 3), (.small 3, 1), (.step 12270233 3 [(.small 2, 3), (.small 13, 1), (.small 127, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)],
  .step 294525379 2 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 333929 3 [(.small 2, 3), (.small 7, 1), (.small 67, 1), (.small 89, 1)], 1)],
  .step 294564973 2 [(.small 2, 2), (.small 3, 1), (.small 13, 3), (.step 11173 5 [(.small 2, 2), (.small 3, 1), (.small 7, 2), (.small 19, 1)], 1)],
  .step 294604483 2 [(.small 2, 1), (.small 3, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1), (.step 126223 6 [(.small 2, 1), (.small 3, 1), (.small 109, 1), (.small 193, 1)], 1)],
  .step 294644239 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 412667 2 [(.small 2, 1), (.small 23, 1), (.step 8971 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 23, 1)], 1)], 1)],
  .step 294683791 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.step 338717 2 [(.small 2, 2), (.small 7, 1), (.step 12097 5 [(.small 2, 6), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 294723493 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 173, 1), (.step 1193 3 [(.small 2, 3), (.small 149, 1)], 1)],
  .step 294763069 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1), (.step 481639 6 [(.small 2, 1), (.small 3, 1), (.step 80273 3 [(.small 2, 4), (.small 29, 1), (.small 173, 1)], 1)], 1)],
  .step 294802723 2 [(.small 2, 1), (.small 3, 2), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1), (.step 5843 2 [(.small 2, 1), (.small 23, 1), (.small 127, 1)], 1)],
  .step 294842363 2 [(.small 2, 1), (.small 29, 1), (.step 5083489 13 [(.small 2, 5), (.small 3, 2), (.small 19, 1), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1)], 1)],
  .step 294882067 3 [(.small 2, 1), (.small 3, 3), (.step 5460779 2 [(.small 2, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 9857 5 [(.small 2, 7), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 294921701 3 [(.small 2, 2), (.small 5, 2), (.step 2949217 5 [(.small 2, 5), (.small 3, 1), (.small 31, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 294961343 5 [(.small 2, 1), (.small 13, 1), (.small 31, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1)],
  .step 295001039 7 [(.small 2, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 437687 5 [(.small 2, 1), (.step 218843 2 [(.small 2, 1), (.small 13, 1), (.small 19, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 295040687 7 [(.small 2, 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 503 5 [(.small 2, 1), (.small 251, 1)], 1), (.step 937 5 [(.small 2, 3), (.small 3, 2), (.small 13, 1)], 1)],
  .step 295080341 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.step 641479 6 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 295120073 3 [(.small 2, 3), (.small 13, 1), (.step 2837693 2 [(.small 2, 2), (.small 11, 3), (.small 13, 1), (.small 41, 1)], 1)],
  .step 295159691 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 23, 1), (.step 183329 3 [(.small 2, 5), (.small 17, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 295199363 2 [(.small 2, 1), (.step 147599681 3 [(.small 2, 6), (.small 5, 1), (.small 31, 1), (.step 14879 7 [(.small 2, 1), (.small 43, 1), (.small 173, 1)], 1)], 1)],
  .step 295239103 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 31, 1), (.step 93371 2 [(.small 2, 1), (.small 5, 1), (.step 9337 5 [(.small 2, 3), (.small 3, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)], 1)],
  .step 295278749 2 [(.small 2, 2), (.step 73819687 3 [(.small 2, 1), (.small 3, 1), (.step 12303281 3 [(.small 2, 4), (.small 5, 1), (.small 11, 2), (.small 31, 1), (.small 41, 1)], 1)], 1)],
  .step 295318417 5 [(.small 2, 4), (.small 3, 1), (.step 6152467 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 29, 1), (.step 1861 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 295358101 10 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 1973 2 [(.small 2, 2), (.small 17, 1), (.small 29, 1)], 1)],
  .step 295397803 7 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 2344427 2 [(.small 2, 1), (.small 7, 1), (.small 151, 1), (.step 1109 2 [(.small 2, 2), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)],
  .step 295437487 3 [(.small 2, 1), (.small 3, 1), (.small 107, 1), (.small 137, 1), (.step 3359 11 [(.small 2, 1), (.small 23, 1), (.small 73, 1)], 1)],
  .step 295477199 17 [(.small 2, 1), (.step 147738599 7 [(.small 2, 1), (.small 7, 1), (.step 10552757 2 [(.small 2, 2), (.small 61, 2), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)], 1)],
  .step 295516913 3 [(.small 2, 4), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 48733 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1), (.small 131, 1)], 1)],
  .step 295556579 2 [(.small 2, 1), (.small 23, 1), (.step 6425143 6 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 46559 7 [(.small 2, 1), (.step 23279 7 [(.small 2, 1), (.small 103, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 295596383 5 [(.small 2, 1), (.small 233, 1), (.step 634327 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.step 1373 2 [(.small 2, 2), (.small 7, 3)], 1)], 1)],
  .step 295636009 13 [(.small 2, 3), (.small 3, 1), (.small 43, 1), (.step 286469 2 [(.small 2, 2), (.small 7, 1), (.small 13, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 295675811 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 1285547 2 [(.small 2, 1), (.small 109, 1), (.step 5897 3 [(.small 2, 3), (.small 11, 1), (.small 67, 1)], 1)], 1)],
  .step 295715419 2 [(.small 2, 1), (.small 3, 1), (.step 4993 5 [(.small 2, 7), (.small 3, 1), (.small 13, 1)], 1), (.step 9871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 47, 1)], 1)]
]
private theorem block29_21 : Witnesses 29723 29787 := by
  exact certifyTable 29723 29787 data29_21 (by decide) (by decide) (by decide +kernel)

private def data29_22 : List PrimeTree := [
  .step 295755133 6 [(.small 2, 2), (.small 3, 1), (.step 24646261 10 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 73, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)], 1)],
  .step 295794853 2 [(.small 2, 2), (.small 3, 1), (.step 24649571 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1), (.step 677 2 [(.small 2, 2), (.small 13, 2)], 1)], 1)],
  .step 295834601 3 [(.small 2, 3), (.small 5, 2), (.step 1479173 2 [(.small 2, 2), (.step 369793 5 [(.small 2, 7), (.small 3, 3), (.small 107, 1)], 1)], 1)],
  .step 295874377 10 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1), (.step 1433 3 [(.small 2, 3), (.small 179, 1)], 1)],
  .step 295914011 6 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1), (.step 3889 11 [(.small 2, 4), (.small 3, 5)], 1)],
  .step 295953751 3 [(.small 2, 1), (.small 3, 4), (.small 5, 4), (.small 37, 1), (.small 79, 1)],
  .step 295993567 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 79, 1), (.small 127, 1), (.small 149, 1)],
  .step 296033327 5 [(.small 2, 1), (.small 59, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 9539 2 [(.small 2, 1), (.small 19, 1), (.small 251, 1)], 1)],
  .step 296072989 6 [(.small 2, 2), (.small 3, 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1), (.step 19141 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 29, 1)], 1)],
  .step 296112689 3 [(.small 2, 4), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1), (.step 6857 3 [(.small 2, 3), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)], 1)],
  .step 296152433 3 [(.small 2, 4), (.step 1319 13 [(.small 2, 1), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)], 1), (.step 14033 3 [(.small 2, 4), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 296192203 5 [(.small 2, 1), (.small 3, 1), (.small 167, 1), (.step 295601 3 [(.small 2, 4), (.small 5, 2), (.step 739 3 [(.small 2, 1), (.small 3, 2), (.small 41, 1)], 1)], 1)],
  .step 296231917 2 [(.small 2, 2), (.small 3, 1), (.small 37, 1), (.small 109, 1), (.step 6121 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)],
  .step 296271667 2 [(.small 2, 1), (.small 3, 2), (.step 16459537 7 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.small 23, 1), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1)], 1)],
  .step 296311427 2 [(.small 2, 1), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)],
  .step 296351177 3 [(.small 2, 3), (.small 11, 1), (.small 61, 1), (.step 55207 5 [(.small 2, 1), (.small 3, 2), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)], 1)],
  .step 296390929 22 [(.small 2, 4), (.small 3, 1), (.step 6174811 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 19, 1), (.small 23, 1), (.small 157, 1)], 1)],
  .step 296430703 5 [(.small 2, 1), (.small 3, 1), (.step 4999 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 17, 1)], 1), (.step 9883 2 [(.small 2, 1), (.small 3, 4), (.small 61, 1)], 1)],
  .step 296470541 2 [(.small 2, 2), (.small 5, 1), (.small 179, 1), (.step 82813 2 [(.small 2, 2), (.small 3, 1), (.small 67, 1), (.small 103, 1)], 1)],
  .step 296510233 7 [(.small 2, 3), (.small 3, 1), (.small 73, 1), (.step 169241 3 [(.small 2, 3), (.small 5, 1), (.step 4231 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 47, 1)], 1)], 1)],
  .step 296549983 3 [(.small 2, 1), (.small 3, 2), (.step 16474999 3 [(.small 2, 1), (.small 3, 1), (.step 2745833 3 [(.small 2, 3), (.small 23, 1), (.step 14923 2 [(.small 2, 1), (.small 3, 2), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 296589977 3 [(.small 2, 3), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1), (.step 57301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 191, 1)], 1)],
  .step 296629559 7 [(.small 2, 1), (.small 19, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1), (.step 9649 7 [(.small 2, 4), (.small 3, 2), (.small 67, 1)], 1)],
  .step 296669309 2 [(.small 2, 2), (.small 13, 1), (.step 5705179 2 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 37, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1)], 1)],
  .step 296709089 3 [(.small 2, 5), (.small 13, 1), (.step 713243 2 [(.small 2, 1), (.step 356621 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 1621 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1)], 1)], 1)], 1)],
  .step 296748901 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.small 7, 2), (.step 2243 2 [(.small 2, 1), (.small 19, 1), (.small 59, 1)], 1)],
  .step 296788649 3 [(.small 2, 3), (.small 13, 1), (.step 2853737 3 [(.small 2, 3), (.small 31, 1), (.small 37, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 296828471 7 [(.small 2, 1), (.small 5, 1), (.small 211, 1), (.step 140677 2 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 296868227 2 [(.small 2, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1), (.step 209357 2 [(.small 2, 2), (.small 7, 1), (.step 7477 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 89, 1)], 1)], 1)],
  .step 296908033 10 [(.small 2, 8), (.small 3, 1), (.small 29, 1), (.step 13331 2 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.small 43, 1)], 1)],
  .step 296947843 2 [(.small 2, 1), (.small 3, 1), (.small 151, 1), (.step 327757 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 191, 1)], 1)],
  .step 296987681 3 [(.small 2, 5), (.small 5, 1), (.small 11, 1), (.step 168743 5 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 709 2 [(.small 2, 2), (.small 3, 1), (.small 59, 1)], 1)], 1)]
]
private theorem block29_22 : Witnesses 29787 29851 := by
  exact certifyTable 29787 29851 data29_22 (by decide) (by decide) (by decide +kernel)

private def data29_23 : List PrimeTree := [
  .step 297027433 5 [(.small 2, 3), (.small 3, 3), (.small 13, 1), (.small 139, 1), (.step 761 6 [(.small 2, 3), (.small 5, 1), (.small 19, 1)], 1)],
  .step 297067237 2 [(.small 2, 2), (.small 3, 1), (.small 157, 1), (.step 157679 7 [(.small 2, 1), (.step 78839 13 [(.small 2, 1), (.step 39419 2 [(.small 2, 1), (.step 19709 2 [(.small 2, 2), (.small 13, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)], 1)], 1)],
  .step 297107089 14 [(.small 2, 4), (.small 3, 1), (.small 29, 1), (.small 61, 1), (.step 3499 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 53, 1)], 1)],
  .step 297146879 7 [(.small 2, 1), (.small 7, 2), (.small 47, 1), (.step 64513 5 [(.small 2, 10), (.small 3, 2), (.small 7, 1)], 1)],
  .step 297186671 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 1129 11 [(.small 2, 3), (.small 3, 1), (.small 47, 1)], 1), (.step 2393 3 [(.small 2, 3), (.small 13, 1), (.small 23, 1)], 1)],
  .step 297226471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.step 25339 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.small 103, 1)], 1)],
  .step 297266273 3 [(.small 2, 5), (.step 9289571 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 103, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1)], 1)],
  .step 297306197 2 [(.small 2, 2), (.small 11, 2), (.step 499 7 [(.small 2, 1), (.small 3, 1), (.small 83, 1)], 1), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)],
  .step 297345913 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 37, 1), (.step 19697 3 [(.small 2, 4), (.step 1231 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 41, 1)], 1)], 1)],
  .step 297385727 5 [(.small 2, 1), (.small 11, 1), (.small 17, 1), (.step 795149 2 [(.small 2, 2), (.small 137, 1), (.step 1451 2 [(.small 2, 1), (.small 5, 2), (.small 29, 1)], 1)], 1)],
  .step 297425551 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 1982837 2 [(.small 2, 2), (.small 47, 1), (.small 53, 1), (.small 199, 1)], 1)],
  .step 297465379 2 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.step 144541 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 73, 1)], 1)],
  .step 297505291 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 9916843 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 127139 2 [(.small 2, 1), (.small 11, 1), (.step 5779 2 [(.small 2, 1), (.small 3, 3), (.small 107, 1)], 1)], 1)], 1)],
  .step 297545063 5 [(.small 2, 1), (.small 47, 1), (.step 3165373 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 53, 1), (.small 79, 1)], 1)],
  .step 297584899 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.step 224423 5 [(.small 2, 1), (.small 11, 1), (.small 101, 2)], 1)],
  .step 297624731 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1), (.step 2269 2 [(.small 2, 2), (.small 3, 4), (.small 7, 1)], 1)],
  .step 297664669 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.step 1181209 11 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 79, 1), (.small 89, 1)], 1)],
  .step 297704507 2 [(.small 2, 1), (.small 11, 1), (.small 109, 1), (.step 124147 5 [(.small 2, 1), (.small 3, 3), (.small 11, 2), (.small 19, 1)], 1)],
  .step 297744259 10 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 5449 7 [(.small 2, 3), (.small 3, 1), (.small 227, 1)], 1)],
  .step 297784183 3 [(.small 2, 1), (.small 3, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 67709 2 [(.small 2, 2), (.step 16927 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 31, 1)], 1)], 1)],
  .step 297823963 2 [(.small 2, 1), (.small 3, 1), (.step 49637327 5 [(.small 2, 1), (.step 24818663 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1), (.small 151, 1), (.small 241, 1)], 1)], 1)],
  .step 297863831 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.step 2707853 2 [(.small 2, 2), (.small 7, 1), (.small 97, 1), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 297903691 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.small 163, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1)],
  .step 297943577 3 [(.small 2, 3), (.small 7, 1), (.step 5320421 2 [(.small 2, 2), (.small 5, 1), (.small 7, 2), (.small 61, 1), (.small 89, 1)], 1)],
  .step 297983417 3 [(.small 2, 3), (.step 37247927 5 [(.small 2, 1), (.small 31, 1), (.small 41, 1), (.step 14653 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.small 37, 1)], 1)], 1)],
  .step 298023283 2 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 43, 1), (.step 16741 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 31, 1)], 1)],
  .step 298063273 5 [(.small 2, 3), (.small 3, 1), (.small 13, 2), (.small 43, 1), (.step 1709 3 [(.small 2, 2), (.small 7, 1), (.small 61, 1)], 1)],
  .step 298103017 15 [(.small 2, 3), (.small 3, 1), (.small 167, 1), (.step 74377 5 [(.small 2, 3), (.small 3, 2), (.step 1033 5 [(.small 2, 3), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 298142909 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 43, 1), (.step 13033 5 [(.small 2, 3), (.small 3, 2), (.small 181, 1)], 1)],
  .step 298182809 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1), (.small 19, 1), (.small 73, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)],
  .step 298222663 13 [(.small 2, 1), (.small 3, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 108761 3 [(.small 2, 3), (.small 5, 1), (.step 2719 3 [(.small 2, 1), (.small 3, 2), (.small 151, 1)], 1)], 1)],
  .step 298262533 2 [(.small 2, 2), (.small 3, 1), (.small 19, 2), (.small 31, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)]
]
private theorem block29_23 : Witnesses 29851 29915 := by
  exact certifyTable 29851 29915 data29_23 (by decide) (by decide) (by decide +kernel)

theorem window29part5 : Witnesses 29659 29915 := (combine (combine (combine block29_20 block29_21) block29_22) block29_23)
end Yamamura.Research.AdaptiveBandTwoCore
