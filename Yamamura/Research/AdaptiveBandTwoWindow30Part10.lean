module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data30_40 : List PrimeTree := [
  .step 607564109 2 [(.small 2, 2), (.small 73, 1), (.step 2080699 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 20399 7 [(.small 2, 1), (.small 7, 1), (.small 31, 1), (.small 47, 1)], 1)], 1)],
  .step 607621013 2 [(.small 2, 2), (.step 1831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 61, 1)], 1), (.step 82963 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 607677979 2 [(.small 2, 1), (.small 3, 1), (.small 43, 1), (.step 1367 5 [(.small 2, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1), (.step 1723 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 41, 1)], 1)],
  .step 607734871 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 17, 1), (.step 1191637 5 [(.small 2, 2), (.small 3, 2), (.small 79, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 607791953 3 [(.small 2, 4), (.small 31, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1)],
  .step 607848749 2 [(.small 2, 2), (.small 13, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 32561 6 [(.small 2, 4), (.small 5, 1), (.small 11, 1), (.small 37, 1)], 1)],
  .step 607905721 21 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 17, 2), (.step 5843 2 [(.small 2, 1), (.small 23, 1), (.small 127, 1)], 1)],
  .step 607962679 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 2471393 6 [(.small 2, 5), (.small 7, 1), (.small 11, 1), (.small 17, 1), (.small 59, 1)], 1)],
  .step 608019649 7 [(.small 2, 6), (.small 3, 1), (.step 3166769 3 [(.small 2, 4), (.small 11, 1), (.small 19, 1), (.step 947 2 [(.small 2, 1), (.small 11, 1), (.small 43, 1)], 1)], 1)],
  .step 608076533 2 [(.small 2, 2), (.small 7, 1), (.small 19, 1), (.small 31, 1), (.step 36871 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 1229 2 [(.small 2, 2), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 608133481 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 29, 1), (.small 37, 1), (.step 4723 2 [(.small 2, 1), (.small 3, 1), (.step 787 2 [(.small 2, 1), (.small 3, 1), (.small 131, 1)], 1)], 1)],
  .step 608190463 3 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.step 3071669 2 [(.small 2, 2), (.small 53, 1), (.step 14489 3 [(.small 2, 3), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)], 1)],
  .step 608247391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 20274913 11 [(.small 2, 5), (.small 3, 2), (.small 7, 1), (.small 89, 1), (.small 113, 1)], 1)],
  .step 608304329 3 [(.small 2, 3), (.small 73, 1), (.step 1041617 3 [(.small 2, 4), (.step 65101 2 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 31, 1)], 1)], 1)],
  .step 608361287 5 [(.small 2, 1), (.small 13, 1), (.small 17, 1), (.step 1376383 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 32771 2 [(.small 2, 1), (.small 5, 1), (.small 29, 1), (.small 113, 1)], 1)], 1)],
  .step 608418313 7 [(.small 2, 3), (.small 3, 1), (.small 71, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1), (.step 1289 6 [(.small 2, 3), (.small 7, 1), (.small 23, 1)], 1)],
  .step 608475233 3 [(.small 2, 5), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 61141 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 1019 2 [(.small 2, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)],
  .step 608532191 11 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 19, 1), (.small 67, 1), (.step 6829 2 [(.small 2, 2), (.small 3, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1)], 1)],
  .step 608589187 2 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.step 967 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 23, 1)], 1), (.step 3617 3 [(.small 2, 5), (.small 113, 1)], 1)],
  .step 608646167 5 [(.small 2, 1), (.small 43, 1), (.small 61, 1), (.small 181, 1), (.step 641 3 [(.small 2, 7), (.small 5, 1)], 1)],
  .step 608703103 5 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 2131 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1), (.step 2267 2 [(.small 2, 1), (.small 11, 1), (.small 103, 1)], 1)],
  .step 608760137 3 [(.small 2, 3), (.small 23, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1), (.step 3209 3 [(.small 2, 3), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1)], 1)],
  .step 608817067 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 13, 1), (.small 251, 1), (.small 257, 1)],
  .step 608874089 3 [(.small 2, 3), (.step 76109261 2 [(.small 2, 2), (.small 5, 1), (.step 3805463 5 [(.small 2, 1), (.small 89, 1), (.step 21379 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)], 1)], 1)],
  .step 608931053 2 [(.small 2, 2), (.small 37, 1), (.small 79, 1), (.step 52081 17 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 31, 1)], 1)],
  .step 608988203 2 [(.small 2, 1), (.small 241, 1), (.step 1263461 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.step 5743 10 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 29, 1)], 1)], 1)],
  .step 609045053 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 7351 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 2)], 1)],
  .step 609102047 5 [(.small 2, 1), (.small 7, 2), (.small 47, 1), (.step 132241 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 19, 1), (.small 29, 1)], 1)],
  .step 609159029 2 [(.small 2, 2), (.small 17, 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1), (.step 10453 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 67, 1)], 1)],
  .step 609216037 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 13, 1), (.small 89, 1), (.step 3989 2 [(.small 2, 2), (.step 997 7 [(.small 2, 2), (.small 3, 1), (.small 83, 1)], 1)], 1)],
  .step 609273011 10 [(.small 2, 1), (.small 5, 1), (.small 71, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1), (.step 2473 5 [(.small 2, 3), (.small 3, 1), (.small 103, 1)], 1)],
  .step 609330083 2 [(.small 2, 1), (.small 17, 1), (.small 53, 1), (.step 338141 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 29, 1), (.small 53, 1)], 1)]
]
private theorem block30_40 : Witnesses 42693 42757 := by
  exact certifyTable 42693 42757 data30_40 (by decide) (by decide) (by decide +kernel)

private def data30_41 : List PrimeTree := [
  .step 609387067 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.step 1991461 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 33191 7 [(.small 2, 1), (.small 5, 1), (.step 3319 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)], 1)],
  .step 609444037 2 [(.small 2, 2), (.small 3, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1), (.step 39097 5 [(.small 2, 3), (.small 3, 3), (.small 181, 1)], 1)],
  .step 609501043 3 [(.small 2, 1), (.small 3, 2), (.step 33861169 23 [(.small 2, 4), (.small 3, 2), (.small 11, 1), (.step 21377 3 [(.small 2, 7), (.small 167, 1)], 1)], 1)],
  .step 609558071 11 [(.small 2, 1), (.small 5, 1), (.small 11, 3), (.small 41, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)],
  .step 609615107 2 [(.small 2, 1), (.step 304807553 3 [(.small 2, 7), (.small 7, 1), (.small 17, 1), (.step 20011 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 29, 1)], 1)], 1)],
  .step 609672113 5 [(.small 2, 4), (.small 7, 2), (.step 777643 2 [(.small 2, 1), (.small 3, 1), (.step 129607 5 [(.small 2, 1), (.small 3, 1), (.step 21601 7 [(.small 2, 5), (.small 3, 3), (.small 5, 2)], 1)], 1)], 1)],
  .step 609729143 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1), (.small 37, 1), (.small 73, 1), (.step 331 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1)], 1)],
  .step 609786167 5 [(.small 2, 1), (.small 11, 1), (.small 23, 1), (.step 587 2 [(.small 2, 1), (.step 293 2 [(.small 2, 2), (.small 73, 1)], 1)], 1), (.step 2053 2 [(.small 2, 2), (.small 3, 3), (.small 19, 1)], 1)],
  .step 609843197 2 [(.small 2, 2), (.step 1597 11 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 19, 1)], 1), (.step 95467 5 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1)], 1)],
  .step 609900229 2 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 17, 1), (.small 19, 1), (.small 59, 1), (.small 127, 1)],
  .step 609957349 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 13, 1), (.small 17, 1), (.small 29, 1), (.small 103, 1)],
  .step 610014319 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 2479733 2 [(.small 2, 2), (.small 29, 1), (.step 21377 3 [(.small 2, 7), (.small 167, 1)], 1)], 1)],
  .step 610071359 7 [(.small 2, 1), (.small 13, 1), (.small 43, 1), (.small 223, 1), (.step 2447 5 [(.small 2, 1), (.step 1223 5 [(.small 2, 1), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 610128367 3 [(.small 2, 1), (.small 3, 1), (.step 101688061 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.small 31, 1), (.step 2377 5 [(.small 2, 3), (.small 3, 3), (.small 11, 1)], 1)], 1)],
  .step 610185461 2 [(.small 2, 2), (.small 5, 1), (.step 30509273 3 [(.small 2, 3), (.small 61, 1), (.small 101, 1), (.step 619 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1)], 1)], 1)],
  .step 610242467 2 [(.small 2, 1), (.step 9091 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 101, 1)], 1), (.step 33563 2 [(.small 2, 1), (.small 97, 1), (.small 173, 1)], 1)],
  .step 610299587 2 [(.small 2, 1), (.small 13, 1), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 69653 2 [(.small 2, 2), (.small 11, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1)], 1)],
  .step 610356611 2 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 167, 1), (.step 21499 3 [(.small 2, 1), (.small 3, 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)], 1)],
  .step 610413691 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 2591 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 37, 1)], 1), (.step 7853 2 [(.small 2, 2), (.small 13, 1), (.small 151, 1)], 1)],
  .step 610470739 7 [(.small 2, 1), (.small 3, 2), (.small 23, 1), (.small 107, 1), (.step 13781 7 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 53, 1)], 1)],
  .step 610527767 5 [(.small 2, 1), (.small 17, 1), (.step 17956699 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.step 130121 3 [(.small 2, 3), (.small 5, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)], 1)],
  .step 610584839 7 [(.small 2, 1), (.small 79, 1), (.step 3864461 2 [(.small 2, 2), (.small 5, 1), (.small 23, 1), (.small 31, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 610641877 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 79, 1), (.step 49549 6 [(.small 2, 2), (.small 3, 1), (.step 4129 13 [(.small 2, 5), (.small 3, 1), (.small 43, 1)], 1)], 1)],
  .step 610698941 3 [(.small 2, 2), (.small 5, 1), (.step 401 3 [(.small 2, 4), (.small 5, 2)], 1), (.step 76147 2 [(.small 2, 1), (.small 3, 1), (.small 7, 3), (.small 37, 1)], 1)],
  .step 610756039 15 [(.small 2, 1), (.small 3, 4), (.small 97, 1), (.step 38867 2 [(.small 2, 1), (.step 19433 3 [(.small 2, 3), (.small 7, 1), (.step 347 2 [(.small 2, 1), (.small 173, 1)], 1)], 1)], 1)],
  .step 610813087 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 7830937 10 [(.small 2, 3), (.small 3, 2), (.small 61, 1), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 610870189 7 [(.small 2, 2), (.small 3, 1), (.small 59, 1), (.step 862811 10 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.step 6637 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 79, 1)], 1)], 1)],
  .step 610927271 11 [(.small 2, 1), (.small 5, 1), (.step 1091 2 [(.small 2, 1), (.small 5, 1), (.small 109, 1)], 1), (.step 55997 2 [(.small 2, 2), (.step 13999 3 [(.small 2, 1), (.small 3, 1), (.step 2333 2 [(.small 2, 2), (.small 11, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 610984373 2 [(.small 2, 2), (.step 152746093 2 [(.small 2, 2), (.small 3, 2), (.small 19, 1), (.step 223313 3 [(.small 2, 4), (.small 17, 1), (.step 821 2 [(.small 2, 2), (.small 5, 1), (.small 41, 1)], 1)], 1)], 1)],
  .step 611041553 3 [(.small 2, 4), (.small 11, 1), (.small 23, 2), (.step 6563 5 [(.small 2, 1), (.small 17, 1), (.small 193, 1)], 1)],
  .step 611098547 2 [(.small 2, 1), (.small 23, 1), (.step 13284751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3), (.step 17713 7 [(.small 2, 4), (.small 3, 3), (.small 41, 1)], 1)], 1)],
  .step 611155619 2 [(.small 2, 1), (.step 10333 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 41, 1)], 1), (.step 29573 2 [(.small 2, 2), (.step 7393 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)]
]
private theorem block30_41 : Witnesses 42757 42821 := by
  exact certifyTable 42757 42821 data30_41 (by decide) (by decide) (by decide +kernel)

private def data30_42 : List PrimeTree := [
  .step 611212699 2 [(.small 2, 1), (.small 3, 2), (.step 33956261 3 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 61, 1), (.step 2141 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1)], 1)], 1)],
  .step 611269783 5 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 829 2 [(.small 2, 2), (.small 3, 2), (.small 23, 1)], 1), (.step 7229 2 [(.small 2, 2), (.small 13, 1), (.small 139, 1)], 1)],
  .step 611326999 3 [(.small 2, 1), (.small 3, 2), (.step 33962611 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 97, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)],
  .step 611384017 5 [(.small 2, 4), (.small 3, 1), (.small 97, 1), (.step 131311 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 1459 3 [(.small 2, 1), (.small 3, 6)], 1)], 1)],
  .step 611441099 2 [(.small 2, 1), (.step 941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1)], 1), (.step 324889 7 [(.small 2, 3), (.small 3, 1), (.step 13537 7 [(.small 2, 5), (.small 3, 2), (.small 47, 1)], 1)], 1)],
  .step 611498273 3 [(.small 2, 5), (.small 7, 1), (.small 11, 1), (.small 41, 1), (.step 6053 2 [(.small 2, 2), (.small 17, 1), (.small 89, 1)], 1)],
  .step 611555341 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.small 53, 1), (.step 17483 2 [(.small 2, 1), (.step 8741 2 [(.small 2, 2), (.small 5, 1), (.small 19, 1), (.small 23, 1)], 1)], 1)],
  .step 611612557 11 [(.small 2, 2), (.small 3, 1), (.step 50967713 3 [(.small 2, 5), (.step 599 7 [(.small 2, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 2659 2 [(.small 2, 1), (.small 3, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 611669647 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.step 693503 5 [(.small 2, 1), (.step 346751 11 [(.small 2, 1), (.small 5, 3), (.small 19, 1), (.small 73, 1)], 1)], 1)],
  .step 611726651 2 [(.small 2, 1), (.small 5, 2), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1), (.step 3761 3 [(.small 2, 4), (.small 5, 1), (.small 47, 1)], 1)],
  .step 611783771 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 53, 1), (.step 88793 3 [(.small 2, 3), (.small 11, 1), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1)], 1)],
  .step 611840939 2 [(.small 2, 1), (.small 71, 1), (.small 79, 1), (.step 54541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 101, 1)], 1)],
  .step 611898047 5 [(.small 2, 1), (.step 305949023 5 [(.small 2, 1), (.step 152974511 7 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 19, 1), (.step 61933 5 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)], 1)],
  .step 611955151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 4079701 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.step 1511 11 [(.small 2, 1), (.small 5, 1), (.small 151, 1)], 1)], 1)],
  .step 612012307 2 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 53, 1), (.step 101293 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)],
  .step 612069427 2 [(.small 2, 1), (.small 3, 3), (.step 1619 2 [(.small 2, 1), (.step 809 3 [(.small 2, 3), (.small 101, 1)], 1)], 1), (.step 7001 3 [(.small 2, 3), (.small 5, 3), (.small 7, 1)], 1)],
  .step 612126653 2 [(.small 2, 2), (.small 59, 1), (.step 2593757 3 [(.small 2, 2), (.small 11, 2), (.small 23, 1), (.small 233, 1)], 1)],
  .step 612183749 3 [(.small 2, 2), (.small 11, 1), (.step 1493 2 [(.small 2, 2), (.step 373 2 [(.small 2, 2), (.small 3, 1), (.small 31, 1)], 1)], 1), (.step 9319 3 [(.small 2, 1), (.small 3, 1), (.step 1553 3 [(.small 2, 4), (.small 97, 1)], 1)], 1)],
  .step 612240821 3 [(.small 2, 2), (.small 5, 1), (.small 257, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1)],
  .step 612298021 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.step 10204967 5 [(.small 2, 1), (.step 2143 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 17, 1)], 1), (.step 2381 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 612355111 6 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 53, 1), (.step 385129 7 [(.small 2, 3), (.small 3, 3), (.step 1783 10 [(.small 2, 1), (.small 3, 4), (.small 11, 1)], 1)], 1)],
  .step 612412261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 23, 1), (.step 443777 3 [(.small 2, 7), (.step 3467 2 [(.small 2, 1), (.step 1733 2 [(.small 2, 2), (.step 433 5 [(.small 2, 4), (.small 3, 3)], 1)], 1)], 1)], 1)],
  .step 612469441 7 [(.small 2, 6), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 19333 2 [(.small 2, 2), (.small 3, 3), (.small 179, 1)], 1)],
  .step 612526571 2 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.step 2663159 7 [(.small 2, 1), (.step 1331579 2 [(.small 2, 1), (.step 665789 2 [(.small 2, 2), (.small 17, 1), (.step 9791 11 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 89, 1)], 1)], 1)], 1)], 1)],
  .step 612583753 7 [(.small 2, 3), (.small 3, 1), (.small 11, 1), (.small 53, 1), (.step 43781 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 199, 1)], 1)],
  .step 612640891 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 6807121 11 [(.small 2, 4), (.small 3, 1), (.small 5, 1), (.small 113, 1), (.small 251, 1)], 1)],
  .step 612698057 3 [(.small 2, 3), (.small 43, 1), (.step 1781099 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 4261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)], 1)],
  .step 612755249 3 [(.small 2, 4), (.small 7, 1), (.small 61, 1), (.step 89689 7 [(.small 2, 3), (.small 3, 1), (.small 37, 1), (.small 101, 1)], 1)],
  .step 612812399 22 [(.small 2, 1), (.small 11, 1), (.small 29, 1), (.step 960521 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.small 37, 1), (.small 59, 1)], 1)],
  .step 612869563 2 [(.small 2, 1), (.small 3, 2), (.small 61, 1), (.small 223, 1), (.step 2503 3 [(.small 2, 1), (.small 3, 2), (.small 139, 1)], 1)],
  .step 612926723 2 [(.small 2, 1), (.step 269 2 [(.small 2, 2), (.small 67, 1)], 1), (.step 1139269 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 67, 1), (.small 109, 1)], 1)],
  .step 612983941 6 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 89, 1), (.small 191, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)]
]
private theorem block30_42 : Witnesses 42821 42885 := by
  exact certifyTable 42821 42885 data30_42 (by decide) (by decide) (by decide +kernel)

private def data30_43 : List PrimeTree := [
  .step 613041173 2 [(.small 2, 2), (.small 23, 2), (.step 289717 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3449 3 [(.small 2, 3), (.step 431 7 [(.small 2, 1), (.small 5, 1), (.small 43, 1)], 1)], 1)], 1)],
  .step 613098287 5 [(.small 2, 1), (.step 306549143 5 [(.small 2, 1), (.small 31, 1), (.step 4944341 2 [(.small 2, 2), (.small 5, 1), (.small 173, 1), (.step 1429 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1)], 1)], 1)], 1)],
  .step 613155481 23 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 729947 2 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)], 1)],
  .step 613212697 10 [(.small 2, 3), (.small 3, 2), (.step 8516843 2 [(.small 2, 1), (.step 1787 2 [(.small 2, 1), (.small 19, 1), (.small 47, 1)], 1), (.step 2383 5 [(.small 2, 1), (.small 3, 1), (.step 397 5 [(.small 2, 2), (.small 3, 2), (.small 11, 1)], 1)], 1)], 1)],
  .step 613269887 5 [(.small 2, 1), (.step 4349 2 [(.small 2, 2), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1), (.step 70507 2 [(.small 2, 1), (.small 3, 2), (.step 3917 2 [(.small 2, 2), (.small 11, 1), (.small 89, 1)], 1)], 1)],
  .step 613327019 2 [(.small 2, 1), (.step 1583 5 [(.small 2, 1), (.small 7, 1), (.small 113, 1)], 1), (.step 193723 2 [(.small 2, 1), (.small 3, 1), (.small 83, 1), (.step 389 2 [(.small 2, 2), (.small 97, 1)], 1)], 1)],
  .step 613384223 7 [(.small 2, 1), (.small 11, 1), (.step 281 3 [(.small 2, 3), (.small 5, 1), (.small 7, 1)], 1), (.step 313 10 [(.small 2, 3), (.small 3, 1), (.small 13, 1)], 1), (.step 317 2 [(.small 2, 2), (.small 79, 1)], 1)],
  .step 613441459 3 [(.small 2, 1), (.small 3, 3), (.small 7, 1), (.step 1622861 3 [(.small 2, 2), (.small 5, 1), (.small 53, 1), (.step 1531 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 613498681 21 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 31, 1), (.step 54973 14 [(.small 2, 2), (.small 3, 3), (.step 509 2 [(.small 2, 2), (.small 127, 1)], 1)], 1)],
  .step 613555819 10 [(.small 2, 1), (.small 3, 1), (.step 102259303 3 [(.small 2, 1), (.small 3, 1), (.small 61, 1), (.step 279397 2 [(.small 2, 2), (.small 3, 3), (.small 13, 1), (.small 199, 1)], 1)], 1)],
  .step 613613029 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.step 429701 2 [(.small 2, 2), (.small 5, 2), (.step 4297 5 [(.small 2, 3), (.small 3, 1), (.small 179, 1)], 1)], 1)],
  .step 613670279 17 [(.small 2, 1), (.small 13, 1), (.step 23602703 5 [(.small 2, 1), (.small 53, 1), (.small 107, 1), (.step 2081 3 [(.small 2, 5), (.small 5, 1), (.small 13, 1)], 1)], 1)],
  .step 613727509 2 [(.small 2, 2), (.small 3, 1), (.step 51143959 3 [(.small 2, 1), (.small 3, 2), (.small 197, 1), (.step 14423 5 [(.small 2, 1), (.step 7211 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 613784651 7 [(.small 2, 1), (.small 5, 2), (.small 127, 1), (.small 163, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)],
  .step 613841903 5 [(.small 2, 1), (.small 47, 1), (.small 61, 1), (.step 107053 5 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 811 3 [(.small 2, 1), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 613899113 3 [(.small 2, 3), (.step 2531 2 [(.small 2, 1), (.small 5, 1), (.small 11, 1), (.small 23, 1)], 1), (.step 30319 3 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 163, 1)], 1)],
  .step 613956341 2 [(.small 2, 2), (.small 5, 1), (.step 30697817 3 [(.small 2, 3), (.step 1009 11 [(.small 2, 4), (.small 3, 2), (.small 7, 1)], 1), (.step 3803 2 [(.small 2, 1), (.step 1901 2 [(.small 2, 2), (.small 5, 2), (.small 19, 1)], 1)], 1)], 1)],
  .step 614013523 2 [(.small 2, 1), (.small 3, 1), (.step 102335587 2 [(.small 2, 1), (.small 3, 1), (.step 1327 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 12853 5 [(.small 2, 2), (.small 3, 3), (.small 7, 1), (.small 17, 1)], 1)], 1)],
  .step 614070757 2 [(.small 2, 2), (.small 3, 2), (.small 13, 1), (.small 103, 1), (.step 12739 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 193, 1)], 1)],
  .step 614128027 2 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1), (.step 4049 3 [(.small 2, 4), (.small 11, 1), (.small 23, 1)], 1)],
  .step 614185259 2 [(.small 2, 1), (.small 29, 1), (.step 1031 14 [(.small 2, 1), (.small 5, 1), (.small 103, 1)], 1), (.step 10271 7 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 79, 1)], 1)],
  .step 614242547 2 [(.small 2, 1), (.small 53, 1), (.step 5794741 2 [(.small 2, 2), (.small 3, 4), (.small 5, 1), (.small 7, 2), (.small 73, 1)], 1)],
  .step 614299711 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 151, 1), (.step 135607 3 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.small 233, 1)], 1)],
  .step 614356961 3 [(.small 2, 5), (.small 5, 1), (.small 7, 1), (.step 548533 5 [(.small 2, 2), (.small 3, 4), (.step 1693 2 [(.small 2, 2), (.small 3, 2), (.small 47, 1)], 1)], 1)],
  .step 614414173 6 [(.small 2, 2), (.small 3, 1), (.small 19, 1), (.small 31, 1), (.step 86929 14 [(.small 2, 4), (.small 3, 1), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)],
  .step 614471423 5 [(.small 2, 1), (.small 61, 1), (.step 5036651 2 [(.small 2, 1), (.small 5, 2), (.step 100733 2 [(.small 2, 2), (.step 25183 5 [(.small 2, 1), (.small 3, 2), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1)], 1)], 1)], 1)],
  .step 614528731 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 139, 1), (.step 49123 2 [(.small 2, 1), (.small 3, 2), (.step 2729 3 [(.small 2, 3), (.small 11, 1), (.small 31, 1)], 1)], 1)],
  .step 614585953 5 [(.small 2, 5), (.small 3, 2), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1), (.step 4861 11 [(.small 2, 2), (.small 3, 5), (.small 5, 1)], 1)],
  .step 614643163 3 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.step 2090623 5 [(.small 2, 1), (.small 3, 1), (.step 348437 3 [(.small 2, 2), (.small 11, 1), (.step 7919 7 [(.small 2, 1), (.small 37, 1), (.small 107, 1)], 1)], 1)], 1)],
  .step 614700497 3 [(.small 2, 4), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1), (.step 19219 2 [(.small 2, 1), (.small 3, 1), (.step 3203 2 [(.small 2, 1), (.step 1601 3 [(.small 2, 6), (.small 5, 2)], 1)], 1)], 1)],
  .step 614757719 7 [(.small 2, 1), (.small 29, 1), (.step 10599271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.step 32119 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.small 101, 1)], 1)], 1)],
  .step 614814997 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.step 158621 3 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 11, 1), (.small 103, 1)], 1)]
]
private theorem block30_43 : Witnesses 42885 42949 := by
  exact certifyTable 42885 42949 data30_43 (by decide) (by decide) (by decide +kernel)

theorem window30part10 : Witnesses 42693 42949 := (combine (combine (combine block30_40 block30_41) block30_42) block30_43)
end Yamamura.Research.AdaptiveBandTwoCore
