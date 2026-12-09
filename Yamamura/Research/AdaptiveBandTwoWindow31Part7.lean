module
public import Yamamura.Research.AdaptiveBandTwoCore
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def data31_28 : List PrimeTree := [
  .step 1142661899 2 [(.small 2, 1), (.small 7, 1), (.small 37, 1), (.step 2205911 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 31513 7 [(.small 2, 3), (.small 3, 1), (.small 13, 1), (.small 101, 1)], 1)], 1)],
  .step 1142739893 2 [(.small 2, 2), (.small 7, 1), (.step 40812139 2 [(.small 2, 1), (.small 3, 2), (.small 17, 1), (.small 41, 1), (.step 3253 2 [(.small 2, 2), (.small 3, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)], 1)],
  .step 1142818031 11 [(.small 2, 1), (.small 5, 1), (.small 17, 1), (.small 101, 2), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1)],
  .step 1142896067 2 [(.small 2, 1), (.small 13, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 155327 5 [(.small 2, 1), (.small 37, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)],
  .step 1142974087 6 [(.small 2, 1), (.small 3, 1), (.small 97, 1), (.step 1963873 10 [(.small 2, 5), (.small 3, 3), (.step 2273 3 [(.small 2, 5), (.small 71, 1)], 1)], 1)],
  .step 1143052189 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 1999 3 [(.small 2, 1), (.small 3, 3), (.small 37, 1)], 1), (.step 2803 2 [(.small 2, 1), (.small 3, 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)],
  .step 1143130243 2 [(.small 2, 1), (.small 3, 1), (.step 190521707 2 [(.small 2, 1), (.small 29, 1), (.step 3284857 10 [(.small 2, 3), (.small 3, 2), (.small 43, 1), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)],
  .step 1143208327 5 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.step 14656517 2 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.small 41, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 1143286429 6 [(.small 2, 2), (.small 3, 1), (.step 95273869 13 [(.small 2, 2), (.small 3, 1), (.small 173, 1), (.step 45893 2 [(.small 2, 2), (.small 7, 1), (.small 11, 1), (.small 149, 1)], 1)], 1)],
  .step 1143364517 2 [(.small 2, 2), (.small 7, 1), (.small 139, 1), (.step 293773 6 [(.small 2, 2), (.small 3, 1), (.step 24481 11 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.small 17, 1)], 1)], 1)],
  .step 1143442637 2 [(.small 2, 2), (.small 7, 4), (.small 67, 1), (.step 1777 5 [(.small 2, 4), (.small 3, 1), (.small 37, 1)], 1)],
  .step 1143520723 3 [(.small 2, 1), (.small 3, 2), (.step 63528929 3 [(.small 2, 5), (.step 1985279 7 [(.small 2, 1), (.small 107, 1), (.step 9277 5 [(.small 2, 2), (.small 3, 1), (.step 773 2 [(.small 2, 2), (.small 193, 1)], 1)], 1)], 1)], 1)],
  .step 1143598831 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 11, 2), (.small 47, 1), (.step 6703 5 [(.small 2, 1), (.small 3, 1), (.step 1117 2 [(.small 2, 2), (.small 3, 2), (.small 31, 1)], 1)], 1)],
  .step 1143676907 2 [(.small 2, 1), (.step 8971 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.small 23, 1)], 1), (.step 63743 5 [(.small 2, 1), (.small 7, 1), (.small 29, 1), (.small 157, 1)], 1)],
  .step 1143755009 3 [(.small 2, 8), (.small 11, 1), (.small 19, 1), (.step 21377 3 [(.small 2, 7), (.small 167, 1)], 1)],
  .step 1143833101 19 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 17, 2), (.small 79, 1), (.small 167, 1)],
  .step 1143911261 2 [(.small 2, 2), (.small 5, 1), (.step 57195563 2 [(.small 2, 1), (.small 37, 1), (.step 772913 3 [(.small 2, 4), (.small 7, 1), (.small 67, 1), (.small 103, 1)], 1)], 1)],
  .step 1143989359 6 [(.small 2, 1), (.small 3, 1), (.small 179, 1), (.small 193, 1), (.step 5519 13 [(.small 2, 1), (.small 31, 1), (.small 89, 1)], 1)],
  .step 1144067413 2 [(.small 2, 2), (.small 3, 1), (.step 95338951 22 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 29, 1), (.small 31, 1), (.small 101, 1)], 1)],
  .step 1144145579 2 [(.small 2, 1), (.step 572072789 2 [(.small 2, 2), (.small 7, 1), (.step 20431171 2 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 31, 1), (.step 2441 6 [(.small 2, 3), (.small 5, 1), (.small 61, 1)], 1)], 1)], 1)],
  .step 1144223657 3 [(.small 2, 3), (.small 241, 1), (.step 541 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1)], 1), (.step 1097 3 [(.small 2, 3), (.small 137, 1)], 1)],
  .step 1144301783 5 [(.small 2, 1), (.small 13, 1), (.step 443 2 [(.small 2, 1), (.small 13, 1), (.small 17, 1)], 1), (.step 99349 11 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.step 487 3 [(.small 2, 1), (.small 3, 5)], 1)], 1)],
  .step 1144379953 10 [(.small 2, 4), (.small 3, 2), (.step 7947083 2 [(.small 2, 1), (.small 11, 1), (.small 13, 1), (.small 37, 1), (.step 751 3 [(.small 2, 1), (.small 3, 1), (.small 5, 3)], 1)], 1)],
  .step 1144458041 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.step 2601041 3 [(.small 2, 4), (.small 5, 1), (.small 13, 1), (.small 41, 1), (.small 61, 1)], 1)],
  .step 1144536139 2 [(.small 2, 1), (.small 3, 2), (.step 1249 7 [(.small 2, 5), (.small 3, 1), (.small 13, 1)], 1), (.step 50909 2 [(.small 2, 2), (.small 11, 1), (.small 13, 1), (.small 89, 1)], 1)],
  .step 1144614281 3 [(.small 2, 3), (.small 5, 1), (.small 103, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 757 2 [(.small 2, 2), (.small 3, 3), (.small 7, 1)], 1)],
  .step 1144692443 2 [(.small 2, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1), (.step 302989 6 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.step 3607 5 [(.small 2, 1), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)], 1)],
  .step 1144770581 2 [(.small 2, 2), (.small 5, 1), (.step 2423 5 [(.small 2, 1), (.small 7, 1), (.small 173, 1)], 1), (.step 23623 6 [(.small 2, 1), (.small 3, 1), (.small 31, 1), (.small 127, 1)], 1)],
  .step 1144848767 5 [(.small 2, 1), (.step 283 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1)], 1), (.step 2022701 2 [(.small 2, 2), (.small 5, 2), (.small 113, 1), (.small 179, 1)], 1)],
  .step 1144926911 7 [(.small 2, 1), (.small 5, 1), (.small 101, 1), (.step 1133591 14 [(.small 2, 1), (.small 5, 1), (.step 113359 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 2699 2 [(.small 2, 1), (.small 19, 1), (.small 71, 1)], 1)], 1)], 1)],
  .step 1145004979 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 17, 1), (.small 241, 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)],
  .step 1145083187 2 [(.small 2, 1), (.small 13, 1), (.step 44041661 2 [(.small 2, 2), (.small 5, 1), (.small 13, 1), (.small 233, 1), (.step 727 5 [(.small 2, 1), (.small 3, 1), (.small 11, 2)], 1)], 1)]
]
private theorem block31_28 : Witnesses 58549 58613 := by
  exact certifyTable 58549 58613 data31_28 (by decide) (by decide) (by decide +kernel)

private def data31_29 : List PrimeTree := [
  .step 1145161261 2 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 23, 1), (.step 92203 2 [(.small 2, 1), (.small 3, 1), (.small 11, 2), (.small 127, 1)], 1)],
  .step 1145239463 5 [(.small 2, 1), (.step 311 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1)], 1), (.step 1841221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 53, 1), (.small 193, 1)], 1)],
  .step 1145317577 3 [(.small 2, 3), (.small 13, 1), (.step 11012669 2 [(.small 2, 2), (.small 17, 1), (.small 71, 1), (.step 2281 7 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 19, 1)], 1)], 1)],
  .step 1145395729 17 [(.small 2, 4), (.small 3, 4), (.small 127, 1), (.step 6959 7 [(.small 2, 1), (.small 7, 2), (.small 71, 1)], 1)],
  .step 1145473951 15 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 7636493 2 [(.small 2, 2), (.step 659 2 [(.small 2, 1), (.small 7, 1), (.small 47, 1)], 1), (.step 2897 3 [(.small 2, 4), (.small 181, 1)], 1)], 1)],
  .step 1145552087 5 [(.small 2, 1), (.small 7, 3), (.step 1123 2 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 17, 1)], 1), (.step 1487 5 [(.small 2, 1), (.step 743 5 [(.small 2, 1), (.small 7, 1), (.small 53, 1)], 1)], 1)],
  .step 1145630267 2 [(.small 2, 1), (.small 11, 1), (.step 2213 2 [(.small 2, 2), (.small 7, 1), (.small 79, 1)], 1), (.step 23531 2 [(.small 2, 1), (.small 5, 1), (.small 13, 1), (.small 181, 1)], 1)],
  .step 1145708503 3 [(.small 2, 1), (.small 3, 1), (.step 4391 14 [(.small 2, 1), (.small 5, 1), (.step 439 15 [(.small 2, 1), (.small 3, 1), (.small 73, 1)], 1)], 1), (.step 43487 5 [(.small 2, 1), (.small 17, 1), (.step 1279 3 [(.small 2, 1), (.small 3, 2), (.small 71, 1)], 1)], 1)],
  .step 1145786573 2 [(.small 2, 2), (.small 7, 1), (.step 40920949 2 [(.small 2, 2), (.small 3, 2), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1)], 1)],
  .step 1145864813 2 [(.small 2, 2), (.step 286466203 12 [(.small 2, 1), (.small 3, 2), (.small 11, 1), (.small 173, 1), (.step 8363 2 [(.small 2, 1), (.small 37, 1), (.small 113, 1)], 1)], 1)],
  .step 1145942921 6 [(.small 2, 3), (.small 5, 1), (.step 28648573 2 [(.small 2, 2), (.small 3, 1), (.step 733 6 [(.small 2, 2), (.small 3, 1), (.small 61, 1)], 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1)], 1)],
  .step 1146021083 2 [(.small 2, 1), (.small 31, 1), (.small 71, 1), (.small 257, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)],
  .step 1146099263 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.step 7442203 2 [(.small 2, 1), (.small 3, 1), (.small 23, 1), (.small 199, 1), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1)], 1)],
  .step 1146177457 5 [(.small 2, 4), (.small 3, 1), (.step 23878697 3 [(.small 2, 3), (.small 103, 1), (.step 28979 2 [(.small 2, 1), (.step 14489 3 [(.small 2, 3), (.step 1811 6 [(.small 2, 1), (.small 5, 1), (.small 181, 1)], 1)], 1)], 1)], 1)],
  .step 1146255641 3 [(.small 2, 3), (.small 5, 1), (.step 28656391 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.small 17, 1), (.small 23, 1), (.step 349 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1)], 1)], 1)],
  .step 1146333863 5 [(.small 2, 1), (.step 573166931 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 8188099 3 [(.small 2, 1), (.small 3, 1), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1), (.step 3257 3 [(.small 2, 3), (.small 11, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 1146412013 2 [(.small 2, 2), (.step 929 3 [(.small 2, 5), (.small 29, 1)], 1), (.step 308507 2 [(.small 2, 1), (.small 11, 1), (.small 37, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)],
  .step 1146490207 3 [(.small 2, 1), (.small 3, 1), (.step 191081701 2 [(.small 2, 2), (.small 3, 3), (.small 5, 2), (.small 17, 1), (.small 23, 1), (.small 181, 1)], 1)],
  .step 1146568457 3 [(.small 2, 3), (.small 11, 1), (.step 359 7 [(.small 2, 1), (.small 179, 1)], 1), (.step 36293 2 [(.small 2, 2), (.small 43, 1), (.small 211, 1)], 1)],
  .step 1146646607 5 [(.small 2, 1), (.small 7, 1), (.small 79, 1), (.step 1036751 7 [(.small 2, 1), (.small 5, 3), (.small 11, 1), (.small 13, 1), (.small 29, 1)], 1)],
  .step 1146724819 3 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 1301 2 [(.small 2, 2), (.small 5, 2), (.small 13, 1)], 1), (.step 3583 3 [(.small 2, 1), (.small 3, 2), (.small 199, 1)], 1)],
  .step 1146803039 7 [(.small 2, 1), (.step 991 6 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1)], 1), (.step 578609 3 [(.small 2, 4), (.small 29, 2), (.small 43, 1)], 1)],
  .step 1146881311 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 47, 1), (.small 53, 1), (.small 103, 1), (.small 149, 1)],
  .step 1146959431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38231981 2 [(.small 2, 2), (.small 5, 1), (.small 17, 1), (.small 23, 1), (.step 4889 3 [(.small 2, 3), (.small 13, 1), (.small 47, 1)], 1)], 1)],
  .step 1147037729 3 [(.small 2, 5), (.small 43, 1), (.small 179, 1), (.step 4657 15 [(.small 2, 4), (.small 3, 1), (.small 97, 1)], 1)],
  .step 1147115867 2 [(.small 2, 1), (.small 13, 1), (.small 79, 1), (.step 558479 11 [(.small 2, 1), (.small 37, 1), (.step 7547 2 [(.small 2, 1), (.small 7, 3), (.small 11, 1)], 1)], 1)],
  .step 1147194089 3 [(.small 2, 3), (.step 143399261 2 [(.small 2, 2), (.small 5, 1), (.small 107, 1), (.small 113, 1), (.step 593 3 [(.small 2, 4), (.small 37, 1)], 1)], 1)],
  .step 1147272419 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1), (.step 546841 19 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.small 7, 2), (.small 31, 1)], 1)],
  .step 1147350559 6 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.step 4068619 2 [(.small 2, 1), (.small 3, 1), (.step 678103 6 [(.small 2, 1), (.small 3, 1), (.step 113017 10 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 277 5 [(.small 2, 2), (.small 3, 1), (.small 23, 1)], 1)], 1)], 1)], 1)],
  .step 1147428767 5 [(.small 2, 1), (.small 11, 1), (.small 47, 1), (.small 151, 1), (.step 7349 2 [(.small 2, 2), (.small 11, 1), (.small 167, 1)], 1)],
  .step 1147507069 6 [(.small 2, 2), (.small 3, 1), (.small 47, 1), (.small 137, 1), (.step 14851 2 [(.small 2, 1), (.small 3, 3), (.small 5, 2), (.small 11, 1)], 1)],
  .step 1147585217 3 [(.small 2, 6), (.small 29, 1), (.step 618311 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 11, 2), (.small 73, 1)], 1)]
]
private theorem block31_29 : Witnesses 58613 58677 := by
  exact certifyTable 58613 58677 data31_29 (by decide) (by decide) (by decide +kernel)

private def data31_30 : List PrimeTree := [
  .step 1147663471 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38255449 13 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 11, 1), (.small 127, 1), (.small 163, 1)], 1)],
  .step 1147741717 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.step 8695013 2 [(.small 2, 2), (.small 23, 1), (.small 29, 1), (.step 3259 3 [(.small 2, 1), (.small 3, 2), (.small 181, 1)], 1)], 1)],
  .step 1147819927 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.step 557 2 [(.small 2, 2), (.small 139, 1)], 1), (.step 31223 5 [(.small 2, 1), (.small 67, 1), (.small 233, 1)], 1)],
  .step 1147898239 6 [(.small 2, 1), (.small 3, 1), (.small 41, 1), (.step 4666253 2 [(.small 2, 2), (.step 1166563 3 [(.small 2, 1), (.small 3, 4), (.small 19, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1)], 1)], 1)],
  .step 1147976429 2 [(.small 2, 2), (.small 19, 1), (.step 15104953 7 [(.small 2, 3), (.small 3, 2), (.small 193, 1), (.step 1087 3 [(.small 2, 1), (.small 3, 1), (.small 181, 1)], 1)], 1)],
  .step 1148054749 6 [(.small 2, 2), (.small 3, 1), (.step 95671229 2 [(.small 2, 2), (.step 1489 14 [(.small 2, 4), (.small 3, 1), (.small 31, 1)], 1), (.step 16063 5 [(.small 2, 1), (.small 3, 1), (.step 2677 2 [(.small 2, 2), (.small 3, 1), (.small 223, 1)], 1)], 1)], 1)],
  .step 1148132989 7 [(.small 2, 2), (.small 3, 3), (.small 19, 1), (.small 31, 1), (.step 18049 13 [(.small 2, 7), (.small 3, 1), (.small 47, 1)], 1)],
  .step 1148211187 3 [(.small 2, 1), (.small 3, 1), (.small 53, 1), (.step 263 5 [(.small 2, 1), (.small 131, 1)], 1), (.step 13729 23 [(.small 2, 5), (.small 3, 1), (.small 11, 1), (.small 13, 1)], 1)],
  .step 1148289427 14 [(.small 2, 1), (.small 3, 3), (.step 877 2 [(.small 2, 2), (.small 3, 1), (.small 73, 1)], 1), (.step 24247 3 [(.small 2, 1), (.small 3, 3), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1)], 1)],
  .step 1148367767 5 [(.small 2, 1), (.small 7, 1), (.small 13, 1), (.small 197, 1), (.step 32029 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 157, 1)], 1)],
  .step 1148445941 2 [(.small 2, 2), (.small 5, 1), (.small 47, 1), (.step 1221751 6 [(.small 2, 1), (.small 3, 3), (.small 5, 3), (.small 181, 1)], 1)],
  .step 1148524219 2 [(.small 2, 1), (.small 3, 3), (.step 21268967 5 [(.small 2, 1), (.small 173, 1), (.step 61471 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 683 5 [(.small 2, 1), (.small 11, 1), (.small 31, 1)], 1)], 1)], 1)],
  .step 1148602493 2 [(.small 2, 2), (.step 337 10 [(.small 2, 4), (.small 3, 1), (.small 7, 1)], 1), (.step 852079 3 [(.small 2, 1), (.small 3, 1), (.small 29, 1), (.small 59, 1), (.small 83, 1)], 1)],
  .step 1148680759 13 [(.small 2, 1), (.small 3, 1), (.small 19, 1), (.small 31, 1), (.small 43, 1), (.step 7559 13 [(.small 2, 1), (.step 3779 2 [(.small 2, 1), (.step 1889 3 [(.small 2, 5), (.small 59, 1)], 1)], 1)], 1)],
  .step 1148759063 5 [(.small 2, 1), (.small 11, 1), (.small 107, 1), (.step 488003 2 [(.small 2, 1), (.small 17, 1), (.small 31, 1), (.step 463 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 11, 1)], 1)], 1)],
  .step 1148837293 5 [(.small 2, 2), (.small 3, 2), (.step 271 6 [(.small 2, 1), (.small 3, 3), (.small 5, 1)], 1), (.step 117757 5 [(.small 2, 2), (.small 3, 2), (.step 3271 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 109, 1)], 1)], 1)],
  .step 1148915569 22 [(.small 2, 4), (.small 3, 1), (.step 449 3 [(.small 2, 6), (.small 7, 1)], 1), (.step 53309 2 [(.small 2, 2), (.step 13327 3 [(.small 2, 1), (.small 3, 1), (.step 2221 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 37, 1)], 1)], 1)], 1)],
  .step 1148993851 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.step 2617 5 [(.small 2, 3), (.small 3, 1), (.small 109, 1)], 1), (.step 2927 5 [(.small 2, 1), (.small 7, 1), (.small 11, 1), (.small 19, 1)], 1)],
  .step 1149072149 2 [(.small 2, 2), (.small 7, 2), (.small 37, 1), (.step 158449 19 [(.small 2, 4), (.small 3, 1), (.step 3301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 11, 1)], 1)], 1)],
  .step 1149150421 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.step 580379 2 [(.small 2, 1), (.step 290189 2 [(.small 2, 2), (.step 72547 2 [(.small 2, 1), (.small 3, 1), (.small 107, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1149228709 2 [(.small 2, 2), (.small 3, 1), (.step 491 2 [(.small 2, 1), (.small 5, 1), (.small 7, 2)], 1), (.step 195049 11 [(.small 2, 3), (.small 3, 4), (.small 7, 1), (.small 43, 1)], 1)],
  .step 1149307007 5 [(.small 2, 1), (.step 574653503 5 [(.small 2, 1), (.small 29, 1), (.step 9907819 2 [(.small 2, 1), (.small 3, 1), (.step 379 2 [(.small 2, 1), (.small 3, 3), (.small 7, 1)], 1), (.step 4357 2 [(.small 2, 2), (.small 3, 2), (.small 11, 2)], 1)], 1)], 1)],
  .step 1149385291 12 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38312843 2 [(.small 2, 1), (.step 19156421 2 [(.small 2, 2), (.small 5, 1), (.step 957821 2 [(.small 2, 2), (.small 5, 1), (.small 83, 1), (.step 577 5 [(.small 2, 6), (.small 3, 2)], 1)], 1)], 1)], 1)],
  .step 1149463681 29 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 83, 1), (.step 7213 5 [(.small 2, 2), (.small 3, 1), (.step 601 7 [(.small 2, 3), (.small 3, 1), (.small 5, 2)], 1)], 1)],
  .step 1149541931 2 [(.small 2, 1), (.small 5, 1), (.step 114954193 5 [(.small 2, 4), (.small 3, 2), (.step 798293 2 [(.small 2, 2), (.small 11, 1), (.step 18143 5 [(.small 2, 1), (.small 47, 1), (.small 193, 1)], 1)], 1)], 1)],
  .step 1149620221 2 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 7, 1), (.step 912397 2 [(.small 2, 2), (.small 3, 1), (.small 139, 1), (.step 547 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 13, 1)], 1)], 1)],
  .step 1149698489 6 [(.small 2, 3), (.small 31, 1), (.small 127, 1), (.small 173, 1), (.small 211, 1)],
  .step 1149776809 21 [(.small 2, 3), (.small 3, 1), (.small 23, 1), (.small 113, 1), (.step 18433 5 [(.small 2, 11), (.small 3, 2)], 1)],
  .step 1149855211 15 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 7, 1), (.step 608389 2 [(.small 2, 2), (.small 3, 1), (.small 11, 2), (.step 419 2 [(.small 2, 1), (.small 11, 1), (.small 19, 1)], 1)], 1)],
  .step 1149933419 2 [(.small 2, 1), (.step 574966709 2 [(.small 2, 2), (.step 143741677 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.small 251, 1), (.step 3671 13 [(.small 2, 1), (.small 5, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)], 1)], 1)], 1)],
  .step 1150011739 2 [(.small 2, 1), (.small 3, 2), (.step 63889541 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 13, 1), (.small 89, 1), (.small 251, 1)], 1)],
  .step 1150090061 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.step 8214929 3 [(.small 2, 4), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 1399 13 [(.small 2, 1), (.small 3, 1), (.small 233, 1)], 1)], 1)]
]
private theorem block31_30 : Witnesses 58677 58741 := by
  exact certifyTable 58677 58741 data31_30 (by decide) (by decide) (by decide +kernel)

private def data31_31 : List PrimeTree := [
  .step 1150168463 5 [(.small 2, 1), (.step 575084231 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.step 457 13 [(.small 2, 3), (.small 3, 1), (.small 19, 1)], 1), (.step 17977 5 [(.small 2, 3), (.small 3, 1), (.small 7, 1), (.small 107, 1)], 1)], 1)],
  .step 1150246693 5 [(.small 2, 2), (.small 3, 2), (.small 7, 1), (.small 31, 1), (.small 73, 1), (.step 2017 5 [(.small 2, 5), (.small 3, 2), (.small 7, 1)], 1)],
  .step 1150325039 13 [(.small 2, 1), (.small 53, 1), (.step 10852123 2 [(.small 2, 1), (.small 3, 1), (.step 1808687 5 [(.small 2, 1), (.small 11, 1), (.small 19, 1), (.step 4327 3 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 103, 1)], 1)], 1)], 1)],
  .step 1150403339 2 [(.small 2, 1), (.small 7, 1), (.small 41, 1), (.small 43, 1), (.small 127, 1), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1)],
  .step 1150481671 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 13, 1), (.step 2949953 3 [(.small 2, 6), (.step 46093 2 [(.small 2, 2), (.small 3, 1), (.small 23, 1), (.small 167, 1)], 1)], 1)],
  .step 1150560107 2 [(.small 2, 1), (.step 569 3 [(.small 2, 3), (.small 71, 1)], 1), (.step 1011037 2 [(.small 2, 2), (.small 3, 1), (.small 13, 1), (.step 6481 7 [(.small 2, 4), (.small 3, 4), (.small 5, 1)], 1)], 1)],
  .step 1150638409 11 [(.small 2, 3), (.small 3, 2), (.small 31, 1), (.step 515519 7 [(.small 2, 1), (.step 383 5 [(.small 2, 1), (.small 191, 1)], 1), (.step 673 5 [(.small 2, 5), (.small 3, 1), (.small 7, 1)], 1)], 1)],
  .step 1150716691 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 12785741 2 [(.small 2, 2), (.small 5, 1), (.small 11, 1), (.small 89, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1150795027 2 [(.small 2, 1), (.small 3, 7), (.step 307 5 [(.small 2, 1), (.small 3, 2), (.small 17, 1)], 1), (.step 857 3 [(.small 2, 3), (.small 107, 1)], 1)],
  .step 1150873469 2 [(.small 2, 2), (.small 29, 1), (.step 9921323 2 [(.small 2, 1), (.small 59, 1), (.small 83, 1), (.step 1013 3 [(.small 2, 2), (.small 11, 1), (.small 23, 1)], 1)], 1)],
  .step 1150951729 13 [(.small 2, 4), (.small 3, 1), (.small 67, 1), (.step 357883 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.step 8521 13 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 71, 1)], 1)], 1)],
  .step 1151030113 11 [(.small 2, 5), (.small 3, 1), (.step 11989897 7 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.step 29387 2 [(.small 2, 1), (.small 7, 1), (.step 2099 2 [(.small 2, 1), (.step 1049 3 [(.small 2, 3), (.small 131, 1)], 1)], 1)], 1)], 1)],
  .step 1151108411 6 [(.small 2, 1), (.small 5, 1), (.step 769 11 [(.small 2, 8), (.small 3, 1)], 1), (.step 149689 26 [(.small 2, 3), (.small 3, 5), (.small 7, 1), (.small 11, 1)], 1)],
  .step 1151186783 5 [(.small 2, 1), (.small 19, 1), (.small 257, 1), (.step 117877 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 19, 1), (.small 47, 1)], 1)],
  .step 1151265169 7 [(.small 2, 4), (.small 3, 2), (.step 7994897 3 [(.small 2, 4), (.small 7, 1), (.small 13, 1), (.small 17, 2), (.small 19, 1)], 1)],
  .step 1151343497 3 [(.small 2, 3), (.small 17, 1), (.step 8465761 7 [(.small 2, 5), (.small 3, 2), (.small 5, 1), (.step 5879 11 [(.small 2, 1), (.step 2939 2 [(.small 2, 1), (.small 13, 1), (.small 113, 1)], 1)], 1)], 1)],
  .step 1151421877 2 [(.small 2, 2), (.small 3, 2), (.small 11, 1), (.step 2907631 3 [(.small 2, 1), (.small 3, 3), (.small 5, 1), (.small 11, 2), (.small 89, 1)], 1)],
  .step 1151500243 2 [(.small 2, 1), (.small 3, 1), (.small 103, 1), (.step 1863269 2 [(.small 2, 2), (.small 11, 1), (.small 17, 1), (.small 47, 1), (.small 53, 1)], 1)],
  .step 1151578591 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.step 38385953 5 [(.small 2, 5), (.small 11, 1), (.small 167, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1151656967 5 [(.small 2, 1), (.small 23, 1), (.step 25036021 6 [(.small 2, 2), (.small 3, 3), (.small 5, 1), (.small 71, 1), (.step 653 2 [(.small 2, 2), (.small 163, 1)], 1)], 1)],
  .step 1151735341 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 7, 1), (.step 2742227 2 [(.small 2, 1), (.step 1371113 3 [(.small 2, 3), (.step 367 6 [(.small 2, 1), (.small 3, 1), (.small 61, 1)], 1), (.step 467 2 [(.small 2, 1), (.small 233, 1)], 1)], 1)], 1)],
  .step 1151813723 2 [(.small 2, 1), (.step 575906861 2 [(.small 2, 2), (.small 5, 1), (.step 2347 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 23, 1)], 1), (.step 12269 2 [(.small 2, 2), (.step 3067 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 73, 1)], 1)], 1)], 1)],
  .step 1151892109 2 [(.small 2, 2), (.small 3, 2), (.step 617 3 [(.small 2, 3), (.small 7, 1), (.small 11, 1)], 1), (.step 51859 3 [(.small 2, 1), (.small 3, 2), (.small 43, 1), (.small 67, 1)], 1)],
  .step 1151970539 2 [(.small 2, 1), (.small 29, 1), (.step 19861561 7 [(.small 2, 3), (.small 3, 2), (.small 5, 1), (.step 55171 10 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.step 613 2 [(.small 2, 2), (.small 3, 2), (.small 17, 1)], 1)], 1)], 1)],
  .step 1152048851 6 [(.small 2, 1), (.small 5, 2), (.small 19, 1), (.step 1212683 2 [(.small 2, 1), (.step 606341 10 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.small 61, 1), (.small 71, 1)], 1)], 1)],
  .step 1152127241 3 [(.small 2, 3), (.small 5, 1), (.small 11, 1), (.step 1543 5 [(.small 2, 1), (.small 3, 1), (.small 257, 1)], 1), (.step 1697 3 [(.small 2, 5), (.small 53, 1)], 1)],
  .step 1152205693 2 [(.small 2, 2), (.small 3, 1), (.small 11, 1), (.small 227, 1), (.step 38453 2 [(.small 2, 2), (.step 9613 2 [(.small 2, 2), (.small 3, 3), (.small 89, 1)], 1)], 1)],
  .step 1152284011 17 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 181, 1), (.step 212207 5 [(.small 2, 1), (.step 106103 5 [(.small 2, 1), (.step 53051 6 [(.small 2, 1), (.small 5, 2), (.step 1061 2 [(.small 2, 2), (.small 5, 1), (.small 53, 1)], 1)], 1)], 1)], 1)],
  .step 1152362423 5 [(.small 2, 1), (.small 23, 1), (.step 25051357 2 [(.small 2, 2), (.small 3, 6), (.small 11, 2), (.small 71, 1)], 1)],
  .step 1152440879 7 [(.small 2, 1), (.step 576220439 7 [(.small 2, 1), (.step 15901 10 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 53, 1)], 1), (.step 18119 17 [(.small 2, 1), (.step 9059 2 [(.small 2, 1), (.small 7, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)], 1)], 1)], 1)],
  .step 1152519217 5 [(.small 2, 4), (.small 3, 1), (.small 17, 1), (.small 37, 1), (.small 59, 1), (.step 647 5 [(.small 2, 1), (.small 17, 1), (.small 19, 1)], 1)],
  .step 1152597899 2 [(.small 2, 1), (.small 127, 1), (.step 4537787 2 [(.small 2, 1), (.small 11, 1), (.step 206263 3 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.step 1637 2 [(.small 2, 2), (.step 409 21 [(.small 2, 3), (.small 3, 1), (.small 17, 1)], 1)], 1)], 1)], 1)]
]
private theorem block31_31 : Witnesses 58741 58805 := by
  exact certifyTable 58741 58805 data31_31 (by decide) (by decide) (by decide +kernel)

theorem window31part7 : Witnesses 58549 58805 := (combine (combine (combine block31_28 block31_29) block31_30) block31_31)
end Yamamura.Research.AdaptiveBandTwoCore
