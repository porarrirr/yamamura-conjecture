module
public import Yamamura.Research.AdaptiveBandTwoWindow27Part0
public import Yamamura.Research.AdaptiveBandTwoWindow27Part1
public import Yamamura.Research.AdaptiveBandTwoWindow27Part2
public import Yamamura.Research.AdaptiveBandTwoWindow27Part3
public import Yamamura.Research.AdaptiveBandTwoWindow27Part4
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
theorem window27 : Witnesses 14189 15327 := (combine (combine (combine (combine window27part0 window27part1) window27part2) window27part3) window27part4)
end Yamamura.Research.AdaptiveBandTwoCore
