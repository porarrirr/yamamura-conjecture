module
public import Yamamura.Research.AdaptiveBandTwoWindow26Part0
public import Yamamura.Research.AdaptiveBandTwoWindow26Part1
public import Yamamura.Research.AdaptiveBandTwoWindow26Part2
public import Yamamura.Research.AdaptiveBandTwoWindow26Part3
@[expose] public section
namespace Yamamura.Research.AdaptiveBandTwoCore
theorem window26 : Witnesses 10035 10837 := (combine (combine (combine window26part0 window26part1) window26part2) window26part3)
end Yamamura.Research.AdaptiveBandTwoCore
