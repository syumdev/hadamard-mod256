import CW.O.O2796
import CW.O.O2892
import CW.O.O3052
import CW.O.O3460
import CW.O.O3940
import CW.O.O4796
import CW.O.O4820
import CW.O.O4844
import CW.O.O5364
import CW.O.O5588
import CW.O.O6580
import CW.O.O7612
import CW.O.O8412
import CW.O.O8636
import CW.O.O8660
import CW.O.O8668
import CW.O.O9140
import CW.O.O9652
import CW.O.O9964
import CW.O.O9972
import CW.O.O10188
import CW.O.O10220
import CW.O.O10388
import CW.O.O10452
import CW.O.O10676
import CW.O.O10700
import CW.O.O10716
import CW.O.O10972
import CW.O.O11220
import CW.O.O11508
import CW.O.O11772
import CW.O.O11956
import CW.O.O12020
import CW.O.O12028
import CW.O.O12220
import CW.O.O12276
import CW.O.O12284
import CW.O.O12500
import CW.O.O12788
import CW.O.O13020
import CW.O.O13244
import CW.O.O13300
import CW.O.O13516
import CW.O.O13532
import CW.O.O13756
import CW.O.O13772
import CW.O.O13788
import CW.O.O13972
import CW.O.O14036
import CW.O.O14060
import CW.O.O14268
import CW.O.O14292
import CW.O.O14300
import CW.O.O14484
import CW.O.O14540
import CW.O.O14796
import CW.O.O14996
import CW.O.O15028
import CW.O.O15252
import CW.O.O15316
import CW.O.O15540
import CW.O.O15548
import CW.O.O15564
import CW.O.O15572
import CW.O.O15820
import CW.O.O16060
import CW.O.O16276
import CW.O.O16348
import CW.O.O16820
import CW.O.O16828
import CW.O.O17332
import CW.O.O17556
import CW.O.O17900
import CW.O.O18156
import CW.O.O18612
import CW.O.O18620
import CW.O.O18644
import CW.O.O19180
import CW.O.O19692
import CW.O.O20172
import CW.O.O20460
import CW.O.O21172
import CW.O.O21964
import CW.O.O21996
import CW.O.O22508
import CW.O.O22764
import CW.O.O23788
import CW.O.O25068
import CW.O.O27372
import CW.O.O28140
import CW.O.O28908
import CW.O.O29932
import CW.O.O30444
import CW.O.O31212
import CW.O.O31980
import CW.O.O33516
import CW.O.O34028
import CW.O.O35308
import CW.O.O37100
import CW.O.O37356
import CW.O.O38124
import CW.O.O38380
import CW.O.O40172
import CW.O.O42732
import CW.O.O45292

namespace Hadamard256CW
open Hadamard128

/-- The large classical orders discharged by Cooper–Wallis (Track L6). -/
def l6Orders : List ℕ := [2796, 2892, 3052, 3460, 3940, 4796, 4820, 4844, 5364, 5588, 6580, 7612, 8412, 8636, 8660, 8668, 9140, 9652, 9964, 9972, 10188, 10220, 10388, 10452, 10676, 10700, 10716, 10972, 11220, 11508, 11772, 11956, 12020, 12028, 12220, 12276, 12284, 12500, 12788, 13020, 13244, 13300, 13516, 13532, 13756, 13772, 13788, 13972, 14036, 14060, 14268, 14292, 14300, 14484, 14540, 14796, 14996, 15028, 15252, 15316, 15540, 15548, 15564, 15572, 15820, 16060, 16276, 16348, 16820, 16828, 17332, 17556, 17900, 18156, 18612, 18620, 18644, 19180, 19692, 20172, 20460, 21172, 21964, 21996, 22508, 22764, 23788, 25068, 27372, 28140, 28908, 29932, 30444, 31212, 31980, 33516, 34028, 35308, 37100, 37356, 38124, 38380, 40172, 42732, 45292]

theorem l6_mh : ∀ n ∈ l6Orders, MHExists 256 n := by
  intro n hn
  simp only [l6Orders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact O2796.mh
  · exact O2892.mh
  · exact O3052.mh
  · exact O3460.mh
  · exact O3940.mh
  · exact O4796.mh
  · exact O4820.mh
  · exact O4844.mh
  · exact O5364.mh
  · exact O5588.mh
  · exact O6580.mh
  · exact O7612.mh
  · exact O8412.mh
  · exact O8636.mh
  · exact O8660.mh
  · exact O8668.mh
  · exact O9140.mh
  · exact O9652.mh
  · exact O9964.mh
  · exact O9972.mh
  · exact O10188.mh
  · exact O10220.mh
  · exact O10388.mh
  · exact O10452.mh
  · exact O10676.mh
  · exact O10700.mh
  · exact O10716.mh
  · exact O10972.mh
  · exact O11220.mh
  · exact O11508.mh
  · exact O11772.mh
  · exact O11956.mh
  · exact O12020.mh
  · exact O12028.mh
  · exact O12220.mh
  · exact O12276.mh
  · exact O12284.mh
  · exact O12500.mh
  · exact O12788.mh
  · exact O13020.mh
  · exact O13244.mh
  · exact O13300.mh
  · exact O13516.mh
  · exact O13532.mh
  · exact O13756.mh
  · exact O13772.mh
  · exact O13788.mh
  · exact O13972.mh
  · exact O14036.mh
  · exact O14060.mh
  · exact O14268.mh
  · exact O14292.mh
  · exact O14300.mh
  · exact O14484.mh
  · exact O14540.mh
  · exact O14796.mh
  · exact O14996.mh
  · exact O15028.mh
  · exact O15252.mh
  · exact O15316.mh
  · exact O15540.mh
  · exact O15548.mh
  · exact O15564.mh
  · exact O15572.mh
  · exact O15820.mh
  · exact O16060.mh
  · exact O16276.mh
  · exact O16348.mh
  · exact O16820.mh
  · exact O16828.mh
  · exact O17332.mh
  · exact O17556.mh
  · exact O17900.mh
  · exact O18156.mh
  · exact O18612.mh
  · exact O18620.mh
  · exact O18644.mh
  · exact O19180.mh
  · exact O19692.mh
  · exact O20172.mh
  · exact O20460.mh
  · exact O21172.mh
  · exact O21964.mh
  · exact O21996.mh
  · exact O22508.mh
  · exact O22764.mh
  · exact O23788.mh
  · exact O25068.mh
  · exact O27372.mh
  · exact O28140.mh
  · exact O28908.mh
  · exact O29932.mh
  · exact O30444.mh
  · exact O31212.mh
  · exact O31980.mh
  · exact O33516.mh
  · exact O34028.mh
  · exact O35308.mh
  · exact O37100.mh
  · exact O37356.mh
  · exact O38124.mh
  · exact O38380.mh
  · exact O40172.mh
  · exact O42732.mh
  · exact O45292.mh

end Hadamard256CW
