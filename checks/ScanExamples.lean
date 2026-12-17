import Further

namespace WG.ScanExamples
open WG.TwoStep
def one : Mat ℚ := 1
def U : Mat ℚ := !![1,1;0,1]
def V : Mat ℚ := !![0,1;1,0]
def D : Mat ℚ := !![2,0;0,1]
def testScan (l : List (Mat ℚ)) : Bool × ℕ := let r := WG.Scan.run l; (r.1.isSome, r.2)
#eval testScan [one,one]
#eval testScan [U,V]
#eval testScan [V,D]
#eval testScan [V,V]
#eval testScan [V,!![0,1;2,0]]
end WG.ScanExamples
