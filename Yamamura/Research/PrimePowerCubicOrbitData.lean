module

public import Yamamura.Research.PrimePowerHenselOrbitCertificates

@[expose] public section

namespace Yamamura.Research.PrimePowerCubicOrbitExamples

open PrimePowerHenselOrbitCertificates

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def thirteenOrbit : Orbit := ⟨3,4,549,[7693,14159,20934]⟩
def twentyNineOrbit : Orbit := ⟨3,4,6097,[456181,342956,408121]⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem thirteen_certified : Certified 13 thirteenOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem twentyNine_certified : Certified 29 twentyNineOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel


local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

def thirtySevenOrbit : Orbit := ⟨3,4,12663,[424749, 1696526, 738191]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem thirtySeven_certified : Certified 37 thirtySevenOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

def fortyOneOrbit : Orbit := ⟨3,4,8615,[1398484, 1638649, 918650]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem fortyOne_certified : Certified 41 fortyOneOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel

end Yamamura.Research.PrimePowerCubicOrbitExamples
