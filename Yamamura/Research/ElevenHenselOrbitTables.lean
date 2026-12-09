module
public import Yamamura.Research.ElevenHenselOrbitCertificates
@[expose] public section
namespace Yamamura.Research.ElevenHenselOrbitCertificates
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem six_certified : Certified sixOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem eight_certified : Certified eightOrbit where
  hd := by decide
  hd0 := by decide
  hodd := by decide
  hm := by decide
  hm8 := by decide
  hlarge := by decide +kernel
  hcycle := by decide +kernel
  hband := by decide +kernel
  hdigit := by decide +kernel

end Yamamura.Research.ElevenHenselOrbitCertificates
