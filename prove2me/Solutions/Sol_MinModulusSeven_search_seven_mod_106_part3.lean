import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P3_c0 : checkRoot 106 2 28 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P3_c1 : checkRoot 106 2 72 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P3_c2 : checkRoot 106 53 54 105 = true := by decide +kernel

theorem solution :
    checkRoot 106 2 28 71 = true ∧
    checkRoot 106 2 72 105 = true ∧
    checkRoot 106 53 54 105 = true :=
  ⟨MinModulusSeven.Cert106.P3_c0, MinModulusSeven.Cert106.P3_c1, MinModulusSeven.Cert106.P3_c2⟩
