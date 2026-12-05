import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c0 : checkRoot 114 2 32 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c1 : checkRoot 114 2 50 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c2 : checkRoot 114 3 4 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c3 : checkRoot 114 6 7 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c4 : checkRoot 114 19 20 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c5 : checkRoot 114 38 39 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P8_c6 : checkRoot 114 57 58 113 = true := by decide +kernel

theorem solution :
    checkRoot 114 2 32 49 = true ∧
    checkRoot 114 2 50 113 = true ∧
    checkRoot 114 3 4 113 = true ∧
    checkRoot 114 6 7 113 = true ∧
    checkRoot 114 19 20 113 = true ∧
    checkRoot 114 38 39 113 = true ∧
    checkRoot 114 57 58 113 = true :=
  ⟨MinModulusSeven.Cert114.P8_c0, MinModulusSeven.Cert114.P8_c1, MinModulusSeven.Cert114.P8_c2, MinModulusSeven.Cert114.P8_c3, MinModulusSeven.Cert114.P8_c4, MinModulusSeven.Cert114.P8_c5, MinModulusSeven.Cert114.P8_c6⟩
