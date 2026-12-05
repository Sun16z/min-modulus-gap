import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c0 : checkRoot 122 2 14 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c1 : checkRoot 122 2 18 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c2 : checkRoot 122 2 24 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c3 : checkRoot 122 2 32 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c4 : checkRoot 122 2 42 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c5 : checkRoot 122 2 64 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P7_c6 : checkRoot 122 61 62 121 = true := by decide +kernel

theorem solution :
    checkRoot 122 2 14 17 = true ∧
    checkRoot 122 2 18 23 = true ∧
    checkRoot 122 2 24 31 = true ∧
    checkRoot 122 2 32 41 = true ∧
    checkRoot 122 2 42 63 = true ∧
    checkRoot 122 2 64 121 = true ∧
    checkRoot 122 61 62 121 = true :=
  ⟨MinModulusSeven.Cert122.P7_c0, MinModulusSeven.Cert122.P7_c1, MinModulusSeven.Cert122.P7_c2, MinModulusSeven.Cert122.P7_c3, MinModulusSeven.Cert122.P7_c4, MinModulusSeven.Cert122.P7_c5, MinModulusSeven.Cert122.P7_c6⟩
