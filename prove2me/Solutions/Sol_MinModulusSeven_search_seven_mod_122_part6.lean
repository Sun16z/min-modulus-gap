import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c0 : checkUnitRange 122 59 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c1 : checkUnitRange 122 59 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c2 : checkUnitRange 122 59 13 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c3 : checkUnitRange 122 59 14 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c4 : checkUnitRange 122 59 16 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c5 : checkUnitRange 122 59 34 120 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c6 : checkRoot 122 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P6_c7 : checkRoot 122 2 10 13 = true := by decide +kernel

theorem solution :
    checkUnitRange 122 59 10 10 = true ∧
    checkUnitRange 122 59 11 12 = true ∧
    checkUnitRange 122 59 13 13 = true ∧
    checkUnitRange 122 59 14 15 = true ∧
    checkUnitRange 122 59 16 33 = true ∧
    checkUnitRange 122 59 34 120 = true ∧
    checkRoot 122 2 3 9 = true ∧
    checkRoot 122 2 10 13 = true :=
  ⟨MinModulusSeven.Cert122.P6_c0, MinModulusSeven.Cert122.P6_c1, MinModulusSeven.Cert122.P6_c2, MinModulusSeven.Cert122.P6_c3, MinModulusSeven.Cert122.P6_c4, MinModulusSeven.Cert122.P6_c5, MinModulusSeven.Cert122.P6_c6, MinModulusSeven.Cert122.P6_c7⟩
