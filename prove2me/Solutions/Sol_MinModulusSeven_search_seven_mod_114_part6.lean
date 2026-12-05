import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c0 : checkUnit 114 35 12 13 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c1 : checkUnit 114 35 12 62 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c2 : checkUnitRange 114 35 13 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c3 : checkUnitRange 114 35 14 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c4 : checkUnitRange 114 35 15 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c5 : checkUnitRange 114 35 16 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c6 : checkUnitRange 114 35 17 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P6_c7 : checkUnitRange 114 35 19 20 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 12 13 61 = true ∧
    checkUnit 114 35 12 62 113 = true ∧
    checkUnitRange 114 35 13 13 = true ∧
    checkUnitRange 114 35 14 14 = true ∧
    checkUnitRange 114 35 15 15 = true ∧
    checkUnitRange 114 35 16 16 = true ∧
    checkUnitRange 114 35 17 18 = true ∧
    checkUnitRange 114 35 19 20 = true :=
  ⟨MinModulusSeven.Cert114.P6_c0, MinModulusSeven.Cert114.P6_c1, MinModulusSeven.Cert114.P6_c2, MinModulusSeven.Cert114.P6_c3, MinModulusSeven.Cert114.P6_c4, MinModulusSeven.Cert114.P6_c5, MinModulusSeven.Cert114.P6_c6, MinModulusSeven.Cert114.P6_c7⟩
