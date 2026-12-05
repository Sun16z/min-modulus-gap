import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c0 : checkUnit 90 23 6 46 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c1 : checkUnitRange 90 23 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c2 : checkUnitRange 90 23 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c3 : checkUnitRange 90 23 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c4 : checkUnitRange 90 23 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c5 : checkUnitRange 90 23 11 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c6 : checkUnitRange 90 23 15 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c7 : checkUnitRange 90 23 18 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P1_c8 : checkUnitRange 90 23 27 88 = true := by decide +kernel

theorem solution :
    checkUnit 90 23 6 46 89 = true ∧
    checkUnitRange 90 23 7 7 = true ∧
    checkUnitRange 90 23 8 8 = true ∧
    checkUnitRange 90 23 9 9 = true ∧
    checkUnitRange 90 23 10 10 = true ∧
    checkUnitRange 90 23 11 14 = true ∧
    checkUnitRange 90 23 15 17 = true ∧
    checkUnitRange 90 23 18 26 = true ∧
    checkUnitRange 90 23 27 88 = true :=
  ⟨MinModulusSeven.Cert90.P1_c0, MinModulusSeven.Cert90.P1_c1, MinModulusSeven.Cert90.P1_c2, MinModulusSeven.Cert90.P1_c3, MinModulusSeven.Cert90.P1_c4, MinModulusSeven.Cert90.P1_c5, MinModulusSeven.Cert90.P1_c6, MinModulusSeven.Cert90.P1_c7, MinModulusSeven.Cert90.P1_c8⟩
