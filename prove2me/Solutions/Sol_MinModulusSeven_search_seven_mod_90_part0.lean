import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c0 : checkUnitRange 90 23 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c1 : checkUnit 90 23 3 4 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c2 : checkUnit 90 23 3 20 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c3 : checkUnit 90 23 3 52 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c4 : checkUnit 90 23 4 5 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c5 : checkUnit 90 23 4 28 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c6 : checkUnit 90 23 5 6 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c7 : checkUnit 90 23 5 33 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P0_c8 : checkUnit 90 23 6 7 45 = true := by decide +kernel

theorem solution :
    checkUnitRange 90 23 2 2 = true ∧
    checkUnit 90 23 3 4 19 = true ∧
    checkUnit 90 23 3 20 51 = true ∧
    checkUnit 90 23 3 52 89 = true ∧
    checkUnit 90 23 4 5 27 = true ∧
    checkUnit 90 23 4 28 89 = true ∧
    checkUnit 90 23 5 6 32 = true ∧
    checkUnit 90 23 5 33 89 = true ∧
    checkUnit 90 23 6 7 45 = true :=
  ⟨MinModulusSeven.Cert90.P0_c0, MinModulusSeven.Cert90.P0_c1, MinModulusSeven.Cert90.P0_c2, MinModulusSeven.Cert90.P0_c3, MinModulusSeven.Cert90.P0_c4, MinModulusSeven.Cert90.P0_c5, MinModulusSeven.Cert90.P0_c6, MinModulusSeven.Cert90.P0_c7, MinModulusSeven.Cert90.P0_c8⟩
