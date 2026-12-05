import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c0 : checkUnitRange 94 45 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c1 : checkUnit 94 45 3 4 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c2 : checkUnit 94 45 3 18 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c3 : checkUnit 94 45 3 38 93 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c4 : checkUnit 94 45 4 5 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c5 : checkUnit 94 45 4 29 93 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c6 : checkUnit 94 45 5 6 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c7 : checkUnit 94 45 5 59 93 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P0_c8 : checkUnitRange 94 45 6 6 = true := by decide +kernel

theorem solution :
    checkUnitRange 94 45 2 2 = true ∧
    checkUnit 94 45 3 4 17 = true ∧
    checkUnit 94 45 3 18 37 = true ∧
    checkUnit 94 45 3 38 93 = true ∧
    checkUnit 94 45 4 5 28 = true ∧
    checkUnit 94 45 4 29 93 = true ∧
    checkUnit 94 45 5 6 58 = true ∧
    checkUnit 94 45 5 59 93 = true ∧
    checkUnitRange 94 45 6 6 = true :=
  ⟨MinModulusSeven.Cert94.P0_c0, MinModulusSeven.Cert94.P0_c1, MinModulusSeven.Cert94.P0_c2, MinModulusSeven.Cert94.P0_c3, MinModulusSeven.Cert94.P0_c4, MinModulusSeven.Cert94.P0_c5, MinModulusSeven.Cert94.P0_c6, MinModulusSeven.Cert94.P0_c7, MinModulusSeven.Cert94.P0_c8⟩
