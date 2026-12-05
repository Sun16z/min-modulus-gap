import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c0 : checkUnitRange 106 51 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c1 : checkUnit 106 51 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c2 : checkUnit 106 51 3 12 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c3 : checkUnit 106 51 3 18 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c4 : checkUnit 106 51 3 27 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c5 : checkUnit 106 51 3 38 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c6 : checkUnit 106 51 3 67 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P0_c7 : checkUnit 106 51 4 5 16 = true := by decide +kernel

theorem solution :
    checkUnitRange 106 51 2 2 = true ∧
    checkUnit 106 51 3 4 11 = true ∧
    checkUnit 106 51 3 12 17 = true ∧
    checkUnit 106 51 3 18 26 = true ∧
    checkUnit 106 51 3 27 37 = true ∧
    checkUnit 106 51 3 38 66 = true ∧
    checkUnit 106 51 3 67 105 = true ∧
    checkUnit 106 51 4 5 16 = true :=
  ⟨MinModulusSeven.Cert106.P0_c0, MinModulusSeven.Cert106.P0_c1, MinModulusSeven.Cert106.P0_c2, MinModulusSeven.Cert106.P0_c3, MinModulusSeven.Cert106.P0_c4, MinModulusSeven.Cert106.P0_c5, MinModulusSeven.Cert106.P0_c6, MinModulusSeven.Cert106.P0_c7⟩
