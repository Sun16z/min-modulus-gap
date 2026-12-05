import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c0 : checkUnitRange 96 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c1 : checkUnit 96 31 3 4 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c2 : checkUnit 96 31 3 15 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c3 : checkUnit 96 31 3 27 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c4 : checkUnit 96 31 3 54 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c5 : checkUnit 96 31 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c6 : checkUnit 96 31 4 19 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P0_c7 : checkUnit 96 31 4 47 95 = true := by decide +kernel

theorem solution :
    checkUnitRange 96 31 2 2 = true ∧
    checkUnit 96 31 3 4 14 = true ∧
    checkUnit 96 31 3 15 26 = true ∧
    checkUnit 96 31 3 27 53 = true ∧
    checkUnit 96 31 3 54 95 = true ∧
    checkUnit 96 31 4 5 18 = true ∧
    checkUnit 96 31 4 19 46 = true ∧
    checkUnit 96 31 4 47 95 = true :=
  ⟨MinModulusSeven.Cert96.P0_c0, MinModulusSeven.Cert96.P0_c1, MinModulusSeven.Cert96.P0_c2, MinModulusSeven.Cert96.P0_c3, MinModulusSeven.Cert96.P0_c4, MinModulusSeven.Cert96.P0_c5, MinModulusSeven.Cert96.P0_c6, MinModulusSeven.Cert96.P0_c7⟩
