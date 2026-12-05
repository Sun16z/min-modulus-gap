import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c0 : checkUnitRange 120 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c1 : checkUnit 120 31 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c2 : checkUnit 120 31 3 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c3 : checkUnit 120 31 3 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c4 : checkUnit 120 31 3 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c5 : checkUnit 120 31 3 15 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c6 : checkUnit 120 31 3 17 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P0_c7 : checkUnit 120 31 3 20 22 = true := by decide +kernel

theorem solution :
    checkUnitRange 120 31 2 2 = true ∧
    checkUnit 120 31 3 4 8 = true ∧
    checkUnit 120 31 3 9 10 = true ∧
    checkUnit 120 31 3 11 12 = true ∧
    checkUnit 120 31 3 13 14 = true ∧
    checkUnit 120 31 3 15 16 = true ∧
    checkUnit 120 31 3 17 19 = true ∧
    checkUnit 120 31 3 20 22 = true :=
  ⟨MinModulusSeven.Cert120.P0_c0, MinModulusSeven.Cert120.P0_c1, MinModulusSeven.Cert120.P0_c2, MinModulusSeven.Cert120.P0_c3, MinModulusSeven.Cert120.P0_c4, MinModulusSeven.Cert120.P0_c5, MinModulusSeven.Cert120.P0_c6, MinModulusSeven.Cert120.P0_c7⟩
