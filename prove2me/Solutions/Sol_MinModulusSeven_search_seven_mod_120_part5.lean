import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c0 : checkUnit 120 31 5 58 94 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c1 : checkUnit 120 31 5 95 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c2 : checkUnit 120 31 6 7 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c3 : checkUnit 120 31 6 13 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c4 : checkUnit 120 31 6 18 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c5 : checkUnit 120 31 6 23 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P5_c6 : checkUnit 120 31 6 30 37 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 5 58 94 = true ∧
    checkUnit 120 31 5 95 119 = true ∧
    checkUnit 120 31 6 7 12 = true ∧
    checkUnit 120 31 6 13 17 = true ∧
    checkUnit 120 31 6 18 22 = true ∧
    checkUnit 120 31 6 23 29 = true ∧
    checkUnit 120 31 6 30 37 = true :=
  ⟨MinModulusSeven.Cert120.P5_c0, MinModulusSeven.Cert120.P5_c1, MinModulusSeven.Cert120.P5_c2, MinModulusSeven.Cert120.P5_c3, MinModulusSeven.Cert120.P5_c4, MinModulusSeven.Cert120.P5_c5, MinModulusSeven.Cert120.P5_c6⟩
