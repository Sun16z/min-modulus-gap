import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c0 : checkUnit 120 31 8 39 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c1 : checkUnit 120 31 8 62 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c2 : checkUnit 120 31 9 10 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c3 : checkUnit 120 31 9 16 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c4 : checkUnit 120 31 9 25 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c5 : checkUnit 120 31 9 36 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P8_c6 : checkUnit 120 31 9 64 119 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 8 39 61 = true ∧
    checkUnit 120 31 8 62 119 = true ∧
    checkUnit 120 31 9 10 15 = true ∧
    checkUnit 120 31 9 16 24 = true ∧
    checkUnit 120 31 9 25 35 = true ∧
    checkUnit 120 31 9 36 63 = true ∧
    checkUnit 120 31 9 64 119 = true :=
  ⟨MinModulusSeven.Cert120.P8_c0, MinModulusSeven.Cert120.P8_c1, MinModulusSeven.Cert120.P8_c2, MinModulusSeven.Cert120.P8_c3, MinModulusSeven.Cert120.P8_c4, MinModulusSeven.Cert120.P8_c5, MinModulusSeven.Cert120.P8_c6⟩
