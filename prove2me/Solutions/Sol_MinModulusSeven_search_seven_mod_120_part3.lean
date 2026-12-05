import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c0 : checkUnit 120 31 4 22 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c1 : checkUnit 120 31 4 28 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c2 : checkUnit 120 31 4 34 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c3 : checkUnit 120 31 4 41 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c4 : checkUnit 120 31 4 56 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c5 : checkUnit 120 31 4 78 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P3_c6 : checkUnit 120 31 5 6 10 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 4 22 27 = true ∧
    checkUnit 120 31 4 28 33 = true ∧
    checkUnit 120 31 4 34 40 = true ∧
    checkUnit 120 31 4 41 55 = true ∧
    checkUnit 120 31 4 56 77 = true ∧
    checkUnit 120 31 4 78 119 = true ∧
    checkUnit 120 31 5 6 10 = true :=
  ⟨MinModulusSeven.Cert120.P3_c0, MinModulusSeven.Cert120.P3_c1, MinModulusSeven.Cert120.P3_c2, MinModulusSeven.Cert120.P3_c3, MinModulusSeven.Cert120.P3_c4, MinModulusSeven.Cert120.P3_c5, MinModulusSeven.Cert120.P3_c6⟩
