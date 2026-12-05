import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c0 : checkUnit 120 31 12 13 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c1 : checkUnit 120 31 12 30 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c2 : checkUnit 120 31 12 70 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c3 : checkUnit 120 31 13 14 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c4 : checkUnit 120 31 13 34 74 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c5 : checkUnit 120 31 13 75 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c6 : checkUnit 120 31 14 15 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P10_c7 : checkUnit 120 31 14 44 119 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 12 13 29 = true ∧
    checkUnit 120 31 12 30 69 = true ∧
    checkUnit 120 31 12 70 119 = true ∧
    checkUnit 120 31 13 14 33 = true ∧
    checkUnit 120 31 13 34 74 = true ∧
    checkUnit 120 31 13 75 119 = true ∧
    checkUnit 120 31 14 15 43 = true ∧
    checkUnit 120 31 14 44 119 = true :=
  ⟨MinModulusSeven.Cert120.P10_c0, MinModulusSeven.Cert120.P10_c1, MinModulusSeven.Cert120.P10_c2, MinModulusSeven.Cert120.P10_c3, MinModulusSeven.Cert120.P10_c4, MinModulusSeven.Cert120.P10_c5, MinModulusSeven.Cert120.P10_c6, MinModulusSeven.Cert120.P10_c7⟩
