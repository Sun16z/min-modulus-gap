import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c0 : checkUnit 120 31 15 16 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c1 : checkUnit 120 31 15 33 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c2 : checkUnit 120 31 15 53 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c3 : checkUnit 120 31 16 17 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c4 : checkUnit 120 31 16 36 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c5 : checkUnitRange 120 31 17 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c6 : checkUnit 120 31 19 20 80 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P11_c7 : checkUnit 120 31 19 81 119 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 15 16 32 = true ∧
    checkUnit 120 31 15 33 52 = true ∧
    checkUnit 120 31 15 53 119 = true ∧
    checkUnit 120 31 16 17 35 = true ∧
    checkUnit 120 31 16 36 119 = true ∧
    checkUnitRange 120 31 17 18 = true ∧
    checkUnit 120 31 19 20 80 = true ∧
    checkUnit 120 31 19 81 119 = true :=
  ⟨MinModulusSeven.Cert120.P11_c0, MinModulusSeven.Cert120.P11_c1, MinModulusSeven.Cert120.P11_c2, MinModulusSeven.Cert120.P11_c3, MinModulusSeven.Cert120.P11_c4, MinModulusSeven.Cert120.P11_c5, MinModulusSeven.Cert120.P11_c6, MinModulusSeven.Cert120.P11_c7⟩
