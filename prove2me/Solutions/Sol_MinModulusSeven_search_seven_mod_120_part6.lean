import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c0 : checkUnit 120 31 6 38 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c1 : checkUnit 120 31 6 51 78 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c2 : checkUnit 120 31 6 79 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c3 : checkUnit 120 31 7 8 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c4 : checkUnit 120 31 7 15 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P6_c5 : checkUnit 120 31 7 22 30 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 6 38 50 = true ∧
    checkUnit 120 31 6 51 78 = true ∧
    checkUnit 120 31 6 79 119 = true ∧
    checkUnit 120 31 7 8 14 = true ∧
    checkUnit 120 31 7 15 21 = true ∧
    checkUnit 120 31 7 22 30 = true :=
  ⟨MinModulusSeven.Cert120.P6_c0, MinModulusSeven.Cert120.P6_c1, MinModulusSeven.Cert120.P6_c2, MinModulusSeven.Cert120.P6_c3, MinModulusSeven.Cert120.P6_c4, MinModulusSeven.Cert120.P6_c5⟩
