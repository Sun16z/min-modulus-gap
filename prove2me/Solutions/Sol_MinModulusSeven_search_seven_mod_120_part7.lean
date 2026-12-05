import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c0 : checkUnit 120 31 7 31 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c1 : checkUnit 120 31 7 43 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c2 : checkUnit 120 31 7 67 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c3 : checkUnit 120 31 8 9 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c4 : checkUnit 120 31 8 17 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P7_c5 : checkUnit 120 31 8 27 38 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 7 31 42 = true ∧
    checkUnit 120 31 7 43 66 = true ∧
    checkUnit 120 31 7 67 119 = true ∧
    checkUnit 120 31 8 9 16 = true ∧
    checkUnit 120 31 8 17 26 = true ∧
    checkUnit 120 31 8 27 38 = true :=
  ⟨MinModulusSeven.Cert120.P7_c0, MinModulusSeven.Cert120.P7_c1, MinModulusSeven.Cert120.P7_c2, MinModulusSeven.Cert120.P7_c3, MinModulusSeven.Cert120.P7_c4, MinModulusSeven.Cert120.P7_c5⟩
