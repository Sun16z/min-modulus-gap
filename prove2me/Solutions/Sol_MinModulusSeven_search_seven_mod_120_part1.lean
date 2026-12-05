import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c0 : checkUnit 120 31 3 23 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c1 : checkUnit 120 31 3 26 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c2 : checkUnit 120 31 3 30 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c3 : checkUnit 120 31 3 35 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c4 : checkUnit 120 31 3 40 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P1_c5 : checkUnit 120 31 3 47 59 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 3 23 25 = true ∧
    checkUnit 120 31 3 26 29 = true ∧
    checkUnit 120 31 3 30 34 = true ∧
    checkUnit 120 31 3 35 39 = true ∧
    checkUnit 120 31 3 40 46 = true ∧
    checkUnit 120 31 3 47 59 = true :=
  ⟨MinModulusSeven.Cert120.P1_c0, MinModulusSeven.Cert120.P1_c1, MinModulusSeven.Cert120.P1_c2, MinModulusSeven.Cert120.P1_c3, MinModulusSeven.Cert120.P1_c4, MinModulusSeven.Cert120.P1_c5⟩
