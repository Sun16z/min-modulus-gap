import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c0 : checkUnit 120 31 5 11 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c1 : checkUnit 120 31 5 15 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c2 : checkUnit 120 31 5 19 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c3 : checkUnit 120 31 5 25 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c4 : checkUnit 120 31 5 31 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P4_c5 : checkUnit 120 31 5 41 57 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 5 11 14 = true ∧
    checkUnit 120 31 5 15 18 = true ∧
    checkUnit 120 31 5 19 24 = true ∧
    checkUnit 120 31 5 25 30 = true ∧
    checkUnit 120 31 5 31 40 = true ∧
    checkUnit 120 31 5 41 57 = true :=
  ⟨MinModulusSeven.Cert120.P4_c0, MinModulusSeven.Cert120.P4_c1, MinModulusSeven.Cert120.P4_c2, MinModulusSeven.Cert120.P4_c3, MinModulusSeven.Cert120.P4_c4, MinModulusSeven.Cert120.P4_c5⟩
