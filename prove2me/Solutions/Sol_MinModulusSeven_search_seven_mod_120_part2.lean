import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c0 : checkUnit 120 31 3 60 74 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c1 : checkUnit 120 31 3 75 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c2 : checkUnit 120 31 4 5 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c3 : checkUnit 120 31 4 9 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c4 : checkUnit 120 31 4 12 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c5 : checkUnit 120 31 4 15 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P2_c6 : checkUnit 120 31 4 18 21 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 3 60 74 = true ∧
    checkUnit 120 31 3 75 119 = true ∧
    checkUnit 120 31 4 5 8 = true ∧
    checkUnit 120 31 4 9 11 = true ∧
    checkUnit 120 31 4 12 14 = true ∧
    checkUnit 120 31 4 15 17 = true ∧
    checkUnit 120 31 4 18 21 = true :=
  ⟨MinModulusSeven.Cert120.P2_c0, MinModulusSeven.Cert120.P2_c1, MinModulusSeven.Cert120.P2_c2, MinModulusSeven.Cert120.P2_c3, MinModulusSeven.Cert120.P2_c4, MinModulusSeven.Cert120.P2_c5, MinModulusSeven.Cert120.P2_c6⟩
