import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c0 : checkUnit 120 31 10 11 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c1 : checkUnit 120 31 10 23 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c2 : checkUnit 120 31 10 34 57 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c3 : checkUnit 120 31 10 58 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c4 : checkUnit 120 31 11 12 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P9_c5 : checkUnit 120 31 11 31 119 = true := by decide +kernel

theorem solution :
    checkUnit 120 31 10 11 22 = true ∧
    checkUnit 120 31 10 23 33 = true ∧
    checkUnit 120 31 10 34 57 = true ∧
    checkUnit 120 31 10 58 119 = true ∧
    checkUnit 120 31 11 12 30 = true ∧
    checkUnit 120 31 11 31 119 = true :=
  ⟨MinModulusSeven.Cert120.P9_c0, MinModulusSeven.Cert120.P9_c1, MinModulusSeven.Cert120.P9_c2, MinModulusSeven.Cert120.P9_c3, MinModulusSeven.Cert120.P9_c4, MinModulusSeven.Cert120.P9_c5⟩
