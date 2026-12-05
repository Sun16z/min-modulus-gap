import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c0 : checkUnitRange 120 31 20 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c1 : checkUnit 120 31 21 22 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c2 : checkUnit 120 31 21 52 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c3 : checkUnit 120 31 22 23 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c4 : checkUnit 120 31 22 61 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c5 : checkUnitRange 120 31 23 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c6 : checkUnitRange 120 31 24 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P12_c7 : checkUnitRange 120 31 25 25 = true := by decide +kernel

theorem solution :
    checkUnitRange 120 31 20 20 = true ∧
    checkUnit 120 31 21 22 51 = true ∧
    checkUnit 120 31 21 52 119 = true ∧
    checkUnit 120 31 22 23 60 = true ∧
    checkUnit 120 31 22 61 119 = true ∧
    checkUnitRange 120 31 23 23 = true ∧
    checkUnitRange 120 31 24 24 = true ∧
    checkUnitRange 120 31 25 25 = true :=
  ⟨MinModulusSeven.Cert120.P12_c0, MinModulusSeven.Cert120.P12_c1, MinModulusSeven.Cert120.P12_c2, MinModulusSeven.Cert120.P12_c3, MinModulusSeven.Cert120.P12_c4, MinModulusSeven.Cert120.P12_c5, MinModulusSeven.Cert120.P12_c6, MinModulusSeven.Cert120.P12_c7⟩
