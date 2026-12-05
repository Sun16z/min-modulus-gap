import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c0 : checkUnitRange 88 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c1 : checkUnit 88 39 3 4 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c2 : checkUnit 88 39 3 23 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c3 : checkUnit 88 39 4 5 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c4 : checkUnit 88 39 4 44 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c5 : checkUnitRange 88 39 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c6 : checkUnitRange 88 39 6 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c7 : checkUnitRange 88 39 8 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P0_c8 : checkUnitRange 88 39 12 86 = true := by decide +kernel

theorem solution :
    checkUnitRange 88 39 2 2 = true ∧
    checkUnit 88 39 3 4 22 = true ∧
    checkUnit 88 39 3 23 87 = true ∧
    checkUnit 88 39 4 5 43 = true ∧
    checkUnit 88 39 4 44 87 = true ∧
    checkUnitRange 88 39 5 5 = true ∧
    checkUnitRange 88 39 6 7 = true ∧
    checkUnitRange 88 39 8 11 = true ∧
    checkUnitRange 88 39 12 86 = true :=
  ⟨MinModulusSeven.Cert88.P0_c0, MinModulusSeven.Cert88.P0_c1, MinModulusSeven.Cert88.P0_c2, MinModulusSeven.Cert88.P0_c3, MinModulusSeven.Cert88.P0_c4, MinModulusSeven.Cert88.P0_c5, MinModulusSeven.Cert88.P0_c6, MinModulusSeven.Cert88.P0_c7, MinModulusSeven.Cert88.P0_c8⟩
