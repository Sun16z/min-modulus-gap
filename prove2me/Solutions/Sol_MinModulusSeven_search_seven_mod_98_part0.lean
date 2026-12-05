import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c0 : checkUnitRange 98 41 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c1 : checkUnit 98 41 3 4 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c2 : checkUnit 98 41 3 16 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c3 : checkUnit 98 41 3 30 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c4 : checkUnit 98 41 3 70 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c5 : checkUnit 98 41 4 5 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c6 : checkUnit 98 41 4 23 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P0_c7 : checkUnit 98 41 4 77 97 = true := by decide +kernel

theorem solution :
    checkUnitRange 98 41 2 2 = true ∧
    checkUnit 98 41 3 4 15 = true ∧
    checkUnit 98 41 3 16 29 = true ∧
    checkUnit 98 41 3 30 69 = true ∧
    checkUnit 98 41 3 70 97 = true ∧
    checkUnit 98 41 4 5 22 = true ∧
    checkUnit 98 41 4 23 76 = true ∧
    checkUnit 98 41 4 77 97 = true :=
  ⟨MinModulusSeven.Cert98.P0_c0, MinModulusSeven.Cert98.P0_c1, MinModulusSeven.Cert98.P0_c2, MinModulusSeven.Cert98.P0_c3, MinModulusSeven.Cert98.P0_c4, MinModulusSeven.Cert98.P0_c5, MinModulusSeven.Cert98.P0_c6, MinModulusSeven.Cert98.P0_c7⟩
