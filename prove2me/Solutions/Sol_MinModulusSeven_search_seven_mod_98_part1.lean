import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c0 : checkUnit 98 41 5 6 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c1 : checkUnit 98 41 5 35 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c2 : checkUnitRange 98 41 6 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c3 : checkUnit 98 41 7 8 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c4 : checkUnit 98 41 7 67 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c5 : checkUnitRange 98 41 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c6 : checkUnitRange 98 41 9 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert98.P1_c7 : checkUnitRange 98 41 13 24 = true := by decide +kernel

theorem solution :
    checkUnit 98 41 5 6 34 = true ∧
    checkUnit 98 41 5 35 97 = true ∧
    checkUnitRange 98 41 6 6 = true ∧
    checkUnit 98 41 7 8 66 = true ∧
    checkUnit 98 41 7 67 97 = true ∧
    checkUnitRange 98 41 8 8 = true ∧
    checkUnitRange 98 41 9 12 = true ∧
    checkUnitRange 98 41 13 24 = true :=
  ⟨MinModulusSeven.Cert98.P1_c0, MinModulusSeven.Cert98.P1_c1, MinModulusSeven.Cert98.P1_c2, MinModulusSeven.Cert98.P1_c3, MinModulusSeven.Cert98.P1_c4, MinModulusSeven.Cert98.P1_c5, MinModulusSeven.Cert98.P1_c6, MinModulusSeven.Cert98.P1_c7⟩
