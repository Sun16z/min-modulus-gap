import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c0 : checkUnit 96 31 5 6 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c1 : checkUnit 96 31 5 25 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c2 : checkUnit 96 31 6 7 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c3 : checkUnit 96 31 6 33 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c4 : checkUnit 96 31 7 8 73 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c5 : checkUnit 96 31 7 74 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c6 : checkUnitRange 96 31 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P1_c7 : checkUnitRange 96 31 9 9 = true := by decide +kernel

theorem solution :
    checkUnit 96 31 5 6 24 = true ∧
    checkUnit 96 31 5 25 95 = true ∧
    checkUnit 96 31 6 7 32 = true ∧
    checkUnit 96 31 6 33 95 = true ∧
    checkUnit 96 31 7 8 73 = true ∧
    checkUnit 96 31 7 74 95 = true ∧
    checkUnitRange 96 31 8 8 = true ∧
    checkUnitRange 96 31 9 9 = true :=
  ⟨MinModulusSeven.Cert96.P1_c0, MinModulusSeven.Cert96.P1_c1, MinModulusSeven.Cert96.P1_c2, MinModulusSeven.Cert96.P1_c3, MinModulusSeven.Cert96.P1_c4, MinModulusSeven.Cert96.P1_c5, MinModulusSeven.Cert96.P1_c6, MinModulusSeven.Cert96.P1_c7⟩
