import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c0 : checkUnit 100 39 4 44 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c1 : checkUnit 100 39 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c2 : checkUnit 100 39 5 23 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c3 : checkUnit 100 39 5 65 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c4 : checkUnit 100 39 6 7 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c5 : checkUnit 100 39 6 37 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c6 : checkUnitRange 100 39 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P1_c7 : checkUnitRange 100 39 8 8 = true := by decide +kernel

theorem solution :
    checkUnit 100 39 4 44 99 = true ∧
    checkUnit 100 39 5 6 22 = true ∧
    checkUnit 100 39 5 23 64 = true ∧
    checkUnit 100 39 5 65 99 = true ∧
    checkUnit 100 39 6 7 36 = true ∧
    checkUnit 100 39 6 37 99 = true ∧
    checkUnitRange 100 39 7 7 = true ∧
    checkUnitRange 100 39 8 8 = true :=
  ⟨MinModulusSeven.Cert100.P1_c0, MinModulusSeven.Cert100.P1_c1, MinModulusSeven.Cert100.P1_c2, MinModulusSeven.Cert100.P1_c3, MinModulusSeven.Cert100.P1_c4, MinModulusSeven.Cert100.P1_c5, MinModulusSeven.Cert100.P1_c6, MinModulusSeven.Cert100.P1_c7⟩
