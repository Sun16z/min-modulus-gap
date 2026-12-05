import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c0 : checkUnitRange 100 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c1 : checkUnit 100 39 3 4 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c2 : checkUnit 100 39 3 14 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c3 : checkUnit 100 39 3 24 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c4 : checkUnit 100 39 3 39 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c5 : checkUnit 100 39 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P0_c6 : checkUnit 100 39 4 19 43 = true := by decide +kernel

theorem solution :
    checkUnitRange 100 39 2 2 = true ∧
    checkUnit 100 39 3 4 13 = true ∧
    checkUnit 100 39 3 14 23 = true ∧
    checkUnit 100 39 3 24 38 = true ∧
    checkUnit 100 39 3 39 99 = true ∧
    checkUnit 100 39 4 5 18 = true ∧
    checkUnit 100 39 4 19 43 = true :=
  ⟨MinModulusSeven.Cert100.P0_c0, MinModulusSeven.Cert100.P0_c1, MinModulusSeven.Cert100.P0_c2, MinModulusSeven.Cert100.P0_c3, MinModulusSeven.Cert100.P0_c4, MinModulusSeven.Cert100.P0_c5, MinModulusSeven.Cert100.P0_c6⟩
