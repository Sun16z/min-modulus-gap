import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c0 : checkUnitRange 114 35 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c1 : checkUnit 114 35 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c2 : checkUnit 114 35 3 9 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c3 : checkUnit 114 35 3 12 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c4 : checkUnit 114 35 3 15 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c5 : checkUnit 114 35 3 19 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P0_c6 : checkUnit 114 35 3 24 29 = true := by decide +kernel

theorem solution :
    checkUnitRange 114 35 2 2 = true ∧
    checkUnit 114 35 3 4 8 = true ∧
    checkUnit 114 35 3 9 11 = true ∧
    checkUnit 114 35 3 12 14 = true ∧
    checkUnit 114 35 3 15 18 = true ∧
    checkUnit 114 35 3 19 23 = true ∧
    checkUnit 114 35 3 24 29 = true :=
  ⟨MinModulusSeven.Cert114.P0_c0, MinModulusSeven.Cert114.P0_c1, MinModulusSeven.Cert114.P0_c2, MinModulusSeven.Cert114.P0_c3, MinModulusSeven.Cert114.P0_c4, MinModulusSeven.Cert114.P0_c5, MinModulusSeven.Cert114.P0_c6⟩
