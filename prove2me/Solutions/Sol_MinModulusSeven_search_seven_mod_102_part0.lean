import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c0 : checkUnitRange 102 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c1 : checkUnit 102 31 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c2 : checkUnit 102 31 3 12 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c3 : checkUnit 102 31 3 19 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c4 : checkUnit 102 31 3 30 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c5 : checkUnit 102 31 3 51 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P0_c6 : checkUnit 102 31 4 5 15 = true := by decide +kernel

theorem solution :
    checkUnitRange 102 31 2 2 = true ∧
    checkUnit 102 31 3 4 11 = true ∧
    checkUnit 102 31 3 12 18 = true ∧
    checkUnit 102 31 3 19 29 = true ∧
    checkUnit 102 31 3 30 50 = true ∧
    checkUnit 102 31 3 51 101 = true ∧
    checkUnit 102 31 4 5 15 = true :=
  ⟨MinModulusSeven.Cert102.P0_c0, MinModulusSeven.Cert102.P0_c1, MinModulusSeven.Cert102.P0_c2, MinModulusSeven.Cert102.P0_c3, MinModulusSeven.Cert102.P0_c4, MinModulusSeven.Cert102.P0_c5, MinModulusSeven.Cert102.P0_c6⟩
