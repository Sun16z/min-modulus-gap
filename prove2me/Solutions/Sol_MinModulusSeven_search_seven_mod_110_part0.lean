import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c0 : checkUnitRange 110 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c1 : checkUnit 110 39 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c2 : checkUnit 110 39 3 11 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c3 : checkUnit 110 39 3 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c4 : checkUnit 110 39 3 22 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c5 : checkUnit 110 39 3 30 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P0_c6 : checkUnit 110 39 3 41 61 = true := by decide +kernel

theorem solution :
    checkUnitRange 110 39 2 2 = true ∧
    checkUnit 110 39 3 4 10 = true ∧
    checkUnit 110 39 3 11 15 = true ∧
    checkUnit 110 39 3 16 21 = true ∧
    checkUnit 110 39 3 22 29 = true ∧
    checkUnit 110 39 3 30 40 = true ∧
    checkUnit 110 39 3 41 61 = true :=
  ⟨MinModulusSeven.Cert110.P0_c0, MinModulusSeven.Cert110.P0_c1, MinModulusSeven.Cert110.P0_c2, MinModulusSeven.Cert110.P0_c3, MinModulusSeven.Cert110.P0_c4, MinModulusSeven.Cert110.P0_c5, MinModulusSeven.Cert110.P0_c6⟩
