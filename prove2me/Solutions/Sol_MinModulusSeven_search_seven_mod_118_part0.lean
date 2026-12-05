import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c0 : checkUnitRange 118 57 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c1 : checkUnit 118 57 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c2 : checkUnit 118 57 3 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c3 : checkUnit 118 57 3 11 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c4 : checkUnit 118 57 3 14 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c5 : checkUnit 118 57 3 17 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P0_c6 : checkUnit 118 57 3 21 25 = true := by decide +kernel

theorem solution :
    checkUnitRange 118 57 2 2 = true ∧
    checkUnit 118 57 3 4 8 = true ∧
    checkUnit 118 57 3 9 10 = true ∧
    checkUnit 118 57 3 11 13 = true ∧
    checkUnit 118 57 3 14 16 = true ∧
    checkUnit 118 57 3 17 20 = true ∧
    checkUnit 118 57 3 21 25 = true :=
  ⟨MinModulusSeven.Cert118.P0_c0, MinModulusSeven.Cert118.P0_c1, MinModulusSeven.Cert118.P0_c2, MinModulusSeven.Cert118.P0_c3, MinModulusSeven.Cert118.P0_c4, MinModulusSeven.Cert118.P0_c5, MinModulusSeven.Cert118.P0_c6⟩
