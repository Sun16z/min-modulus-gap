import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c0 : checkUnitRange 84 23 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c1 : checkUnit 84 23 3 4 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c2 : checkUnit 84 23 3 27 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c3 : checkUnit 84 23 4 5 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c4 : checkUnit 84 23 4 46 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c5 : checkUnitRange 84 23 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c6 : checkUnitRange 84 23 6 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c7 : checkUnitRange 84 23 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P0_c8 : checkUnitRange 84 23 8 9 = true := by decide +kernel

theorem solution :
    checkUnitRange 84 23 2 2 = true ∧
    checkUnit 84 23 3 4 26 = true ∧
    checkUnit 84 23 3 27 83 = true ∧
    checkUnit 84 23 4 5 45 = true ∧
    checkUnit 84 23 4 46 83 = true ∧
    checkUnitRange 84 23 5 5 = true ∧
    checkUnitRange 84 23 6 6 = true ∧
    checkUnitRange 84 23 7 7 = true ∧
    checkUnitRange 84 23 8 9 = true :=
  ⟨MinModulusSeven.Cert84.P0_c0, MinModulusSeven.Cert84.P0_c1, MinModulusSeven.Cert84.P0_c2, MinModulusSeven.Cert84.P0_c3, MinModulusSeven.Cert84.P0_c4, MinModulusSeven.Cert84.P0_c5, MinModulusSeven.Cert84.P0_c6, MinModulusSeven.Cert84.P0_c7, MinModulusSeven.Cert84.P0_c8⟩
