import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c0 : checkUnitRange 92 43 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c1 : checkUnit 92 43 3 4 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c2 : checkUnit 92 43 3 19 48 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c3 : checkUnit 92 43 3 49 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c4 : checkUnit 92 43 4 5 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c5 : checkUnit 92 43 4 29 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c6 : checkUnitRange 92 43 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P0_c7 : checkUnitRange 92 43 6 6 = true := by decide +kernel

theorem solution :
    checkUnitRange 92 43 2 2 = true ∧
    checkUnit 92 43 3 4 18 = true ∧
    checkUnit 92 43 3 19 48 = true ∧
    checkUnit 92 43 3 49 91 = true ∧
    checkUnit 92 43 4 5 28 = true ∧
    checkUnit 92 43 4 29 91 = true ∧
    checkUnitRange 92 43 5 5 = true ∧
    checkUnitRange 92 43 6 6 = true :=
  ⟨MinModulusSeven.Cert92.P0_c0, MinModulusSeven.Cert92.P0_c1, MinModulusSeven.Cert92.P0_c2, MinModulusSeven.Cert92.P0_c3, MinModulusSeven.Cert92.P0_c4, MinModulusSeven.Cert92.P0_c5, MinModulusSeven.Cert92.P0_c6, MinModulusSeven.Cert92.P0_c7⟩
