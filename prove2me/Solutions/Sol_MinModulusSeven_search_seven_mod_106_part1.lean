import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c0 : checkUnit 106 51 4 17 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c1 : checkUnit 106 51 4 32 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c2 : checkUnit 106 51 4 77 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c3 : checkUnit 106 51 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c4 : checkUnit 106 51 5 23 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c5 : checkUnit 106 51 5 64 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c6 : checkUnit 106 51 6 7 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P1_c7 : checkUnit 106 51 6 42 105 = true := by decide +kernel

theorem solution :
    checkUnit 106 51 4 17 31 = true ∧
    checkUnit 106 51 4 32 76 = true ∧
    checkUnit 106 51 4 77 105 = true ∧
    checkUnit 106 51 5 6 22 = true ∧
    checkUnit 106 51 5 23 63 = true ∧
    checkUnit 106 51 5 64 105 = true ∧
    checkUnit 106 51 6 7 41 = true ∧
    checkUnit 106 51 6 42 105 = true :=
  ⟨MinModulusSeven.Cert106.P1_c0, MinModulusSeven.Cert106.P1_c1, MinModulusSeven.Cert106.P1_c2, MinModulusSeven.Cert106.P1_c3, MinModulusSeven.Cert106.P1_c4, MinModulusSeven.Cert106.P1_c5, MinModulusSeven.Cert106.P1_c6, MinModulusSeven.Cert106.P1_c7⟩
