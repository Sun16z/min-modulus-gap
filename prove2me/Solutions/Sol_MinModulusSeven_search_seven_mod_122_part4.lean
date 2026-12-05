import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c0 : checkUnit 122 59 5 29 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c1 : checkUnit 122 59 5 43 70 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c2 : checkUnit 122 59 5 71 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c3 : checkUnit 122 59 6 7 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c4 : checkUnit 122 59 6 19 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c5 : checkUnit 122 59 6 33 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P4_c6 : checkUnit 122 59 6 62 121 = true := by decide +kernel

theorem solution :
    checkUnit 122 59 5 29 42 = true ∧
    checkUnit 122 59 5 43 70 = true ∧
    checkUnit 122 59 5 71 121 = true ∧
    checkUnit 122 59 6 7 18 = true ∧
    checkUnit 122 59 6 19 32 = true ∧
    checkUnit 122 59 6 33 61 = true ∧
    checkUnit 122 59 6 62 121 = true :=
  ⟨MinModulusSeven.Cert122.P4_c0, MinModulusSeven.Cert122.P4_c1, MinModulusSeven.Cert122.P4_c2, MinModulusSeven.Cert122.P4_c3, MinModulusSeven.Cert122.P4_c4, MinModulusSeven.Cert122.P4_c5, MinModulusSeven.Cert122.P4_c6⟩
