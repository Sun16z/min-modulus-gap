import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c0 : checkUnit 122 59 4 33 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c1 : checkUnit 122 59 4 43 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c2 : checkUnit 122 59 4 62 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c3 : checkUnit 122 59 5 6 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c4 : checkUnit 122 59 5 12 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P3_c5 : checkUnit 122 59 5 21 28 = true := by decide +kernel

theorem solution :
    checkUnit 122 59 4 33 42 = true ∧
    checkUnit 122 59 4 43 61 = true ∧
    checkUnit 122 59 4 62 121 = true ∧
    checkUnit 122 59 5 6 11 = true ∧
    checkUnit 122 59 5 12 20 = true ∧
    checkUnit 122 59 5 21 28 = true :=
  ⟨MinModulusSeven.Cert122.P3_c0, MinModulusSeven.Cert122.P3_c1, MinModulusSeven.Cert122.P3_c2, MinModulusSeven.Cert122.P3_c3, MinModulusSeven.Cert122.P3_c4, MinModulusSeven.Cert122.P3_c5⟩
