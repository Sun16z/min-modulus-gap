import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c0 : checkUnit 122 59 3 23 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c1 : checkUnit 122 59 3 27 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c2 : checkUnit 122 59 3 31 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c3 : checkUnit 122 59 3 36 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c4 : checkUnit 122 59 3 43 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P1_c5 : checkUnit 122 59 3 53 64 = true := by decide +kernel

theorem solution :
    checkUnit 122 59 3 23 26 = true ∧
    checkUnit 122 59 3 27 30 = true ∧
    checkUnit 122 59 3 31 35 = true ∧
    checkUnit 122 59 3 36 42 = true ∧
    checkUnit 122 59 3 43 52 = true ∧
    checkUnit 122 59 3 53 64 = true :=
  ⟨MinModulusSeven.Cert122.P1_c0, MinModulusSeven.Cert122.P1_c1, MinModulusSeven.Cert122.P1_c2, MinModulusSeven.Cert122.P1_c3, MinModulusSeven.Cert122.P1_c4, MinModulusSeven.Cert122.P1_c5⟩
