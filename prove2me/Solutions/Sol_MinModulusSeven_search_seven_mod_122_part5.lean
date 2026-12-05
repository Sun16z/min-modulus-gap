import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c0 : checkUnit 122 59 7 8 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c1 : checkUnit 122 59 7 25 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c2 : checkUnit 122 59 7 52 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c3 : checkUnit 122 59 8 9 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c4 : checkUnit 122 59 8 30 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c5 : checkUnit 122 59 9 10 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert122.P5_c6 : checkUnit 122 59 9 48 121 = true := by decide +kernel

theorem solution :
    checkUnit 122 59 7 8 24 = true ∧
    checkUnit 122 59 7 25 51 = true ∧
    checkUnit 122 59 7 52 121 = true ∧
    checkUnit 122 59 8 9 29 = true ∧
    checkUnit 122 59 8 30 121 = true ∧
    checkUnit 122 59 9 10 47 = true ∧
    checkUnit 122 59 9 48 121 = true :=
  ⟨MinModulusSeven.Cert122.P5_c0, MinModulusSeven.Cert122.P5_c1, MinModulusSeven.Cert122.P5_c2, MinModulusSeven.Cert122.P5_c3, MinModulusSeven.Cert122.P5_c4, MinModulusSeven.Cert122.P5_c5, MinModulusSeven.Cert122.P5_c6⟩
