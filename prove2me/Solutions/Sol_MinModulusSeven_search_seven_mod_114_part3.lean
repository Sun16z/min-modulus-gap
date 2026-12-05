import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c0 : checkUnit 114 35 5 21 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c1 : checkUnit 114 35 5 30 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c2 : checkUnit 114 35 5 44 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c3 : checkUnit 114 35 5 90 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c4 : checkUnit 114 35 6 7 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c5 : checkUnit 114 35 6 18 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P3_c6 : checkUnit 114 35 6 28 39 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 5 21 29 = true ∧
    checkUnit 114 35 5 30 43 = true ∧
    checkUnit 114 35 5 44 89 = true ∧
    checkUnit 114 35 5 90 113 = true ∧
    checkUnit 114 35 6 7 17 = true ∧
    checkUnit 114 35 6 18 27 = true ∧
    checkUnit 114 35 6 28 39 = true :=
  ⟨MinModulusSeven.Cert114.P3_c0, MinModulusSeven.Cert114.P3_c1, MinModulusSeven.Cert114.P3_c2, MinModulusSeven.Cert114.P3_c3, MinModulusSeven.Cert114.P3_c4, MinModulusSeven.Cert114.P3_c5, MinModulusSeven.Cert114.P3_c6⟩
