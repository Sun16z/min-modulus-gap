import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c0 : checkUnit 110 39 7 8 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c1 : checkUnit 110 39 7 31 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c2 : checkUnit 110 39 8 9 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c3 : checkUnit 110 39 8 41 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c4 : checkUnit 110 39 9 10 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c5 : checkUnit 110 39 9 50 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c6 : checkUnit 110 39 10 11 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P3_c7 : checkUnit 110 39 10 72 109 = true := by decide +kernel

theorem solution :
    checkUnit 110 39 7 8 30 = true ∧
    checkUnit 110 39 7 31 109 = true ∧
    checkUnit 110 39 8 9 40 = true ∧
    checkUnit 110 39 8 41 109 = true ∧
    checkUnit 110 39 9 10 49 = true ∧
    checkUnit 110 39 9 50 109 = true ∧
    checkUnit 110 39 10 11 71 = true ∧
    checkUnit 110 39 10 72 109 = true :=
  ⟨MinModulusSeven.Cert110.P3_c0, MinModulusSeven.Cert110.P3_c1, MinModulusSeven.Cert110.P3_c2, MinModulusSeven.Cert110.P3_c3, MinModulusSeven.Cert110.P3_c4, MinModulusSeven.Cert110.P3_c5, MinModulusSeven.Cert110.P3_c6, MinModulusSeven.Cert110.P3_c7⟩
