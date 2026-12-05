import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c0 : checkUnit 110 39 3 62 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c1 : checkUnit 110 39 4 5 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c2 : checkUnit 110 39 4 14 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c3 : checkUnit 110 39 4 23 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c4 : checkUnit 110 39 4 36 70 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c5 : checkUnit 110 39 4 71 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P1_c6 : checkUnit 110 39 5 6 14 = true := by decide +kernel

theorem solution :
    checkUnit 110 39 3 62 109 = true ∧
    checkUnit 110 39 4 5 13 = true ∧
    checkUnit 110 39 4 14 22 = true ∧
    checkUnit 110 39 4 23 35 = true ∧
    checkUnit 110 39 4 36 70 = true ∧
    checkUnit 110 39 4 71 109 = true ∧
    checkUnit 110 39 5 6 14 = true :=
  ⟨MinModulusSeven.Cert110.P1_c0, MinModulusSeven.Cert110.P1_c1, MinModulusSeven.Cert110.P1_c2, MinModulusSeven.Cert110.P1_c3, MinModulusSeven.Cert110.P1_c4, MinModulusSeven.Cert110.P1_c5, MinModulusSeven.Cert110.P1_c6⟩
