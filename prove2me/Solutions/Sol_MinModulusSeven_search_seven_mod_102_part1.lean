import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c0 : checkUnit 102 31 4 16 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c1 : checkUnit 102 31 4 30 73 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c2 : checkUnit 102 31 4 74 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c3 : checkUnit 102 31 5 6 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c4 : checkUnit 102 31 5 21 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c5 : checkUnit 102 31 5 44 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P1_c6 : checkUnit 102 31 6 7 26 = true := by decide +kernel

theorem solution :
    checkUnit 102 31 4 16 29 = true ∧
    checkUnit 102 31 4 30 73 = true ∧
    checkUnit 102 31 4 74 101 = true ∧
    checkUnit 102 31 5 6 20 = true ∧
    checkUnit 102 31 5 21 43 = true ∧
    checkUnit 102 31 5 44 101 = true ∧
    checkUnit 102 31 6 7 26 = true :=
  ⟨MinModulusSeven.Cert102.P1_c0, MinModulusSeven.Cert102.P1_c1, MinModulusSeven.Cert102.P1_c2, MinModulusSeven.Cert102.P1_c3, MinModulusSeven.Cert102.P1_c4, MinModulusSeven.Cert102.P1_c5, MinModulusSeven.Cert102.P1_c6⟩
