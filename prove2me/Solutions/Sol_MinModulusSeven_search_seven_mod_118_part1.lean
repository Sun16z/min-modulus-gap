import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c0 : checkUnit 118 57 3 26 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c1 : checkUnit 118 57 3 31 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c2 : checkUnit 118 57 3 37 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c3 : checkUnit 118 57 3 44 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c4 : checkUnit 118 57 3 59 81 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c5 : checkUnit 118 57 3 82 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P1_c6 : checkUnit 118 57 4 5 11 = true := by decide +kernel

theorem solution :
    checkUnit 118 57 3 26 30 = true ∧
    checkUnit 118 57 3 31 36 = true ∧
    checkUnit 118 57 3 37 43 = true ∧
    checkUnit 118 57 3 44 58 = true ∧
    checkUnit 118 57 3 59 81 = true ∧
    checkUnit 118 57 3 82 117 = true ∧
    checkUnit 118 57 4 5 11 = true :=
  ⟨MinModulusSeven.Cert118.P1_c0, MinModulusSeven.Cert118.P1_c1, MinModulusSeven.Cert118.P1_c2, MinModulusSeven.Cert118.P1_c3, MinModulusSeven.Cert118.P1_c4, MinModulusSeven.Cert118.P1_c5, MinModulusSeven.Cert118.P1_c6⟩
