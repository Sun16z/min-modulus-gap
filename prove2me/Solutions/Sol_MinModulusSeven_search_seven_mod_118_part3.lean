import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c0 : checkUnit 118 57 5 13 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c1 : checkUnit 118 57 5 24 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c2 : checkUnit 118 57 5 37 72 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c3 : checkUnit 118 57 5 73 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c4 : checkUnit 118 57 6 7 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c5 : checkUnit 118 57 6 22 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P3_c6 : checkUnit 118 57 6 41 117 = true := by decide +kernel

theorem solution :
    checkUnit 118 57 5 13 23 = true ∧
    checkUnit 118 57 5 24 36 = true ∧
    checkUnit 118 57 5 37 72 = true ∧
    checkUnit 118 57 5 73 117 = true ∧
    checkUnit 118 57 6 7 21 = true ∧
    checkUnit 118 57 6 22 40 = true ∧
    checkUnit 118 57 6 41 117 = true :=
  ⟨MinModulusSeven.Cert118.P3_c0, MinModulusSeven.Cert118.P3_c1, MinModulusSeven.Cert118.P3_c2, MinModulusSeven.Cert118.P3_c3, MinModulusSeven.Cert118.P3_c4, MinModulusSeven.Cert118.P3_c5, MinModulusSeven.Cert118.P3_c6⟩
