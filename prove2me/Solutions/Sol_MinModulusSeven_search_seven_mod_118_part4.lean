import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c0 : checkUnit 118 57 7 8 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c1 : checkUnit 118 57 7 27 74 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c2 : checkUnit 118 57 7 75 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c3 : checkUnit 118 57 8 9 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c4 : checkUnit 118 57 8 34 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c5 : checkUnit 118 57 9 10 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c6 : checkUnit 118 57 9 68 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P4_c7 : checkUnitRange 118 57 10 10 = true := by decide +kernel

theorem solution :
    checkUnit 118 57 7 8 26 = true ∧
    checkUnit 118 57 7 27 74 = true ∧
    checkUnit 118 57 7 75 117 = true ∧
    checkUnit 118 57 8 9 33 = true ∧
    checkUnit 118 57 8 34 117 = true ∧
    checkUnit 118 57 9 10 67 = true ∧
    checkUnit 118 57 9 68 117 = true ∧
    checkUnitRange 118 57 10 10 = true :=
  ⟨MinModulusSeven.Cert118.P4_c0, MinModulusSeven.Cert118.P4_c1, MinModulusSeven.Cert118.P4_c2, MinModulusSeven.Cert118.P4_c3, MinModulusSeven.Cert118.P4_c4, MinModulusSeven.Cert118.P4_c5, MinModulusSeven.Cert118.P4_c6, MinModulusSeven.Cert118.P4_c7⟩
