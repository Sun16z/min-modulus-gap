import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c0 : checkUnit 118 57 4 12 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c1 : checkUnit 118 57 4 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c2 : checkUnit 118 57 4 22 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c3 : checkUnit 118 57 4 30 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c4 : checkUnit 118 57 4 43 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c5 : checkUnit 118 57 4 67 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P2_c6 : checkUnit 118 57 5 6 12 = true := by decide +kernel

theorem solution :
    checkUnit 118 57 4 12 15 = true ∧
    checkUnit 118 57 4 16 21 = true ∧
    checkUnit 118 57 4 22 29 = true ∧
    checkUnit 118 57 4 30 42 = true ∧
    checkUnit 118 57 4 43 66 = true ∧
    checkUnit 118 57 4 67 117 = true ∧
    checkUnit 118 57 5 6 12 = true :=
  ⟨MinModulusSeven.Cert118.P2_c0, MinModulusSeven.Cert118.P2_c1, MinModulusSeven.Cert118.P2_c2, MinModulusSeven.Cert118.P2_c3, MinModulusSeven.Cert118.P2_c4, MinModulusSeven.Cert118.P2_c5, MinModulusSeven.Cert118.P2_c6⟩
