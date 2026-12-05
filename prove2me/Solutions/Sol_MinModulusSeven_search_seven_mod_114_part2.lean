import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c0 : checkUnit 114 35 4 15 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c1 : checkUnit 114 35 4 21 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c2 : checkUnit 114 35 4 30 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c3 : checkUnit 114 35 4 42 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c4 : checkUnit 114 35 4 69 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c5 : checkUnit 114 35 5 6 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P2_c6 : checkUnit 114 35 5 12 20 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 4 15 20 = true ∧
    checkUnit 114 35 4 21 29 = true ∧
    checkUnit 114 35 4 30 41 = true ∧
    checkUnit 114 35 4 42 68 = true ∧
    checkUnit 114 35 4 69 113 = true ∧
    checkUnit 114 35 5 6 11 = true ∧
    checkUnit 114 35 5 12 20 = true :=
  ⟨MinModulusSeven.Cert114.P2_c0, MinModulusSeven.Cert114.P2_c1, MinModulusSeven.Cert114.P2_c2, MinModulusSeven.Cert114.P2_c3, MinModulusSeven.Cert114.P2_c4, MinModulusSeven.Cert114.P2_c5, MinModulusSeven.Cert114.P2_c6⟩
