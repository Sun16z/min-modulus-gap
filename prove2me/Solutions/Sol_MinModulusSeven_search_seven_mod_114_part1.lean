import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c0 : checkUnit 114 35 3 30 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c1 : checkUnit 114 35 3 37 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c2 : checkUnit 114 35 3 47 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c3 : checkUnit 114 35 3 64 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c4 : checkUnit 114 35 4 5 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P1_c5 : checkUnit 114 35 4 10 14 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 3 30 36 = true ∧
    checkUnit 114 35 3 37 46 = true ∧
    checkUnit 114 35 3 47 63 = true ∧
    checkUnit 114 35 3 64 113 = true ∧
    checkUnit 114 35 4 5 9 = true ∧
    checkUnit 114 35 4 10 14 = true :=
  ⟨MinModulusSeven.Cert114.P1_c0, MinModulusSeven.Cert114.P1_c1, MinModulusSeven.Cert114.P1_c2, MinModulusSeven.Cert114.P1_c3, MinModulusSeven.Cert114.P1_c4, MinModulusSeven.Cert114.P1_c5⟩
