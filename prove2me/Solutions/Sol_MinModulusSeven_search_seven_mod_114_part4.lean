import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c0 : checkUnit 114 35 6 40 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c1 : checkUnit 114 35 6 69 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c2 : checkUnit 114 35 7 8 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c3 : checkUnit 114 35 7 19 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c4 : checkUnit 114 35 7 38 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P4_c5 : checkUnit 114 35 8 9 27 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 6 40 68 = true ∧
    checkUnit 114 35 6 69 113 = true ∧
    checkUnit 114 35 7 8 18 = true ∧
    checkUnit 114 35 7 19 37 = true ∧
    checkUnit 114 35 7 38 113 = true ∧
    checkUnit 114 35 8 9 27 = true :=
  ⟨MinModulusSeven.Cert114.P4_c0, MinModulusSeven.Cert114.P4_c1, MinModulusSeven.Cert114.P4_c2, MinModulusSeven.Cert114.P4_c3, MinModulusSeven.Cert114.P4_c4, MinModulusSeven.Cert114.P4_c5⟩
