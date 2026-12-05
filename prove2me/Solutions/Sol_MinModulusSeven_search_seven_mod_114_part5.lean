import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c0 : checkUnit 114 35 8 28 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c1 : checkUnit 114 35 8 96 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c2 : checkUnit 114 35 9 10 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c3 : checkUnit 114 35 9 27 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c4 : checkUnit 114 35 9 61 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c5 : checkUnit 114 35 10 11 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c6 : checkUnit 114 35 10 34 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P5_c7 : checkUnitRange 114 35 11 11 = true := by decide +kernel

theorem solution :
    checkUnit 114 35 8 28 95 = true ∧
    checkUnit 114 35 8 96 113 = true ∧
    checkUnit 114 35 9 10 26 = true ∧
    checkUnit 114 35 9 27 60 = true ∧
    checkUnit 114 35 9 61 113 = true ∧
    checkUnit 114 35 10 11 33 = true ∧
    checkUnit 114 35 10 34 113 = true ∧
    checkUnitRange 114 35 11 11 = true :=
  ⟨MinModulusSeven.Cert114.P5_c0, MinModulusSeven.Cert114.P5_c1, MinModulusSeven.Cert114.P5_c2, MinModulusSeven.Cert114.P5_c3, MinModulusSeven.Cert114.P5_c4, MinModulusSeven.Cert114.P5_c5, MinModulusSeven.Cert114.P5_c6, MinModulusSeven.Cert114.P5_c7⟩
