import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c0 : checkUnitRange 108 35 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c1 : checkUnit 108 35 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c2 : checkUnit 108 35 3 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c3 : checkUnit 108 35 3 14 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c4 : checkUnit 108 35 3 19 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c5 : checkUnit 108 35 3 26 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P0_c6 : checkUnit 108 35 3 34 47 = true := by decide +kernel

theorem solution :
    checkUnitRange 108 35 2 2 = true ∧
    checkUnit 108 35 3 4 9 = true ∧
    checkUnit 108 35 3 10 13 = true ∧
    checkUnit 108 35 3 14 18 = true ∧
    checkUnit 108 35 3 19 25 = true ∧
    checkUnit 108 35 3 26 33 = true ∧
    checkUnit 108 35 3 34 47 = true :=
  ⟨MinModulusSeven.Cert108.P0_c0, MinModulusSeven.Cert108.P0_c1, MinModulusSeven.Cert108.P0_c2, MinModulusSeven.Cert108.P0_c3, MinModulusSeven.Cert108.P0_c4, MinModulusSeven.Cert108.P0_c5, MinModulusSeven.Cert108.P0_c6⟩
