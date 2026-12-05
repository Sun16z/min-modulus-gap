import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c0 : checkUnit 108 35 9 25 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c1 : checkUnit 108 35 9 72 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c2 : checkUnit 108 35 10 11 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c3 : checkUnit 108 35 10 46 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c4 : checkUnitRange 108 35 11 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c5 : checkUnitRange 108 35 12 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c6 : checkUnitRange 108 35 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P4_c7 : checkUnitRange 108 35 15 15 = true := by decide +kernel

theorem solution :
    checkUnit 108 35 9 25 71 = true ∧
    checkUnit 108 35 9 72 107 = true ∧
    checkUnit 108 35 10 11 45 = true ∧
    checkUnit 108 35 10 46 107 = true ∧
    checkUnitRange 108 35 11 11 = true ∧
    checkUnitRange 108 35 12 12 = true ∧
    checkUnitRange 108 35 13 14 = true ∧
    checkUnitRange 108 35 15 15 = true :=
  ⟨MinModulusSeven.Cert108.P4_c0, MinModulusSeven.Cert108.P4_c1, MinModulusSeven.Cert108.P4_c2, MinModulusSeven.Cert108.P4_c3, MinModulusSeven.Cert108.P4_c4, MinModulusSeven.Cert108.P4_c5, MinModulusSeven.Cert108.P4_c6, MinModulusSeven.Cert108.P4_c7⟩
