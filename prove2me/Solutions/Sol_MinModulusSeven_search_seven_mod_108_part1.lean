import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c0 : checkUnit 108 35 3 48 85 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c1 : checkUnit 108 35 3 86 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c2 : checkUnit 108 35 4 5 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c3 : checkUnit 108 35 4 12 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c4 : checkUnit 108 35 4 19 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c5 : checkUnit 108 35 4 31 54 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P1_c6 : checkUnit 108 35 4 55 107 = true := by decide +kernel

theorem solution :
    checkUnit 108 35 3 48 85 = true ∧
    checkUnit 108 35 3 86 107 = true ∧
    checkUnit 108 35 4 5 11 = true ∧
    checkUnit 108 35 4 12 18 = true ∧
    checkUnit 108 35 4 19 30 = true ∧
    checkUnit 108 35 4 31 54 = true ∧
    checkUnit 108 35 4 55 107 = true :=
  ⟨MinModulusSeven.Cert108.P1_c0, MinModulusSeven.Cert108.P1_c1, MinModulusSeven.Cert108.P1_c2, MinModulusSeven.Cert108.P1_c3, MinModulusSeven.Cert108.P1_c4, MinModulusSeven.Cert108.P1_c5, MinModulusSeven.Cert108.P1_c6⟩
