import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c0 : checkUnit 108 35 6 34 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c1 : checkUnit 108 35 6 70 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c2 : checkUnit 108 35 7 8 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c3 : checkUnit 108 35 7 27 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c4 : checkUnit 108 35 8 9 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c5 : checkUnit 108 35 8 38 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P3_c6 : checkUnit 108 35 9 10 24 = true := by decide +kernel

theorem solution :
    checkUnit 108 35 6 34 69 = true ∧
    checkUnit 108 35 6 70 107 = true ∧
    checkUnit 108 35 7 8 26 = true ∧
    checkUnit 108 35 7 27 107 = true ∧
    checkUnit 108 35 8 9 37 = true ∧
    checkUnit 108 35 8 38 107 = true ∧
    checkUnit 108 35 9 10 24 = true :=
  ⟨MinModulusSeven.Cert108.P3_c0, MinModulusSeven.Cert108.P3_c1, MinModulusSeven.Cert108.P3_c2, MinModulusSeven.Cert108.P3_c3, MinModulusSeven.Cert108.P3_c4, MinModulusSeven.Cert108.P3_c5, MinModulusSeven.Cert108.P3_c6⟩
