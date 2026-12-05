import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c0 : checkUnit 108 35 5 6 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c1 : checkUnit 108 35 5 16 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c2 : checkUnit 108 35 5 27 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c3 : checkUnit 108 35 5 45 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c4 : checkUnit 108 35 6 7 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P2_c5 : checkUnit 108 35 6 19 33 = true := by decide +kernel

theorem solution :
    checkUnit 108 35 5 6 15 = true ∧
    checkUnit 108 35 5 16 26 = true ∧
    checkUnit 108 35 5 27 44 = true ∧
    checkUnit 108 35 5 45 107 = true ∧
    checkUnit 108 35 6 7 18 = true ∧
    checkUnit 108 35 6 19 33 = true :=
  ⟨MinModulusSeven.Cert108.P2_c0, MinModulusSeven.Cert108.P2_c1, MinModulusSeven.Cert108.P2_c2, MinModulusSeven.Cert108.P2_c3, MinModulusSeven.Cert108.P2_c4, MinModulusSeven.Cert108.P2_c5⟩
