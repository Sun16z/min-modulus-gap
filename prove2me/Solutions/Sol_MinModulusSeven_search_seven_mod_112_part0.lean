import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c0 : checkUnitRange 112 47 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c1 : checkUnit 112 47 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c2 : checkUnit 112 47 3 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c3 : checkUnit 112 47 3 14 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c4 : checkUnit 112 47 3 19 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c5 : checkUnit 112 47 3 25 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P0_c6 : checkUnit 112 47 3 32 40 = true := by decide +kernel

theorem solution :
    checkUnitRange 112 47 2 2 = true ∧
    checkUnit 112 47 3 4 9 = true ∧
    checkUnit 112 47 3 10 13 = true ∧
    checkUnit 112 47 3 14 18 = true ∧
    checkUnit 112 47 3 19 24 = true ∧
    checkUnit 112 47 3 25 31 = true ∧
    checkUnit 112 47 3 32 40 = true :=
  ⟨MinModulusSeven.Cert112.P0_c0, MinModulusSeven.Cert112.P0_c1, MinModulusSeven.Cert112.P0_c2, MinModulusSeven.Cert112.P0_c3, MinModulusSeven.Cert112.P0_c4, MinModulusSeven.Cert112.P0_c5, MinModulusSeven.Cert112.P0_c6⟩
