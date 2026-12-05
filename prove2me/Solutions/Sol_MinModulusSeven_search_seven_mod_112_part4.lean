import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c0 : checkUnit 112 47 8 28 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c1 : checkUnit 112 47 8 78 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c2 : checkUnit 112 47 9 10 56 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c3 : checkUnit 112 47 9 57 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c4 : checkUnitRange 112 47 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c5 : checkUnitRange 112 47 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c6 : checkUnitRange 112 47 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P4_c7 : checkUnitRange 112 47 15 20 = true := by decide +kernel

theorem solution :
    checkUnit 112 47 8 28 77 = true ∧
    checkUnit 112 47 8 78 111 = true ∧
    checkUnit 112 47 9 10 56 = true ∧
    checkUnit 112 47 9 57 111 = true ∧
    checkUnitRange 112 47 10 10 = true ∧
    checkUnitRange 112 47 11 12 = true ∧
    checkUnitRange 112 47 13 14 = true ∧
    checkUnitRange 112 47 15 20 = true :=
  ⟨MinModulusSeven.Cert112.P4_c0, MinModulusSeven.Cert112.P4_c1, MinModulusSeven.Cert112.P4_c2, MinModulusSeven.Cert112.P4_c3, MinModulusSeven.Cert112.P4_c4, MinModulusSeven.Cert112.P4_c5, MinModulusSeven.Cert112.P4_c6, MinModulusSeven.Cert112.P4_c7⟩
