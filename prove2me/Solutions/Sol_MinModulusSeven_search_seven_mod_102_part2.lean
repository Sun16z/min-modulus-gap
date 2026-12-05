import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c0 : checkUnit 102 31 6 27 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c1 : checkUnit 102 31 6 70 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c2 : checkUnit 102 31 7 8 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c3 : checkUnit 102 31 7 39 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c4 : checkUnitRange 102 31 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c5 : checkUnit 102 31 9 10 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c6 : checkUnit 102 31 9 69 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P2_c7 : checkUnitRange 102 31 10 10 = true := by decide +kernel

theorem solution :
    checkUnit 102 31 6 27 69 = true ∧
    checkUnit 102 31 6 70 101 = true ∧
    checkUnit 102 31 7 8 38 = true ∧
    checkUnit 102 31 7 39 101 = true ∧
    checkUnitRange 102 31 8 8 = true ∧
    checkUnit 102 31 9 10 68 = true ∧
    checkUnit 102 31 9 69 101 = true ∧
    checkUnitRange 102 31 10 10 = true :=
  ⟨MinModulusSeven.Cert102.P2_c0, MinModulusSeven.Cert102.P2_c1, MinModulusSeven.Cert102.P2_c2, MinModulusSeven.Cert102.P2_c3, MinModulusSeven.Cert102.P2_c4, MinModulusSeven.Cert102.P2_c5, MinModulusSeven.Cert102.P2_c6, MinModulusSeven.Cert102.P2_c7⟩
