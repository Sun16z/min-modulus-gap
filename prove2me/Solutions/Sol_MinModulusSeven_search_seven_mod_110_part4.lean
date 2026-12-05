import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c0 : checkUnit 110 39 11 12 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c1 : checkUnit 110 39 11 46 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c2 : checkUnitRange 110 39 12 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c3 : checkUnitRange 110 39 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c4 : checkUnitRange 110 39 15 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c5 : checkUnitRange 110 39 19 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c6 : checkUnitRange 110 39 26 108 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P4_c7 : checkRoot 110 2 3 11 = true := by decide +kernel

theorem solution :
    checkUnit 110 39 11 12 45 = true ∧
    checkUnit 110 39 11 46 109 = true ∧
    checkUnitRange 110 39 12 12 = true ∧
    checkUnitRange 110 39 13 14 = true ∧
    checkUnitRange 110 39 15 18 = true ∧
    checkUnitRange 110 39 19 25 = true ∧
    checkUnitRange 110 39 26 108 = true ∧
    checkRoot 110 2 3 11 = true :=
  ⟨MinModulusSeven.Cert110.P4_c0, MinModulusSeven.Cert110.P4_c1, MinModulusSeven.Cert110.P4_c2, MinModulusSeven.Cert110.P4_c3, MinModulusSeven.Cert110.P4_c4, MinModulusSeven.Cert110.P4_c5, MinModulusSeven.Cert110.P4_c6, MinModulusSeven.Cert110.P4_c7⟩
