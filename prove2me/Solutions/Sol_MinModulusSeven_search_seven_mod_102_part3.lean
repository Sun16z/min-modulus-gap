import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c0 : checkUnitRange 102 31 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c1 : checkUnitRange 102 31 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c2 : checkUnitRange 102 31 15 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c3 : checkUnitRange 102 31 17 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c4 : checkUnitRange 102 31 22 100 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c5 : checkRoot 102 2 3 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert102.P3_c6 : checkRoot 102 2 16 31 = true := by decide +kernel

theorem solution :
    checkUnitRange 102 31 11 12 = true ∧
    checkUnitRange 102 31 13 14 = true ∧
    checkUnitRange 102 31 15 16 = true ∧
    checkUnitRange 102 31 17 21 = true ∧
    checkUnitRange 102 31 22 100 = true ∧
    checkRoot 102 2 3 15 = true ∧
    checkRoot 102 2 16 31 = true :=
  ⟨MinModulusSeven.Cert102.P3_c0, MinModulusSeven.Cert102.P3_c1, MinModulusSeven.Cert102.P3_c2, MinModulusSeven.Cert102.P3_c3, MinModulusSeven.Cert102.P3_c4, MinModulusSeven.Cert102.P3_c5, MinModulusSeven.Cert102.P3_c6⟩
