import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c0 : checkUnitRange 94 45 7 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c1 : checkUnitRange 94 45 9 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c2 : checkUnitRange 94 45 23 92 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c3 : checkRoot 94 2 3 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c4 : checkRoot 94 2 30 93 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert94.P1_c5 : checkRoot 94 47 48 93 = true := by decide +kernel

theorem solution :
    checkUnitRange 94 45 7 8 = true ∧
    checkUnitRange 94 45 9 22 = true ∧
    checkUnitRange 94 45 23 92 = true ∧
    checkRoot 94 2 3 29 = true ∧
    checkRoot 94 2 30 93 = true ∧
    checkRoot 94 47 48 93 = true :=
  ⟨MinModulusSeven.Cert94.P1_c0, MinModulusSeven.Cert94.P1_c1, MinModulusSeven.Cert94.P1_c2, MinModulusSeven.Cert94.P1_c3, MinModulusSeven.Cert94.P1_c4, MinModulusSeven.Cert94.P1_c5⟩
