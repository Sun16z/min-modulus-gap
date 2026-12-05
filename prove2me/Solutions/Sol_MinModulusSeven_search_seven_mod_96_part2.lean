import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c0 : checkUnitRange 96 31 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c1 : checkUnitRange 96 31 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c2 : checkUnitRange 96 31 13 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c3 : checkUnitRange 96 31 17 94 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c4 : checkRoot 96 2 3 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c5 : checkRoot 96 2 18 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c6 : checkRoot 96 2 48 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P2_c7 : checkRoot 96 3 4 95 = true := by decide +kernel

theorem solution :
    checkUnitRange 96 31 10 10 = true ∧
    checkUnitRange 96 31 11 12 = true ∧
    checkUnitRange 96 31 13 16 = true ∧
    checkUnitRange 96 31 17 94 = true ∧
    checkRoot 96 2 3 17 = true ∧
    checkRoot 96 2 18 47 = true ∧
    checkRoot 96 2 48 95 = true ∧
    checkRoot 96 3 4 95 = true :=
  ⟨MinModulusSeven.Cert96.P2_c0, MinModulusSeven.Cert96.P2_c1, MinModulusSeven.Cert96.P2_c2, MinModulusSeven.Cert96.P2_c3, MinModulusSeven.Cert96.P2_c4, MinModulusSeven.Cert96.P2_c5, MinModulusSeven.Cert96.P2_c6, MinModulusSeven.Cert96.P2_c7⟩
