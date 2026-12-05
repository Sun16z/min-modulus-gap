import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c0 : checkUnit 106 51 7 8 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c1 : checkUnit 106 51 7 66 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c2 : checkUnitRange 106 51 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c3 : checkUnitRange 106 51 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c4 : checkUnitRange 106 51 11 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c5 : checkUnitRange 106 51 23 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c6 : checkRoot 106 2 3 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert106.P2_c7 : checkRoot 106 2 14 27 = true := by decide +kernel

theorem solution :
    checkUnit 106 51 7 8 65 = true ∧
    checkUnit 106 51 7 66 105 = true ∧
    checkUnitRange 106 51 8 8 = true ∧
    checkUnitRange 106 51 9 10 = true ∧
    checkUnitRange 106 51 11 22 = true ∧
    checkUnitRange 106 51 23 104 = true ∧
    checkRoot 106 2 3 13 = true ∧
    checkRoot 106 2 14 27 = true :=
  ⟨MinModulusSeven.Cert106.P2_c0, MinModulusSeven.Cert106.P2_c1, MinModulusSeven.Cert106.P2_c2, MinModulusSeven.Cert106.P2_c3, MinModulusSeven.Cert106.P2_c4, MinModulusSeven.Cert106.P2_c5, MinModulusSeven.Cert106.P2_c6, MinModulusSeven.Cert106.P2_c7⟩
