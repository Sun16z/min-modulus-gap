import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c0 : checkRoot 88 2 3 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c1 : checkRoot 88 2 38 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c2 : checkRoot 88 4 5 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c3 : checkRoot 88 8 9 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c4 : checkRoot 88 11 12 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c5 : checkRoot 88 22 23 87 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert88.P1_c6 : checkRoot 88 44 45 87 = true := by decide +kernel

theorem solution :
    checkRoot 88 2 3 37 = true ∧
    checkRoot 88 2 38 87 = true ∧
    checkRoot 88 4 5 87 = true ∧
    checkRoot 88 8 9 87 = true ∧
    checkRoot 88 11 12 87 = true ∧
    checkRoot 88 22 23 87 = true ∧
    checkRoot 88 44 45 87 = true :=
  ⟨MinModulusSeven.Cert88.P1_c0, MinModulusSeven.Cert88.P1_c1, MinModulusSeven.Cert88.P1_c2, MinModulusSeven.Cert88.P1_c3, MinModulusSeven.Cert88.P1_c4, MinModulusSeven.Cert88.P1_c5, MinModulusSeven.Cert88.P1_c6⟩
