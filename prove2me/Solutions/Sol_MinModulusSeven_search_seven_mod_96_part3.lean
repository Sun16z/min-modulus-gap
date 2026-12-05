import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c0 : checkRoot 96 4 5 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c1 : checkRoot 96 6 7 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c2 : checkRoot 96 8 9 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c3 : checkRoot 96 12 13 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c4 : checkRoot 96 16 17 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c5 : checkRoot 96 24 25 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c6 : checkRoot 96 32 33 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert96.P3_c7 : checkRoot 96 48 49 95 = true := by decide +kernel

theorem solution :
    checkRoot 96 4 5 95 = true ∧
    checkRoot 96 6 7 95 = true ∧
    checkRoot 96 8 9 95 = true ∧
    checkRoot 96 12 13 95 = true ∧
    checkRoot 96 16 17 95 = true ∧
    checkRoot 96 24 25 95 = true ∧
    checkRoot 96 32 33 95 = true ∧
    checkRoot 96 48 49 95 = true :=
  ⟨MinModulusSeven.Cert96.P3_c0, MinModulusSeven.Cert96.P3_c1, MinModulusSeven.Cert96.P3_c2, MinModulusSeven.Cert96.P3_c3, MinModulusSeven.Cert96.P3_c4, MinModulusSeven.Cert96.P3_c5, MinModulusSeven.Cert96.P3_c6, MinModulusSeven.Cert96.P3_c7⟩
