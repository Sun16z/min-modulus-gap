import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c0 : checkRoot 90 2 3 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c1 : checkRoot 90 2 22 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c2 : checkRoot 90 3 4 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c3 : checkRoot 90 5 6 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c4 : checkRoot 90 6 7 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c5 : checkRoot 90 9 10 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c6 : checkRoot 90 10 11 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c7 : checkRoot 90 15 16 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c8 : checkRoot 90 18 19 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c9 : checkRoot 90 30 31 89 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert90.P2_c10 : checkRoot 90 45 46 89 = true := by decide +kernel

theorem solution :
    checkRoot 90 2 3 21 = true ∧
    checkRoot 90 2 22 89 = true ∧
    checkRoot 90 3 4 89 = true ∧
    checkRoot 90 5 6 89 = true ∧
    checkRoot 90 6 7 89 = true ∧
    checkRoot 90 9 10 89 = true ∧
    checkRoot 90 10 11 89 = true ∧
    checkRoot 90 15 16 89 = true ∧
    checkRoot 90 18 19 89 = true ∧
    checkRoot 90 30 31 89 = true ∧
    checkRoot 90 45 46 89 = true :=
  ⟨MinModulusSeven.Cert90.P2_c0, MinModulusSeven.Cert90.P2_c1, MinModulusSeven.Cert90.P2_c2, MinModulusSeven.Cert90.P2_c3, MinModulusSeven.Cert90.P2_c4, MinModulusSeven.Cert90.P2_c5, MinModulusSeven.Cert90.P2_c6, MinModulusSeven.Cert90.P2_c7, MinModulusSeven.Cert90.P2_c8, MinModulusSeven.Cert90.P2_c9, MinModulusSeven.Cert90.P2_c10⟩
