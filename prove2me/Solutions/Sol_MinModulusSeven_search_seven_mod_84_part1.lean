import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c0 : checkUnitRange 84 23 10 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c1 : checkUnitRange 84 23 15 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c2 : checkUnitRange 84 23 34 82 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c3 : checkRoot 84 2 3 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c4 : checkRoot 84 2 32 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c5 : checkRoot 84 3 4 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c6 : checkRoot 84 4 5 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c7 : checkRoot 84 6 7 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c8 : checkRoot 84 7 8 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c9 : checkRoot 84 12 13 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c10 : checkRoot 84 14 15 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c11 : checkRoot 84 21 22 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c12 : checkRoot 84 28 29 83 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert84.P1_c13 : checkRoot 84 42 43 83 = true := by decide +kernel

theorem solution :
    checkUnitRange 84 23 10 14 = true ∧
    checkUnitRange 84 23 15 33 = true ∧
    checkUnitRange 84 23 34 82 = true ∧
    checkRoot 84 2 3 31 = true ∧
    checkRoot 84 2 32 83 = true ∧
    checkRoot 84 3 4 83 = true ∧
    checkRoot 84 4 5 83 = true ∧
    checkRoot 84 6 7 83 = true ∧
    checkRoot 84 7 8 83 = true ∧
    checkRoot 84 12 13 83 = true ∧
    checkRoot 84 14 15 83 = true ∧
    checkRoot 84 21 22 83 = true ∧
    checkRoot 84 28 29 83 = true ∧
    checkRoot 84 42 43 83 = true :=
  ⟨MinModulusSeven.Cert84.P1_c0, MinModulusSeven.Cert84.P1_c1, MinModulusSeven.Cert84.P1_c2, MinModulusSeven.Cert84.P1_c3, MinModulusSeven.Cert84.P1_c4, MinModulusSeven.Cert84.P1_c5, MinModulusSeven.Cert84.P1_c6, MinModulusSeven.Cert84.P1_c7, MinModulusSeven.Cert84.P1_c8, MinModulusSeven.Cert84.P1_c9, MinModulusSeven.Cert84.P1_c10, MinModulusSeven.Cert84.P1_c11, MinModulusSeven.Cert84.P1_c12, MinModulusSeven.Cert84.P1_c13⟩
