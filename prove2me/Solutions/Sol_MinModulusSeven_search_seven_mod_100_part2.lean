import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c0 : checkUnitRange 100 39 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c1 : checkUnitRange 100 39 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c2 : checkUnitRange 100 39 14 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c3 : checkUnitRange 100 39 19 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c4 : checkRoot 100 2 3 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c5 : checkRoot 100 2 16 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c6 : checkRoot 100 2 34 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c7 : checkRoot 100 4 5 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c8 : checkRoot 100 5 6 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c9 : checkRoot 100 10 11 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c10 : checkRoot 100 20 21 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c11 : checkRoot 100 25 26 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert100.P2_c12 : checkRoot 100 50 51 99 = true := by decide +kernel

theorem solution :
    checkUnitRange 100 39 9 9 = true ∧
    checkUnitRange 100 39 10 13 = true ∧
    checkUnitRange 100 39 14 18 = true ∧
    checkUnitRange 100 39 19 98 = true ∧
    checkRoot 100 2 3 15 = true ∧
    checkRoot 100 2 16 33 = true ∧
    checkRoot 100 2 34 99 = true ∧
    checkRoot 100 4 5 99 = true ∧
    checkRoot 100 5 6 99 = true ∧
    checkRoot 100 10 11 99 = true ∧
    checkRoot 100 20 21 99 = true ∧
    checkRoot 100 25 26 99 = true ∧
    checkRoot 100 50 51 99 = true :=
  ⟨MinModulusSeven.Cert100.P2_c0, MinModulusSeven.Cert100.P2_c1, MinModulusSeven.Cert100.P2_c2, MinModulusSeven.Cert100.P2_c3, MinModulusSeven.Cert100.P2_c4, MinModulusSeven.Cert100.P2_c5, MinModulusSeven.Cert100.P2_c6, MinModulusSeven.Cert100.P2_c7, MinModulusSeven.Cert100.P2_c8, MinModulusSeven.Cert100.P2_c9, MinModulusSeven.Cert100.P2_c10, MinModulusSeven.Cert100.P2_c11, MinModulusSeven.Cert100.P2_c12⟩
