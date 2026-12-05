import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c0 : checkUnitRange 92 43 7 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c1 : checkUnitRange 92 43 9 90 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c2 : checkRoot 92 2 3 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c3 : checkRoot 92 2 28 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c4 : checkRoot 92 4 5 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c5 : checkRoot 92 23 24 91 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert92.P1_c6 : checkRoot 92 46 47 91 = true := by decide +kernel

theorem solution :
    checkUnitRange 92 43 7 8 = true ∧
    checkUnitRange 92 43 9 90 = true ∧
    checkRoot 92 2 3 27 = true ∧
    checkRoot 92 2 28 91 = true ∧
    checkRoot 92 4 5 91 = true ∧
    checkRoot 92 23 24 91 = true ∧
    checkRoot 92 46 47 91 = true :=
  ⟨MinModulusSeven.Cert92.P1_c0, MinModulusSeven.Cert92.P1_c1, MinModulusSeven.Cert92.P1_c2, MinModulusSeven.Cert92.P1_c3, MinModulusSeven.Cert92.P1_c4, MinModulusSeven.Cert92.P1_c5, MinModulusSeven.Cert92.P1_c6⟩
