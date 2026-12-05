import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c0 : checkUnitRange 114 35 21 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c1 : checkUnitRange 114 35 27 112 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c2 : checkRoot 114 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c3 : checkRoot 114 2 10 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c4 : checkRoot 114 2 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert114.P7_c5 : checkRoot 114 2 22 31 = true := by decide +kernel

theorem solution :
    checkUnitRange 114 35 21 26 = true ∧
    checkUnitRange 114 35 27 112 = true ∧
    checkRoot 114 2 3 9 = true ∧
    checkRoot 114 2 10 15 = true ∧
    checkRoot 114 2 16 21 = true ∧
    checkRoot 114 2 22 31 = true :=
  ⟨MinModulusSeven.Cert114.P7_c0, MinModulusSeven.Cert114.P7_c1, MinModulusSeven.Cert114.P7_c2, MinModulusSeven.Cert114.P7_c3, MinModulusSeven.Cert114.P7_c4, MinModulusSeven.Cert114.P7_c5⟩
