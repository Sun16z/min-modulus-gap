import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c0 : checkUnitRange 118 57 11 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c1 : checkUnitRange 118 57 15 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c2 : checkUnitRange 118 57 19 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c3 : checkRoot 118 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c4 : checkRoot 118 2 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c5 : checkRoot 118 2 14 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert118.P5_c6 : checkRoot 118 2 20 27 = true := by decide +kernel

theorem solution :
    checkUnitRange 118 57 11 14 = true ∧
    checkUnitRange 118 57 15 18 = true ∧
    checkUnitRange 118 57 19 116 = true ∧
    checkRoot 118 2 3 9 = true ∧
    checkRoot 118 2 10 13 = true ∧
    checkRoot 118 2 14 19 = true ∧
    checkRoot 118 2 20 27 = true :=
  ⟨MinModulusSeven.Cert118.P5_c0, MinModulusSeven.Cert118.P5_c1, MinModulusSeven.Cert118.P5_c2, MinModulusSeven.Cert118.P5_c3, MinModulusSeven.Cert118.P5_c4, MinModulusSeven.Cert118.P5_c5, MinModulusSeven.Cert118.P5_c6⟩
