import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c0 : checkUnitRange 120 31 26 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c1 : checkUnitRange 120 31 27 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c2 : checkUnitRange 120 31 29 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c3 : checkUnitRange 120 31 34 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c4 : checkUnitRange 120 31 39 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c5 : checkRoot 120 2 3 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P13_c6 : checkRoot 120 2 6 7 = true := by decide +kernel

theorem solution :
    checkUnitRange 120 31 26 26 = true ∧
    checkUnitRange 120 31 27 28 = true ∧
    checkUnitRange 120 31 29 33 = true ∧
    checkUnitRange 120 31 34 38 = true ∧
    checkUnitRange 120 31 39 118 = true ∧
    checkRoot 120 2 3 5 = true ∧
    checkRoot 120 2 6 7 = true :=
  ⟨MinModulusSeven.Cert120.P13_c0, MinModulusSeven.Cert120.P13_c1, MinModulusSeven.Cert120.P13_c2, MinModulusSeven.Cert120.P13_c3, MinModulusSeven.Cert120.P13_c4, MinModulusSeven.Cert120.P13_c5, MinModulusSeven.Cert120.P13_c6⟩
