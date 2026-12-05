import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c0 : checkRoot 120 2 32 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c1 : checkRoot 120 2 36 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c2 : checkRoot 120 2 42 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c3 : checkRoot 120 2 54 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c4 : checkRoot 120 2 68 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P15_c5 : checkRoot 120 3 4 26 = true := by decide +kernel

theorem solution :
    checkRoot 120 2 32 35 = true ∧
    checkRoot 120 2 36 41 = true ∧
    checkRoot 120 2 42 53 = true ∧
    checkRoot 120 2 54 67 = true ∧
    checkRoot 120 2 68 119 = true ∧
    checkRoot 120 3 4 26 = true :=
  ⟨MinModulusSeven.Cert120.P15_c0, MinModulusSeven.Cert120.P15_c1, MinModulusSeven.Cert120.P15_c2, MinModulusSeven.Cert120.P15_c3, MinModulusSeven.Cert120.P15_c4, MinModulusSeven.Cert120.P15_c5⟩
