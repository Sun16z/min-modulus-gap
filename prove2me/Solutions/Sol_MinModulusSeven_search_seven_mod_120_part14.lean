import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c0 : checkRoot 120 2 8 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c1 : checkRoot 120 2 10 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c2 : checkRoot 120 2 12 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c3 : checkRoot 120 2 14 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c4 : checkRoot 120 2 18 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c5 : checkRoot 120 2 20 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c6 : checkRoot 120 2 24 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert120.P14_c7 : checkRoot 120 2 27 31 = true := by decide +kernel

theorem solution :
    checkRoot 120 2 8 9 = true ∧
    checkRoot 120 2 10 11 = true ∧
    checkRoot 120 2 12 13 = true ∧
    checkRoot 120 2 14 17 = true ∧
    checkRoot 120 2 18 19 = true ∧
    checkRoot 120 2 20 23 = true ∧
    checkRoot 120 2 24 26 = true ∧
    checkRoot 120 2 27 31 = true :=
  ⟨MinModulusSeven.Cert120.P14_c0, MinModulusSeven.Cert120.P14_c1, MinModulusSeven.Cert120.P14_c2, MinModulusSeven.Cert120.P14_c3, MinModulusSeven.Cert120.P14_c4, MinModulusSeven.Cert120.P14_c5, MinModulusSeven.Cert120.P14_c6, MinModulusSeven.Cert120.P14_c7⟩
